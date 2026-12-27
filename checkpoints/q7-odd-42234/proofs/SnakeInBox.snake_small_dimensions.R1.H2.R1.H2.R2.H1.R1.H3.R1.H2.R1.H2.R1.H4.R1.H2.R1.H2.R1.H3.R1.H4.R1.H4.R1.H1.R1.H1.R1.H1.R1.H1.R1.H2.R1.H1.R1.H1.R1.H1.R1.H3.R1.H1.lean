import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7449960551) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 3318163) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557138605) (lf 136354006221012)) (node (node (lf 117110136283283) (lf 16577781975) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 5570601027) (lf 6376054815)) (node (node (lf 837756402579759250) (lf 141304157569216) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824099) (lf 1753174) (lf 12550824099) (lf 12550824099)) (lf 129206375243971) (lf 135805726957799)) (node (node (lf 6644080675) (lf 3244331) (lf 6644080675) (lf 6644080675)) (lf 136902151184537) (lf 5704933395) (lf 138004750246123))) (node (node (node (lf 147339658756124) (lf 1080995317913600174) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289445) (lf 3539303) (lf 128104984289445) (lf 128104984289445)) (lf 532543) (lf 122610379350227)) (node (node (lf 5838725143) (lf 141303956054201) (lf 5838725143) (lf 5838725143)) (node (lf 12819243183) (lf 126455112319016) (lf 12819243183) (lf 12819243183)) (lf 46734412128323) (lf 7181459523)) (node (node (lf 10805813403) (lf 3178761) (lf 10805813403) (lf 10805813403)) (node (lf 99517816152213) (lf 1917034) (lf 99517816152213) (lf 99517816152213)) (lf 6241787981) (lf 9076870068535266164902)) (node (node (lf 1351717) (lf 3522871) (lf 1351717) (lf 1351717)) (lf 105016045559987) (lf 8043744303020015894674) (lf 1941613))) (node (node (node (lf 5570207763) (lf 141303419347177) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 3457393) (lf 102816082665643) (lf 102816082665643)) (lf 35738221944865) (lf 9224362949183415074970)) (node (node (lf 88520954929301) (lf 208915598770268) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 138550545711156) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 59930162520101)) (node (node (lf 4228112411) (lf 3277077) (lf 4228112411) (lf 4228112411)) (node (lf 1396146674166186006) (lf 136355548954736) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1695823) (lf 8121032805)) (node (node (lf 125906229436579) (lf 3227975) (lf 125906229436579) (lf 125906229436579)) (lf 9224227824150619963546) (lf 119311307415701) (lf 68726792429613))) (node (node (node (lf 29138736029715) (lf 811059) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 3187075) (lf 3020251173) (lf 3020251173)) (lf 106115557171361) (lf 139103053766861)) (node (node (lf 32437539397651) (lf 1153060609606779068) (lf 32437539397651) (lf 32437539397651)) (node (lf 1080961229026328744) (lf 125357211287616) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5436399685) (lf 130307497435301)) (node (node (lf 1318945) (lf 3457315) (lf 1318945) (lf 1318945)) (lf 66524816023605) (lf 14966972615) (lf 136905372803241)) (node (node (lf 6912532515) (lf 3473749) (lf 6912532515) (lf 6912532515)) (lf 68723839311917) (lf 119311441748167) (lf 139104396091565)))) (node (node (node (node (lf 1335443) (lf 7449927759) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 3342691) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139101174472861) (lf 1794139)) (node (node (lf 117110136348821) (lf 206716307046456) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 14161584323) (lf 122610177982670)) (node (node (lf 981886983952621714) (lf 3195139) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661834789) (lf 131955757547606) (lf 33538661834789) (lf 33538661834789)) (lf 129207314800843) (lf 135805324288167)) (node (node (lf 6644129827) (lf 3309873) (lf 6644129827) (lf 6644129827)) (lf 1116998273120764056) (lf 6107586627) (lf 138004616011947))) (node (node (node (lf 13691617436) (lf 62129856946257) (lf 13691617436) (lf 13691617436)) (node (lf 6789194545579406164104) (lf 3457387) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228341807) (lf 121510733439179)) (node (node (lf 118208171548823) (lf 1153058410315055288) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 138549740404776) (lf 16040452267) (lf 16040452267)) (lf 6778626117) (lf 15772459235)) (node (node (lf 10805813397) (lf 3260685) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571364) (lf 126459138850916) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315628109) (lf 66527500755045)) (node (node (lf 29140078370853) (lf 3522875) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648939) (lf 46734814781461) (lf 62129722712109))) (node (node (node (lf 82814444134824463330082835) (lf 141303419347121) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167038635) (lf 3424627) (lf 129205167038635) (lf 129205167038635)) (lf 11806208974138999439392) (lf 68725718605909)) (node (node (lf 119309428007063) (lf 1711436585126035516) (lf 119309428007063) (lf 119309428007063)) (node (lf 11216124835161333661736) (lf 119859250413626) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 6912925767) (lf 13134550210374361710628)) (node (node (lf 6375858207) (lf 3375385) (lf 6375858207) (lf 6375858207)) (lf 4362543157) (lf 6375989323) (lf 66528037642281)) (node (node (lf 125906229502117) (lf 3457353) (lf 125906229502117) (lf 125906229502117)) (lf 35738222026805) (lf 972894631594852500) (lf 139104396091627))) (node (node (node (lf 29139004497941) (lf 2023651) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 3416479) (lf 4094042157) (lf 4094042157)) (lf 141300197728417) (lf 1135028616763703500)) (node (node (lf 10404224882845128286226) (lf 901214) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 434227) (lf 136352327729216) (lf 434227) (lf 434227)) (lf 1477237857080344584) (lf 1062975421309026468)) (node (node (lf 1297071879269629980) (lf 3309861) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 35737953443865) (lf 1712209) (lf 1117024664621465768)) (node (node (lf 127004935774371) (lf 3408215) (lf 127004935774371) (lf 127004935774371)) (lf 95507501207548606221221916) (lf 119311441649815) (lf 9298240007368016167084)))) (node (node (node (node (lf 1122313) (lf 132507192090831) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 3457381) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401697964) (lf 51133398278219)) (node (node (lf 954862087519273109) (lf 141303956300009) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3154468903) (lf 98967321215016) (lf 3154468903) (lf 3154468903)) (lf 15235342531) (lf 1859683)) (node (node (lf 4093878299) (lf 3293443) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782356) (lf 125358956118106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173398221003) (lf 135805726941383)) (node (node (lf 12013838499) (lf 3473717) (lf 12013838499) (lf 12013838499)) (lf 34638710399019) (lf 14698586323) (lf 131407411765419))) (node (node (node (lf 1433759) (lf 13577312605488242360368) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 3309933) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405487) (lf 122610245066955)) (node (node (lf 117658348617879) (lf 16980599003) (lf 117658348617879) (lf 117658348617879)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 15504007363)) (node (node (lf 14832345237) (lf 3211535) (lf 14832345237) (lf 14832345237)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 7584161895)) (node (node (lf 10773132750418941878306) (lf 3309885) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105015911276699) (lf 1531270608053633044) (lf 68726792478797))) (node (node (node (lf 14161191059) (lf 132506789224625) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 3252619) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744829) (lf 68725718556749)) (node (node (lf 119309428007061) (lf 139105067180221) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751783081) (lf 128655343566906) (lf 106114751783081) (lf 106114751783081)) (lf 118211393151171) (lf 128108474425541)) (node (node (lf 14966595743) (lf 3162395) (lf 14966595743) (lf 14966595743)) (lf 4362543145) (lf 7449862223) (lf 136904835916005)) (node (node (lf 1026919682631049378) (lf 3244363) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 33539064504365) (lf 52232641470535) (lf 130307900350669))) (node (node (node (lf 10182836931263069331474) (lf 2056403) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315365933) (lf 3539325) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545776) (lf 9298154428528259072156)) (node (node (lf 120407194837147) (lf 7382745150) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 1736788) (lf 483379) (lf 483379)) (lf 58829979623499) (lf 56631493189671)) (node (node (lf 88521290514584) (lf 3309863) (lf 88521290514584) (lf 88521290514584)) (lf 106115288703145) (lf 132505178595533) (lf 59930565173323)) (node (node (lf 126455112851618) (lf 3539287) (lf 126455112851618) (lf 126455112851618)) (lf 106115557187757) (lf 9076798002144061571222) (lf 9298240007367613317292)))) (node (node (node (node (lf 1376393) (lf 131407411994831) (lf 1376393) (lf 1376393)) (node (lf 128105521160359) (lf 3408231) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808193998979228) (lf 12765570287955625001034)) (node (node (lf 2080579607) (lf 136905775456441) (lf 2080579607) (lf 2080579607)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 6778806307)) (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447603) (lf 136354072559706) (lf 103916265447603) (lf 103916265447603)) (lf 5167996997) (lf 9076870068535266394310)) (node (node (lf 15235080355) (lf 3408183) (lf 15235080355) (lf 15235080355)) (lf 11584834534455804051482) (lf 14430134467) (lf 8781713157805590528170))) (node (node (node (lf 1204243) (lf 132507192107185) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 3309935) (lf 58827831894059) (lf 58827831894059)) (lf 105565935485086) (lf 9224371956933029675210)) (node (node (lf 10330428900450345598996) (lf 16846119099) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446959) (lf 126455917625396) (lf 62126769446959) (lf 62126769446959)) (lf 125358017388738) (lf 8634112179769926238370)) (node (node (lf 2214846491) (lf 3326223) (lf 2214846491) (lf 2214846491)) (node (lf 3422871575) (lf 138553901154406) (lf 3422871575) (lf 3422871575)) (lf 14832738501) (lf 7047274537)) (node (node (lf 99517145063587) (lf 3440961) (lf 99517145063587) (lf 99517145063587)) (lf 102816351084699) (lf 119311307530389) (lf 62129722662957))) (node (node (node (lf 12013756563) (lf 9445818464107209818288) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 3449251) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691323553) (lf 12839492372788570325020)) (node (node (lf 7969822186296669536392) (lf 141304224522429) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 116561118134336) (lf 132503030833321) (lf 132503030833321)) (lf 117661570228418) (lf 125909316706469)) (node (node (lf 12819095703) (lf 3178785) (lf 12819095703) (lf 12819095703)) (lf 8120639529) (lf 16040730831) (lf 136904835915945)) (node (node (lf 56627600613411) (lf 3162451) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860061) (lf 1540282755446358038) (lf 139104396091621))) (node (node (node (lf 99516071190675) (lf 1728691) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 9445602263833815416992) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 141304224686273) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840787) (lf 131955623329876) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 13208337187768711561254)) (node (node (lf 1335331) (lf 3457321) (lf 1335331) (lf 1335331)) (lf 136901614280873) (lf 1728595) (lf 13355938164705535475754)) (node (node (lf 26940786663461) (lf 3195229) (lf 26940786663461) (lf 26940786663461)) (lf 103916399665309) (lf 136903762043093) (lf 7584211047))))) (node (node (node (node (node (lf 548883) (lf 61030076833839) (lf 548883) (lf 548883)) (node (lf 89464347790445215167578120) (lf 3342687) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557138589) (lf 119311374647448)) (node (node (lf 99516339658901) (lf 136356019618006) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 1245208) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 12913148743045081579550)) (node (node (lf 981871590655615122) (lf 141303889133760) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 2886000675) (lf 3309867) (lf 2886000675) (lf 2886000675)) (lf 136901614182553) (lf 6107619411) (lf 131407546245323))) (node (node (node (lf 1417373) (lf 1080995317645164718) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 3359083) (lf 128105521160357) (lf 128105521160357)) (lf 4362592303) (lf 122610379350219)) (node (node (lf 10256777031044749778962) (lf 136904835801273) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 55530505150531) (lf 7181459491)) (node (node (lf 10537361557) (lf 3178765) (lf 10537361557) (lf 10537361557)) (node (lf 103916265447573) (lf 1966192) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 9076870067985174806694)) (node (node (lf 29139809902627) (lf 3359035) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559979) (lf 1744981) (lf 62129722712165))) (node (node (node (lf 1812127763) (lf 132507057856721) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 3482023) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568176) (lf 9224371956382669815962)) (node (node (lf 101715094462613) (lf 208915598770236) (lf 101715094462613) (lf 101715094462613)) (node (lf 11215908654132681343016) (lf 105565599039546) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 5839052867) (lf 55531981545509)) (node (node (lf 6375596059) (lf 3211543) (lf 6375596059) (lf 6375596059)) (node (lf 1396149973103722518) (lf 138554572243056) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 5436465223) (lf 66527500738601)) (node (node (lf 99517413531813) (lf 3375433) (lf 99517413531813) (lf 99517413531813)) (lf 9224218816401005428890) (lf 121510330671253) (lf 110016382146554406048989228))) (node (node (node (lf 46730922074131) (lf 679987) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009387) (lf 3219847) (lf 4094009387) (lf 4094009387)) (lf 141300197728441) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 1139548160517701820) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080969475564880044) (lf 126456722931776) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 4765294601) (lf 1062977070778040516)) (node (node (lf 35736342749209) (lf 3178789) (lf 35736342749209) (lf 35736342749209)) (lf 31339638497305) (lf 16040714439) (lf 1117024664621465828)) (node (node (lf 6912598055) (lf 3490133) (lf 6912598055) (lf 6912598055)) (lf 68723839311901) (lf 122610110881991) (lf 139104127590605)))) (node (node (node (node (lf 1597587) (lf 7449927727) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 3375461) (lf 97318121824421) (lf 97318121824421)) (lf 139100905971885) (lf 52233044189267)) (node (node (lf 810733705035423890) (lf 25233924152) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 15235326147) (lf 122610177982622)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (node (lf 33538661834773) (lf 136353804124246) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 87650737709102135901454371) (lf 3375413) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1116994424494424216) (lf 6107586579) (lf 130307900137643))) (node (node (node (lf 385055) (lf 62129856716849) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 3178861) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228341791) (lf 121510733439131)) (node (node (lf 118208171532435) (lf 1121531562716496056) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 6778691653) (lf 15369789635)) (node (node (lf 12684894365) (lf 3293453) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163571348) (lf 128658162139236) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 7047274597)) (node (node (lf 55528357437477) (lf 3178813) (lf 55528357437477) (lf 55528357437477)) (lf 103916399648923) (lf 51132995510293) (lf 68726792478821))) (node (node (node (lf 10134659219) (lf 132507057660081) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 3473779) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421881) (lf 51133398294557)) (node (node (lf 88520954912905) (lf 141304224768237) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318524526761) (lf 1523770) (lf 97318524526761) (lf 97318524526761)) (lf 56630687883331) (lf 13134568224772871192612)) (node (node (lf 10805829787) (lf 3408153) (lf 10805829787) (lf 10805829787)) (lf 3825639465) (lf 7449731147) (lf 7584161833)) (node (node (lf 810742502202319010) (lf 3490121) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738222026797) (lf 990909030104334484) (lf 132507057873101))) (node (node (node (lf 46731190542357) (lf 2023635) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 3441021) (lf 7315267629) (lf 7315267629)) (lf 141300197695665) (lf 995415378645057692)) (node (node (lf 10404368998033204142098) (lf 901182) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959857203) (lf 138551351017536) (lf 3959857203) (lf 3959857203)) (lf 1477237857751449608) (lf 1062977070777794724)) (node (node (lf 106113677910173) (lf 3162407) (lf 106113677910173) (lf 106113677910173)) (lf 66524816023593) (lf 7583965263) (lf 1117024664621449384)) (node (node (lf 127005338443943) (lf 3424599) (lf 127005338443943) (lf 127005338443943)) (lf 95509714830349899919622172) (lf 122609976533143) (lf 8855504637150434525356)))) (node (node (node (node (lf 2751668233) (lf 132507192090799) (lf 2751668233) (lf 2751668233)) (node (lf 101716705222823) (lf 3506533) (lf 101716705222823) (lf 101716705222823)) (lf 9298023808194401697948) (lf 51133398278171)) (node (node (lf 1237015) (lf 141303956299993) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 14161633475) (lf 6913040483)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (node (lf 11363446580124630417428) (lf 126458467762266) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173263995074) (lf 135805726941351)) (node (node (lf 15235063971) (lf 3506485) (lf 15235063971) (lf 15235063971)) (lf 34638710399003) (lf 14295916739) (lf 129207851638955))) (node (node (node (lf 1695903) (lf 13577312604388730732592) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 3342701) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405471) (lf 122610245066907)) (node (node (lf 117658348609682) (lf 16980598971) (lf 117658348609682) (lf 117658348609682)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 15504007331)) (node (node (lf 14832607389) (lf 3244303) (lf 14832607389) (lf 14832607389)) (node (lf 4228325415) (lf 128658296356966) (lf 4228325415) (lf 4228325415)) (lf 14027432133) (lf 62129454243881)) (node (node (lf 10773348923201055662114) (lf 3350935) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105015911211163) (lf 12544200348022960848916) (lf 68726792478765))) (node (node (node (lf 10403111059) (lf 9445818464107210014928) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 3375481) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389105) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 139105067049149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 127007486173379) (lf 128108474425509)) (node (node (lf 10671579287) (lf 3195163) (lf 10671579287) (lf 10671579287)) (lf 4362543129) (lf 14027448523) (lf 128108608659625)) (node (node (lf 1026919682631073957) (lf 3342667) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 33539064504349) (lf 52232641470487) (lf 130307900350637))) (node (node (node (lf 10182981046451145187346) (lf 2056371) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879686315) (lf 3383707) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545760) (lf 1135028616360984732)) (node (node (lf 102814874558611) (lf 7382745150) (lf 102814874558611) (lf 102814874558611)) (node (lf 417827) (lf 125358553464916) (lf 417827) (lf 417827)) (lf 58829979639883) (lf 61029808136231)) (node (node (lf 105563922088092) (lf 3375401) (lf 105563922088092) (lf 105563922088092)) (lf 106115288703129) (lf 14027440332) (lf 59930565173291)) (node (node (lf 126455515512999) (lf 3359067) (lf 126455515512999) (lf 126455515512999)) (lf 106115557187741) (lf 9076770979996205891734) (lf 1957999)))) (node (node (node (node (lf 368669) (lf 131407411994799) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 3424615) (lf 128104447402121) (lf 128104447402121)) (lf 1564735) (lf 12765570287955625000986)) (node (node (lf 47830836387863) (lf 136905775325369) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 5167947843) (lf 7181492323)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (node (lf 101716973740197) (lf 138553095848026) (lf 101716973740197) (lf 101716973740197)) (lf 6241755211) (lf 9076870068535266394278)) (node (node (lf 12013887651) (lf 3424567) (lf 12013887651) (lf 12013887651)) (lf 11584834534455803985946) (lf 14430134419) (lf 9224444023324234301610))) (node (node (node (lf 1543675923) (lf 141303419363561) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 3375473) (lf 58827831861283) (lf 58827831861283)) (lf 105015844126878) (lf 8191345281055680184474)) (node (node (lf 10330428896601853558792) (lf 1135045110511911098) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737416605737) (lf 128654940913716) (lf 35737416605737) (lf 35737416605737)) (lf 125358554259650) (lf 1876069)) (node (node (lf 4228128799) (lf 3522835) (lf 4228128799) (lf 4228128799)) (node (lf 4228177943) (lf 131957099724906) (lf 4228177943) (lf 4228177943)) (lf 15906480325) (lf 66528037642341)) (node (node (lf 125905424130211) (lf 3473729) (lf 125905424130211) (lf 125905424130211)) (lf 7010609527555859234970) (lf 121510330785941) (lf 68727060930637))) (node (node (node (lf 14161240211) (lf 9445818464106941382832) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 3473785) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744817) (lf 121510733455565)) (node (node (lf 7969822190145161576584) (lf 139104127525053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607917) (lf 117660629778496) (lf 132504104607917) (lf 132504104607917)) (lf 126457663250626) (lf 130307766132933)) (node (node (lf 14966579351) (lf 3211553) (lf 14966579351) (lf 14966579351)) (lf 8120639513) (lf 13893198023) (lf 136905372803301)) (node (node (lf 3154452519) (lf 3375445) (lf 3154452519) (lf 3154452519)) (lf 35738221977645) (lf 1540278906820018198) (lf 132507057823949))) (node (node (node (lf 117108257235091) (lf 1126035161941164210) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 105563317338136) (lf 11879686309) (lf 11879686309)) (lf 1597507) (lf 6376087631)) (node (node (lf 120407194820755) (lf 141303956250817) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550840499) (lf 136353669906516) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 13208364209916567142438)) (node (node (lf 2617548835) (lf 3522857) (lf 2617548835) (lf 2617548835)) (lf 136901614280857) (lf 5839167571) (lf 13355929156955920744490)) (node (node (lf 26940786663433) (lf 3277149) (lf 26940786663433) (lf 26940786663433)) (lf 139100906021045) (lf 119311441764505) (lf 62129856897103))))) (node (node (node (node (node (lf 548899) (lf 7449960527) (lf 548899) (lf 548899)) (node (lf 89464347826474012186542088) (lf 3514795) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139101174472885) (lf 136354006220952)) (node (node (lf 117108525703317) (lf 2039929) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 981886983952629915) (lf 3162371) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 837768498751226002) (lf 126458199326806) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 3422871587) (lf 3178801) (lf 3422871587) (lf 3422871587)) (lf 864792845361676440) (lf 5839151171) (lf 131407546245291))) (node (node (node (lf 1679517) (lf 1076488969238724782) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 3391851) (lf 128104447385737) (lf 128104447385737)) (lf 4362592287) (lf 138003676373211)) (node (node (lf 87421443301523) (lf 1153058410315186392) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 131952670539816) (lf 11745452199) (lf 11745452199)) (lf 55531042021443) (lf 106993846205060452603936802)) (node (node (lf 12684861595) (lf 3195149) (lf 12684861595) (lf 12684861595)) (node (lf 101716973625493) (lf 2031736) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 1908841)) (node (node (lf 55528088969251) (lf 3391803) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559963) (lf 51132995625029) (lf 68727060930667))) (node (node (node (lf 5570224147) (lf 132507057856689) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 3359091) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568160) (lf 1810525)) (node (node (lf 119307280507029) (lf 208915598639164) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914795126824) (lf 116560715481146) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 6912794691) (lf 13134568226422340206660)) (node (node (lf 4228112407) (lf 3227927) (lf 4228112407) (lf 4228112407)) (node (lf 1396149972701069334) (lf 138555109113976) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6376005711) (lf 7047258153)) (node (node (lf 125905692598437) (lf 3408201) (lf 125905692598437) (lf 125905692598437)) (lf 9224227823600260169882) (lf 990910679573217476) (lf 110016824881924623630434348))) (node (node (node (lf 46731190509587) (lf 203416228479026) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234859) (lf 3375485) (lf 7315234859) (lf 7315234859)) (lf 106115557105825) (lf 139103053717709)) (node (node (lf 50031738740763) (lf 1153060608667254972) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080969475564880040) (lf 128655746220096) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 5436383241) (lf 1062977070778040484)) (node (node (lf 35736342732825) (lf 3195173) (lf 35736342732825) (lf 35736342732825)) (lf 66524279119913) (lf 16040845519) (lf 1080992019110461608)) (node (node (lf 10847144907794660253730) (lf 3539285) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 68723570810925) (lf 135804653084887) (lf 139104127590573)))) (node (node (node (node (lf 1597603) (lf 110620845065368920025317422) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 3391845) (lf 101716168335525) (lf 101716168335525)) (lf 139100905971869) (lf 52233044189259)) (node (node (lf 954848893111279762) (lf 206716307046456) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 122610177917086)) (node (node (lf 2214830107) (lf 3227907) (lf 2214830107) (lf 2214830107)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (lf 981897982156300482) (lf 131407143526567)) (node (node (lf 11208532131) (lf 3391797) (lf 11208532131) (lf 11208532131)) (lf 1116998273120665752) (lf 102157552558725185994768402) (lf 131407411962059))) (node (node (node (lf 647199) (lf 13577312605488510992464) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 3195245) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 516143) (lf 121510733373595)) (node (node (lf 86871620378770) (lf 1153058409375531192) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040452263) (lf 105565196386356) (lf 16040452263) (lf 16040452263)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 14832378013) (lf 3326221) (lf 14832378013) (lf 14832378013)) (node (lf 828761849185206420) (lf 131956697071716) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 57731273498665)) (node (node (lf 55528894308389) (lf 3195197) (lf 55528894308389) (lf 55528894308389)) (lf 103916399583387) (lf 1531274456545771588) (lf 59930565189709))) (node (node (node (lf 10403094675) (lf 141303419314385) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 3506547) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421873) (lf 68725718605901)) (node (node (lf 119307817394325) (lf 141304224768221) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783085) (lf 125356808634426) (lf 106114751783085) (lf 106114751783085)) (lf 56630687948871) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3490073) (lf 10805829783) (lf 10805829783)) (lf 3825639449) (lf 6375989319) (lf 8121032745)) (node (node (lf 1026915284316102818) (lf 3162443) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738222026781) (lf 990910679573102740) (lf 132507057873069))) (node (node (node (lf 46732801155093) (lf 2023603) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 3473789) (lf 4094009381) (lf 4094009381)) (lf 141300197695649) (lf 1135028616763703452)) (node (node (lf 87421711769747) (lf 770110) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187619) (lf 117661971955796) (lf 3557187619) (lf 3557187619)) (lf 1477237857751433224) (lf 1892455)) (node (node (lf 106113677910169) (lf 3211559) (lf 106113677910169) (lf 106113677910169)) (lf 66524816023577) (lf 7583965261) (lf 1925227)) (node (node (lf 127005338427555) (lf 3473751) (lf 127005338427555) (lf 127005338427555)) (lf 95509714816837451367415836) (lf 9076798002144061571270) (lf 9298240007368015970476)))) (node (node (node (node (lf 145138219417609) (lf 132507192058063) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824393) (lf 3539301) (lf 97318121824393) (lf 97318121824393)) (lf 9298023808194401632412) (lf 52232909905995)) (node (node (lf 1677910035) (lf 141303956299961) (lf 1677910035) (lf 1677910035)) (node (lf 7449468971) (lf 105564391079976) (lf 7449468971) (lf 7449468971)) (lf 15235375299) (lf 7181475939)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (node (lf 11363464594523139899412) (lf 128657491050586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 131407143297191)) (node (node (lf 11476983971) (lf 3522869) (lf 11476983971) (lf 11476983971)) (lf 94902964506261946789871642) (lf 14295916691) (lf 9224444023324234498250))) (node (node (node (lf 1695919) (lf 132507192107241) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 3162479) (lf 1400875) (lf 1400875)) (lf 105565935583406) (lf 122610245001371)) (node (node (lf 1253401) (lf 16846250203) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 1474612) (lf 35737416622121) (lf 35737416622121)) (lf 125908377247941) (lf 15772442819)) (node (node (lf 8117414157133615939732) (lf 3260687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228276263) (lf 131956831289446) (lf 4228276263) (lf 4228276263)) (lf 14832771277) (lf 8121032807)) (node (node (lf 10773348927599370608674) (lf 3375425) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 138001528610987) (lf 1531274456545656852) (lf 68727060930661))) (node (node (node (lf 12013723795) (lf 9445818464107210014896) (lf 12013723795) (lf 12013723795)) (node (lf 1053937981860438178) (lf 3408249) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389089) (lf 12839352759550854397980)) (node (node (lf 7969714099905612644488) (lf 141304224653533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3244315) (lf 12819095707) (lf 12819095707)) (lf 8120705081) (lf 14027448519) (lf 136905372803303)) (node (node (lf 1368103) (lf 3178833) (lf 1368103) (lf 1368103)) (lf 68723570860085) (lf 47834326425623) (lf 139104127639757))) (node (node (node (lf 10182981059645553156114) (lf 1859795) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 120407060603027) (lf 141304224751857) (lf 120407060603027) (lf 120407060603027)) (node (lf 417811) (lf 126458065109076) (lf 417811) (lf 417811)) (lf 12175256455500821782594) (lf 13208364209916567371846)) (node (node (lf 105563922088088) (lf 3408169) (lf 105563922088088) (lf 105563922088088)) (lf 136902151184565) (lf 16107839694) (lf 61030076801067)) (node (node (lf 126455515504802) (lf 3391835) (lf 126455515504802) (lf 126455515504802)) (lf 139101174472891) (lf 9076798002144061472918) (lf 62129856929895)))) (node (node (node (node (lf 630813) (lf 1080995317913796814) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 3457383) (lf 101716705222821) (lf 101716705222821)) (lf 4362592315) (lf 12765561280206010400794)) (node (node (lf 5838675991) (lf 141303956185305) (lf 5838675991) (lf 5838675991)) (node (lf 11879702699) (lf 1376296) (lf 11879702699) (lf 11879702699)) (lf 5704818755) (lf 6913024067)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 103915996995749) (lf 1867876) (lf 103915996995749) (lf 103915996995749)) (lf 7315497035) (lf 8781695141208057757862)) (node (node (lf 15235113123) (lf 3473719) (lf 15235113123) (lf 15235113123)) (lf 11584825526706189451290) (lf 14698569923) (lf 9224435015574619766954))) (node (node (node (lf 1812111379) (lf 132507192074417) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 3408241) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 9224371956933029675162)) (node (node (lf 10330428900450345598984) (lf 2072701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (lf 1026937276964839618) (lf 57731139264549)) (node (node (lf 6375612447) (lf 3178773) (lf 6375612447) (lf 6375612447)) (node (lf 1396149973103820838) (lf 136355146301546) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 15906611405) (lf 7584161893)) (node (node (lf 99517413499043) (lf 3522881) (lf 99517413499043) (lf 99517413499043)) (lf 9224227824150620029098) (lf 121510599237829) (lf 68727060930605))) (node (node (node (lf 7748434236364146507923) (lf 9445818463007429755056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 3506553) (lf 1417261) (lf 1417261)) (lf 141300197744801) (lf 139103053766869)) (node (node (lf 7969822190145161560200) (lf 1153060609606910172) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607913) (lf 119859653066816) (lf 132504104607913) (lf 132504104607913)) (lf 126458200121538) (lf 130307766132901)) (node (node (lf 14966841503) (lf 3277089) (lf 14966841503) (lf 14966841503)) (lf 35737953542185) (lf 14966972619) (lf 132506789388457)) (node (node (lf 56628003282983) (lf 3391829) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977629) (lf 1540282755446259734) (lf 132507057823917))) (node (node (node (lf 99516339626131) (lf 16712130791) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 6376087583)) (node (node (lf 120409073901723) (lf 141304157634800) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148170915) (lf 138552693194836) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 13208364209366475784230)) (node (node (lf 2885984291) (lf 3162411) (lf 2885984291) (lf 2885984291)) (lf 106115288604825) (lf 6107603027) (lf 13355938164155175485482)) (node (node (lf 26940786647049) (lf 3342685) (lf 26940786647049) (lf 26940786647049)) (lf 139100906021037) (lf 136903762043033) (lf 7584211023))))) (node (node (node (node (node (lf 141841429446674) (lf 7449960495) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678582280) (lf 3260771) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139101174472877) (lf 136354006204568)) (node (node (lf 117110136316053) (lf 25233924200) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 126454038577176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624713411) (lf 122610245099679)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482805) (lf 128657222615126) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 135805324288199)) (node (node (lf 6644097059) (lf 3211569) (lf 6644097059) (lf 6644097059)) (lf 1116998273120764072) (lf 5839151123) (lf 130307900334251))) (node (node (node (lf 1679533) (lf 1974385) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 3441003) (lf 128105521225897) (lf 128105521225897)) (lf 516155) (lf 122610379350171)) (node (node (lf 118207768879251) (lf 1153058410315186360) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 136350717116456) (lf 12819226795) (lf 12819226795)) (lf 5704884293) (lf 15504023779)) (node (node (lf 14832345243) (lf 3244301) (lf 14832345243) (lf 14832345243)) (node (lf 103915996881045) (lf 2064508) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 62129454243941)) (node (node (lf 55528894275619) (lf 3440955) (lf 55528894275619) (lf 55528894275619)) (lf 138001528627387) (lf 51132995624981) (lf 62129722712141))) (node (node (node (lf 5570256915) (lf 141303419347153) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 3391859) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238511067168) (lf 51133398294605)) (node (node (lf 119307280507017) (lf 1711436585126035516) (lf 119307280507017) (lf 119307280507017)) (node (lf 11216124835161333678124) (lf 117660227125306) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6912860231) (lf 13134568226422340206628)) (node (node (lf 6375596055) (lf 3277079) (lf 6375596055) (lf 6375596055)) (lf 1515577) (lf 7449747535) (lf 8121098345)) (node (node (lf 125906229469349) (lf 3424585) (lf 125906229469349) (lf 125906229469349)) (lf 1548349) (lf 990910679573217428) (lf 132507057873125))) (node (node (node (lf 46732801122323) (lf 2056439) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 3391869) (lf 3288703013) (lf 3288703013)) (lf 141300197728433) (lf 139103053717661)) (node (node (lf 50031738707987) (lf 7449862207) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (lf 1477237857751449668) (lf 1044961022799544484)) (node (node (lf 1297054836638056472) (lf 3227941) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 66524279119897) (lf 8781650092566125297862) (lf 1117020816129425576)) (node (node (lf 96218610196643) (lf 3359063) (lf 96218610196643) (lf 96218610196643)) (lf 68723570810909) (lf 122610110881943) (lf 9298240007368016167116)))) (node (node (node (node (lf 13020446866) (lf 132507192090855) (lf 13020446866) (lf 13020446866)) (node (lf 92919941079177) (lf 3424613) (lf 92919941079177) (lf 92919941079177)) (lf 7084401006900703232156) (lf 52233044189211)) (node (node (lf 954862087519248530) (lf 206716307046456) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 14161600707) (lf 122609909481630)) (node (node (lf 1946378261) (lf 3260675) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782372) (lf 1785946) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 127008828350631)) (node (node (lf 11476967587) (lf 3424565) (lf 11476967587) (lf 11476967587)) (lf 1531963) (lf 14430150867) (lf 131407411962027))) (node (node (node (lf 148439304618014) (lf 13577312605488510992432) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 3244397) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 516127) (lf 138003542139035)) (node (node (lf 117657945956498) (lf 16980599019) (lf 117657945956498) (lf 117657945956498)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 15772475619)) (node (node (lf 12684861589) (lf 3162383) (lf 12684861589) (lf 12684861589)) (node (lf 846776247694688404) (lf 136354743648356) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 66528037642343)) (node (node (lf 55528894341157) (lf 3277117) (lf 55528894341157) (lf 55528894341157)) (lf 105015911276715) (lf 1531274456545771540) (lf 59930565189677))) (node (node (node (lf 12013707411) (lf 141303419314353) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 3539315) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421857) (lf 68725718605853)) (node (node (lf 119307280490633) (lf 139105067180253) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849709) (lf 126456320278586) (lf 132503030849709) (lf 132503030849709)) (lf 12027736550504854511682) (lf 130307766132963)) (node (node (lf 12819112095) (lf 3522841) (lf 12819112095) (lf 12819112095)) (lf 8120639541) (lf 7449731143) (lf 132506789404901)) (node (node (lf 1026919682362613922) (lf 3195211) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723839311931) (lf 1761367) (lf 139104127639781))) (node (node (node (lf 46732801187861) (lf 2056419) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 3506557) (lf 7315234853) (lf 7315234853)) (lf 7121298999747529801888) (lf 1135028616763637916)) (node (node (lf 102815008792731) (lf 7382745150) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187603) (lf 119860995244116) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 61029808365607)) (node (node (lf 106113677893785) (lf 3227943) (lf 106113677893785) (lf 106113677893785)) (lf 66524279021593) (lf 1513271052884099148) (lf 61030211084331)) (node (node (lf 95668787273890) (lf 3490135) (lf 95668787273890) (lf 95668787273890)) (lf 106115557187765) (lf 8191327264458147414166) (lf 9298226494919463764140)))) (node (node (node (node (lf 1245321) (lf 132507192058031) (lf 1245321) (lf 1245321)) (node (lf 128104984289447) (lf 3359079) (lf 128104984289447) (lf 128104984289447)) (lf 9298010295745849426076) (lf 52232909905947)) (node (node (lf 47830433718291) (lf 136905775456473) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 8338874188302428700867) (lf 6778806339)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 131956025983066) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448843) (lf 135805189808295)) (node (node (lf 12013854883) (lf 3359031) (lf 12013854883) (lf 12013854883)) (lf 11584834534455804051498) (lf 14698602707) (lf 9224444023324234498218))) (node (node (node (lf 13825851550) (lf 141303419363565) (lf 13825851550) (lf 13825851550)) (node (lf 58827831877675) (lf 3285391) (lf 58827831877675) (lf 58827831877675)) (lf 105565935583390) (lf 120410684874907)) (node (node (lf 13745439023113) (lf 16846250171) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 125356405981236) (lf 62125695688745) (lf 62125695688745)) (lf 116561924366530) (lf 15772442787)) (node (node (lf 1302559) (lf 3293455) (lf 1302559) (lf 1302559)) (node (lf 4228276247) (lf 136354877866086) (lf 4228276247) (lf 4228276247)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 95119098552483) (lf 3408193) (lf 95119098552483) (lf 95119098552483)) (lf 138001528610971) (lf 119311307530437) (lf 62129722662989))) (node (node (node (lf 14161207443) (lf 8892402629997261095088) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064430763) (lf 3424633) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744825) (lf 12839492372788972978204)) (node (node (lf 7969822190145161576596) (lf 141304224653501) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 127008023109831) (lf 130307497681061)) (node (node (lf 14966579355) (lf 3277083) (lf 14966579355) (lf 14966579355)) (lf 3825541145) (lf 14966989007) (lf 132506789404841)) (node (node (lf 2751782947) (lf 3342673) (lf 2751782947) (lf 2751782947)) (lf 68723570860077) (lf 1540282755446358086) (lf 139104127639725))) (node (node (node (lf 86321931657363) (lf 1859763) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 9445602264933327044768) (lf 6376087639)) (node (node (lf 120409073885339) (lf 141304224751809) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840803) (lf 128657088397396) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 13208364209916567371814)) (node (node (lf 105563922071704) (lf 3424553) (lf 105563922071704) (lf 105563922071704)) (lf 101716973658265) (lf 16107839692) (lf 13355938164705535475786)) (node (node (lf 1384489) (lf 3178845) (lf 1384489) (lf 1384489)) (lf 103916399665325) (lf 9076798001593970114710) (lf 7584211051)))) (node (node (node (node (lf 630829) (lf 1080995317913796782) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 3506535) (lf 97318121808009) (lf 97318121808009)) (lf 4362592315) (lf 12765570287405265141786)) (node (node (lf 5838659603) (lf 141303956185273) (lf 5838659603) (lf 5838659603)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 6778560579) (lf 6913024035)) (node (node (lf 6241624093) (lf 3383707) (lf 6241624093) (lf 6241624093)) (node (lf 103915996995733) (lf 1884262) (lf 103915996995733) (lf 103915996995733)) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 8338730055520019054755) (lf 3506487) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11584834533905444192282) (lf 14698569875) (lf 9224444022773874507946))) (node (node (node (lf 3422724115) (lf 132507191877809) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 3441009) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 9224371956933029609626)) (node (node (lf 10330428900450345582600) (lf 68726792364093) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (lf 125358554316997) (lf 59930162520133)) (node (node (lf 2080595991) (lf 3227925) (lf 2080595991) (lf 2080595991)) (node (lf 1396149973103820822) (lf 138554169589866) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 125905692565667) (lf 3547567) (lf 125905692565667) (lf 125905692565667)) (lf 9224227824150620029082) (lf 121510599237781) (lf 68726792429645))) (node (node (node (lf 1220629) (lf 811091) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 3539321) (lf 3288703019) (lf 3288703019)) (lf 106115557171377) (lf 121510733455517)) (node (node (lf 1269787) (lf 1153060609606910140) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 1572928) (lf 864788446912544936) (lf 864788446912544936)) (lf 126458200178887) (lf 128108474179749)) (node (node (lf 8191210140627843104918) (lf 3391779) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953542169) (lf 16040714443) (lf 136904835899561)) (node (node (lf 6912548903) (lf 3424597) (lf 6912548903) (lf 6912548903)) (lf 68723839311925) (lf 12617996332616565440534) (lf 139104396091597))) (node (node (node (lf 117108525670547) (lf 16712130775) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 117657945423896) (lf 15906250925) (lf 15906250925)) (lf 5033730115) (lf 6376054863)) (node (node (lf 120409073868947) (lf 141304157634752) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 128108608643271)) (node (node (lf 3422855203) (lf 3195179) (lf 3422855203) (lf 3422855203)) (lf 136902151184553) (lf 5704933443) (lf 131407546245347)) (node (node (lf 57727649128485) (lf 3277151) (lf 57727649128485) (lf 57727649128485)) (lf 139100906021021) (lf 136903762026649) (lf 7584210991))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x203449b8a011471353e61286c691df107c47749cd94c22732209c4870a5a12f2208c413004610426a6c5910c7931a647c8d4b187a1f7c6344d4b91c2237c6a4c6671975351e02a80ac987b102461e4d458a6e14cc3714d43902e07b438d4d41977e1432683c4d71a0d34fe078863a9a7b14e425b4d3b9102003426a8d398e3234de38f881703dd34d629c84bc9a433484699c74b0e7a2a7a698c81710b534866908b2c9a57349c3f187e51a5534be35386e69a5b349c3f087df1a572e4c0148d2988122382693c8dd11be101c5c94d2586c6348e00980be9a431d145524d1f8e561d145504d1d8b2e190c31c85f700a6198c0804b938cc62e4a68dc4d1092d34662af855310b5345e202832a98b717ec62d4d158cea34425eac81717a9344e3918d118fe623a264cc12d0a7a3262687cbb7110d343615682309a170b5c1194915922a29544434d099922221a4e4ca431391341e40a87189a0b1e843714d0383aa1c8a680cc2914a933fe140802899fb1fcc67dc42111d533e634881d50e3533de1bd88a899eb0dec4534cf38d5e1c62678ca73141527ae52c89ea978b2f141024cef972e175a676ca7313cd33ae160820899d32fcc5054ce78ec22402672c1c70eba1b924d6ca631359338e34d872f19c3132437a4cdf8d5221ea66ec1c70eba1aa43e386e4994315146504c4d86e2313266dc2fb07de0ca266cc37105ba11ba49cca03122700bc489893899af0f541cc4cd590ee1e5a669c8630b61334633a8ccf884223b2666c48509b5332e45a887a99930ba41894cc781fe0f12662c7db0051330e20288e092f724744bd4cc1901223a24bbca5912ed32fe6198bee997b10141944cbb8fbe326265ccb5d131d32de5ae89de996b1fe434986f499671a4c37c4cb18d261fe439386f6995f28344ba4cad901623aa655c56310b532a63fc88e894df0aac01b491b93c6231448d8a6e994f1d544524ca58cf620144794ca3931a26da650c54711d1327e4d583ea993b0dd4454498d94d2263264dc9c5141b29a45064c998fc200a24b9cb7512e5325e52e894d940a253264ac87f17c1324e40086fc936b265c53989b49923245c52b495194c22542647ca5714b226e2646c15d0871322e476855111d524c601780eb1262254e53189529913106c4764c878ffa23a2642c2dd08ed320e1fd83be937719dc47649798ffe23aa48cc979088624644dd4c8194b6287437b4c7f896a00a263ec57b0b6131ee1e788c498f326441028c77923225e263ac6850a12190a639c4af0b8931c63f2802898df1d64636c37f114d31ae33a88e898d3199446e4c67918a319652a8c6394d2299a630c5f91155317e2fc88a898bb0dd44534c5b8b1e17ca62ccb751315315e458863c98ab245450c4c538cea17c25fdcbfb0409314634385f6989f19d44764c4d85ba11e2625c7f30e3531261e48396988f142c3214c458626265648e899498830dfc16e823093bb31044ee4c43931a310648a8c3f94aa222a61ec407005130ee4468a5514d226341894c398b6230de48d89e2986b23dc4544c338b6228465088a4313c130c61898c2f93c630b6502899298572714614ca6913b9309e1bc88aa984b2e7c4c84c238d36200437a4c218ff223aa60fc88f183b1bd460dcbf314a5306652b8a59147d305e43b8328982b131c37a4c139392290c52d4c11883e110a607ca53111525be528896e981b0e5c4d1c91f1345302e2eb854f11d12fee5fd897898131d4445249cb9236272a603c7cf115e237a602c7f311e5300e3f988ea98030dd447d88a6938329444e04bff8d3621925fec4c909d12fee48c8a5b11192fe64468bb5976a26325fbc2eb07aa0c3a5fac2e90696077c18986f913162fce5398a1697e314e40144bef89561b225f6c6930d8d2fae25a85c117d30cbc5f3c40317cb10040144be38afa21925dfc52f177d2f862c785f90be12f7e37386e50a761f740144bdd8dce1b9429d84b69797158c5e54bdb84a21e7a5ecc6950f461de25ebc1e90eb21c7a5eac815006d2f4e407879e97a321f443d4bcf8d2a1eac3bb4bcd94ca288e5398a2297970abc01b4bc98fea2c7a5e3c5310c812f1650b8bc394e625ca5e0c5d9013a2a0a5dfc53111b92ef643c83ab0c792eee12083c097731ab443d4bb7941a2ed65348a549767028404f8baa97632a0c5d7c06d15692eb64ce8a1d948628725d5c1e103c62d8e5b180069753017c2d74ba783421ba25d2c3bf02ba18f25d1c0ff0c792e8652d86c5173f24645084b9d813a0cfa5cdc1df06792e5e5cb89e6973324544ee85ae972f247c4ed4b958dd21b8c3af81ca96f7001c0d78b7a972719840144b9187fe2dba5c7c301171b0c0c0074b8b8f2e1e7c1428b898a6200a25c3c931124b0084485c90b12492e160f582b097071fd437b4905920a001a5c0c6b50a161e725bfc06f16fb001c5bdc021120a29844914b79867a2dde5298b7594e6265a5b9c73b0d8d2dc64978a6113a92dbe3eb87d500512db617d83ef077d2dae21388ea96d31ed45b3c3df11852d96282849696c700bc4848a6312612d86498802e96bf23045aec91714d52d6e5228a7314a52d6624584870f292d5e2cc859b001d2d560f4871e96a71cbc4444b518e7622225a7c4b30b912d3604385c896970d544454b49968e2d241ac8355038e2a525a4c34706522d1e1a783551559) (ReplayFast.packedGroup 6 0x19dc2c185d69e23217c3624f0f99222222786c879077d3c2e3d288c29e13215429b885a9e0f054423b4f0598c627a2781c47108e609fc29e8f01825a00a277fc87f0bfa22a277ec0930681242648480069df70b0c485c0211216261a66accd507793be612783bc9def218c6e24ef587ea237a779c7a315ed3bc60268123011d3bbe0c781d09ddb065c0ca83bc9dd7344438d4a6794d2299c4614ee984ea0ef2773c1e10d3e1bda772c87110ce17c2771c5310fd92dc65b8802e9dc309441de4edf90d617ba76ec3c703420c3a76dc87f11553b660e38cda9daf0fbc2394e4f8606393a76ac59710f53b4e0a5812102e13b463228e149d8f3b1c37a4ecf8ec2229a766c75f114d381e1e388c2942f381c50b4ecb8a0e125a764c58315dd3b1e42f85da9d8b20bc4618c63147933161e283bd024a2e2a3f4c7dd19891f9e3f380270fd13b0e45a87969b8f1cfc6e34ec185e23afe21383989d7b009401187ea9d77164432e88e11a9a3ae631c828517c304945df8028886f05640ae8be0886b10dc01884349d6f10bc75ac68111d9304654e8b2315960b046084eb38176004c54e4eb189b215542b188569d5f0efc1dd88b71d5b0aa412a4eab976a0c3a754c6670cca00a2753c025004e103a752c32d065204bc0464ea395a20f3c5724ea18a6e15ca6a8c6931aa13a7e1a882f1083a0cf274ec7611b753a6e52388649d3306ec3724c2b985613a264dcc9b09d13a5e3ad86ea9d2b09f42074e938b1e17e42e34be389562f8c3628b9f14953a4629a88589d0f06b47438cf09d1f05642fb4e8d801600347244e8b8c7a18fc249850e9d131a4c34a8b329bab04943204d899b1237546e24caf995e0812497ca61125d3a1e612830e9d0b121c2874ce98dea33a43624e83825e32ea740c8651baa175a51aca61146939fe175830e942316b450886c89cfb1eac4604e7b858220ca73cc09d0bb539de3da8e7293bf29644ef4e75877221ea739c4ab1abe16b2738c82d1c7228f2507ca59141d39be3f98b6a9cdb06b45fa4e6188423982735c8fb194d39a647d8c9c9ccf1e4c3214e6185d235641a48e60996b1ed465a8e0b1181271e52c89c69ccb35744604e638d3620046f14e6194d6266c19f4e5f81020caa4d0c9bf134130763498c1c9cbb106c23a4e5b8f260f1272cc427067d395e02c81009cab220400584d5015a17da729c37d08dd38e65348e389ca335cc2374e4f80a60efa726c5d70dea392e50e89ec9c930c1443d4ca790fa329a52bc7b5118229ac52c8a571c8f1cec4434e4583d21c6a721c7f719f5390617d8e3f8d5238f645b887a9c771d4438d4e3994ce230271bc677199d29065218a409c6b19dc6d64e33910e38c668085ac9c5f0bfc43d4e2d8b1e17b2616c6a7038e1d4c37349e393c630b41884e2b94aa2232714c7a31c45389e04e83531b8a1084712cddb067d1686004800d0b41388e34a86c69c431d4c371433b86761bea5d9c33f17660cf2499c933005d387e48a8e149c3b1d3c3714e1b8fe6216270cc80111d1385e21388ec9c2b1e944604da9801603fc6d44bcd979a1de2709c8790a162e041dc86429c23160c6e24e0f8f421b92706c3d511892f0e43282051786291262fc87f18bd2d7e5a887b516bd382e5f98a649c1329c44ca830e9c0f29cc51d4e0590461e52701c2fb077d380604380dc9bff2d7c4444dfd8e8e22226fdc7f50d361bd26fcc2e9061d37062608dc09be3017c6f84df781020cba6fac1c70ed137ce1c38087071937c624c85c899e306b45f6499799e2265a6f7c78f078937b62fe8cf69bd732241df4de99a221e526f3c7a10d89379603683129bc7077c37b4c5583be219437b8c55148d266e52c899a9437296450d4de1884e23ca4eec9dd0b5d377e35787949bbb107c4764ddb93de28144cf4dd981a2032402e4dd78012002c35c4dd593d229a45234b978af6132425585d7172e16b26e9c3c7118933be6778db89ba306b418b4dcf8582081a6e6c37b01b9372e1b789e69b9333b452949e78e9a223248fc9db013a247c4f385d89b8f0b044174dc5813a17626e1c57b0b5937063f986f49b7f167c0804dbd8e82343c5f74dbb86f2229a6dcc57b0b5d36de68786c69b6b1cec6d9c88f176e1b1a5adc86516b622326d8c7f71b5f107c4754dad8fee23a26d5c50f0c7136a628786429b4f310c18b49bd888a247648e89bc9b4b2d746c54da385d23686210833c96bb2d745074d9f8e52221a6cec3551119366e39288869b3312a43624d978cea18e26cac09d1b27107419f4d91911a2ddc19f4d8f8d2a1eb425686c49b1b1d5447a88a69293265c53989489b171eac4614d8985e221926c3c8b30779361647487f30e31360e34a87a30e761b12484ca6312112e1e5c3802e9b0313042ed4d659aca1dea6bfc2e9067d1df63be87790a3a13d26bec80119f535ee034831098fb01b463e4d79942e247c52988869aef200437b4d7586c20bac1e4830e9247248c0104d73883623aa6b8cd5d11892d7e5af8a569adf15ec6b6c06d0b5d35ae3a08d6989561b126b3c3671115359614a823c9ac723ac20d83bc920f30cc3624905920e24126b0c4c90bad357e5af89de9abb29ac48bc91714ae222a6adc8c1122b24545334d5987be23126abc06d062135563628d5396be283a6a8c4ab0d8a28442d64c75916a165c63a4a39805e)) (q (ReplayFast.packedGroup 6 0x2c9c54e8b0f156a350433d867d16422c941b2874d1112295452d898d03162c7c353905716461f643a790490dca413456f50578fee2daa82ac80116d5414e35088038b1227ca0c5ca1d05d61a6c4f9858b0b12414437b88031266243411d81a3031541460ee81d916c5413e2fd85c4a09b06846ba504b9922279a824c6a70fb2341c3718f4d096a217461e904785b63aa447250458dce1b8c821c283039541061e881a9061d40fe7f385f910fe22943a8875b207b2c8c58f903b8ff22daa6a0c8af0f9e350481ccea911b940de56f83c9182135063f286a9115e237c14082770dd21e5c3ce84b30abe350281acdad164540ce2138fdca06312640d08d2ea05f1aa445787cf11ba237c3718539205b04cc335502b801a06345ee50299646409e6548b1ea04b377456f50238eb61b92810c2c106ba110a80fc381115940761a58b9aa037158c26c50198d4e1d4443e8718a02f0adc5c350158d4208fa809c5930966125a808c6a70dc5403e2aa8572a01b23b447488050f5a1ebc1e9900b885640262148b86a00f0d9444550058eaa229a801c0e716f940062ff8ff09fff010c30f4ffd915e3fbc333866516de30f446f4ffb88363fca7fcc3c91fef0b044da4ff585d627ca7f9cfe111d93fc61c088a89fdf22bc46e88e11fdb10245b74feb928a24ca7f4c4ad0b593f9e7f08e169fcb3f941b5836115213f9654a836515593f8e1ac834f152129661e48a589fc32c3c7efc67716013f76178833c9fb7090c3cd4fd98b9212142f94fd7801e12442f94fd5883a3f4e1e784429fa309446624fcf8112100c1954fcd813a17727e5c35b06b229d27e4c15702053f1e1b7801304113f160a881709f871fa40148fc1896a1ba27dfc2a9055a067a7dec1ed0e453eee70b8ad49f73094479587969f6f3cac3ca4fb5806a15747d9c79f149a094a7d8c5610aba125a7d7c15b01613eb670b8ad09aef1a6c6bb4fa39c2e3e8a7d5c7f50eed3ea60ab81009f4f3a247d2c7ab0d893e8e6678ac29f431a543624f899f122cec3d58b2c9f3f1a242b2868d0062056c41187030be53e762b288231f3700c43474f998d6e1a2e17e887a8d131a2c01986889f2f20ec42087949f2b164c35a887a9f27056c0594f918d621c625e4cbc916413e3e17e887b03260ca27c6c32b06620bf40e64f8b86a20d4c53a4f898f4a1ed45954f878d6e003a7c2cf6d15953e0e7c0866f0b893e062e481310b893dfe17f859510f529a632d8a689edb230c1ea8ab49ebf0b8413f8e9b84e61e5a743c487095e34ea531c00905fe298a72accb9118536a601281008bab17541a04d3b8f2a29343f84d2d8dd2292e0c78a4a99071d244444bd7835a2fda539c727154129a6311865f149a00a2531c08114c30cb4195828103992966175835d035a0c3a528c41d06a2110a527c50b092d29363ca82790f3d292e13a81ca936b0bc420e835103be0cf44da8442949306ac5f64a4591f23d7a521c72d1d0d28de3588d3a945b166472a4a09917236a2503c8b11a5928164598c82940321f45eb49b3853a3db2010c9b3004100be500802e800f28040034935946e24d2494ca371251244651b8910921f28dc487490d94a224324b3ca5112cd25165288944927f294449f49f994c628b24faca6313f1273e53189ce92ff298c4bf496594c625922c6ca610b1925f6530897c92d729844b5495f94b2257a4f9ca691d3524b6534892c93df29a44fa49a594d2269249dca73127526fe53989f2809326fc02449a9937e26a24a7c9bf129d276650289ee8317290c0c54865949e21924b0ca4d10c9257e524886492772914432493794962192352ca090d4924d650386a48b1b27642c6418b92c2062a496c95f0315012649d8048805f24dc0174929926a00ba010c92d0041249e4938020922324a401040079222001a487c90f000d2436486800697b71adc45b8bda996b1c9c65a4f7d8d2a2f8a662c8b7198933a63498ce89aa31cac6a84d1d916234727bdc88b164936a62cf8da89a5b23e46964cd5916e335279ac6a91e69384e45a8e1299c71fd46714c938d36324a7bcc8b311c131b63af8c6c99070bec6414cf18e5a33c26a1c6b31a852f4e3578bd297af1acc5eb4bbd90e62ef2777c2751ddd10de43f84369eef23dc7ab4f7586ea336a76cc3711db12e0645a8b809d0b14b47424f738ebe22aa7b8c343067e07544318d810e413dbe0dc81c304a93db613982e29ed704cc3398f69804e10627b3caf71ecb1fdc4754f638a1218e25ffc4d70e45291e5348a4717fd3d863e488de9ebf22cc1fa8c99993211e27aec16f08f13d6e2b2855710b53d6642a855910b93d5e4598ef49eab142435788190f293d4e1a68b9c9ea3121438f4f4f90ba3d366a285729453290c5144f4b9e66222a7a4c42d11d53d1e0ea84c10e3d3d160e282329a0f22046834f4390ce31b27a0c78b0c813cfe187898f94b2263a79ec88110f53cee0e286e4944b29a45124f3984161c6a79bc12108e531be43e8c6e9e6b1f443ca852d0dc53cce5338a549e63049c1df4f2f82ae0efa796c58315d9326646f8c9911c13cae3e587cd00513ca61348267061d3c9e5b788de9e4b09241de4f2389ae159a497c92f005d3c8627e87949e3f09e412a4f1d87ce231278dc29b05320cf278cc06907ce0c4278bc11d06213c560c783bc92570084500892a9e27) (ReplayFast.packedGroup 6 0x269c4d4898f14e239fc5eb88c30342383c58e50df953a18241a590de80370bac5358a65131e257c4d18399072e06243ba823f003606a407590e180ce0c5286fcc8b21ab0bac1ea8929125e255c86a8e0d118619443298923181b40341328c0d131543561758a6b14ca263c4d190d50731437654e82eb07aa2c941b28bf9163a436c52a8c63134a230c1cb88eb0f421dbc11a87f321763b0c59050db964a279c54e50d98eea08fa86bc06f06294356175907d0622019c07550d38b02019c2d750d1943a24da867c67f0bb1302e33f8c0aa19b153c2eb50cb8cfe3302864c36505d60f5452a8a5318c626344d28e0d1186410473f907d062214a40d180670b4e248c493890d127625444be86a101d608fc1ce44a1925e12845b0418b83162ad2863c87d0e45431634a8abaa1872af43fc8ab8a1832aec3fb8abca17f01ac05f50b79eb215ca724c8b111c2237c3f28b928943248c2508908937b1a6434b89088317062c1c78b27137a24b457849bd953a18241c785a3216e2b7c20f83c906ba26f44c98a591cfe2c740d088eb1162418485d86e51c921f3c3ec887d217b2f2459150bb8d4e1aa485ccb1f213b2004590499386ba0f2420f82eb1316264c4c689a3186e26dc1cc839711d623b4222844302860a542a8810d057624bc5b0891312b2248c4a98a0302ce03ac341806d0b0e36e429285b0937b2a7485b8adf164a107c1ae83c917f22c741c788eb11da3dec4de8a5f0fb2247460849bd8aa20f24445909d14be04f44de50b7884e23ac5039085216b2c8c859c7f7164142c62bf8581121142be35486e4a15b1a9c80c84d517b942ae5a18c21167142a60ca825298a7266419f88ed0126314a842d08516de349a724cbdd001600342ce8e48a14f278c6dc50a59276282c36350a381be18f2850c4ab0e8a16b442f8bee85330a3c14c8200a13b22c4304909c8907120c4f9509f852a0e7a84ec88b14aa263483e89a505d6237c46e83c70c8a0e641cb8ebb2137160403389dc894315fc25085ac9fd70cfc78d8feb0145426624c86e8a12f15e449d4d279162349a84acb071dfe2a22849c6af1d85424625586cca11f32ec5b79088a11b1fe4571508b965a1fdc595508995ca1fdc57350878d2a2c1a842c8b10cc634a277fc3811dfd420e3ad88a6a1031adc1238ec2a0ff15ec2ec507d85d60f4c83dc06f062141e60a88474a0ef004c10350438dce1b8c0c69042a0df1a9c3e3906ea0eb1aa43e986e8a0e7004c27650718d4e41be3a786e497f306b43a18bf91cfd41b66d68b40a0cb06b43664edd96861fe459c4ebb852a24c275cc8b111c2237475c863c925b22c432e88e111ba0a142c88ebb125a1f3c3f18029024a04bc32085cb1bab1574742492d9162197447088dd050a164475d892d025e00a45df8641009a3ea2496c2850b22197445885cb0a7612e401484871ba9062e55a818b164e2a744968b2506ca3b74804c99514be279a76ecaf1153a2c3c1b2857d20ca40244ee8b0f0cfa19ec5788a9d20d62c741b2857d00ce3b72834c69d0d3e2d8a833c67d0cf6414c8334edd85d6222c52a8c2913e616b434884990906419c59087cf180e3b7437450678d4624248338b60a0132bc45878a9d20ca41041b282eb20d20c441e99008a0d32bc45878a9d20ca41041b2806f201315f44458a55185227bc2d6861b0c3223b447480e50a32152c8045065953a41041b2838f0c8a191c3258925200e297c836891d0cf619f48329068a0db0e3c52f891d11da23a4832842b08522c844028b60a0d70d942be82eb035a1d0c4448a55185226344f9904106261a5c34c806f00ce241449190638c8e3fa27f3c80f0e3124b60c58af1161e15f454e8b2705d63f9c1c790631c2e24b458e8ff9150601b4835898b1326263449d8c37136e1a442d885af093219148328b210d362c7c3a8906d0dc541ae2be82eb06260c440d083c7180e2c8483585af13b624ec348869b163e1d44372906d8fb2415c591506b85d60c441e9867d0cf6191c8354ff990fe17f445288a90ea21d6c1c08b1f16463fe456f506b85d60c4c18881a9078e2494603906996c22c84833c429206f201c475492d953a418c43f82eb071e24b44c58993131a24ec61b89b70d261a5458f8b2120ca19146b68a830bfa22a46538381206d41964578fef11c2237456f83c70f923042496c1ad20c621fc175831314b201b456f892d1505418e43f834706c622a42fe8a82a0c31d443ad905f963e1fe4591504186ca403617590408b530c4c42f85a90d9130c60368c311ad93fc62bf8581120924b62fe8ff087a32b843a88ae283173f9c2c7818b164e2a745878b1d156a06b4175905f164a0d943a1888914aa296c506898d18ee296473f8adf07a60f447fe8b210d2a40346f886c70cf619f42fd87ad1506249c4918fc7125a0a2c497505f85d62a741c785f910fe22a4824834720be2c844578ffd15be107c52c83c91bba262c4c689a3136e0e641cb88eb1822185c11a87f30f9224ec3488796a0bf1c941a385f905d62a740d6858f0d2a37c44cc8e17084e0cfc82ec6750126325282dc58b121941663e28021146524b634a82eb13e6414c2c5890d034e08ec496504d885623b2806c1ad0d2a0d944448a55141a2634363900d1cfd41262fc887f114940fe0d68df1941a26343648df10625062e7f3903f1c2e))) (q (q (ReplayFast.packedGroup 6 0x7fc0fe85c9093213a200dc18b0726068c59383d5153a0bac4808b23084e43d457888ed191623ac3ff90d515060e048038a6b14ca263c4d1839902862d8400d86090afa3f844af85fd18222c748308edaa00f1fdc59087f9163e1abc3f983d51c1a230c32487a10f6a2c3c58e8ec320c2401a86ac3d505d60d8c893898b132a268c53883991c1a050c32490d48313062487550f5869623b489285a307aa0bac49886091fc221fc2fc90e1223e3832870c2eb0c8a183c749839900be43d2806c98f062130460d690e11379068e54e82eb071e23dc47a8adf1646107c1e4835d182226e44db898f134a403473f8399072e23b464588eb0346050c14a8b610fee443286bcc631331006e1758a6513460e5c14a839914d6263c017892916c2260c4ab801b0b0242c407581a321ad44a625b86e8a24f0d8c6ab4cb999720c42892c58f0b223f82891c5850bad44865718e1915c9447e6318c52a23b0af43de882ea20717e43a88edaa1c7036406d812902e5437e2c189f2a1bb17f476d50db8af6175a856c75121594326458879511aa18e2810c41f07924082825d1030c710e4e1c98b24926b1f1c371439387262a741b2904b0c1224d457890db21ba10ac21490c8a097437c82549358b460d943048931085624d280ac6e92013292c3ce500794961b9275dc97d047d36463a786a70fb21b9224dc42717390e4e1758393164e2a7459283651c2e19d424d8a831d763f842fd8427223a163c44085f101261d346c84ebb950619d454e8365164e0bac1c790070bf6402475d50078b2219d459388b10cba18f406f8a9d06ca0bac58086810cfe438c8038a5514a626945ba842716d63c6c19f833d073e2d8404f85d303ae25fc484901513e544663fb8b228f4f15b43d3882c893719d4592836522322c3c7f0867b0cfa109c5b5849b223b419c58f449b8b1e2c941b282eb11021d340098d6721c6295452d8a53131a27245ba8d7b1e360cfc19e8b61012602540eb89250bee2424260849b09d1446e35b887aa23302d4592836505d61644458865d0c7a41ac2e385cb0932359c52d8a5313922dd4302874d002613a42608427067e0cf404981df0bee220458f5117802613a288ac15700b944468358640a207055c320509f92522572835c123009a022a833c73703be22245bb8fdc9d771644458865d0b8a171c6a6863900be048c0268101090e14b41888033078e143c2d5cb6f11c51286175911087272c9c5928e1715e22a74175818b09422c3c33d867d20d62c7488190e3200e0e4c52a86470c1e269449290ff16c2427c47543938afa2a741b282eb200e426c52a8c29131a27bc4f985ad0d22419c24c8b21115e1f3c37481a1149639fc3ce879709de1fcc30e839311d5128654e836515e20bac30488b12206438c80384a114aa1914506898d134a109c4758c8b1d760f1c1e48adf11f22c8c3a487f71642444c58e81ad0626019c2d385ab13e61b3434c86970a522df275dc2eb06220e641cb806702863aea250c609153a0d9457882eb2206438c803909b14aa294c5ba911515be23e4591842711d6322c3ff84a1028e0cfa250c9a5185212845b0892912a627fc0758683073e15ec0c489f2a22b401c52a89a5131a30a41b2909b21c6440c175841f079235d44758c8b072e0e640d1829502861282889c7cf11c544461e98f16a21f14a4492510d92fe08fa885c1a3062544263e786e89af70bac1e98d7aa20f181c2f85105846a3b0a881c36511162ed483e50e386ca438a880c3d7118609941cb50ff885610a45b04a498f82292272cc2f11cb1062e0c58ab487370e5c1cd82f901d53fe639b81df16f32de44444c0d85e2314a0c5ca9d06962a7460682eb03160f5458784271ff2262c4ca89a314e20e64476860f1c193fe6213904b1ff22bc45eb8b1d11d623b483090491fc13fe658782eb07aa19247068a6b131e0c445eb88ed00da2c747fc8fe0a0972c3c592904b07aa0bac706888b14aa26941cc860f11d9437e5929009164a412c1ea8e7f034606841758311201a2c945fc8b1d161e10a4215838f1f0a38343d085290c9e24944958b61130628c433d90ff21be439c8298c870f8543fe52a888911d21c9487ed0bb0dc9437e4d290dea1f7163c2e450f995ea1fe457c413f827e010c07550f7828a04ec05e50f38d261cb436450df807a01041ce89f3052643aa606d0df0c12062c54e8427069624c617583d521e62c946068a6b14ca263c4d18311073223ac4768c8b021e00f470781431261303617583d51c1a230c2948c0d21e2044c08e839921eb0c444c789a6a1e70bac1ea893521e629944d18399028623b2879c2eb07aa38344618529181a245c87889a702260e62878c65513f724444fd4935926a412e8258a6a926b0f545fc82eb1c1a230c48b89a7126a04748048310926b14a417583d50caa27dc4fe89fb12a2008480682650f66262c4ca839d14be03ac44480010006011c39b8935127530361758c0ca1df2d7446150ed90022cda875c773047d43a62958572a1cf39fc80681a316f9439625985c4a1c7310c82050df8316109c54e90dd21be438c1ae836315be2a0c77f8eb51601438e47682eb07aa050c34083991602269c4c7831117ae01b458e8ff99ff22a0a86fd0dd153a437c1a588eb1c1f0bac1ea87ff100e202c14a8b2316422c7c1cb86af0eaa) (ReplayFast.packedGroup 6 0xc3c93bc267088543ee2fd90faa4eb259c0d95273849e1e7a938c2af087149be4c7899b123a0c3c19e81f924db0f7c221507b87ba41ea647c88b191e1112935c8b311c549a606e9267829a02ca932c7591155498e4768c8b127149862108c20a4bf1e843bd4e618c8a398292ec7610709278e03689e31add247e2be8d6f0cee247a4a4c0bb12920d028a5c1ad0e8a452a92dd0b116c149663fb8bd8a4af07bc3915255900a24ba498c6eb12621ba230fc8e90a96187a929c8f911bd4946217833f028e23b2927c7bf20ca493629288c0a49700f4074512d87ca44b2924c42f01320cfa923c4a90a42139a922c6a90dd1490e32e92418b22172a91fc3eb135f24444d7523d8d263a0291dc651118148e6196844b065d48de23f84f4a46b26841a0523381421762918ca5316ea0d02917c911135e0fa2714c73f1c5148b649d8a52a4570f1c7a54c8183be0d646408c82a4530fbc1de4c558fea1a6c62a522785460b82912c36722cd488e3fe867f11e1488622381170885487e90e8445023204546dc521d823e046c6dc521b8752094a643c67f190d48660f582d10561485e1ea8f4aa42b24544615213885a3c6c4755211849e1e5a907c6751f454836631920b118136ce3a18db2a41730a44f986bf0b5936ce1b281ad0d2a36ca904c743035a36ca903c15d02ae0f02902c15901a5480e16e8232a40319d470b51ff9fe2258c0d84e1b8d26077c7ee8999133a283463b89c9143a1b1410384ed0dee1e8415985691c3547f60548172a3f71a5c34c8904a3f308bc119829f05c5452e2558bef0626217c8a551f7870622a28fac03309b547ce3fc8ec4a3e3217c2d84e559caa0c42528c2c114a147be264896113b239e28f6c4c91bf547ae4d291e98c7a479e06f8ec0a3cb06b439f82c1234626e422151e381ba03640a68172a3c31f243ca51df89b21c8a828c6f9013641428eec4ad094a2df28edc93b14c94766439887902e6052c8e8863ca3af1a6c72651d590323eca8e9c55d0c8147460a88172a39f1f041f088c89c4706bc71151cd8fa61f4401451cb83be1a741a0809f12194726043832aa38f009401187ee9c97176c72586f8a38b132c2668b62a387102c206802897e3237c46e840b081a2fc28e0c8df11ba1b940998cfea37b0ff41ff91bca37f10748da833ea37b3aa4014853b11b946ee496865d11c223741fe83ff237314ec01451b781ee19028dac9f3133146ce50c86f6a363219c43683bf078a09dc20c51af877e09dc1e251ad879e3fda60cc82d18322222148c291030608f28d5ce0307860a9c78f51a9838e1b928d3c73f0d2a1fdc36291479b8e283451e4e298d2a451c71451a587c6059422451a3941e263c36391a190c20c3a77ac8731de9467e8a386c4a33b071c8cdc7d30fa20ca41969199825e00a25bdc1a716f53f9e3578fe6996b0f94658c7c1118526c634c82ed13e513863da86930e4e1fe44758cb109c21bd46748cb51432286c2928a0d18c628fc5f688c3105e047c136892b087e26244d882c319e2109c1f444e18ff223a427087f90e4e1a4c3da8a3f147a283c6318bed0d8a230446188eb04da12a408f8cb1232f24948c544e18ff21c9c34987b5105a20bc2b684e10d8a2e7c53688eb1182230c658918b023e09a44924cb18ff21c9c3da8297051a32c450bca17105d46565ba893b067e0cf434e809501322eaa617c3d50c920c4461785aea3270dcc66d519182a602b28c7c6b1231b1acc007518b8a9a46260a48b60a30f0cfc14b83408987161426185daa30b01841778310a307171c2e4813318fd2f967e78be497071a6c5c14fb390e621dc7d951818e8622228bfc67b19812fe61b28bf8a2fb203c38d517b8b0a24228bcc5f30ac233328bbc737111145d62b18ccca2e71d147be5171896a38728b7c67b11d145b62be861aa2d7012c045516985b621628b3c06d1ace2ed65da8310a2cb05f4130823e830306040d951638e8e221a6e4c57b0bb237244455161929e27c28afc7b510594576326864f2015456e4d48a70a2b330dc4b04d5786be355a8abc41f18414556142840ea2a7121425c51518e7e38a249cc9390d05302643e8c08a29f2004475514d891a156c26c4e29835a38a28a5cc2f0b6145264748dad0ff22cca8a3cb9f126d45160368d24a28710a44bc4c718fc631c28a0c38f1f7544fe4de89f29e4f22bc793513d8412081414582c6a2771a543d186c493ff24a45b089ff0d0615f449284a70c8e16b289cc36506ba2ba289bca591621006e00d8ab4a26b1bd442f85d6a26721f43aa88aaa2630f64462512f87ae44b63de88c2a25709bc4615127910e2afa891c207040a099c16351138f66230a886c7b7106543f681d8ab8a1eb077c7ee41d98d3e076437b50eb8b8a438624390d58a5a12e284fd06b0b9542660d09098a00f1264707c57d0b593046261912292631a9c3b443938bf6171a0ffc28d040d068e2c8865d0b8d062e457911280370bac0c58393153a068c59383d5003623ec56f841f06ba07fc57888ed191623ac70790d5126229ac5328a71131e268c48e907d073211140a18993a13e059a498c41f11d60d741ea8e0d118619243d0899314b22fdc58e81a10eb643f20ffc35d083e0f5417585a31bba19d489289310c123f8443f85f91c5a43842608e0d14d629c44c789c7123a0c445fb844300be)) (q (ReplayFast.packedGroup 6 0x3792a14c00b0201509e3ad8c00a84b0f5472a542380da0d341884a51879e2942a10c34d1bc9507e25985caa83b07d4118541b8cea3222a0cc087282f0ddc1965415810e1812a09c4d916a950461ea88c2a81f071ca06c3710651502e749804b1929502621092f0a80f09b41348200a80b065c0f745d58baa3712a01c1d51895500691a8a20a7ff1d4443e88aaa03f23ec80f53fd831e07324d7c3fb11c50fb64d783eca7f700ec03953f980be0cc29fbc0870b954fd61288796a7e7021c1974f11985228347884449888a112414682c49e233c442d653f185d20d029f7c69902f61b1a8b3c73b0d2a459a9f6c5cb0b9a163c30253eb901623ac14b93d299630f5c65853e98f7e2e1a9f3ca0d0d894f962e685c70b2612e29f1c34112e608127a9c2e91ea54f86005808aa7bf3bfc05653dd8bfe44ca9edc98d062d4f6613482c4a7af109447653d58d2a36da850c1a121414f4e34986f6a7a3074c0cf53cf8f561a546c586c7279b0f1c0d08328a79706340e653c986d646029e3c7b912454d0e45c9342a78b225c2e253c3846608c40c681d0a783123426d53bf8b3621ea9dec7c911b94eee2fd85f0a77319d46ee53b7823211129dac2e906214ece327864d12493a1e2598e86a763132476353af8f42381a9d6c1450bb14eae8968b869c7338e44f453a98af638ca9d3c3e3274b194c46253a38ca2129c2d653a1916e380a973c35506850ae615c92e6a73f1b8c37482230ed1270e3a888a68bbb13242ee89c2a73b106c601539b8b3a21ea9ccc7ff1e914e5e1f087bd1e954e563de88c304d220ba866c55121994e4e6768c0aa723167c07f88b90c794e3e0e0832ea71b108c656538b8e9633ae009836919d54e2645b87949a0b1264682538780da4e166ac8cb7996e49ea9c1c3cf11854e06046832ea6ff0f84221537d8a8a1544416537b88422e729bcc50b0c714dde244887aa2cf1e8c6db4cd386ce459c0368cd2a6eb124426d537384d6110a9b8c887176e1b22671cd7919c54dbe07f83c2a6db1eac363409181a202429b5c64d118135563da8d54a6d3192446053678d1a17c29b2cd1110ad4d8e24584bc9ad31cf46b453618cea36b29afc0ff0c814d7651f8a1b1bc54d6e24584b8a6b3122c971535793e626645ce53559dda07ba9a9c05700aa21ea9a8c4c11fcd442e176910aa1cb164c872472190d21c829a7c0db01ba012c059534d810e171a9a5c6c910c20c4a9a4c7d109621e542b18496a68f0b7442a52fb8ea64bea6a7c745035a353c52c534587f64d0e17d83bca6831e8c3bb45d590c6175286acb5921a94cfe7318ad0a67b04c469e933b8016023299cc8b704a21e72998c32d065204bc998533785f60ca499ac3f707f200a2999c2fd0d5a0cb419486e50dce04bc29d9331850a00a2997c74716694cb61468978a6571d646135135918223143dd83d912454146433886d077e0f140998277005117765f98ced226a175c2ee880910be16142c39050a26b2fcc6769134a6530abc21d8033104135a63d18d68a64f163c2fc85c4a64b14f40998028a0b7162482d532385f64722990c12102054c7e31c863b1172052c0908100a63b0ff446f531b9166238446e83ff19754c662be8b5aa62f22bc5b7840d11c14c5647088e510e221cc989c5cb0dc20cba988ca0f131e4684364530f8eae4c360f5871a9b331efc6cc530b91f64c24239816b00514c2647d82db08e1405e60c911d105e1e9c2b59016a60f056c056530591f20b7442e530385fa4c0617f800ea5ff23ac645813b051e2d8297ec2ff0d5e21b417e800f05f63ecc2988487091a1c6439181ef185a4bee3ab87f0a5f3008451987c2a5ef1b048d052f596a22edc6c14d03884e2dac19e87f31a054bce04080890205474e2c891d31a9948f6174923ca5e30ba41a4833ca5df04bc04552ed8fea2aea975d0f5067a0cfc0ef809d150d3fde5488ab9157a2ab47fb8aaaa1eb2c1487a8ac6a5d30cb40288ea4a5cf0afc5c352e58266049c1e052e38a7612e2970d22d110d4b7e296850ca43709dc90d48f1884223c296ec12502014b6e12d8286a5b309d412952d7895638ca22ac40508aa04b409488e125ab21cc19552d38cee23a2968c69514214b3e0948474a59b04b40b852cb824e040a755c34f05d23aac44451898a8a4622964c32b065e0de40e652c78af6389a962c8810e454b0e0c181e491930f7c4644b7b895a12945bd52c18d5e203c38e52bf83ba0a6437b52bd834e0bb418952bb813a02e295cc88d1a0334042d852b78af64aae03692aaa56b1d8445652b3916e1abc40d9210a563004c839928909d14abe3e092ad87c2230a955c745095630cc8a543db87b606bc18b52a98d0e17c2953c5830cee358294cc01325314a9632788c4a54719f447652a19fc223a294fc6491c654a76239846f109e23f294ac5832529452e0d6914b10c22fba24fc49f0d2e1b2294dc92100294a6626284e8a52f10945c352958cee1762949c8f7114d4a4631c813d8aca1e5209dc13b027a23b2947c4431186318c4db528d8c8a2302145c297051506160c2817b061d0a2e1458442a2131aa4884528b85ea16044f952898a8615ba915d22b065d4a1e24e8b7ca3e312ac8f88d6aa50b027483f4f71933627ac7b8528387f60cba940c4a50b5949fe32488c4a4fb23d4653527b8afa19242d7527987b6) (q (ReplayFast.packedGroup 6 0x3c061bf847108e60b5c7805255900e4952aaec7572609556e041832a9dbf0fec4d7832b010632ea2facedf0be95566324861caaaf213c4208286a3733a4c993812f2371554eaa9863caaab16446a695538c7203dc936c5030051258e1ef828b08860c3c93c81f903ca258c0d9510f88421bbc475426b87be26e4535926d088a2d9c6ac826b25fe04648874bb39336257c34e8bb2aaa321c443a879f149a42a2aa7c59d2a9b167c0074ca38886328c187554b90fe17e47164f25916e0ff4792554986b60d5453d53b39a964eccaa3c8df11ba19948e15545916621eaaa1c74918315506202886d10ce0ca446f8cc3050614f43f5553f9c322c1aa9ec8f71ff954ee1cb82350f2d54e60dc8328aa6f238446e93b38fbe470a8aeca5518c6450c9d9915d2a6b1ff48b7515d885644bc8ae892f22694ece8a18a5518c644bc4768c8b0cfa24bc5b093b3226954ce3278b869d77107475d424d849a00daa98cfe11bb954be43c81bd08160cbaa78c69b29e13f06a97840b081a3f02a97c87910e20cbca9585bb18e2238aa96c3c302aa040aa95c87901120cbaa94c3f307e200a2a93c8e32a4b0ffca91c3fd0051548647088dd07fe31c2a8fc4f1170d3f0643a802918e23f02a8ec42115b5546e438887517b61e5c5c882850a621fc2a8ccfe1199d545e1948df3065d54562c78b00aa271a546c587ab1799406e38d901b0e3d54464758c8b14714dce1389372a4ef09b493b550f86a20bcc0eb8da0aa1b040c014815507fa542e12283bcaa130ecca5c5507868e0cb47f155059022540e4098036aa03540454f8737165154063948743154153fe5988743155153f6138922ea5970f0c1de8155259548b62bd922d111553ee2bf8581175553e634987290d8953de45787c90f3553d632f865b005153ce043812b025a472443c85c6a9e348b45a94be5810e2f929b6c69526d953be14081d0a9db049408154eb8d62003aa74d1c311be539e141832ea9cb22d43ca54e39d521fb2a70c87529bf14ec29e85caa9bb071c8d486e70a764cc2a6dc42115cd53665f98b75295a21841a054d783be2c7a75dc3551d7622225f2d1c9065a2f94a6ac28129a704cc20a54d1850a0a0c19854cf915e3cd2a66c08306e63e325dcc87710ea21bc4348bb90d56003a5a5cb4b083a3aeaa65cb6f0f2d532645983ff07fa0e940148b930a0618faa63c12728ad4afe79785f10b1e166c0464f2f809602b2657c15d1e5d327e210842715d63dd456b443f995e43ca0a2c34b03be1cb434981ad0d92282c50a8bf316ea25ec4ca93d30df20cf41a092bf04020c3c189854f028a09a421f811b125e327aa62c86d10ee1c7c7c894c3855a07baa60c65b0c8152fe3ce87950552094aa5ec0af02bd52ee3ca879b0d6e52e61538252a96f198433194b5a3863c9aa59d31711b952c6098832aa10b23dc84254af84e22492932c87d24c952b60ef87390df14ad61bf88fb256952ae43b887502b64452a54c55b091a1432070c00d0a0e0952032c87d0eb21c6a024c925121201940708048a94f0c04007545782a6515aa52c1a1050d528e3498d6aa93b0574a4e54a18e9e1c6aa4fc7410956139aa4ec15518ad25ae07b83c292c725ac4b1549b8d361ddaa4cc3e1057e110a75dca5f123a294c5ba8a55134a318c1e782f118f64e0c8978fdd07320e5c29481130f4a248c14581831d75492e30e86190286492aa4bc07f00b9525611a8286a92707549e94b5b8d2a2d6aa48c0ab001d523e0ac805ca91b1e842b48852a917154c8744e25884e0bc47125489884e0bc41a25487814a003aa42c01b1555520e2708abca90309cc16f547f8f423542615c013185551f611a8778a8f736bc555547983d208baa34c4ab28d151de4008abaa8eb0a041de5473899251c64008ce8a8df318c9c1454b937e23b447486190536152c51c4fa58d2a3e92a36c4c90f5633a2a35c4ab099251a63958ce8a8cf15ec6a8546585e22aaaa31c52f0a1d364e1a48d92a8c3476c460545f959a06b45494ff7955a2aac1e78ff6a8bb190c31c81270201516e0118672a8b32b4c3da8acca8af014c0805455958a01b453c52ed957a4bb455c545395e2192458754518afe069c5bf544f8826190c31c944d824e512e29c8672a89302a42f85447a1a237eaa22c12f08314dee15680369a070bc46814c558e6631529a4c1f70035469e3d191a6985f15f46174fd78d6a4d227d3c35326f5388e3b68fa6903f1ebc711481d90d23f5a390c12300511c76390871c8cdb207401a881e8cd319a4012866ca3cb0d748f2514b8e8a452a640c737190130be1758c2ea8870c1c00d534989f24d22671c73519c548261b292089d0f122c7434fd98b263f629a0c695268145c63ed91709f6b15947da4fc78e9a3f1a534c62514d13f5e43a8fd694931cb452451ed8e6247b26b4c6951ad14c3e40b930e9f7b1acc7de534591664d1299cc6b726713d5645a8f54831309940c450138d56404a854c2a521514f062ad93c0a6b31b549ac521b8336486a96cc18f25b146460299190a88301ec02e4c6798ce223a7bcc3f51ef150fe60188569dab22c476a543d801207047524df9869237e24fcc9f916c150ee244858f096d50e6180887aa86f23dc46e54359852370aa19c01306d20822a18c4d90e3d50be45180d4a85b21846d0542b8012022a63cc01318f2) (ReplayFast.packedGroup 6 0x2425c802502025a86a0d863aad333e24b4c8b30ad3f2b34596905716555a2635b9692ac47583400696892c461ab436f969d006e03f40ae863b1d0a140c25b569d86020aacb4dc24b033d5a6659f87a316855a5eaa48888ad135834b445695a0be23aa912cad5158a489453c5693855e0a9c3cb5691acae5a3e553934915a95a2600684bb096e1ab436f80250a5a5a24b46c15d02aa18ee31d88710c7d5a2601b8a6f2d120a9cb45c873033d5a26004803714de0404153864110f2067ab43c12302015836019960d2d0b00d421d56838ebe5a0600d8acaacff006c56b567d80362b3c8a78ad0acf32cc4b3c8b42acf70bac66b56799b062cfa680cd01110d59de06c80db0252023ab3ac69b0ded59ce2bd8b00ace32be42bd8b08acdf2bdc34d8af4acdb1a6c640566ba9ae2a72b34c8b12ccf30f44715665958e15ec562562798422d0ab0fc8e308a22372b06c03511720c04b0f960d23a60eccb1386ad0dbe1d743a79632acc73a245078a1b0d925972b30d41b0c71597e5078a1b2cba59667449658acbb2cac5818b292cb7132461156598d92388c55d81ad1545589ea0d9626acaf3f8c444565588ae114c42c565386e64722b13d60d1172589ab28cb3f229e2ce2b27c8eb2c92388c572826b1575593659e914f166d592eb2488eaa1db3a24475964926e243b459e564996562004594560da8365832b14cfe5111d5836b11841b2c52300cb065647967a386459b5641910e2cbab15c2df11fe2162b0fc301117200d4b0f962b23a616441d996392c821ab436f96458ebe58cab20c8b90602587cb1585912c72474c1d288e30932590433a86850aba4ce43929149a2922c9ab21c3792a7145268a49470ac6f0de419454719f122cd459d8b2d161258dca385641917258acb13c591001a589c31c563f96622ce45548ac1028b0ba40a2563d96462c9cb1dcb1f09c22c72b1cc6b317a158aeb11941b2c55475e5848b35167658dc40091d6ac6f132459a4e899d122cac34d8b28ac6b2cac5948e63153d58ce0f9819eac63386459c561f860222e4019961f0d5a1b7cb1891d30b2212d41d983a501ee21ec0cf80290e1257b414382d70ed158c6a0d962b2c3d58be5918bc911d558b699c866d0acd58aeb1486df0d5a0c0445c800d096e583429693390c7e19b41d98705033d58a645c800d0b2e18e427d84b6ac3f0034b0f962789f612e2b0fc8b92c46474c1d288e307660c0420d84992672587ab12c709033d587e39287630ed61acc0f4819f0342586cb12961f16895896b0d96251f121b3458e5625973e296c4438f651679588e00684baac43238c46e83f51205587e59f916716615876194832f06ee0232b0dcb3b165a2d04b0cc69526e1585e384887aac2b2d0c6d68b3eac272c2c5818b091b062c1ab08cab915622afc55e8ce31575583e1748ff8ac1b1b7c35683011172003425b852d0a6618fc2b383b309ba1c2c0cf5609ac122d12b05cb6715bd581eb038abeac132d0c5758b3f16620d8497a5607957a2aec55b8b4725e958161ff8028ac0714cc25b560185f641aaaffc8810be557f613490f0abf7148487855f998d618e28cac0f7025e0f0a834d195127610b483455f78d0e00daafac53d29c957ce01485031f6d57c617d88b90f2e1f2c795896ba66a25aaaf7c15902a60f12af6c2ab087157ae0a98053016557a645a8b3f16861fdc45c95e796d62b5aaf2c65f1d25578e34a919eabc32ce43248b128f3713242bd84e7139625823ccc79b10de1e62aefc025004e105aaeec0dd1ee600627dcc8b71f71576e0d6835d0409571e39495c727a54de645a859d26f12e8e2cf8ba2abb3071c1b88330abaf21d435385f30be215849ba54478d36511aaeac2dd0eae08c2a28cbef21a616d4a2885acaba7102c3f088dea5070bec94145d593d226642ea55d18b22474c7428640ab9f172c02f8c430621573632e85911c9223743e78c71024a04bc8e986411d0a172aae5c85910a60a74139875d05bd57260148be72ab551e60dc9478ab8f306c44655c58eba5372ae1c2f912755706981887aab7f21dc196558b8d4e07a4ac555bd8d4e1c64391875303dd56ee2cd80ab0bed56e635387532b6f06ec5ee55b585fe0bf4ac655b3aa2a17ec9a655b18bf656b404385c70a723aa48e195af83860cc2ad6c08721f556ae391871d0d4e1daaad4c0a70bed569e35387530e35400e0719002ab4b0aac0f755a3814e01728a3d1510f46451aad0c4e900262a3aacfc3d52822456e8ad8398ab3b03f401b559b906e1b92accc3d51e15565e4c48448ab2b17247c0808aab270b441145591833a3c7aac7c50b29c9563626a800eab171d4c38f558989aa1c8aac3c2db1f8a11d2ac2c2a110b1560e93b82bb041142fe0b290beab03206c40c8036aaff205c01b557d90b6214c13f82deaaf731dc4e4820709d60acc2b4885aaaf3259c49355778a1652faa3ed47d077955d626b8036a14731ec1cc8645214555ce098808ca51313a494484ecaae308c4117827b05c5325e1b78013111e325c05d556f86de004c5fd556da5c6172aab5c27b05c155a62aa84d8aacf070419655658032180406c5563832e064411655618c8218e40ab868eaabf15ec74048cf8a7a233c47b955f08ea11c40968381005209e476983c0aabf14f4467827f0052049c97283bf053a0c0417087c904a9))))) (q (q (q (ReplayFast.packedGroup 6 0x5c7601981552e373a143215719965e2d146aa8b40ae2f004429c84beae2b23dc77f571395e64ea4597561f94262e7c61b8a5b110e2bec6e18b0aac1b3a244608a6b141e1b14b2550d5824e3e260aa81008023106cb0680111f12587c86a84b3189e22d4b87cba3001d4356a0d80111f125be486a568da66a0cbab0fd41b2c3e164400888b52e11587e7c48011116a5834209968d12c64354b0f970f2e23159401b570f916a53943cc887507661902b0fc2af16b2003a86ac8b50c7218ec43a83b30f393e2686a961f2c1a3e2400886d1283622d4b49841b1a9a3d8c080802329725c366018ec2ac3f004445a90d50da25a4cb06961f2e0f05747da8036ac3f004445a90d50da258349bc93629ec722d42cf8f63006d52ee0aa800f0b3e18f29b1d6f92c3e12da86ad7072c1a00449b18f89116a5c2ca5d800b006e159486a54bbac1a00449b18f890b2222d4870864102020094011935b297d435686a94bb09715c2e2c89709a1c218e2b83c011116a0abc86a8a16add30d6c54256519c2e2b329b1c8b508265a3450b80372a9e18e47da856526c652ee01394baac3f009ca5f4a17855e3f6ca5d47f585821fd43d28a1680235834008841b189e567e45c8ba326be56662ce800ea6bf22e45d196e30c71335e01b855d12c722e42cf935e830b06144b14011886a0044458961e802310d400886df2c1a594425984b519ae003cb81968299af106c6278cd6a5db2b5459e8b451682566455f4cd780221b7c21a9651096a583425996e919ae10ec0079703006a3a1415082ab0b22106c39286390c76219c06f959f0ea64bb2b82c01b15a23d945694cd78022594421a86df08361c943ae874f189e335ab81cbe71bef0bfc6fb4cd7add210ec01a8e850b22106cb6c86390c76170443980df2472335ab80c451050d445e5518b33160e445c54456fd8ede0e5ab28c4352dd2004436f86d12c1a10ec01a954f1d0a59443ad87510ebe5bf4436886710fe1904b5d92392d715bf6a0d96fcadff2cfc59c8e6315515bf6b74843b006a3334742954f2cc218ec43996bb24725b24b5cd6fd2d722ac2b7ec2e928862b44b328acf1526315456956b9957a2aac55d8aaf15225ae455c56c98bee17b42fe9190aca35ba421d80351d0a5834aa7841b2ca2219cb645651ac1a004421a941b2ca15bee194833110e65aec3205651add210ec01a8e852a9e0a8415586df0da2106c39296610c7621cc06f96bb24725becb2892eda5da1b7c3b48ccd0bee17b48c880c9018e08a2b28ce850c76037c392875d19af5934b2b8a5514b6269450e88eb28ee0ba499f8cd72ca14cfe567933f15255a9e2bb8566a5db593497696a6adf71c943a787532df218ec06f959facfe567c475888714aa2694860967b15a21fdc56956f98a5a121c25b52eda5da221cacfcad5167a2d0455f82eb0f4a567a976ca5511d62694976967b159e1fe456956f7a8ae18ea87ad0f515315bd65918b1f16425b2c54e56f3850e00a2b78c07d00b9445e2649116addf2b443d28ad2addb59945638dc514f15bae56d8ae323da2b9ab74c0331d0a5a32b73c2eb07920e62b50cae5229e2b8ab30c87b0c7a18e402c96e2a29319d424c87250d1e003c2b285610aae12bc24580292d865b148b4914880235a842c8801111725834ae880ff2dc65982b72c8ff10b21d8ab71c487001d0046b5085910836004445890e12d915b861bf8764a8bf517c55556d98b225b6431d5477a8ee2ae2008d6a11f12004421d56df965e2cf45a2947396162cdc3d59472adbb200447956db899233a2b6cd6bb0b8d0046a0d8010ad4b219c43796d89f1300ccb524011ad42164420d803500620abc15582a11d0a18e431d80111f1210d2b6ccbfd0e453e262c88e850c765aec31c85c710ce21bc7c48e930bfe22744518ed308f20494080800b09b21c8cb4a4f8981be219c439886f09321c943b1876b11fa1c8c24284b909b217ec76995e91f125954aef8479068e5b4cb6c96ad157d5b667c49217157a2adc97a8abaacab0dc4195832d078e0684b20cf892d4629ac5078c910d9a59025fec48509b10046b50859100625aec2e3887305420aac1578035086a106c24c87252d9e2164b2a889d08a20cac6d987572c9a221c52d89c911d643b40d082290022005c2fd8b1f10022ff45834db380362b445668ad715aa2a4c55587ab1b655b5e59f96d590022ce2b04d60705d25b1cb6996091f12567ab69cad1159a2b5497a8ad2ada30ddc19556cf8a6615cab66c1cf050d5b0e3ac887d24ad5a86b50841b189e22e420996c30c715b2e0ef8b82ad93313c31c56c7968e0d2457456c5912221eab61c59d09755a86b5081551b515a8620996a0aabf1324aaf56c191f22162b5fd2dd11c55af609294569c5315ec71456bb809a5a1a4d4c9a910c95ae617896b78af63152b56c2e92b3d5a8e7c488c29b5312ec25f800b1b515a262998858ac4700940138414ac1b5834b1196a5006e5a8c45c96892d595ad635686df2d395ace50786c4ad6306f414356af90b214cc25c56adad465834b1188b90b225ab2b51d60d2c465a9401b82a7055e29bc2c896a30d5a1b7c761968b2d5b3a14b3056ab966e2b5482a8b3cad53178c26c56a7967e2ce45868ce316855a960ae81551a9a18ec45a8e84ad475a8c35b88b52d255a2e437968aad4758347428031001a) (ReplayFast.packedGroup 6 0x197469a560d85aa21628a4cbe72ca63b4c23a506795ae2d145548aeb06b210748334a17883a2b82172d727118a39f475140118836285c17297252c2600441d0c75b0ea258ba008ca1711725c94b09859d2e3a122c2428487001a0b9400886450836126439297170cba0e84b4c9149006e583445c887d2d8621ec2b29752a2935a6420d8725055e0aac863960c8743285c45c82e52e4a167424580112e2e53d42e196132e3a00343b0975508720fc41d09719039e21461ba832a87430044b8b94f5142e22e417297250b3a122cb09971d090e1214baa843905b65ad432e865f001a002c1d0914910a15d563b082a12eaa5b14b8c83a0ae4b004429c82e521da106cb9287512d295ad6b5a954aaea70ec4321571985f65d4a876c75b09710b9650b88b90022106c172859d090e43b436f976717260ff4724976b1206116c14383b32e315dae1728a1711721674b09971d21da1b7c008976717260ff4bb58a0708715dae15382a1050d5da6572975d8f4a2b9a428c59d1172190c1d983a5050e2144bae5767a1da004429c8a1705ca121c45c859d0966106c33980f72e33313c32150ed942e0b94b0980110c8a126439290ed2e2e1974b89d6992e32221cb88ca5518c6587e4608b26ac27122c243859d11721e74b498b590766190c89dc15d2e21360eb0f913b15e62bec57c8d8315ed44eeb0f96132e264ea459e913b16815c665978b3d0d2a5c62bb2c8810bd95d8e3628b9f141a29b451e882f168639f459d50ed85ca122c2438a1711720044b8b94f52ebe43b2bb0c3b110f552961a78ab6a1db0044b8b94f505ca5d843b382d90932285c24388b90b3a106c392941b0c8643b41d983a529495d8600897170cba126450b82e5090e1214a7a88b90b3a5c74245800d08361c943ab976108620fc416d803703de20543918c4f10da190c2b383b30ad20a1c0d081cf164a594c4438a5b13925d8cb0c8b1caec72a8c8398a88aec323fcbaa8438aebf09243ce575daaae0a1ca2f883d2eb7159c01b42e5802214e420d82e523ea5c943a99694a3eb1d7425c42e5942e106c8fa82e5086210cc3b497331eaa00dab99cb23216742cc47556b58d0a00da172d1f500225ccca7a8591142e22e429c97250da21b7c3b497572d6a09249598ec305ca1c041d08e3ead6b22e4b5a975988725c760ae971cad6b00d401896b50d1e2824007575791025d465c7887aa10f421c58151f580225ccca7a85c3142e14e420d97250dbe1d3cb4691f507e20b6c14382492c9a3f8cb8dc8eb28ee5d2cb07cb332c1e2a8a8fac0112e66197450b97250dbe1d3c36894f50b225d3445c88ff2eaa47d421c8883006603f40ae97512e355d2e8a78b1ea3eb5d2c8fa8438aeab00d4b67945eaea70c040e75751849222e443d8ec3107a0e82ba5c43902b205742fa568d85f65a32b83c8b92d260924761879d0a12208a7c4cb9307fa39221d0c3af07420a1a50bc011142e1b447c488b52d265d2c45a800d2e0e5c7aba5c0112e96164469e574f8c4653942b28822ae9b16f469e574b9f1222d450b86d10dbe004420d8d3d0b8610d4ba596810ea61d74b4a574bae8221b491c4ff79fee2b02ba4cc7b15b15d1e194833105fe0232b8fc59d2e3d5d0e1ac8ff8ae8321ec7cc9300ae3f22d4005850b2e3d59f647b8d2a9f13506c7c450d595fa15ec5864f89942e1b7c00885391f12002c2ce8487090a12cc86a864310e659f4ba1875f2e825a02ba1d0d50c8622c443388730dbe14e4322841b09321c94ba097430ed25d1c2f685f702b210d4b4280ad087629bc063837d054208a2ba3d64d122a5cbcb9f8e0d2e8b2af470a8abaae871b4432284990e4a1d4cb9885f702b24ca4b428a6f0e455d06b9e9741086959f67c4859d090e004400590d50c8622c44398a1709661b7c29c841b0eba1d3cb3e5741a4722f9c046837306515cfe57e93a9161959f6339967d2e7b04c4099832e9f13285c00897331f12106cb9e9694ad0b00ccb42573d8b861b7c29c841b0ea610d4b82970324725cee17e800e9f130044b9985c3142e164436f853908361d743a7967d086a5c0c91c90d510e60bf47c45739958e027453c573797ce5762b9ace570c855cce69e8010ae635a3c00d972f958a59947195257833e003a7c4d6e30c85285e0089257116a3e240ae8623142e5c94b888b589f13495c45a8f8900215cb61ea83cf15595cae02e800eae533f947c58ae8a0cf2b5c59c8b4520ce2aa2b93cacd18f62b827c4c539097e438425c85910cbe190c0058f88ae032f9c195558597ce0cc292bd41b24ad517e1579584a4af495cb9480110a72454cb8b85910b7a1974a7a86450836126439290e126b612e4005800d21aa190ca2f972726525b0aa2fc86704b61d8421a82db11f622a464e844b2d99495e008853922a65c5c2c884990cba5ca4a7a90e126b612e4005800d21aa190c43392572d9e00cc21d525784b6191421a925716462c9c58e8a571649495e20d82db18065c043ab9256a7ab006c5688acd15ae2b54a2f87ab27a95ca6008853922a65c5c2c8865d29ea191420d84990e4a00d415782ab054e0a8474296cf2e4a002c24590d50c86219c3919701086a45a4b93d6992c1b5834593516991f645a2b80c41b0e4a1d8cb7290ed22d20684b80572580225c8e29c84b8ae4317b42fa886728ae190ab8fd0d50c85)) (q (ReplayFast.packedGroup 6 0x5fae06f814b08ee0d1c1b993d5164a221c52a8a5318c626945ba97e2afcb2d2c17286df0da21c943b497ad096a5f94bf4c6752f4d5f9e6888ec2afcb2f9c2c883c7116a18e431e850901be590409296bb006e5f7420b85c705a221ec13b88831d8617ec3f9937b002e08a41a397e128ca221c52a8a5318c626945ba97e515ae56841cc57e59186231429497e3aee62b2abd6c8b52df212dc9b187950f3a3db401280092f5a00cc41157dd824a395a5a5c8b505ca1b44b118411169612dc2c8930310f61c047618277005204949078d4c96971044b1182e50dbe1b4425b93030b221044b1188b510f6220cbef97dd01020cb42e383470bca18f4092841504ee3b0c3f98b4b2fc32dac56a4b4b9696579abeec8b525ba474cbee56bd8b2e18f4b5e85f4afbf165c45a80332c821a1c31e57dda4ae093400752579d864dec92b57dba3da2b1abecc397028203aabebcce1163d0e2600b838904515f565828dc5150d31f65788b01156a31f454157d3873a0e64149823eafa303c401457cf87be2b0a79bc1251e6d5f3610b846eaf972874a5657c9870e034abe3d73b070d5f1626494acaf870bc474057c190f23efcaa752cf825e4b3abdfc0f5001d5ef60368d0096972c8c5658b4b15bd5eeeb7c97b99eda00dabbec47108ea0df476942e5aefa0b92bdbd57903615ed6680811d1c655ece01b8fbd001d2ed65da88889c4f0bc471357b191ba59a44815709871a2982172c2e52e2e5e74b8442e5aefa0b92bd7c37106595eb645a8101049a159431f57ab916a3db4281978d1d86090cbc44f6d8f2a0aa43ce44bd96d62b32172cf6d05ca12f43b157a791d25e96bb887f92eef385c56957719c2e2b3ab85cb4711115b4e0f3819eacab06dc0cf56418062208cbc0561b8062208aaf4c0fb001d34d63da9410897b22d47aa86af097a438425c8db329ca530440d8157006d12f63578f55116a34d425e8413004e1e74825824d297d3db6bbe82e500225e94b91849909763db4af4970aac13070c194560789c22b9a7b6c4991eda57a633a96150e4a3eec4438a552eee23b27b6c4b9004a1c9424c876321c223f443984bb0c76515cbd385c12bd2181456596071eda221c5924f6dad3229546318f6d164d581e39283772caa0cb45988b452ee22cfaaf4c02528ae037c013876310ce21cc2fb870b0e06135caf496552bbe586cb20800901f600dc12c82b105a2581cb0496c7084e5b4ab20c1012b1a00c412b968aac371c940d0822104465904b0d84712e5a3a8c56a91671599595639296552c465ea61958223065d5e9e31d886710de171cb6c8ee5009a00cc0188bfd001e20840f48722af4b0b943b557a394d6283c93357a188422b0a172d77d05c95e7eb11832f00be2dac56a8d0115895ac6044808117ce00a4b58800e85cb0b9445a8db32f3b19d4bcdce1715955e661ea839caf2f17ccbcac04b001d5e4e45a85c72f0a1424bc697892f23090c01b578f884e3fe2bc6c6b7049a3b0abc5c6b7048e1e72bc0c0f101f65e04014578980525e1e03f800eaf0b18e4bbd8640af0743843b3880f0d5e5392bc0d081001d5dfeb5d832ea8cb0ba4a3242e585ca5df62c884baaef7055cb5d42e585ca5c5cb848675116212ec6348fa2ae1322c4b84577991da2224ad08a552eef283493357759a220ac2172d76f05c95dc60d09618aedf1c9424c86751f76221c52a88ed141a499cad0c42715ad499e213976e85cb0b946d94c9b81ba298c93380d885cb5c8c172801119354f5656b8b45161a2a3c1788427110e3f2c5bb8b9c993712ec24c872521c212e431d80250a2a515c64d87572d5656844438a5514b6294c5068c63134a28745ba975327aa17ecb52d65d1c462c829eac0df1da60b7428a93d52bbe11bc1a39774a7ab33641b883c727aa3b0456655a18e4a5aac744863b004a515c06f80270b8e5b64772804d0062052c007888704ae295452d8a0d18c6269450e965d26e20684b458219253a0f1caef93d51d822b5a9eac873279e5a9264dd0e10c76037c43384990e4a0064bb885c127aa5ddc30285f7098256845978b3d154e2d1454687ab0026326c7d055a1910e295452d8a53141a318c4d289c916ea5682bbbc37314c64c7c06955a18bee17ec2608fcb2eea56845545775aee65dbebb78accaee70bc42138ec116d649448808c8b07b23c6c5c357718ece438424c87252db23b940198bfd27aa4d34592886710de221c7e58a5514a628345ba97732ee2340c56b577390ce21bc6818accaee3219c4378d032edf3e94568575395ae2ce482a8b3e942f285c56642e585ca36ce87084b90a7218e2172d7530e4a126487084b90976009401385330a72588c31d80df1b661d5cb55888714aa296c5068c63134a2874b2e8b271d121b141728e23117e5a967608ad09b67438431d8725093221cc6d987672ee2170419781a1039a0634004810100665a94bb78c02aee336ccb6c85c7006237ccb15832918060684bb7c4272eaa2b54b0c8accaedb2b5c20f8aeaaed720046d7576795aa2ba420f964caeab2b4420f8ae4aea71c9424c886711fe438425c84bb004a14cc29c96230c76515c77285f70b8213042fd97530eae136c019856310b2088411396fb2d562c9c74488872a92295452d8c91141a28747d1964f11ce109c37a8aceaea721cc6d9838d06555c960d68ac0ae2f) (ReplayFast.packedGroup 6 0x27472c5813aee23864bc7cad12f1e2a8abfed7fd300f221c52d8a1d1642604c99f57fd95aa2cf45538b3715f62c2c1788e630d3615ec868576b95965dac56f57939642540c9134c1f86ca132460f4c1b9002306c6705661a17223a2a81c801163d4f5633a8beb91d223b4baa88012f3d1a0ea81825305ca00449ea868317d65a043a997eeabfb158426d5507afd623aa5f5c8fd2bfa12d42cb86df17ce2facbfd96612ffa21ccae84bebabfa1b7c3688769110212d4b8185970b9e56cc0568b4b0cea541c5f585f09827221c6099072abfb1b7c36897930ed22204b4085970b9e56cc1c68fa30cea541ca8b832d025e170495f4683a7aa1b7c36887252df212dc01285332bfa60743a988fd164a42f4c0395df2ff605c41be847105a231ac3414a0396862ce4ad08c208d0719b42e78609006e15042b384c1110e295452d8c63143a42f4ba98b4b11d605243418a03303e60865b58ad2b03f607c61187a5159e504455c581f95a2450c489581d896e0094b409807b0365be42cb863b0c72541cb5d94571dca0cb41b98606b0031e9441755fd8b2e1b7c36896232bfa5e4e3a99691a17a489aafed6f92d023e8c33a863b2a0e5dfa9eac72527aa6004afe566197ce5032afed78d0dbe1b4439287690b461824afe981b0b22541c25a8be917d65aecb6c95d11d0a156c4339806abfb5a44b3f9811302a295452d8c63148257f2a83c86d10e60bf4b3053d58e4a600425b8515004a5be4bc686df0e4a5e4cb40888714aa294c63189a516ea2d2c33a863b01be5aec72b832d2a0e4f52c0dc6751697385c5a58ad0b0031d4cc00581980be02e2c0bd0bd11d160565699443157957f63d28f0b1c2a1fdc417882d023e1484afe581195a2510c55d580b80a6003aa81c25305ca1b7c36884990e4a00cc74297e32a061d3c3ae84db30123144c058591096a412c43998112d56221c52d89c9143a4cfc00d8be72ca6445cc09d055163d604601882e52a061d743a7825300663a1439286d10dbe602c2c8904b10e62094b67962b11fe216413e95172d01603e60d933eb01700cc7428031096e009c12b81f33016003c07d863b0cea5aac4438a5b143a385c99f580b833e5a2c43c904a98a3165c628580990d6219c825579f959e107c571550384a600cc74297e305ca0044392979f0b22412c43395030ea6136c6289801ad565f6e85e888714b628745b58ad1159e5f6c56957e382b65f8aa81c25300663a1400882e52f3e1644825886710e612d436f86d10ed26004c0486870c7634fc07d81530052003c2fb870b11fa540c13b819eb0131da40198e850b22412c4338873096a1b443928bfd300f2c944438a5316ea2b2c00d8be72ca63f2c681580184a65e32bcfd79f0ea65fc2bfbc1530bed5fc6bf59694afdf58bcbf5c42715955f8e0a9863aaf3f00cc74280310dbe1b4439284b7004e0b84bc688fd2f3e19d40a8868708ea11dc59295df110e0dccbefca5319da385cb76579f8e4a5f7c825886710e600c401382570ed218ec07d8153001e067c38585f7164a221c52a8a5318c626945ba979eafbf21c42cb8b25110e29545298c63134a2dd4bcf979d0c7d5e7e47e8031004e0b8428a80df029611d423b95df068e4f561b997e327a95e4e56a8b3d20ae2d02bc6cb232de72c84ad5c7f7244d540e82588730c7634fc07d814b0052003c23a8273033d2d2e6d68ad284a70b9436f86d1116a094c3ae8b4b0b2212d494895ab2de6540c761978d2f3e35342c892910d1e540c76197930bca5a042c897032fbd5bcead582e50da22d2c2c8929104a65b3cbf555ab85ca1b445a58591252212d4129874f0eba22d436f96cf2b565bccbc08d4d0d0e220cc0556f3916a164482587f3107a5bcc6358d4cade75fc4b7955ab91fe4d8cad557ebaa065eae47f95aaaf3f5efcbc88fc2ab57572c76153638fe6489e56f8daf15952d2e17282530eba22d436f86d10022126439296f9096e4d8c3ca879d1f2e1fcc41e8811049a066c82585791696600482585970a2a577cbf597ee96975e7cb404253916a0b9436f86d100222d2c12987531eaa489c2c884b5300e6024ad5887b11021c04347978d2fee3532ad5c7531eaa601c2c888b510da6034761978d006e0a94bfb97ab2b563534b5485c6b01b206c01b57f7af7e00a4bfb8036b0130b9436886df1696094c3a98f550022489c25a98070b2222d447e98090e02602eba09680b01300c445a97811ebe41e46a65807ad0260169819516ade75e0407887912de5489e45a96f926c65eec3ca978b0fe6489cbff88fd300311d40a8814b0c7d5ffe67d8ade84a72d2c45a82e50da200443b497ad0b2212d4bf9825311fa5fecbff887b30025fa46a6580395aa2cdc81d8b40b003048472b57ff8b22220cbfe8d4d0bca171c09480291f8a0b5c1be8470affb5aec1c98ed2aff74a741138474afbf22d4b20cf99001d094e2c89291116a00c4bef9641104623f44418d4d1d8621ec0a8819b04a60b5c23a5291916a4a42bfcc0850b8d4a462849290afef090c166c2cd050d5e3e17883592f1d5fd61269256827b22d4284813cafe75a54bf6cadf083e2b2a846d08d15cd5f96b2096ba96970b9436880110e4a2d2cbf287531eaa5fb425a97f197ce5a02bf6c8b52df212dcbdd8795004e1454aef904b0fe6489c2cb97ed2fdf31ac31f57ed91fa))) (q (q (ReplayFast.packedGroup 6 0x1b7c0129381307a610e33a9841999e2b7ac1ec9630dbe12dc01293810a661b4417d88b909321c9431c863f0af2553c07e8b2515be60f467e85670e16067c1d6832f00be3404578583d8b2e1b7c3688bfd307960feaa78e3ead375a6c01b583d90d65eccbe08036b05b3444a724d978dbe1b44129801128b2258cc1684b7004a009c9c08d9730772c7cc1ccadf306f35f45904d97917257cc99c87f311d2553c6cb583595d21084b26538185f60fbc8c99380b05b094c45c89af0dbe0044a2c896305f61c943b484b7004a58741e39805304f2c945938887164629546318f0b1641601699c800eae2f5394b31cf6d104559067858a6b143632445c18b371b3a2b8aa2cc2fb117214b420993350dbe0ef4701968d01fe1c8412296e284a7094c67b945911625c5c46e88e311ee590475384b8ac83094ca2c88b119ee5c5c46e889d11c6470c29696410b225e140d1545999ee094c00884990e4a5904b3187550eb2438425c8025004e14e4c0295df304e22742ff88a328b211c423982e1006205c2a2cc01b302a2b345498ad728b22aac56183df08424792c13c5910b8e5e1445a9835304e0e0403d969900362d2cc168ad6b04f41acc1358358b22171cbc288b53063006cc089815159a2a4c5558ac30fee451ac02d0e10972009429c82e5004e1d543ac859109321c94c1885c1113a228c5308a63300a58e445a981b0c764c7c080847700620b82c19c675116a2d2ac18c5910b8e5e1445a969901025f941ba982b169660b62c88675164618ecb6c931f01be00c4170846f078e230c5358a65141e268c93388eb1d821fdc568582b968656847b28b3eafcb2c8c58e8a9d15be469c590566384a6590467b982b0ec2598cb404f9b806a3e6ab31d0e121da009429c82e5004e1d842c884990e4a60b447d83752fca17042ff85f9112e3e341968a61078e06840c9887b116a2c9cb318a6b1d1260bc3648d8b1426272c88b582fac9212f2c16c539004e4384b11982d0b82228c7c6582d8b22171cbc288b52f2560ae67b963cac7703042375471964e58eca385805804a14e4172962312020cac2e097e485cb21cc17257e58b22171c45488672f095eb659c8b4324c22baab45c86d11326014140832aac8333dc25d5437884e592a67bc2530da21d6c3a88cf7116259042c8865d2b9a238c25a96c5286e22742e39703025e013c9488029001e5f948408c570fe619d45b588f11585590667b88b104a61d443ad86d11a7a50dcbd69690ab0b286cb7a4cf784a61d7c3a8875b0dbe1b4467b84b52d16170cac296809c17382c70a50fd95962af6a2190fd15795616c02964106ea5612b20d6412d21607e85e8b6aac83164445a9640b00b21b444c832cad175a2cb418252ae071644bc295d11d0a5bde01996baad1733dc25a82530dbe5a2c1ba970317ce5cec194568b99ee164412987510eb61b44b458e050eb61d44b484e05916a3db49488e04ad17094c36886df0eb61d4467b84b52d22164445a85092c8221b444b887f1132171c19480892fca10546a682771f3a3b0ab20cf7f2c8133de12987510eb61b7c3688011225234f4bd69683300a219c4398871004e0094b7c8d3d0ebe1d6c36f981f06ea0ca41968cf7113a60ac03c80cd08ee0b8414e829f2d16003a67bccf730365bdc2f84cf7803233dcc15c08d009a609ec0d863ab03f0094b1197c7065e0134907863ab00b009c01296f91a7a1d7c3a8875b0dbe1b441729827303e5be4172875f00321d6c36f86d106ea6014196978510d6165c2cf808d19ee2274066847705c20a7414f819f2a9d33de1ba8cf708d24d3cbf180dab04f0094172875f0ea21d6cb119805303f607c43d887f2d71607e3ad87510ebe165cb5c580585ca5f1c197859f2f0929665948aa115c6296455c5803947a20babe3c32f06520dec04642e590f219048258e5684a7094c172865d1a795eee33a981685cb2c9417297c704a634f42e187530a721b7cc1387530c8a1c94bdd87530c8a1c94593888714aa318c6e99804af8f094c29c864505ca1b7c39298030eba34f42e197c715aa2cdc5538b450036607c5748c7b14d6266c74f57c78c8a5f1ac14c4c118455f1ebe39827ad02607eb81973b17d15f1e4438a5518c62c9cbb38dd3065e0cc417f97c6b007600c12985390c8a0b943928d3d0ed2170cc0f4915922a2312c12cad716722d0c8ab8aeab03f221cbf98a552e6e318c5939669acd22312bddcfe51112295463197672cfd307e5808b1f16422a7455a869b183d3a7e0ef8e9eaecf2314b968aab1ab22b0ab34cab507aa2b2a341c8c511823a8c3d28ad318f62b9a129c2e504a622c446e88e30d061d3c3a98903080a5a02341c683164957e650397668d071a0c17282531162237447187252bf212d48e18c3d12061d74c0755f9adf257e45039792abf322c485e96690b2e57e2b34c7252fb548962f2887a8d071a0c7aa82e50ea61d3c12988b111ba238c1e386d1120659a420284070812118c29684b5297e1e543ce97bb003600240cd870128ca5f8c555808f1daa5594912468385ca094c36886830eba5eb425a981eb0472b5459b8b4122ae2ba2c0fc8b111ba238c61e8902ae1b08d4b8646839162237447186d10ed23e5c29691c32d01094e172872504a61a0c3a7875d2f1d603e00d980f2cad5e3ec0396aaa0ab2c7c82a978eb03b) (ReplayFast.packedGroup 6 0xa2b20c3010e4a0914b2583bd03aa0f1c1f89641168e222452d8a1d217a23ac80b967530ef10845725641967a2d04b208b44b0eb3ba4129935f30e73754c2ac963001d613e07e83c4af071d5cbc15625ac4a613c12986af1dd222e487098551b6561ae181887ab09f58943578ee904a60044c2783011fa21c0471f584f9dd2589412992b311721abc7aa8011309e19d4c16852d0c6a61ac43683bf078a09dc014812f006e056cb95586b971a38fac27c2532c6322e4b8756259dd2094c45c82272c6261ac3ab84bb21c212e4ae88963004e074c00783010d66613c471887b075a5892c27cee92c62094c45c986b1b6643848258725044e1d5c4b1800f0972009c0e98301309e1a142a081790cea145424c88ed22f62aec59f986d085e10b41f383e5170d45eec388b0b157e2d1459782e9085e10b43d58695233e2d842c3917ab0e3221c52a8a0d163a61beb0c8fa10f5658aac36cb3d16562aec55181ad1d5561aeb188ee904a622e4ac28db2b0d315842b28722b0cf0c04c27c6b32d365c960f68036ac633ba412988b90da21b7cb1895d1096a03fc07b8029294e21ecb57c709001e592e122819eac63094c45c8ee90e9e5be4b16c6392b0b19d48ebd03516413ba62c884bb0b22167c12996f9300a21d477485910dbe44a429985972c621374b7c875b10f215e412982270e4a56147bb954f16422ad4b1680fd0c7619d46d691d6ac5b42f458f869b229e23a4a6d86752c5a5a6c0ea8b83143a0ba449b558590ea3ba42c886df225214cc2cb963109ba5be43af875b04a6004439295852a9931561748c54ab0b165c43c857911722c9c85e8b212c96561407e83bf0c760f141e38675046a2f348eb5585ad5e0f1c593958514d63c2c59156af90f221d445c83bf1dda18ccb16969a979b1e945e68f0aac971a6c58f56318ea212ea774c5911dd212eab15d7251551405e2108ae29dd3167c00782271dd258ac2c884b7004e5be43a9874f04a6004499c85970b2221e445c8725164a2ad4590963111fa592c1e383bd04960b842388347160244644748b230d02221c52d8a4114aa318c5938af1153a38543d28653202d592e4438a5518c62c8c7858b26ac631c94592888714aa2c846318adf16464bd4593562b84a622e43a79620a8b328943bc52f587be3c2a774c59f001e165c2c882272df2094c39293391dd21d7460fcb1f164a2c844008c1e9dd32c945908b011646338c58f4ed7801e21e443a984e929f29546148c7c87a309441e2422784a622e400882fb07a2089c29c85c329ea4cd4774968c844f0f442c8825305f622e4113894f1dae1704451889721c20cb443d89630326003a76bc25311720f442c8822705f6171c0408ed7222f58e40074ed787a216442e38081269a094c45c8227129e438425c8db32982445c76b800ea22f21fc34284db232217ca76bc2270932094c1e888b9135e16444a7934d0022171c6d9867521c24ce4c0b876101123f1425c802720960bec392868f006a159476b819d03260ef47ba83c7244a51642ee8da52c6117765998a891546177488b522595c21084b254ed78ec20bec43d96c511325abc76b82de929f0bec36886df096a21ec44c9336844f094c45c89af07a216444a785c125ea438425c8db312c6009c2998227001e164445c904b135e0bec359922510f61814380868f006a6194b1581b9282d58aeb15876ab0cb0bec1f79652844f0bec3b3822730c306e400742278ece19d419697af044e3444b72585f875a34443cc585d999e2ba2c2ccf4b30af108457087ab15c94bd636f9149896a5a324a7c253117226bc1e88591002212642e3934d00be022404098572292438425c8db32096009c2998fc525ea1d5cbc1918f0eae0bec392887b2eae1c0434780352c560fbc94e8347017761645538b45165e2c2c59e8a8d00261a543d5809d0d8a02ec4a78a14b0b3221c52a8a0d30ba2aa45869859151d6176c2e8fa5150a2a7cc2c8b02b0bb2c1c544985915454bd61e885910b8e02249a6801104a622e44d79857229202046d98fc50cea438425c94c10932003c3b582fb0d6606e40f49339033e23f41d697fb11da0ca421094db068e2ba457092f515c9452604482fb0dbe12d43a78753266e4cd40148df311fa0ef470182732291615e1e885910b8e0204007825311720f442c88011135e4d342e3808901026174c2f852d0c7219d4a608ed3002e1d9c825853330c20bec0dc985726721a142b2986519b20ca411396e4b0cb1c9460d83c707de60d4aa488e91e9659243d59863999e2b92c2fc2fb30bd6176c3082fb11721b4436f84b51f864cd4c2e586191721d8c17d84b530bf4cd4014985d877a616e122800eb0b3027464b585785f606e401b824b03ce0b4c1de832304510f4669e83d0b0ab19d4c1652258b2e489431c5853865e03441944c1b968a2ce45868b3f110e1a6c60d5851806a07cac27c03703ce5a6a1e8c3d10975613634a8b209b4b36947114fbf806e5a6c7df984b853e2162c24cb1d26e22c92c23c633078951665828adb1afa2c1a6cbcaf515b235f457b43d184a60044a2c8963117226bc17d86bb0da21b7c6cb875b0ea21d7c8948f75004a5f1c1e398052cd60f4264fc96330090f4639290bd307a23aca6d8c9f08423c2c1e88a6b308b286c5c1583d99f62b926cbc2530022365ca2c84b712c6)) (q (ReplayFast.packedGroup 6 0xf1c1f683ef189e58ccc3743ed890e167445c864107560f1c3ab874f2096122c24c872510f661b4440868f163a15048bd8c4e817761ec3ab874f107603dc45c838f0cea122c242800d0016004424c872530b20c1c17d83bd0176009c28a84af039a095415292c506524e041a38c4f07da61be2108ae887db2224b198a55141a30a4c2f98631f421ebc3d58b0d15fa48741f6585f999e2b8205dc2fb093200a425f827504820ca401b968d068e1a1402f808701754a1656d8ad9250a29eac2cc49930932c944438a55141a2c74c378b20afeb19d48d857b9806e07c4158570fa8ee200459c83df15c55b566d296d4ad4b15ec6b05689956e2b046d28abaac1b126439296a4aa1706b45534ee98bba121c24588b913f2167432080f7209619d40088bf52a161d5cb0682fb1dd20f1c1f7985d2c6758ccb22c35506b22a52b19c8ed30b2585e6678aeaa8db00dc16f946c9dd3122c1de9617053a3ba2b0bc00d2c660952b06d50b0eae1774243859d11721904825848b13f22fd407b80110e4a5914b448037102e585c01385332c1a1062b0bd50b0bba167424388b920961c9432080f7091627e45fa875700225914b448037102e0eb41d5802904fa585c1585689878e19d424c85410d0a23b458e986d22f761c48bd8695157e069cc245645801a073c24584852c8a00a42999689102e216414e829f077a21b43915689801a00dc12a81ef077a21b4c345645891658cc1678ee9050d58ce01b946d04e60ef4436940530d1542e2ee84871172122c4fc987aa8db155c2b28858a36323b447490171002618a774c24105525a240144bf58e9e61ea4fcc59d20964a44bdc45dd93f23ba412988b923622fd42ee86390c7a4d7cc3c8bbd1d0a0eb4b1c8281006a36cc36896448bbb2fd48d889f91dd2094c45c86751baa258c32083ab0bba237447a800f2c72605a7dfc6d110f5177612988b91dd227e45fa91b11baa19041d598732c7219d42ee9816988b1d44c0b45dda362094c1138ee913f22fd41e398731172375432083ad075603dc82589630cea0e3c24c87250eb61d843aa90ed0976009c299841903a623ec62280350d0a58cc43490012c7e597c53588c311d259243d585dd160d311647d8fbf10d240040458e930d1d2fd68d889f91dd2094c45c82270022238c5fa935f30f20c04a854bf591723754825867517ea61cc1808eed077a092c0ce80370ac21594863981697eb22e46ea904b0cea0e3c24c87250eb61d843aa84bb30aa0c041de824b033a00dc43d86852c7e225c2e3805f17ea2a8455c8b29310a06b450a82e9069631125facbf5156e2aec558947728d92fd65fa8e1915452fd674488e92c9220040d68b0709922fd2b12ce19164146c67748253117258948d88ba30c7218f4aa98bbd01fa0a04284800f0d6e5fd28d8d62504a60044c4c91b107fe0ff4c4a8028a3635894008825331326154870801104a662644fc8ee91172089c36898752df22e342968635078a38fca948249112e46c40979182ac4b094c45c80111dc25894b87582d90461d4487057e787721e72b12c01104a622e477097e72c4939d673a879cafcf5f9c008825311723b844fc8ee90da21d44c168e04afcf004412988b91dc227e43ad82532c4b4384c2a4f87a09600da4fcc9f91dd2094c0088f8731325894bf3988eac4b004412989f91f0e6264b1297e79cb66152b12c9f91dd24a44b1297e70022094c7c3989931155f9e12989f91f0e19d477488b9312e5f9c8fa852d30be1902c4cc8b9267218d41e84e5b90ee22e431a8e5ab12f27e412988b900223b84bf391f5312b14b4c2a58939a2257ca770c3011dc15f9eb1297e70ecd623ec3a852d24af22e4c3a863507a22e341e28249049e00a4097800f24ae335ac45c8b92e2e60b631a8b8d077d5f9e3688f8713f2094c00897e70cea22e4c16863531032e3c1df57e78da23e1c4fc8ee904a622e400898750a5a18d41e898750c6a19d445c97e7078a6204124815b001e00a4c44c12f00b95f9e1d497e6b10361d431a88b9078a093c66b800eb0eb22e43209851875a1e721e8c30107a1495e0ad805c9f0f27e477482531172004431c863d2aa614241248f87171e0ef27c3c24901fa22e45d18bbd05023e1c92b49f9b102209cb12987530a23ba412988b90022126439298890cea3754320904b311e22f4c4591f5097614544718c69237a0eb441d884f312600dc2a086852c8e3a244438a5514b6283450e88ed2cba4dc4362826f11d20a6c58f880115ca1f1421289f8b127079c158589195422004551588f9dd2094c45c98891baa412cb1298750602614400884990e4a623c1de824b006e5a96342947398365a9459e9473165d5a964438a5514b6283450e96a4b11f6204c4591f5004e6144113825311723ba4c448dd50c8203dc82586752c4a61d400884990e4a0f1c1d6841905ba61f4c478685006e079cbba588f9836221c52a8a5b18c62874461988dacba1eac590588bb0a258943b3588984a6614477488b91b65621eb1586c8b10b2ce4b2c8b28b1074894b1f8da530d96206b1298510ec561f659e8b451b4a2cbac28d6250da21b7cc3a987d0eba094c774987b11720c0431c98791d0a6144b25587fad9e3efac3ec25311723ba4c3a9625044e0044b1088b90da21b7cb20987930f719d4b305879917218e431e852d01ee) (q (ReplayFast.packedGroup 6 0x64005800d0b7a197c2e194f50cba4a7443f86872d6a3f6443d946d26220c1473480ad23a23732988c38f04820becb8c963f07820b341e39225118a3694b448a6b15460d2c0d69310a53b02ec689875b0a7212fc32e94f50b86197c2de90ed001a1d843aa86270c4a19d400884990e4a3e6c94e947104b651ccb458e6917d551ce5f581cf00360b6c143967f078e5afaa38c67520a246bc17d961911f654a48009586a53b02ec689875b0a7212fca7a935b21da188c312801116b22e0409e8f970fe620f412482770d1e0544836c475244d344ea388d13002202ec3128627253a2e4cafb8bbb20da606a6c1c2a9054a4b12695c0cb08dd344e05d8d1320da51c432284990e4a34ac6c1531f964a2bc49d48b009a574c7c05d929d1a2641b4a388485001a189433a85390c8a004424c872528e634ac4818bf12e621d4c5f54d2ba8e241b405d929d1f36603c24c80110a724c7c00684851a2651cc12d86df172618943228725187a34ac14382d708d61da4b98832910da56f2a39cb930c4e189433a90511776603cade981697770ff45dd529d9a2651c498f80bb0c4e189433a85390c8a004424c87250ce604cc836929d2bee1c9424c929d091612145a583c1054a0aa49629816a53b2c94b9f8b23110e29546318e15164141b605d85391a2651c433a84bf0e9e5982689cd130176197498f84b328e25dba689c0bb0cba4c7c25994710c8a1c9468986752d3258546ad906c9a27004405d86250c4e53d429c90510cba4c7ca3886751a2657dc12083c12a5246c447f929c9a274c7c00880bb0c4e14e4828865d096651c42458485001a19d424c87252c1a00c4a3987570ece07bc689560d8d1e02ec32e80110c4a189ca7a91af05f64c7c25994710e4a58343ab9858a8e34c7c05d86251a2a2d6298fc0bb0022094c29c84b70c4e1894a7a93099b522e348d74da9860209141e245dda94e3efa05dc0110bba002c006859d090e121424580bb2c8e60c4b6a863b26be4c2498f94711b5200cc0188821304e1d64b1e54718ea25fba98fd309090e1674006935f0016122c24284990e4a12ccaa59471263d59e608096bb25ba008c964531f8eca4c7c01980312bbf2084b61531f8c760404b5d92dd2db2008c44e88a31e6e5ff2984c4870b3a18e44338873001a4d7c31d800b263e12643ad8761261236a425f80f1004e0734aef96232f8e5a02aefc7250eb61d843aa88fb2bbe5f1c1e397532d7e50dc6d28b20abbf577c23988a32cf14c263aa84870b3a18e4433800d26be18ec005931f095e5e4c3b0875b11f64004984906b0b8e228c79b847308ee09f401458319162238c46e864120965b141d592dcabef1a14afb5827ad861d92c09c6872d69603e2b28820affb3e34c1857fb85f621eab75d6eb15c95b562ee84872daa19d4245964723ad5dfe6d68b20a8e31d64a3857798916121400696c3302d5ca617d83ef06ea5bcab7dd6fb1f422aeab87c2410eca21f443d83ab2e320a1c151829f218d5bee7d0906515455bce1de829d08e14ade5518b0715762bdc95b8a88a6171b7c25882cdaa520b34014530997ce0dd4984930b039a5beab6ac0bb0bba121c24596470eaa61eab5fcad11b4a2b32b3ccc9d2d01591e45a89f8ac33489447498632e1e5b52aafcaf31606557c594546d916a3db205dc5dd002202eca3684870b3a18e4458800d26f24d7c005931f09325864392876b2d3223f45928b23110e2954b798a0d18c65fec7039678ac33121c2ce8639116221cc006937926be18ec005931f0dbe12cc25888fd0e4a2c8cb7993d52d025fec1e39826a7ab2f9c9ea832f065203c41b9808ca8db177405d84870b3a18e4458937909321c94a368fa5964a221c5938a55141a2c847d28b1ca8db121c2ce863910ce21cc006937926be18ec242800b0e4a1b7c259874f0eba3ea49ea97e318a25ff29ead2dd2efd3ea600d980f15a9334e21396ac97eb2a7c8398a8481771774243859d001602ec5fa88b10c82412cb5f4bf581762fd4c1980bb17ea22d46698fa8a53b122c24286850d0e5b3cc4a80369f5322d4bb74cd38cea1d3c3ae98132c8d2fd62ee84870b3a190405d848b13f2412c0088bf519a63ea424c86752c2a5a64392906d110e29545068c63118623b47518fa1142d3ea60058fa902424b743b588fd2ff5334e24c80110bba02ec2ce84872096122c4fc864100164b747d4812117ea334c011848527aa1d5c47f946d006a205cb67868f30964b12669c675253a1c946694fbb88ea0b5401b4cd3868e5de47dd4bf58cea2fd45a540bb917202ecb1085dd1172121c2ce864101ee02ecc399523135e122c4fc904b09321c94c47875711c60eac66980350d1e220476a4cd381ee0fd48e883c70032002c0478675006e1a1430095eb30da0354b948cd3165e2bec5538b0b157e4adc5464cd3910e29544768c2930be5864c4b8cd3313310845564cd3835a334c53a5897955e06b454b5895902e216414f8722aa47238c2579522b11f177445c84870176122c4fc988f07ea5fd2c47c8b911c602eac42c8e911da200480b58738962548c47140bb8bba121c24588b913f202ecac25871a66a0ef2b19c67507d945ee47e977ca0db41b459e4ee987e20b321f6c8ed30c636b4a6d42cd84820b3205dc5dd090e122c45c89f90b3a412c32086751dd261ec3a787570176) (ReplayFast.packedGroup 6 0x94c2c886d129ea1b7c310864301fe529cb578fbe9d7f188405d85392df24a72628d72f1112294c5ba8d02859b22046284227844e02ec29c82cd097d33de57483df157d0b3605d931f044e0b3467b86210b3a3afc33184871162190c29c8c450016040401986d12e2e5fbaa25c87f0bed4c7e75f875f017614e41138c45059a33dc242859d00161b7c310931f289621cc45a96592c9e59d45f397c6aceb1d7cb5c5659ae7a5a0ab27c7250c8a5d4c34190bd14d6286cb758daf267d4c7e43f85ed0ce6228c098813306625a0a75fc0bb044e191424c87251d7e4c7a96dc27711bd3afe05d85390da21b7c1668cf7001a121cb278b930016198c2ce86211162190c080803300624b6c0a5945701be121411385f72e4221b43039659011e3afa96dc8b1140e30f43b4971705ae4b6a75fd46511621c94b2d875d2e2e240c46f83c73046221c52a89a51d7e597e5688acf1afa2b0ab2dc0192f9159668e19852ac9f0b34a2588b52fde512c45a8873044e0b3436f80bb0e4a1d7429c8fa92c7f5cf43395619967e5db48a7547195322c1458381df2ce9512e1668cf7090e167431086430176049c113944aa2d322e443c862b235d0b36a3888b90dbe1b441138621017614e4166875f22525be42ce84850c86049c014975f22d20ff472488912d8a5b241738b1f16462c04984caf1153a5adc59042cda8e21b7c36882270c4202ec29c93091726198c1fe8e4912060b3445c96f9096e15dcbaf859d090a19b432185672b39555e285800e8bbb231446097450bba0f7cbae547191721b7c1138621017614e4b7c84b70b3a1214321812701fa00a498483fd1c92213441d94712aad4c2611380bb0a7222e4b7c8621253b12dc2ce864322d3049c339483d83be2a5a2eecabb1ab22b92113c0bb044e20f432e963c844f089c05d883d0cba53d432f85910c4214e432280110e4a1b4436f84b30aee094c8fa88b90cda36a407f862d01fa177426e8b2722d2159c00782cd04820c04b4d83bd03aa0f1c58f88c5217a2c8c53598453079177643f85dca2d319b4876c4dd2eb520f611380bb0b7a1d8441e8867116a22e4bc98e692d0120f61138621017614e43ad91532a9643b4005876121c21974a7a85c30cbe1644322801109321c94321883d253a040401980312d9e20948b49792a53b0e3c94e930928db5a3417d827530e14c26912963f2cbe29ac73e8b20a53b23ec16d952908ea11c41c08ed2907b089c3ad90e10b22188432180bb0a724d6c87694f500222d645c0946d2ebe1fcc408883d04ee00dc0a5958698371a4c670422798361d8c60d80bb0cba53d42c8862100221b4436f84b304a6089c45c91f52c824f7c6d451f591724c24baf4c1b81761974a7a85c30cbe16f42c886210a72191400884990e4a306c94e91530bda21a4436886723ea121c32197212ebe1d9c07e96192c9e070cb46564fb06a221c5a38a5519222834631964f15d62ce46be8b3eac9f2304c2b964eac330b64a94977d077a213441d947184825d6a8facc1b0b22188405d85bd0a724a748a985ed10ce21b4434865d29ea004424c872504a6089c8fa838f20a203fc316800f2ebe09141de83c72a52620a94ecc1b01761974a7a85bd0b22188429c80110da21b7c3ae84b304a622e4a38864301fe03f494e886d001e09140cf961503e623fc01a987ea8e318b49e090510bd9306e05d865d0c8a126439294712c3222d460d561981761974a3894f50c8a1264392965b2c32306c245848716b25d7c9b15619acb602ec32e947129ea16443108539002212643928253044e47d4b0c8e891b5203fc0078301048a0ef41e3987d2c522c7452a8a0d2cb2621a6d4c6431b5246bc18196e2ac3353d4124961910ee1adc9ef91aeacb702ec32e947129ea1644310864500221264392965b090e122c32187672d12306e60d96df110e295452d8c63143a6234460568985b62e047cb82772ef9596e05d94f50a7200441299529171e0efc1de80ff30b551c605d865d29ea164429c864500221c9436886df0eba12cc1298227117251c4b0a961918364a7443683bd078e23145358a1b192258a459b8b0b2cb62cf2b0cc8b929ea1e74984c62d2611585616d9529050d51c645c84b329ea164429c8245253a41449efc0ff001d4a762ee83031f7d37363a884be988b1d6c25f46218c424a743428d131b9a02ec31186250cea14e425f86d10ea25c5c6224621817619742de8d13253a1a1c43f8dcd0c4e188c31286210cea14e4322801109321c94a38915309724d6cc0985f3001651b4bdd8d8327be2404b0696990cea23b4ad097a311815836a9483c0a7bf4f7c1f65471817653d4689887f0c4e189431080111f7e12cc1298da917194c4654b8af715e62b648a38aae9a4f23dc693529d817614e498884bf1f3602ec29c931122a6373468994f5253a003424594712c1a603cb61560d817653d494e8d13091618940088b59170204f43f9824904ee09cc34781512b0f489ca39c475113e11baa38c0bb29ea373433a8f9d28e2605a94ec0bb0c4e1894008929ca8e302ec311862516b21e641248252a623373468980bb0c46189433a85390da21d447ce8f9b0f2a4c44bbc84b6a62302ec3138625002212cca7a929da612094a6e6cd130176189c31186250c4214e4322801109321c943ad87610eaa43b48a9935b097e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c14088e326de3e9433a86270176106cc429256a6df0c0c9b75245935e07245c94fa5802218c43748a070eba1c940e582811c92213441d800f2c52296c50e8fa5248a106c7f2971aa4af583c55d5245839609ec52580bb01fa5ee27d2c5050ace13042688b1f184661dc7d2506d8b3a539268dd335077d18c668d86a920da4914a0d813d2e2e142c31a86310c46140c1e892573115491668d86a920da49142ce859f300a142431b954f04a20f44761969310454916008906d1a36491435494e52bde6014b3a85030a1209440df8ec32aa600a4411969325c957be18180ff2e1e2e8c32197072d26140c28480292bde00dab3ac011001e5396285849729ca158cb8b4df5a67209440cf85091d860ab44114d1ba0da346c6fa97bb05f659d26facd1b00221ba48368df4ae2753d42e5531f85f603fc98f8ba29a3741b468d97bb10ee59d643a90bd177235ccb874d1ba0da42f4bdd8d732cea41b400887251a364e7c37481c504422c9443c973f0c7a190c29788fd00524b94099823508e25c4cbd6573f87565a548bd973188422b7a68dcd1b164937ee2ce863d0c7203dc27f80289a3759d4836866d00221c94b98964f037608841088dfb078a0ef415880ff01ee03f41e38029001e1674b9f8d1a9bf7553c43d970f1bf618f4321852f20a137eeaa78dfaae7f13fc31c8645122937ee07b802904aa0eb4007829d09fe18e424b8645098245ec4438a5514b6318c50e85dd16722cfc6fd8b42ae6359d400881c50dd1346e59c8b3f168600dc0078ce30a0a346c586572f8c8a13bc31c5721966a2cec007869b1aee308c23d928b098e2eaab89d0bd168e222452a8a2511d6536cc3b90170d361e943bc570f81fe2e8c8d783bf0c8653d4099852f0ce559d68368768ac9f004437440bb949602ec0e5506da0da593c354875d002259d437481c90cea1aa4627841b312603dc1fc8e02ad7f0dccae456758d5234b468a8ec2a0db593c35496d52d721d7400887252cea00dc07e906d05f61ba40e481c12e26165c31e86431c7e53d4281850b20a219cc00795ef82b25c3a836c6a92d725b5401b86e901fa1aa40d08a4b17021e74b5f8503039600a4b90830107a24654aaa95ef0866053cb2d906cae43292cb5f81cb00520c0409983c2ad7f0a040df8b8d078559d6b2786a90eba004439296750dd206840e481c105f65afcb89d54f110638fab5fc2fb0d525b54b5c85972aa6221c52a8c632d7e2ce4554803701fa077c321956f0a06142c5478029001e02a4b87c13100b959d6b2786a92daa5ae43ae80110d521ba45258ec30f3a1fcc475841b006e59d407e96fb90f20f12b3ac503149600dc07e863d2cea5b7e9728672adab204c1278ec2ad7f554c32282fb0d525ae446283c71df200dc07e86431c060f0c28184330f2215ccbd54ef9ad263be2a3ad47503955ae6284881129c95ade1f29112a82b1714a0a85caad5f0724b46569b8cb65a32b44d1af29e959fe4978985058d59d66a683c12cb30a04a7a4e4d90023932ab2cb1f2aca221ab27cb250e4a221c52d8a1d0eba4e0458f563f8a0a00daac3c877177203fc1df545b804e516aab2ca5b27ab28749c0ca9d1cc62c8275fd8352c523afc52d9017143a61dcb358d76a63f190c29793352617380c1e182a704a94a7624b800ea0db2cdc57d8aa7157e2a341a582e903be31e27d2d14f160e2a8c57284c906d6279c7fc8a5b10c25f2a75fcfe51112324470fd6a111d651dc310914f04d62ce2310c26b167d094e140841881770a041e04011893202ec29c822704a61d443aa87591b9a12e42e1800d002221cc45c86212d0231461ba8a608c4322d4bf24011844e094c05d85391b9a197c2c8875121c218843218c510972002c080814b006200cc9ad800d22a653d40088e1f16b22e043f9827704e6561a70fc7552bbd3146113825310fa02ec29c8dcd0b221d449ad887b21c2188432184b9001a1974a7a85c322a61d643aa8645002212643928e752e1e51b4b8c83ab07725a64b6182870fe60acc4a788c1167e2cc434a9762929f29ac50796fb16391b465f3828688d7167401b80fd0c85094e05d86d10cba14e425f80bb0da21974113846b04a6121433188b10b3a1884243864328ae002c08082cd029600c4019848b001a2e4c29c86450022126439286df0e9e1d4cb988bf12386240c9ea886d2b7a20845c0827308de0d1c6288b2488d702ec368865d0a7212fc00880bb0da22e4c8b483fd04ba197433188b1044e188429c864509321c9436f874f0ea639242bb96f9096e240c321800b090a4c2c9c080fd006e023c2a085670fe61c047df82e707720a1c2358e1f2bd65594592894f2cad387e2e785f701262c94b2b8fe314aa294c5ba8c2911d223ac0a48af10b6a2ad48c3806f13fd1b4611380bb09321c943688873116a22e41298fa50e9e12cc3a986df0a721914392963f2d1e59fcc0a8e1f30211b461138621017614e400886d11d7e094c005859d090e190c09381010052052c94e8b5917025e0c3f9827704e623f4836529d89321c947d24ebf8da2438475f8591044e188405d86d129ea191424c864301fe4a7498f848b23194c7e392975f2e254a7675f8227017614e4368801129ea170ca3684990e4a5e0c3ab98488da3188405d80111d7e1644a7a84b304a61b443168da88da302ec75f82270966) (ReplayFast.packedGroup 6 0x52fc0c585032385415682a85450fb218c4afc50558a8a1f643188a070eba4154b2f4fa98a8a1f64318875d0bba1c947d487d90d521ba489c88dd1c920a045c956418ca619444914ba78d52142ca7293790d9f190c09391cc8a8b2e9c59b86cf16821fe42a297e0a3371b748cd539f81060cc25a6c59116993b769be854d147e286c6114deb959e2b4c549966d15a12e9e5d385450d9e177439286090ed2071cbf786a90dd21e8476e8a03038e41d435486e9110e1f443d08a5518c623049c186451bd621e48ce8371211a2daa6f5cb6b2f4a423433a8deb2e6d3b765678ad30ff2458c52d8a5314822874676882d11d623a49cc856b085e0cec49c4ba78d9e2e9c2a28725273e51943548887084e23ac8618edd293729546318c9107aa50449d8c7a129354e7e2a294650d9e1c945678ad315561fe41a7888914b6294c50e8ced11d64e7c19dc4c906764ec29cfcacf0d9e2b4c3fc872515560d3c4448a5311d61084561841b16ea49449cc8a5b148223a45d38609273e1e849f1d37d12714e7e36787250ed21aa42ee939f0dd206841108eab078e45ee47e8470974f15143678725174d427eac394f5213d2e9e304981f174d338e1a78aae974f42f456b8acf15a62b445558ce30f4a0d3c60c88e911d615ac217842d12711b3e8bd87c70d521d742a285dd0e4a2e9c37481a103920704a5f85030a1600a43678aa715aa003c2cf82ff01ea01f443d805d01262cdc44182f103be029c546801306ae4f8a367c5dd174e45ec3e386a90dd207242a281c10eba52fc28587250d9e220cb084e2f8b3e38bab08d54f1c5e003aaf7c5912bdd1b3e0d094bf0a16140c01486cf0b2e003c178842705fe03d403e888700ba294c04980a716ea3f2c19f55ef81125c4a696c0f50c791b3e5678a93001e1b3c2cf82ff01ea01f40ef888910f6017452d888318ee029c102801314f12e9e2a2917b0f8e1d742ee8ba71a59147e48989d70a3d34b66968ad4a937269cb868396974f15148bd87c70eba17743928ba6a3970f5417583969ff31a7c8e541ff83ba07fa5d3cd2d174e2b3a696c6a91a5a2daa5d3d4651fc6595c52a898d14a62dd452d8a1d0d522a4c55581df1ff20d042168ba71a5b1fcc6968ec2974f23a437b81d90df6462c34e890900762e9c189451f89d213ac28f856e82cb05945c3517b8a8a1d74392978e9bd71c8431e46cf86b22a4a2eec6db044d151631886dd0a8a1f448e687d30d9e177260fc3c30f1637aa367c0f705f64cd4b9e83c3198a1e2c33a8dea8bbb18c42a291cd0fa61f4460f86cf0bba2c92336c431006d177607b87a10e4a19b4a9485dd198a19d46f5878b283658326f5c64110f237aa662d5530c7621e43c583c28bbb1c94322888714aa318c46085dd069e2b02336c7a1168e19b407b917b0f061e2c70f86752aa621e4662925788365a528bdc63f0cea387e47688e929b61fe480b466d8c8a1776b8888888a8b151460f86310dba1da476c8e1f0fda14c429e85370cda58cc2ee4e1f85f60fdc13c8e1e9daf164431385e50b89356e1f882790779151660f97bb183e1da433686310dba15143f685310a7a14dc2eec9630c7618e407e859d0b2e13742b38ed68a8b307c3b485dd0c62009c1f8827f04f2151492b8d5a9d7f28943bb4d5ba2f658322a2c5dd07e218c413c936f04fe008c60f87690db61e8439285450b223afc6ad8b269d7f172c2e2808b06fa03345c1c8fd08f1151660f86310f421c945788ebf16722cfc5608b43217a0d3c1748c1922c623a461094f10a8a296c0a494fb143a2e0a75fc63104f2177460f86dd0d9e1e843b48af107e24dbc12e81f7087a1c9485e888711d6106cb2090bd14aa296c4758c6314822874217842d11862304b90811f0ca23bec4174d5b8c8a356a2eec631183e1e8439296330bb9387e1de8cf7883658ba2eecebf2f5a230c67b8b470bba22242cb8a5b2c2228745b396ea8bbb3afc2ee86450c7213bc5a3888914aa324451290bd1c3e61dca4d90169d7f29ac64890bd11d65c2cc374c1f8c621e8439287c70eba1f6c3f48841108a3afcc3d952901ee307cb3a8b6c983f03dcaf7863d0b2e307aaf7c645025a11e41a395ef11122c92af7ca5514b6318c50e88c12dfd3afe07b8ebf266a59d47015587a9ea353275fc7251d7d47d628789629f13335c5d14c9f806e213e1d885050c8518c60088631109e1aa437492451f1244e483691f51726062c1ff80290a06327a8fac6a905025c1c8fa818aa2731aa43ae883b14963b0a7c4cf8911b93f961fe8b92909f3f9442790bd0c6258845c983fd1ae6561a7f2c63100221ba44278fe5038a2e4cb104fe58ed2213e42788770c623f945dc8b3d166e44e433a8e18a4af106cb26513981fe2e8c5c9964d083646ba7f2c84f0da621dc3188a070eba3f941fd928306521ab4355800f00f20e327f2c84f0c62281c3ae91390cea3f94c42987724ad44e635686ab10ee44e4af78ba3177157be3308a09177144e60198035001e03fc5d18b93087246ba427c63100221ba49228a070eba1c944278b37167a2a9c5748abf22723e960ef8e6305d22eb46d0484f8eba004431886e9248a292c7d281bf031a2e4c46e88e3109a20ec42783ff005214fc27d95ef2ceb106cb14cb1f2c1f453c59055ef86020f14158959c9f4b1d7431880110dd249145038fe51496)) (q (ReplayFast.packedGroup 6 0x167c45a8643009a5ea2111c22306553c460d093f89b8322d400686b52aed338e1c48a5518c61914462872511822b2c1ec87bf04e22bc400784ab124605e47f88e32983b12ac56c44118a8a2c742088b268da322d435a850b092e37047db44118cea0e243688011116a5d8c3928c1d1a9a338c208804d2481104645a8d4d26f20b64011802700220404007978102aa052cbd5883b082211dc1be92ef2481338e2c888b50c724de416c80272d0e070ca0a87f30f224904ad68887050e0c8c00b8a5b2d6208a450e8f10983b19d41c486d12ec61c943228c1d110e29546319668983b191439281c3110e29546318dd31bee19142c882d90046004445a87251ba6608c35a850b2e3e125cb5c8f970c863edc26084df2efa1fccad6970f183a5a5a368c3890cea2c9c392888714a62dd452a89a518c6516c9bc8023116a1b44840800f0b3e18f431c80df28ae03ec9e095051ec6090c3cb869110d2519449d85f72cca59cc58f8ce3249a5dca840d0812dcb1fcca8346d1a8b64de4bb182d9004e22d42a281c3304e167c31e863901f61424a828f630ae6090c36896e4b04f2b2c0078e6f2101608e6e9981faf56003ac09cff114555eae0db8247050d3c460ea88eb27a65e7a517cb3915fa2b0434984ab1b7a221c71981a714aa296c2c0857f121a3fc46148f11139228bc49085b50f8a01b4bd557b98d6a142c5265749828624e2b87cacf18f62b8aae3d74915890e2633a85450e4a0e243d087cd1e56555407b888714aa28346318cc52b3a2cc2662c7a1116a23044618645078e3312acecb3929462bf21c4c54507122c72a49c50326710e2633a97e5116a5d8c39294930b22555412497a507122ce455c888714aa318cace86451746353431c800f01fa1424bdc559d804e35644628ae3078e58549b781b7001d0e2633a95552f4a092401383890d6e06dc18090812caa5854ae343898cea5554bd282d90492009c2c897e5116a003c07f83032e1e4dbc32183f10502142447f857328be523c03d81f50711555645a9554a9271c94bb18675110e296c50e94932fca22d4ace955330260944aa6581390f221d445a8ec30f3a1fcc31b981191d6106c1e2559d8cea5f9445a959d04a2093caa698110ce6140c9ef8642b02304c407b88b50c861424007948f86065c3ca478036ab3b19d4bf288b5302256743395811916a03dc09983c326de529ac03c251001d5ff645a896b0a061e72bf2c8b50d6a142cb5c96d508d552c6a588028afc303dc321559d8a061e643ce88111026567443a864292d70bec4b58028a92722d4a2d937917462c7c124800f0d6e0c0484096550fe6524abedd01711d55f269ce8796ab8f1fcc0ea8b472b8d5ee635b96d5006d5eb645a88750c525d7abd5c0150a4613b2bd2c3f705b20924bd1c1c3050d307e45c82fb266a307abc7d1af2b0d563e7e8800f0d6a563abc1c597116a03fc181970f18ea0f14343824f006d3f4635b83011fa15de6181970ea52f108c94b44cd9012133437a576f94922d7495757638a8a1d9aaaad4f52aa95d76af78028ae8b1914a7a88c504920f1c66a573f85f64cd4b855687916a35349bc863124825e04b43572180362b32b02d70b1e4a5812b8dd1c311c55c2e45a970aae272b2c1ec900aae232b2cb86d00b2263194c898570b877e0ef407b96bcadff318c926929685330a64475828d052e0802527c6b5149d07760ee880b27a55bae29486c4ad7b092401453b794be247452a8c6307c64edc462524d98c628343df924d29f159b63498a55141a593452d8a1d27d6318c61488e702921bd42a6966d12714dfe45a8b932aa50aee15d937ead57149c46053a587ce4e926f3c7250932379c11353fd84ea4ff294bd3a7252d59b63408b61124a597e329921d1189593625687bf0d8957e65039016a46f152491b53cfa0aa21e44398deaa273295452d8a0d18c628749b68e231cfa362c61193eb229e09b4292811f232d41565068c63279d3ea60d6936c9bd728946318e7d2e5e2f3a2a2c5451bd622d445c96aa9bd7151445c88b51bd65fba786c36b06da29d26f5c545117222d4392875d300d32f6567880115a118c604092408bdf37ac78645458bba15142f787cf0d521ba47d48631197a06ec0e294bf1726140cbd84f0d83922e4c0c54deb85021f3c35481c12386140ca5f4d1d958a36bc56c4cbd9f521da22f7c6312d563ea431885450bba17bc68e81c7197a31c43f186632d225cdc1b88123266221e4c0d863c997b071c37488772d220dc465e4d1d9f5218c46f545ef9f5242f431885450bba1c946f58d1d0f4231c43f187e50cc63c3461e90bd1e1a42f45a5962f0cea106cc1085ef0b22172c09195868bdf42f4bed88870b2e296c31e8639148204849e0882f056611bc1be8607232217ba68ec5451f5218c46f590bd0bba1c9468e88dd11c63c34234840908c6606c471872520aa315c2cb97daa0ab1774392945720aa16442e285cb20d617ecbed50558bba1c9477897db0b2e18e49e096bd0bee181c43480d3044a1ba2786cb6b2cbd34763308b93302e071433a86e92fb621a435586ad2c5e3c3461e82d7050e096c01a803126ea143c68e4f0d884e597a6f5d0bd16d637aa318c5450c6231c41ff866301ee3ea43e7962f302e19d420d8f0d18ad3ea62a285dd0fb218c47d490550d521ba40e481c11726) (ReplayFast.packedGroup 6 0x189c3688a2f87fa0924baf887707850e2622482232ec60e245174ba3861a3402517c8e90fe623b420d8a2f2f3528d670b8ac4945f4de44588ba3101b3f44007438987121b465038fa288932c942a282232ec6112458e454f87920d8422144498cea11243e480111162164432e8d4d0c72238c9bc88dd2482140c41d87212f020ff4b5d44498e4a1f2400886d1163e1a4c392888714aa1f2445884490a9e21d42bc88dd11c627cc41d8f971d86140c13b971b00520ffca32454f910e296c50e854f18362c02224c7c911621c945c9844910ea18a47cb92db0f391126322844915e212ac9d4438997261f24bd683888da319d43e488b10b2e1b4432e8d4d0c72171492085030bf65c6c83546d1963e165c349888714b628742e786090892153c47586f522724f4a2a7c675116218e428185090ae61f24b8d863d01be4de4443838914aa26943f988e72f022b2c55a80372dce0b4cb608ade8893221c33a86930712296c50e8645089223ac37a93d302920a5c2a68547095636f4719817b24b5151e5b58ac488932e4c16c86450d261f2430488e70aa2202c4438a55134a2b2c5788939095636f40a18e330342218c1cc839f078e52521c4c7c911625f949bf83fd05b209241c4422782321122111c22704465982113c54f044e2b541119140844f151c2c888b50446151447488ed0fe6106c36880ff06065de4bc191af1f3653d47c4822702b65104302949a8da33f442c888b52b1e003c3e68f2b0a1653d48db454f8a8a2c742a785470eda088c3928a2f110e29543688b1f14aa283447685910d26379ca0a880c945f153c11185472ec61c944438a550da25dc47d18a55141a23b420d88e90fe61db43498de7145e2036ad08cc11596203455a4a2f8b9e164445a95b324820224bc28f2b0a065a1c5f38fc519b11b4658f88ed19825684a7a825d0c8a318c92697131189153e2a7854704465d8c3928a2f16721a4c4438a5514b6283450e8de70da2164445a88e911da1fcc20d8fd1001e03fc18197792f0646bc1df8f9b29ea3e2451a815b292e1062368c591116a142c36880f70cbe1902517c54f0a8e164411185452ec607dc39288e911da1fcc20d888714aa297c631891d145e089c60f8a35202e23a44768c630536168c41386091982493455a8cb5198928d62c888b505ba28d4a4d860506fa54a423780cd24813316acb8ade983f23a43f988ed0836318c5178fd1116a5e0c00786b50a164de493995f6946b1f2c28194c10a7e1e641d6884d2ef928bea7a87cd2e89153e2a38591116a088cbb1854505f6528cabb854f29ea1f2c28194c1044e505499c89631dae28ae7ca800e844f22d411390e1236e3caa2a7d4a30a9d1f16a94970a8a9f53d445a973f12d600a41d995ef183e089a2a3cb250eda088c2a2976303ee209c39295a30a8e28acb28876d0a8e1a4c2a78afd1a1e2b5c5608dbd04de0bac44381a7145e295429489f330261f122a7c76d1982153c5628aaf110e203617583d514aa318c4c689a5249a383465888ed21fe402c4bf811d02260c540d397d28a9f1a4c66084ab1b7a221c52a8a53141a30a4631924d1ad623b43e096692e1a2aaa2a3cb2915ea2ce455c888714aa296c5068c2918c6272465a93a511d223b414d8a31124628d4406854f0a8e527a518cd9910be4e8a515c8b50e4a28ac5988af3110e29545298c6319da23a447687f308363f44b528b032f06003c35a850b149a3edc3ca879f01ee093cafb8cc494571db40fb88270e4a1a4cb368afd1a1e2b042558dbd035e069c51785290f8a28ac5188ff119c559b6392888714aa294c578924d18c630a45068693095636f46b5826f2cd22ad2acbc3df06c2356421290f1005e0464acb5669a74a069c4918ff112760c342d855a3964e151458e8b1f2b46088c3928cc1110e295457888ed249a318c50686931ad61f04b8855a3964e151458e8b1f04465d8c57887250d26330417d8dbd110e068452a8a5b141a28746b593eb11da1f04b7f8adf07de5032acec07b2b4555dea519554a8a312ac5068c2928a1088e1118b24a9471f34bd24389a6de607a111c5450e4a18241118e8907122ca4b248b2b1662221c52a8a5b144a28746bb8c23229e0a5c2a6918b098a25fc4e7877d084e0ccc14887b304c63d2a1c4c2230a8a3a24392860907122ce459f96d7110e366e52a8a5b141a289450e8d771846453c14b854d231613144bf89cf0efa109c14887af04c21b1a1c4c2230712366aa4dc5910b8949b61fb81c305f60ca21c4c725071144e614b854d029224e2687cd0f2b390e2658f91391641088e2a28b1d04463cac3e687a1116a19d42a2872507121644a7a95870c72048c840d0e124811046a088aca8713221c52a8a0d163e528c57842238446151458e42238822004433a838904462c9a1c4c8b50b2253d4ac386390a061c8492042238e4a221c1c484111b8222d433a976303ee1c9452a8c63044659a43228acb24da003c35b9080a7f332d4491508194aa318c3048b1f15e242041758cb52cda526a111c411071222d433a976304464fe4936c59f0c7a18e407a926ca7f31c941838a551b8207dc840ca0d163e2bc40078693249a12ac0bc8d6b17de1f040d891ff12d2338ebda892a84475d8c1c4841114aa318c6e086750c8a338c46282ff078e420428180290262088cb9e508185fe))) (q (q (ReplayFast.packedGroup 6 0x6ca348b01153a13243498a83084e077ca56809d06ae307aa34c5912002021c2ff934d2d1653d2426ce79013a0d5c42689f0a79f27644b0528d86ea2f9c78850958956145a788c4ab197e0b9c49d8a0b13b62fbc78885b0997f12ac195832900be068465f4e23831a003a70dc6931c462b2a60bc17b1c36305c56586930ec2388e54e8b0115e213242bd9886982f05ec3ad8183116a1d8443f909524ce228cb40859710fe22d47cc8e232782190c31c812728b63cac20a81cd182e52fa933c597313e17c284ac17b0eb6060c3b096810b2e21fc45a83751f32388c9e086430c72049ca2d8f2b039a3704a5f800f009a56fa711c59710fe22d47cc944f28965b2452794c70c7a5e54281945b0ce604cc7c64e1b82f61d6c58e4183963e060c0bd88fb19d35dac5904183963e060c5934a13a79e28620c1cb211002489c392817b0eb61d840c1982f1d12284c565880100360dd49e78a19183651c2509c87f0bf2552c2608a1315a2006c734926694271eac4008c2319d2286424c8c63251a4c9a0c1cb1f142658640bd875b313a3a243b088270e4a62942cb8e1b03062c8270dcb2b142e453a509cb2702f61d6cc17872502f61d6c3b098a5311e165c74484ab0b9e209c0c18ad11546425428bc013084e0d5c70d4183895621fc3d588011c4651a45058a130982131c2628bf31446272c2f68d77179e1de42fe8183153a2b2c28b8a82b11f2b1457b8af3152e623c00d8375279e286473158a595e2628658e84ab16421eac40096db16016236614988d1b85627656c8ac5312b623c6d7526795a22a8cbb18ae48adf499cc4a4517a0e6402c28b89d50add626e00580acb12b2c345838aed1606624c25598a11c45499e744989d312a56846708a19143a283493398a30af612acc4d8936b147109c562588db11a16c2c50ca0b17e651c2c4fc5ed2782531ac4ece89312a23aac4dc2f115996256c478cbd100215ec26498871545624e4008b06b11f200457b54958fc65252c46c11d13f9622e1a58abeb10f0bc486894aca98f18e4a638642b10b0714143544785d6511a314cb930c521f5cbc5515b85e20f3c9c1841d22b5620e3f281bf0dd161fe0e486e8b0fb157c2875873966a2b9c74f8aa4b0e331c447186e90502103a5cecb07173a2a22c2dcebd11c56166019800b0a0a0404321584b8316315cc24c281024a00a2c22d71b307b140c3ca56eb8a4a5baac1acab70d262ae294ec5630abe4a72c19c27904ad60c69bc945b0d9d609e13a8b808d9f142c9bc86cf1b813eae34d8faab047197ca7a91cd20ea09d4761581f8a122932c09c5091a755eb65c5827708295ea65968acd1d762b82bd2c14f02b2036abbec37103720cc2b80c3712e0157d628195f4aef30b5c237577395a64e0c57357639d3e2eb4a5657478b3e5de2ba2c6a92d715c7e2978642ae273534b5d9240ae233cacb5c5105879e318c4d29383072e1e84882570f83862982b86c2e92b9d5a263139688a63f516c98f46f9a482298419681bd29e90ce637c833912755bfe5948af32d4a2c0ab73cacf158e59946b056b195962c7459087ab2d0f4e0c56f567386fa11da4fcc6b50a1627e2733c87501fe399c9b755ef804657bab36c86d0655592e1bb964b01b159a643680832da159461bb80dd2c9708941984a4f8b3a293ab12c0a7001d57e656f95c398f62b2aad1c65d0b2222c447088dd07f6470c29d85312b3b5e14920559796de198c458959397222382ac7c24926dd55de5c988d505ae11c2a5bc2a5032a07d2a4bc15b0d1d525633088dca8af0a0413e8228a8a3140ca9254418fae26cc16594cb0f3a157c41153db880a0ca419882fd1162101447187d516de1f5c7a0807d2aae5e127a0c0f71e8225aa9e9c371080a19745c9866303865d1a9d4c8e32da2020c5b752db916252dca59525b8b2203fc181959ca3175344a7a514183ce564a4fec02113fa195a2a2c251033d05ee0bd85450ec544e6094812b065543fe58484e1161943a642c90e90f3141e647c88e508f205bc65d500b9fe2570c4824f898f96524a76bc1cd0326063cbfe4de78602592a6ebc301078536fe14e88589b37106c4794d0f82ba41e2671c2e90d2606b41a58e6307122862662c2a7077d18fe31c8dbf0c7d307e510884d93420d0a3bec8b10cba352c9de88dd19763a0c09295d124811b46a2b85f68b534f6c52a4449aa5210c423a4389941a26342d489f285230dc40e182288447375cc35417b84460e240bd8b3d166e453c503986e82f70e24111817b0cea1b4433a962482f70e2411197630a8a1c940bd8449305e22c4392838f110e2cacb248b291d12182452a8a5b144a28746bb8c232cba38648a782970a9a13148c5859712fe273c31c877d09de0a4413287768893112458f46d1abf223b2224c3892c4a15141c48e890e4a1824224888682f73a2430486450cc22e4c32e825d110e1b44c178a5316ea2954304884d185228340fb8b3315ea363c2558dbd28a216d471981a1157247fc02f8863238657e4198817b140e5a841a38da08da3221c7448b1d14aa1b44426c4492c491b466148a0d16662bd46c784ab1b7a51442da81a11572017cb464449964220046cd43898892088c1c4979b0da21f2400888b111d223b43f9841b183e5814281853f109a237260fc8b110ee3b0c1d488e28da31f244588b930c46) (ReplayFast.packedGroup 6 0x229c5628af515b22404c639894b19f14c437157cb958a2bd45768a7d31462a5c41e809d09925224426899d10be5f2ac5ecb6b158d374e6e998b4882b1054bf8533383824cca20ac18302021054c678375180262f44348e1b0fd219ccc6bc5390dc5635657a8af931463082975d2eb14e9633e5658b1f319e40ec59158cf8202060cc638acb0306040420a88fb319e0e04453886910d6219cc6982dd0035634e44886390c7a5be468c86e31e9a1fa442d8f3731a30abc41258cf803623ec63682dd06fe3d0c434886b112218e431e8d191da63a1423c86e3024a1fa2c63d8c7319563360e38379266608cc11782d303e933864008ce0b19722d435487c70dc61b949f4d6f9201133a620f93e897671e6c1a98a76882b2c9c58f8acb03062eccc658901020210541bc8ce9114e1aa443694dcb197060c0808bb319d2632645a86a90f8e1b8c37296f903920704a5f4bb3b1922b2ca328af116022b7c55a8b230af6107c1a48c87176609aac64c10103062b2c00d8ce9318f22d435487c70dc61b94b7c81c5037652fac62c1c117b9630eb7c98c19eda4b643ce572d8706229a4d4d4652e5a2b7c4d48ab4b1431aac3715849825a057ab87c135029e05d26c9c2f10692364a9f4c3cf05d640326cac2f106a636528f5c99b04d546b61b192aa9353107c806479b86920d3453d4415a35a2c8a080d63d02021e6c20a89a90b2e2c7c5938af115962b7c20f83cf23d62ad4a32801b201a0e0c54151eb95be0de454e98391d3e22d48f58998935310541a3879b163e2c9c58e8af115962b7c5808693083e15ec4d48ab528ca305e4af826a93530dec60b44158f3604044d484149b2709ac4cd8d92a01b0d7c0368da5a01a09aa4d4cb2715be2b2c1e78b1f15e22c74c1788b5164212ac3958da4882b2c7c58e86930f362b7c5938acb15e22c042bd8415156a51944af8a6b244e432c6ee960b274e4abc405868127d110560808acb164e2c7c58e86930f362b7c1e78af1160215ec67488b51352060cb878415115526a6435863d01be0bc44d48ec0ae1f2bc4580857b15be2b2c60bca8305e227cc4cc8fa6882b1e6c5938b1d15e22c7c580857b0d2604040c1872b31423c4445a93792c46305c31e8639024a142420a8f2b0ae65c3c13e8f9911262172b87c00f05fe01e4b87832c982f2c7c3498b2715e22c042bd872b09562b2c56f841f079e21d41788c16a91b0d246294bd7b17e0cac196962330911e6e08098bd0f360d1c1bf8b27163a2b2c55a8a9d2cd62f5c2138c591fb91e6e08098bd11f6060cc608b1d15e22b2c58f8ab516025194349857b1fea28642bd8693126e2e7c255872b18361e6c36287f3291963060c188fb10fe229ac5ec8fb030630041ba886b10ce21fc456863d0c72180cc5e8be70a0614c429584fb10a621741518824b17f0134091808cb17b59b406696bb02aa11ca080c10111f619143048b1f164e2c745788acb15be3e8cafc8693079e107c6d7855114d6299440589a305e262ee1cc895f028615ec49c58b585ce218c5d4832a8203060c0808b1f0c8a62ecc5a887f114a17f42e7860915960d1c5938adf1f462a0cafc8daf05e21544535880b1336492449c58bb914e21fcc5acacb163e2c9c58e98b515e162e634998b78956629ac5acb012bf21a4c2bd82f123b5040608098b186ea0dfcb4058a9963a2bc455a8a9d16421cb467141018306040416e88918ade62d4339456f8a7a62c2080c183114e21fc4488101315215bc628cd1f163904060c188a710ce21b443588911c3619cc29e852f0a6a190c429885d0546209401996bb0202002462848918306224416e837f316662d6099812d08f162ce7958673316314d442e489191225a02ae4cef101a522460c18375112222b270dc403026259b2448c183180221fc436886906ea516c30195c92bea1fcc4488b6b159d224670d8b1c830705ec0c188b111221644496865d113a171c6a685c5024600445b79702b15f2ae45578ab728ce2ac2c56cab71522371c55653b19152034c3015267916219845c991c30506237a448c18302f622449334fa586a23e92448c75f2d0222c4b3e875b0bba629444896910f9e4ec2c52c8b11c9252548e15267830622c40bd98ad10fe62943b0982f24ce228c44e85fd002e5fcc5c986611a4e30f416b82832aee08a423c9685029e29bac56c18302f61c94c528761163e2c8c58e88bd0c121fe457898ab983e2c02c54c01b159d629e8ac85acb14b5a04c5294c7a98e2c7ac52c17b0306574c591588f85065344c478328b13f498456f55d3916223d4ae98b932a6d623e027808ca1a306e4752418383062c7a670d0d119c1623626e8566b10f107cb4a582f90fe165c31e863927825b22bb5c2ab03e95d8e3fc8b2cac3700ccb0d56dba782512ab45c53d0fe11a2e356868aa8af0bf47c7887b0332515ab0cc46f120146b654e91ad15bd2e9e35488b510fe165c5d395c0a87b0bf4a1e41838306584659194c7a0762b2a9d8c6a9116a1ba483681c12c21467e13d827d065d307e2bd84ab18365b6c50c87b90f6e623260bd19f12be4ec20c1cb1f030622d40bd875b182e531c60f8b1d0ec22b2c5808a9d09921a4cbb18ade9937021c1bd85ff1935307e0bd875b163a05ec0c188b5182e307ca63c87f0bf2499a60fcc1f159551a66f88a18983f05ec47d8c170ec2)) (q (ReplayFast.packedGroup 6 0x19843318b93248a5f1c99b859f01fe4dbc44f8a0504825d64375590987f622e44d78c710fc61f9407b896b140a46ac125843902ba00cc745590791721aa43e7924531131ba400886e4b00f18b41e050bb8846453a60bcb1f182e2214c7697ff320e1fcc45c87f920c2200485d8b2316421f1cba286e52daa1e543cb803704ea03f4c0395f30b3e0c0cc7a8caf02b66222c83c7f31172105485e86a90f9e1e543cb96f9049209445ca5905a35e0952a4ad4952635640e04f93f0b1571d6c49a4c17963a2c7c60b8af1320622f439386090ff262aa60bcc1729b65a527f2c8b911ba3f9446f548395722adca418ac0b207305cb1e59018a1611aac7fc50b0f3d63f6a2d968a982f2214c7688b9182e23d498d86610cc6549465d88deb1f72c84a35c8010f5651aac7ccccf15b5305e55a8b2716022bc458e8b1f0af61a4c60b8adeb1ef23b4474841b0fe63f4260bc2e908420d2460b539b8d6a4e6ac7ac8b9006203f431e86430a5e3daca2d8673078604c4a4798070a1e003412a58078a16601a87fd0ff160563ce3af91a8ac0f581c57058edb1da2c92c78c1c7266663be119822f053e07d249ac6a9126963b65659201020163263ad98c8b1d7483c0805647ac8e2a529aece271509374e6148c631ba627ca6e3c72726ba371a7adcae11aae2a12783c8fb06fe0b747ad868f02ba3c1ac74cca916453a8642d8ea110a9639e2d38310b1cb0e0c76658e184fa216220ac75b08295cb647a87612e59636e005800d060961166ab8a82899716142658e8080df01bc2d74bed8f7206bc5f6500d87be403289ad12f22693d0645a8f4086771cd419d548f9172523aa86c0092a1955be3a6956e91b722cc46d48cf919e3ddaa66c403299928be3eb8a2e98371cac60d4dfb917237eab65c8b92e8d591e39996caab630ddcad855598afa5562ae6c50b2c8d46e699291b8a96722bca594d41ab9a350260fc73d183d253e690894e809342c40244ee38d563b8a7a0cf410051523e07f948e9b5322e46d44e75916e39d2b8bc8b52e2d5436a868106ac4322ccb104c7986c631e221fc72d087d4ea645793a8aaef4c94abb582d915e6112a91c8b32a455bce2af982caa3710c4b79530b85f64c2a64bc74d192d3b7e128951a91b70bec76f48cf91b6233aa74c02729d153660ef94d8a99b008ca6658838e524faa94cc739253146ae17d91aab0470c1c9a44a2f915e28bab44c6a9304518963129688ae5310c4b9441dd8e5a077277cc8b71df15856013961488d722e4235546d804e51b2b81c5c32e0552ee0ae94baad9321fcb6455b9801a56e2af9c8b52be5554e45b9552ab63163cad854c5801a5312a12c2eb284946ee45891baa05f3504817581f916a607aac7c8b72b1d18a6457862885230b5c14856478d6a591abafc8b72ebd25ae45c896a977722cc5dd579985d65e6266bccd72721590e17e9642a3730a148dc53bd915e4ef2aebc8692bad465645c9194ab67173cad954e38a7a538aa60c5912981532e45794caa2170d94885445588ba11528dec8b323793ee635b8fb8976710f45d9549b8d5a620a91bc65d2935146628c9236a6df22e49b7567d916259f2770c8b71dc10f4645b83d0ad8f0c1cb6357c190ea5f02b54c5612d51573645895ccaacf0bf4ab340e1806a03824d7c8b3135d4cf62e1933ca2e31a9c8b857dd87565f72990c14b26414b7e24392dea64b0a1499250af8f9e42bac6cc13901d5631e3ec88dcae8b1f1cba258b1807a5f4a81ed1db2ecd04065658101207962a635487cf313b1b8cc6186e48bdf22c435487cf0bde1b92c4ace8913e560c643a859d17b9392624a86b8930f14c43f545538702180a080c1011162060c47a8553292a4ef220ac8f5116239243ec841511ba1aac5c9828104fa3a5cb01885c8aa7040447a8183130e525450388f51162237475c88e119761f7c435859d024a229c31d8e8b070661f401a85532af9525645886610cc62e4c65d88df216f09f45d34d93b1522c7a4c3c101140e574c47a8183130e21fc2cb88a71d720e14330866317260b6465d8ba7a16e21724c3c10103062b2c21395d311ea2e9c4c3801a974f23d475c886b1353180c45249878cc62e4c65d82d91806215220ac8b1292a1f648e04101930e62c44d48d932fde10542cb8ba70201364e0c18101312a26a66c98b2712021054080818310fe22942fe8597135222d4354983110f62f74c6d8191001d364e4c3989d1142364ac4ec1830202631c20a887f114a17f459389a9963e26a4c4e4d93964e261c20a859710fe17c40498d9307065a026c9c9a9158a2b6455798a31b253b8e3718ee3092d261e20a818331b2638420a887f0202060c45398d911f6261c2cb8ba7916a60c4c178d3d174d638e2338232b1c321fc45388fb2fdd637e39c87311549637699981c7046608bc16881f4b1b3060c0808415130e21fc4538901312b6324bc957539d3e2a725e6cad11afa2b3a4c3d8dd2ea6105443f8183114e625447d98dd217a10f4c6c8ab515962c7ca328b2316420f5439887a50d363c2c5e693491d8a29ac11d8239046e0b0c4af90b1130d637620a887f0202060c2cb88b50d5260c443d8bdd03220c14c6dc59700b2015463a84db289563660c19895082a21fc45388fb31a9625620a81831db617f4c4a8b2713532b2c4d48a82b12b105443f81010306) (q (ReplayFast.packedGroup 6 0x4c2614181d2a51b61ac0075159850a10625e3c285178d3e2629d84be9edf565c7f24f6795ea2b649308af89cb72ab48618cfa9beb1aa445c8e051ece19026b6d8072ebd02960528b009a3f11e421992cc983f32e446244cda2b235b2052cb1f15e2029460f8a071bea2c74593869331f637d458e888531da15ec05284cd1eea307c0638e5b039a347c013928c9e0f3dbc9fe44cd963e13340528c1f140e37d45788b1d164251ac59344cd963e2bc460f8df5014a281c413843d110a63b42bd8ab5163a2c9c34982e913e624ec4ba89991432282c72d8a9d2cd606b4396834b03ba2924100833d099a10bcb3f4e5b940e23ec16e876106fe3c1c44888a727224de4435800f2aa609440db87cd2c29307e6fa963d1cb637d430488bd163e2bc458e8b231792307a72dcdf5014a4214b1e4df5814a2214c7688b92cfa396c7ba83ef06ea07040e48f890eb6509c47d88692e5237d4985990d01fe1f6c37184b1001d37d60e481c12e8a62ac3e38df5001e52c401b4f89814a59f444298ed1cb63b647ba81c103920dd417d83ef06563e2445c930b01fe2c9c58f8b2317922c8454e800f0f4a1ccc984847b1c320bd4179890d0d023b747a489329f130fbc17d88b91cce5c2c0148721086610c409880371daf1424aa786409cb7029472d8ed71f122bc42bd8b1f156a2c8454e82e9148e28647cec73927013e2605288fb0eb659f444298ed11720b741bf8c6d1e0e21a443598d29daf1d6c35497450f8e632c47d875b05ba3d3a72dcb1f15e20294b3e8e5b156a2c8c5908b270f4a1a6c2bd82e9229e38644af9461085e10b433f8a6b0ca2194c9d54e5b963e2214c7680a51cce54a492b970b060621e477086a91172396a733ce671dad396ec74800f0cea142c72d86431ecf03dc8e64ed7aa9e6012733c7d12925396e28588b91c263e743ca4e49838e58da052c0a5160137d625896132e7d0296052983a99df22e41d6954f0c82392443d4cd785ea243260bc3270785246e7b38af8814b2214c768c171dae0294063c2fb11721adc12899192be2204401b80fd07863e2499a40a5982e2214c7682fb297621a4b8b8dd31f363b5c44298ed182e0bec6fa95d3297621a445c80c72e2e0294a828dd30cea03fc21c803719ae46bc1df85570c8a4c9416f83c710b2215c578889f2d72298402f891b1b7102966e9867501fe21d417d80a502ba52ac72d805f12c61914578857b19de36e426489db19da5f526e9c0ff10ea22e4733974f0c85031ea5d887510d2305c76b888531da0bec45c94a32e2e03fc0638f9b049e190c281896a818f2214c768c1705f637d476b95d3297621a4b8b80ff06f21d8445588751172563c21c8cd72e8e0efc322867515e2374cc7780c7002d374e43a8691064e0174049857b20fe27a46e996b996722e5c598558f910a63b460b82fb1dae52ec434971701fe0de43b088ab10ea029430154bb982e3b5cae98df5110a63b417d88b9323261d4c8a800b0b3e03fcb5c94e510f600cc052991b00fa645c44a97071132563c70182df316652eac8bc2fb32325ae4019859f01fe0294c8d805f266e0ca428183c7322e258a677c57b19dd61d644298ed182e3b5cc8c82fb2ba60de4a5199150b3e03fcb5c8033014a52c4c8d9637266e017c1e387cb0a0661d4c8bc64515e236e44ef8a6b322d5ae607f88b9087200dc66b83bf264a5ae2a58c0ff0b3e0bec45c8033014a646c193936f195e52c2c8dc0ff0b3e01747d7948e814b01e4052805cb22b2214c768c171dae646417d9717001e21acc8a59199026093caf859158a16305c76b888531da0bec45c99150066412c2358caf266a14e426f8a4eb22f23145935915806e10e4b8880252e7d5c5e45c939b001d3b5e6fa888531da305c76b88750d6a1adc7a0963cae0f03fc17d88b9266a0c8c281805d1f5e190aa72d3fd039a0a049b74f4187f63d04ac7800e9e832e4c4d787d51e813b5e44298ed182e37d4a72963d04a2002417d88b907f64d14b2183c301ee2dbcbe397071dad539644298ed182e0bec45c9915322e5c5c194832f06f662fc1e18e030492093c21c94e50066003ca5d882300fa57d4014571791724cd41fb850329ca003c2cf80ff178e190c09e9716b22f2214c7682fb1172645c0e693fd05060a04b8383bcb22f2214c7682fb11720de40e194e5001e167c07f8bc72ffa52c409e868f2e2e32bcba7c50326692f1e3f8968b178d52c607f859f05f622e4aa996cb0c860e8c28194b0818f01e4063805ca9cb142c2ce94e50fe25a2c29d937920963ec434754e58b3a142c70294e51eda5d3ca27591591720bec1fd92db322a0ca444a954527365532c8ac2fb322a073414197071e4964560e18b93135e1f54aa78f40b227009401187ecb2231aa417d81c10a89643e01181c917bd643699a88b9005203dc9854df59bea60eac1fcadf248b1084b4a4df5910a63b460b924505f622e43548df50eb65d14c5587c72daa1b940e081c9307e5cfc99a80292c2610e4657800f0b3e01f4a47583f8a0612c429c98549beb305c44298ed05f637d4c1f886b300a495cb9f590b86f66292c02c6a911721f442818f6d2e2e3814ba78fd70c8603fcc0259098ebe0de4a6e58a585f64cd499b832b0392020c0144df58d520bec0e082511bea1f4cbacc7d112d5491617d88b9314a0fecc83990911aa) (ReplayFast.packedGroup 6 0x3bfcb4083751f32300473485e3006e281c43b82ff001e142c5278f6d0a763112503c8b52736298440982d5001e01f47958fc521d20a9c23b489184461054052887f0d723b3cc64875b31951ae611197e90201112601280230fe10ac6156879e8447029420a88910d72281c33a981711f63bfc343859710fe22e468c8223015a1a146c981f12bee10c416a8d1105623a8467792cd089214f47484cef886222e443f859719de0ea41dc84710c82228c9e085f299df165c43f88b9044621ec677881d1146546a6c9c301006e21ec21882d504960664bba4d19814a105444886b9140e19d4c0b88fb1dfe1a1c34288b910fe165c510875b284e229c45285e70122003cafb86ab08620b548228f4d10b612c415484491da65832048c8b9060603fc01b805d12d604bc0484c9f8bfa17b2503c4151ba6281c45c80a5305e516c35c889110fe165c68c8223193e0c0443d81931eea364a64fc8fb1dfe22e443f8597001e403443d8df5086610c464f4df58b2e21fc00788fb11723f9496680ad2db617dc32184d12fba3eea68cc0a511f63bfc45c982f10fe165c3ad88a72756114c21984310ade00dc3398d192fc1374e50388b9014a60bca2d86b91122105443f85972c7a288468f8dd30d56003c07f97470c8610c429782552a524dba6e9c59710fe22e4510887b05f6072c37285dd1729347e29e87ec8d73281c45c8415014a165c6e98d1f0d7237d443f911b001d37d634386850cda5e0a68fc8b9014a21fc2cb92732236347c3e597e5001d374e50388b9082a029443f85971bea19d434286871ba537d66fa8a071172029443f8597223641b26fac0a5140e165c43f88b9144239d47338e3f0606347c3438685082a19b40528a070b2e21fc45c8a211cea399c71f83031a3e1a1c34284152a5200dc127800f0782142c3138df49a3f22e405285971d4a60ba503c415140e2244467841b210a58ba448c415014a21fc68f88911db25076767963c9123029420a887f112219d47679817014a21fc20a86870d0a19d468f88b90b2e374e88d8dd29d9f0dfc47d8ece9ba722e401b8431049e5e0c00786b50a1634443cf4891814a10541bf8d1f117260bc6e9941d2c7a23ec16e87611121507645c80a506fe60bc68f887f0b2e31b47b9875f144217f400b93ab0862116ca0e53ab814a165c43f88b91442516cb658fe5015a5b6c2fb8643001e03dc80684850ce614f43714fe5917200cc01880fd001e11ac12a852f2c19374e05284151a3e22e41bf982f28b621fc2cb911b1ba63f9400b906d0ec25d12836c0a50b2e22e4a278415305e63f4836800f24e75e0c07f8433086231d401b506da01a41b27f2c0a50b2e21fc45c911b082a347c6368e3f11f60c0cc178e671d4b19cc07b95570c85374e052859710fe22e488d84151a3e0dfc2fe8bb91ee617c4a2780a7001e60bc80698fd20d9347e1bf88f71a4e0fd47bc8eff172655dc16b8d1e919f23dc4678f78998b2b2cba98ade882b1054c754bb98ec258da510c6ad287125ae66283c28d7322e435a850b2bee204c9394415b07e3dbc6e98fe5014a1054510859710fe22e417d887b17725fd4052859710fe22e411182fb10f63dbcc1793ab28b6403435c8193033a3a944b588a1114614f429a931f90ba214c15182dea01b1254248977697735fd45dc4f9d963e3e7454e4bb98d5a4c7c5dc4dd3814a288443f98431ba53f960528415144221fcc1f85fd06f622ac3ad983b05f622e42cb911b2736298477ec079001d2886c1f8f6f1442403260bd47711d5288660b8415014a21fc2cb85fd14423f9457a8af7152e2abc39c8fa494432b8c54a8ae5155a200434d82e90e720d2c0ef8de32242288433a89a11dfa17c27f2c415307e3dbc60b80a51fca17f443f8597163e2ad4590869b2e9d3f9659c8aeb15521ce4acb4f6f91ea3f9498d86631975305ec1f8f6f182e40327b7d83f182e02942cb887f1172446cc2180a50bfa22e443f8597305e17b42f8945b2782029c0549505001e190c35a80f72be5305e47a8f6e882b60fc3b084151172029443f8597292a0bec61383792c6e21ec60b82231d4a06e435c849509225fd4bbb58079186601659097a18f562c72bbbc5972d92190a60bc0170b2e22e417d8f99273663bc6e986850d0e179c17d88b9001e00dc07f805d049e305a6e9c8b905f64e6c2cb8f9910f6374c007577185a608c2a4ad495307d5d3e17483df08420d246298c63131a27ccc7388c4a92b1d84a4a80a52c6e403288dc30122355d160e898eea92b23d4a4a56d5834208b220ac0a5307e1d84b1b8017319a10529d5c59727551056c1f841520194eae2f685f127824eaa73ac8b910fe165c35498ab0f8e5be4b6a8e752bee190a806caf115be2c9c5418ab508420ba480657298fd21b8ab8bd87315a55c2e1bd90dcae0f0cfc72c97a0ad732b2c5788adf15062ad41e48d56ac6f0e0c86e56158ebe0de4c785613963a2c8c6b4cd69164123c64788e17158523c6bb897770ff223c2af8d8df166a1d2c550531f917202942cb931f305d565e59f8ac116723e9455454638c86518c31e558fa17a5ffaaa9c6390ace19842bb5311a6222be2a3ec7a111ae51f2a5dc34906a22a42a58c8e30a7e54926bfc3491afd52ae0e286eaa92742f44789120a8d71b8c47184b12a4951863318b9318e23cea9d5d1910c85))))) (q (q (q (ReplayFast.packedGroup 6 0x22e42cb93910c7a463c5dec87d10f60c04ac696c88ad322e4052856910ee1ac4359800f01fe5d1c9c891af172515a65de8e8b117202942b486451de2423cb659699164e230458e8a6d145245a4269800f171e58e42bc862b078a08d45918e7724b22bda8b4ce8b211e02947788b272d9600d401988b922d21674b1f944f092d45a645c887d171e003c43d862b077e0f141e38235032a431c3f995131641423e0528035006622e443e8661172612fc8b4887b06020c0c5c7929d09a658fcaa94ef19eaa35b4c7e4569977a3a2c45c80a510fa4e446aa9119171e003c25d8ef110f61f9c2bc93d10ad255a42ad853f266a423a2b4cb270fce5a640528a011a4255dc1e39335300e13ec29f8a6d0ad2290459190b510594f4674580a5177a35545938b1d0fce5a6445c911909764e440078b8f27a255a42ad853f0c7603dc0148245077a0f1c12998071bce07a44a783ed2ffe239c255891aa7a32c9c58e9699014a280469097ff21820ba4b058a6b129e283c4af86950d86424457b5119806a00cc2ce963f0c713bc60528bbd1aaa4e4474588b9171e003c25d91192ad2156ca58863b1de20fec847d6432aed3bc60198ebd02e63bc484787590e1600649e888e1113a227c06e97e8a3cb0ba455b508f90fa4fa40f48eed078e3af43d097ff2182423c5918b1d2fca61dc8f28aa2a2334e440078e8b014a280488c83fb2aed44665de8033272202946aa8b8f001e02ccbf08a0100323a2c25d88b9301a1fcc382855f0ab218eca5880f71de21e840b993d111c2227406a960522322184a3e8a25147a2c8c17498aca7a30ff41d693d0b01b2ef40199391014a355400780b32fc2280400c88b91d16431c776952507fe13ec0b9808f0ace14dc46e97f5913a0354bf4d60516465f963fb97feafc3029443e871923b31fccbff4d55a72220649bc880c977b02945de96cb231e3a2c5de91d90c8a2c9c58e8b230e7a2bc473b84ab10be3552beeca07285f4acc01b53b18e3e1c641568820a3b322e48ec84d9091a167431c51d98aea2ef474597dd0fce5b2c48088b9014a21f4a11859d1bf621ec31e802305ce0bec8ec80fd2bd63bc401b97c10032531488c942f27615f0643e875903d61c7aa11c8b9014a21f45c7800f097621ec9bf8821284649ccbe080f70c6e0ef429f8cfeafbb5b2c052887d140e5dd69bc96d589b26034bd94bbd814a2ef4a35c6af1c521984968ca09231d38a60529391231d2eee5c991691ada125c3168bbb2bbd2ef65de8d6d014a21f445c8b9322d221ec74592d105ce1984a929577216a38a2988caf90fee2bda714d31119f62b6c54a8aad15c22b9c7148ae49d7322e438d81ed032a613c01b4bbd814a21f45de939125a23a2c45c85751d7221e42ce84d90976003c9bf8821284649ccbe0863729624d14984537f917221f486397b3032a613a75cc019272222e4052887d10f63ae462b937f05ce0bec44e80f72bd6227c04780d9223351ac88c960595ca3e2c95b546ba6222b7c7c592b716462c0455a8a9d1c522c726b6c6612a4a2e4c33188b916de09246b6537f917221ec31c8c572eea2e3a5dec8b9177a21e4b0287d50a06238cc28863a977b22e443d937f177a1f5c47152d1814a4b44357918f141219849c852d1814a1d6474588b910fa51ac3228663172645a443d83010606003cbbb97e108d65f740f582cb0706005cb6a92d0afc32e4c246862d0e322eec41057dd814a1d6423581eb059608ac0d092d196462c745788b01164215ec39e84ab25a15dde5b78e12a8d71d6445c887d272251ac2ce863918ae5dd624680fd2ea71c7c9bd8718a8d71364500800e9d1722e4052887d0d4e1d447458597144221ec181800f2b1a1c7c38c9777298a07ac2af850b10413a2e05287510d4e21f4745890128d600d49f49783014a1d4443e88a7181222e430196fb06f663947b59354a8d73a2c48096cb117202943a8887d114e3024353860306f66394a30800d0b3a411443d84b128d5518635384d92ea62f72745c0a50ea21a9c43e8e8b27d25e0c01a94612eea5beabc1c55f0ab61c62bbac8b90cc254949aa56fb91724e4431c859d1c4660c29f4c71b0ac61c7a745c0a50ea21a9c45c887d2df65dd4745990727d15dd605287510d4e21f43308b9322d25514677946b896e2ff4a624e8b8d4e22e49c88e8b01ee31c437286e328d62ff4ba9ce230e3d3a2e31d8e8b0a5a633a9f4c7cf215e4fa437156fb814a1d44a30c6a7117256e4a309391001e37ec3f2946a9d233a445474cc79172331ab6dc69b0ef1581e27f853ea94f22e44b5936f294d331e1818cc6a56f4adc5955597a66a0e9499285310c7555de17d88b91c060ef407b80ff27fa5f1aaabc2df04e609f41de549585060742a1cc09d14f5508e45c92732df618f29d5c00d208949ce9c8824b048237ec00750ff825211e2874c6a9049247343ce506d802e08ca5c4ccef17121b8a806c0270a622e527ddd0ff16093a9617494229d232a1c54584e1150939d6b178d93a02e536c2108d929ccf42344754df598061e7a6e9d60715c5364e2708ae09a3304ec2224cef8dce0a0c3714c4585d20d2460f4a07912203f4b6583d1001d2246018803332011ae61c18f72844762fc1974101806663d2052c0a5044661ec08040a5882a22d4052822302021a1c342887f0b2e224435c88fb1d9e) (ReplayFast.packedGroup 6 0x203612283c283a7023c01a80a510fa074c2af97830ab65b0a0e9c4bb011e553c052887d03a622e431c864328b603dc07f8029001e45a425887c589a6125a315c035006610e20e9d54f117218acaa2884f001d023e45c80a5011e21d43578e4f1c5203fc080d71f1411023e25d8629011e02943e287510eb212ec0808301001a002420d88b910fa20345de8b2703a6165c26c8b1d12365ecc86380fd032a0f0c1e3980714d62c8c5078d6883a70c0400688b9014a4464336986703a6009ca2d8daa901b02943e287510eb20404180800d0012023c25d88b910fa094440685972daa03f41e18edf0e0a067c14081d32b2e5ff2406c3011172029488c866d006e619c98492b28f8b12ec0808301001a023c052887d140e10cc33685970f8a029443e8a0701fa0c0420d88b904a20f0c0528597101a300c76f480d90fa003400494608cdb22e4052911931e9040625d81010c5310cc3364101aa9e029425d88b910fa5d8405288b9097604043148bbd0c8618f4297850f091a2034aef4629aa9e02943a8808f097618a407f83b3001e4de4c7e8b808c5302943a8808f097622e4321863d0a5e142cc7e86732d2604c4a47800e8203023c25d80a510fa281c31493b12a9e03f445c80a522320404321848d171d18a607e8891001e167c3144a07aea629bc5e5871a8c53029445c91190c7a190c7b5852f0a1619cc0078131060615a64b5948e811f0294a3584bb1172029443e862b0ad2003418096391daa18a45de8a070eb21d4400c84d92f66431c21980fd02b2053c0ca83c307fe0feca92808f0cc218ecbfa8bbe977b0abc4104a07814a21f425d856906023b5400688b92c7218a43e2c4d9276118a618088b9299218a412888e3078603dc5b7456990fa18acacc887d0c5615a445c95450762315c32186630f8a003c24695df055e203615590c68f8b5ddc007462b8b3e0c0caa24569917221f4007859d2a8a1f141d886630c865ddc24693b0897722e405284bb0eaa3dbcb65880d0b2e463c683908f0c5615a2406c4bb1ede5b2c0528755117221f48c7880d006a20549f4871909a615540078e2306023f440f481951dda0f1407b8a0711f6216c22f88a6940f0f1c26087552aae3ac43f4915917a215e4593980714d6277c4f58af1140e017c196837b160239e45414a07963a12ac2d8480d9ede5b2c0528755117221f440688fb0c560c046a1803701fa0efc453838108c252f2315c8fb1ede5b2c052875510fa18ac007859d0f8a516c7f2803705aa205c750480d814a1d5445c887d0ad200341808d43006e03f41e28195286115a67b796cb014a1d5445c887d0c56003c2ce87c50ad212342358643102e03dc38d8673053e14f429a88568f8b22e431c863d01fa5d4c246800e8c575b2c45c97dd1e56003c07b954f188d15a67b7945b014a1d5445c887d0e3e1c64007881726f6167412a80fd22323dac1e044bb814a15a46aa96cb0976165c315803309ae5d94a2585fd015918ae05288b90976165c84780a50ad2355425d88b92d96393c31587c50b2e513c6b68bbd0c791f162cb96cb11720294bee98fd0c724de43c1880c8c57165c6aa96cb117221f43a88a21177a563431e87c5276112ee45c80a50ad23554b658e4f10fa12eca2d8a07006600d475c8ef122d20c0493993e90eb20b849e89473077e4b3431583812d8a11c2939cd551dda07a49e851699c9e0294aa7800f289e2d962698b649d7300d4a2d887d0ea24fa475c8d1f0dca1b8c0c6853904aa5b7a75cc8191fa24064269800e9c9f463c0524a07897602942b48d5528b65b2c45c8a071a3e36a4727800d06023ae43ac84d927a24dfc1de82a910413ae618080a5117221f475c882105520f1431596389c9f281c05285691aaa22e4b6584bb28b6347c6d496990c8a003c7f2859d006e44647278759164e2c7496888c09c9f5a645908b27163a393c73e511985f62f42727ca6b141e07447278d21129e4db425598969c9f0dfc0f582d1045536a643e87510dca1b8c9d884850a722e3c00795291e29281e25d80a50ad2355450387c531fa50ba3e2cd5511725f743e891cd0f8a03dc97288790f16190a6aac8cf0ab323dc63744bb8ad222e405293911c5236a46aa9119001e393c8b4863b01ee2eec3f38b8f10fa12ec939875927a23bb41de8245005214fc2ac8555218d4f465938b1d2d320f1c1f7980725a3253c2558af0a4e74fa477695290a7e15642aa8718a2d300d445c887d0abe5e0c27d855b0eb254a49aa90c69c9f029443e875127d25e0cb7d4da98ad22eec72791690fce36a42ce93910aea1364a115169814a36a42ce887d27221d44a304e8b9d4a2a0a727cda90ad22eec9c88a070b3a029443e96d49b5315a49c888b9014a18e431e80fd1b5200dc7278b8f222d393e9398bbb117221f46fd848d07e24ec4be083bd0ea25c643f38ee89b5322e431e80fd2722029443e9774977723dc7bc45699172029474585690b2e45a45dd96cb31fa513c8c78e4f1eaa36a2847c3012c71393e05285690b2e2eecb65918f1d1622e4a27916931fa5f746d4cd6d06022f426b6d45b001e563424b852f0ce64b946c18254977702942b491690b2e3a2c45c86612a4a2eec26b944b1c9e463c8474bbb8cc22eec35792d097772e4c3308597117221f46b68ed514120c045c78bbd2b1a36a45dd93b0a2d3)) (q (ReplayFast.packedGroup 6 0x2c72265c69d0995568e7a6885692cb25945b04f4585ae3d12accc2d9038608caacbc017045955de00c80d2aaaf1ab40df86e4aaa731c401488e305021b92a89c087066153266cf8bb729f152f65998b072f8a2a8aa58c37729b9455675e9154a37b46f4470548f96622b049048aa8a8fb03eca31546baa92222aa34c73d165d504e8c79413001d51865a1873b1661513e36d8010a13f427c38e54318d622d9401b54018f4a550a946c6a709662884946536f967a2cbc5a28aa728021a5473e874526de29aa729c16d1ca5508e2b98856a8032cf459787ab16894f46b158312a6ff07acad3536f941e32443639657035a2afa986c2fb2d1a0fdc13a83c2a61312347c8509f8d6213626a7c6951a9d32e62c8909e988b0f7c62248c987be2324174834919714b462ff86b8a4e719142e351f58d260ba4a5681ad28d146ee005800d060a3e527e6c5911f99462e03d85c8969b17fc2c8934d010e0dec8c585ff06f62d3400888aa9f9b5e142e345d594d6318c4f585d51f99299e5808acb150636541e78a67133145a62ff8384a2b343843cc8fe5a1c24d643cf4fbd8bfe47da7b7c37924d9296652c8ace9ed74d640084f5ba37648da79cd4f524813bc62c8865d2b4623848dd92ef0b953ae673984c910be39e2739c4c903be0d5c04e94012959393e17f8bd09c53206c9864dcd89b25d4a6d5cbdd208a072c01384b69b535e0c24697529b0b02946e68010993f21f426a8c9f1459347e5629665159a2b4425595e28bcf206c3cf44598c8618e40939858842b116455b41d3a27205ca048c8b9014a023c0e986b10d661abc04880fd02ba246a048c0a51a3e1d540e98875011e21f410a88fb1802229c4528381231e180c34285e70121085668f8f6f014a1d540e986af0d661ac443b8875011e22e443e918f01fe213c01a88171f3625ac6c28da90e3a29bc10a4da98bd6178c02e8323115536166b48f6b23e9347e05281d30d5e56140474bc7977e258a427c439179508561528cc683a7029477681d3042a023c343884e923700c400783031795213e47d875510fa329c2a9c553114d0856052887d011e074c3aa8ed5042a18ce6a18036842b02940e987551de1074e047863301fa05740e983d12a9e023c319815d01fa074c1e880a51dda355445c887d042a1d4443d83031c9d085645c808f1dda18cc0ae80fd03a60f445b6815102b61a1c052887d109e38fc181800f0a16412c10a84850dce1b8c82291cd264a0dfc972846f0f0a3ce210acd5510fa1c7ca62849706fe12c47b995290ce6180c2378131042a034a427c08f0c661a1c45c8eed03a602940ae8d55006619d442784d9091a412ca2d968b1bd1213e04780a50cea21f46c241d3811e18cc0ae80fd0d0e00c477688b9014a074c5e58879109d074e019800d09b2074a427c0a51dda023c319815d1aaa054401888b9109e1d643a893d1240e51cc1398254909f023c319868711720294018815d01fa2f2c5c783031dda3554019867510fa4ec4246904b15e21914a2d8d1f1b525a645938b21163a23a473987f72ce118ce04780a50c66213c2ce859f0b2e003c48d868e929f4ff41e1484f9dda18cc842808f014a213c3a88bc7129e246c01b494f814a023c7768633210a213c3a88bc7006e42143a88bc70eb221f47b4484f917221f476a97531c521a3a319ceed011e029443e86331aaa2eec2188627006e603c42785612d863b52319ceed011e22e4052887d1eb61d643a8894f10f216742cf85970c66003c75c9869032a4f441e1494f814a22e484780a5117244647ad87510fce0044b4c87591dda023c33a887d164e36ac5c7800f01fe3ef4342803712d60f1cc03894f11d2422c25593109f7b1a3c7cd8f6983de61a26d5c00b16ca00dc6d5958d0d1d36ae21888b91b56125c31a84ff2c193d6e04788b9014a21f476a8037140e19b47ad8879308d3d6e05288b9211e0294778c87d011e3b5450380370cda331c6b64eedb086023a76fc42115d53b562b085650e31373629d8dcc9d7321f401b824b078a0abc26c8fbc9c9f003c285904b31fa1e540088703149d2f1e45c8bc69c531354bab4bc7a566206c127879f0c6a142c5e394a69b570a9415490c69adb1a3cac69752979764141e24a0985460a7c38d466d854a0aa438d44bb96063d4c542445995e647947ad444d84921f343cb41d3860200340048031086620849bf410189b21c62047c8b9014a023c7b781d310ea1acc357918f01fe4e44080864328b600d427d8bca820322e407f81012721074e052808f0eaa12ec45c887d1412002400683011a86074c01988151a0e4fa438c81e9031a0654ab48019087202cc7ba88fb10b61164229844d115a0f0cae4860283a7029443e808f0eaa2824180800d1ede12ec20d8a07086619b42cb84d90eaa21f40e94d69804a3da25edcadf25e22ad2504c0a5011e1d5445c887d2a9e282440a97830e32190c26993de9413023c7b784bb014a21f43aa8a07086603f420d88b90cda190c181800f091a074e6018718811f22e4052808f006a074c43a86b10d661abc00780ff2722190c2978a0928b62f2e339825502664dba504c08f1172074c43a80a50d661ac400780ff0c864e4429786af006a00cc25d952526de3c7c7bb843883a7023c25d841b03a60294b99891b8a1220645ed484f860222e43308b932a4a) (q (ReplayFast.packedGroup 6 0x3d464dc899b1f464174b83470fa9561244b1b995f0bf221fc4559691002e309c47b99550b1e4c9c74990e122223d44ab1848509ae12e401280270116502c02786750d1a00c4171822d0e1e21ec45783ecaac7163c2f985ed02b6655a7a8c20d2ac612e49ad8f50aac70094013808b00120742a55c4912c6e657c2fc887f2d22005c61388f732aa163ca5586a7096a12cccb38e9332ba3254aff85612ac607140dd9788aac712cc353858f215e1b946ea8c710fca232c888807f32361a34007956300620b8acb3cea911aa3ceacaed7951e5e06ecc3581e9006242bc41095a6ad231244b1b995f11ee6554cae94ab096645e4b488e9332cb656c7975691a3223aa446c88cd11aa0714aab86e5215e003c43b80ab2d2225ac42759639336515aa55c49132be4c9c75488d529556576248963710fe17e46138a2eac7f22cca929880a8af5194b83544192d610e2517c5f932ba654a248d95f32aa1d7c3ac94412b621c9447b858f10fe124475493271d2645e4042807b012600a429d84af001e28bc457911b2c7d28be7448fc9217a267450e94930cea552c26086f52fb5124647b85f90b1e21fc24885f30bda029c0548675145e524a7e4cab515be10846bf4a2f80462dbc5178011246d28be0118b6f115e3f24346855d145e515abf7c645264d124601388f72782454c8c59327119a2354bf7958f2f165d7c248800e901b0c0440657ef804e454c99388d5119a4f0443f97ef28af46ecbc5800ea8831d64caf88f70bf2658c99399531d523dbca20920f19295106cb193271d521d642fc995332be227c46c960910ee070c466858f10fe005ca2b8f6f1f0223dccaa8d47006207d411494412fdd658e3ac875f32bb65748bc5961ac1200a2888c1a30cba22c488851798bf2163c43f9178b2bf17e42c7887f209222a47de875f0eb20de4ca9995d22f345e464a595d8bf2163ccab995b8066056ccaccccd2a95655e79780ad0b8e002c33284b8b2ab1d8447a9048b2a7163c43f85c92b2a012c00595fd992a57f42f9518b8bfe16548c553c78f6e4f1aca8c86710de00348d1c18d203528560d6873f0f6a468a262c4c5098e2d8a4bdc2e9141628545ba897b132a4fc410280b70625653ea298b26b29b0d3c17487412631652e4d882ed0f86652635189f2b28f416c4994da587be3692aa3d3252a8d651643e8759114d34fe31d88711a7e03d401b81ed001d650ebc1850e82cb110c22282b502c90ac685482b0b28308c411782d703a164fe43b8879092d64f62708b16b27714f433551418152029c1be8599001e06e48a09193087564e61be8083018264cac9bc57d0af62bfac9acb2516462c9c58e945314ad58760dc82fd080a5872c99cbe72ef200a2c98c1eb05a208c2c97c20b0e3d64b65f395af005164ae00580b2b253056421d4309941a4db40d3881f18c61a5473e8d8b2dd60c241f389f3124e416c878592786ea3f3aa79c08906f617fca7980dcb24b0b7c14e82a10779648e7a7803505463d344294f4f9eb23d3ac90c40511ee237a6c6c87d1b19647e17d832b266e02241418028a4df1aa445787cf315249bc2b1870310464f047b6526f8d521e543cb848d27825be444087530dd2063c525958d0b3657027c3c3df08423564135926f14e1065e0cb887310da21e443b93e90e36206c3c18f86b23b1aa48e686e903920704a5f98278a5e00a26e0d8271b81646e3538f3cb233075438e577f8cea5dfac23d84715f5645e1a98a8c9d371f3474d8854b22b0724372590d8ea646a209cc139021a264ac83ca791d4a2aaac82ca9506de29ea91dc7bb247564060e0988899f327cc67c833cb1f71a9cae051db8d2a476ab39c16d2ce563d63ac8dbab1db5cf4be358eb891a1362c74c34d183d639e07e9462b1bf1a9c3a78718ac83516cb458dc0a26b331458f512fa25e590489a58d3832a07bac67c18d03e962b61a798acb19b03ac1ce58cb8d662982c64c1c70dd562ce13a82548f53071c1bb8328857f0afc3d4882eb15b0ba491658ab8f520af4417587b9c8a553ac3ac4ab0e8236f468081a130e7017c941586b8d6607a49f4585989563402c28d4691682613e3a08b2ca8d31d1ca34584789562cbac21caf109562c728add15b1595428e1e790a2a2b72c9c5908adf163a1eac8ad54a18d4e5282c18cbdf038a00a2696c19303a10f2e2cf8d2c872b0f2c221825f07290ae615c89250796110ac17c6951d0134b6357879729962354696580d8ea21a9cba957f58d5e1d6471457e9846a0e7ab27c7cf2c9e42ba20bc47108ee54a45f382850256105abf2c3e1170d5f8639a8b1eafbb1cd43a08b2897f30f245fc4a6794ce2c9abe8d033159537e61e38df8af8b130438e57b396422c7455a915115394556470915511b94cbe39a932ead4b2c7c57896a51601584eb098af0aeef2bc46dc8b00aeeb01fc2e55761aa022222b6fd6df0c8517562ea8d8aae8f5f44ac344bb89762adab63d6c7168e2afab8fc34f06b629dab8cc04f001d5bee0e2822aadbf156c2469462adab1ba439281a11875331e34a8cc712c60c0c07f823509de0efc3bd83c7145229b46c5567185f61892a73d71b2386539ab32cb3f0d2a2cc225dca17097558fe75388e2ac171134aaa5605a6f218e431e850301e23cacbc05075839241d2af1c6a919dd577e2c8863d20d64902ae4cb011836) (ReplayFast.packedGroup 6 0x2a743228755104e04e42a1970b2ba623d44a793bd15062c3c5658b210afa191c325984300261d1417886951efa25843d789cb0042275c94457cf8272150c02e894f2ba61d54b85887d153a2a0c5788b1d161e2b2cc21857d00261d141789739314e278434a89c916424d442744b7190fa1abc45a8f991c9e003a2a1c75510fa300402e81392e16173c4138adf153a2a0c5788b1d164e0d4c21097cf0c12024456582f1079e60343288543134e26e41cc82bb1f46322c0a181648a872b2c1788a8315be0d4c58e899b138e5f4492481db3086004c3a284e909da4a242a18b70b01b0bc456f83532e4637746d78a6b0aa2266c9248f1b12715f3e3aa887d18022c9c02e8b1d15e2653c587857d2e465e2653589df2e732bc4c2185acae4757e44608e7d0f422c84357880f116e4acc38d98d30f2d04e63aa887d180204e4b78c0912b45253e17d88f511664c6c1fd88df19765cf4093894eab472c0456f957d9c6e2c3a09cd4570271389e56f8e271595515e580857b15e104e602e875510fa3004a2b80b506f6363458097ed15be2a745938af1163a610c56583cf06a20bc4abe89a713720e5c1cc8445244e322c14a8138aafb2b2c1788adf06a2277c4cd89eb12be16c4be8950f1cb2302c34b803b03b624340508932a8af01743aa86031099476633b90da9ee30f0c1de815524e13b2620d83bd2fd9074e26c9569006a074a69fc1ef0e390c96192993715d934de7ee9739068534c693d85b1129312ac59848c788422b7202ec05d23b105d68248bdc80bb05d4353875500ba070417e990910fa350c0068c0117ba4124ab484d903a72054abe417580ba070483887db0eaa4ccc3538bdf05fa21f40068c0111425cf40ba80890b8e5a348928fa282eb1a9c5ee405d80ba05d426a887d03a61a9c3aa805d02ea12143718837129252820bac6a70eaa21f4c6f8f7102e912de7f08fa2864b64dc76441d380ba1a9c3aa887d180236ec51b8175090a134c37187e9064a57bc7a681d32afa1fcc950432580ba21f43aa8dbb114a28dc67a860280bb1a9c3aa887d001e0bfcc84832500ba05d4ab484d903a607bc9f441d3941234c20bac6a71a6e637a02ec3250d4e1d5443e800f05fe6424c87805d0fd200a4371853328ae205440b88c680bb1d54353887d001e01747bf802502ea637c41b84b70dc505d647a87550d4e21f4007805d1efe0bfc43d859f0cd20c947f0805b00ae0144c848c011a7e074c0ba813507f23e8a0e9c37b03a655da69fc3250066136202ec05d006200cc19286a70eaa21f400782ff3212231e26c81ef0e3d017619286a70eaa21f400782ff3212643c60088c71a7e01743f486e317fa3ac4abfc03505bd34fe38d93e92afd231e43e98df102a603202ec7550d4e21f4007807d004a21c447a832505fe642438a88c706f607bc05880350cda017407980f50a1a22ec3e38798918f01f401288f50d4e0bfcc848755321e21f460093ff06564cd409294d30d4e1364b5480352f0618ec16f88bb0f8e3ac2192c7550d4e21f400782ff1a0e166c72783252de25d4c01b8a0726f6282433695a30f421f643f487c70fb601f4ca18ea1118e22842f4832b024a0172463c87d0eaa01f40ea970b05fe300489983472e46024c8c885eb2e7622ec69f864515be10841a1899918c62b2c59383cf118d5cee1fc83baae47166c02e85f101ea1a32b78c6a705fe6424b48c03103dd0c963aa86a710fa003c2cd871b0e3e1fcc40b9575015649f43f48d73064949f617f80ed2de10c9635387550dc6341cb8582ff3212643c43e8c011e9a4c7c47a927d064a44ca93ec0ab05fe17e445085e3096e00940bb815f01f22f5a8ecc87d31be1d5460091d89ee33a7441b91a8929307543538b010eaa21f46008adf001a121461686e3153a07bc3ec87e90fb60d441448b27084225241a197d1013a642c54149498842042c1a88b011332266c61489b90576333c6458eb71fc22d84af7892515e215ec9d1484dae4621f4455837b15062c0404e837515be108493e8b27184e2a741a396910d623e447b8871b0982121424781d50b92004c426805f10c62522b91c87d11560dd48ec569190fa22ac1ba8adf0842300c43e927d164e22ac1ba8adf184e2a741bd83471ee25a4443a86b3001e02042e397230b913dc65418b01013a2b7c210887d15e23dc44dc8a6b0576333c6458eb71fc2024456595f9079e19440b25691999e44947f091152957393cb9d8bd0a22b2c7459388b511722c843d58a66864b4c0c35390711a0e0704192800f222a00dc40b8a092b4544562cd80ab222a17c2a2bc71b10ae28240f754458ec2309a3fdd179199a00cc79744c783be131c3fd86faa8175094be78e549fb346bca2283be82e704ac0a5817298b322e46a644919f4619d464a80931fb25d9c3228e9300be515c62c84909fb3658c53548cd8bf2163c43f88cd0b8e172429c84b9001612147ec80ad2223056c2f648cd8bf2163c46686752a96325402595950116121401284b8919b17e443f88ab06fe6102387cccf15591246a328ab506220f7c1ea8ac2809f17e42c7887f32aa657c47b84912c6e309cb4894ab0e1e199432e88cd009e1abc35886b326b61724bca96331929013e2fc858f10fe21ec8888ed50d1a056caff84d5097217240279594a22317e42c7954b192a135402a84b92b29)))) (q (q (ReplayFast.packedGroup 6 0x463a2f5c8810bd6056cba9413982725f3a6f6c87f1bd937ee17e8d472b1a4442426c5f906f653cc043884d01b2037447b91fc9b2b21f435390191b1b530c38f4d4390ee21bc99a968d0e420f0c4b587872b2134e6436886906e2537268dc86d10d602249894cd1880a1f649294cc78a720cbcb9e85c30cd53036433886d1a3528cea8a85c68ce34c9409986b50dd21b9429c8487002200a43388277115e1e72482c5930966172c99286e88f870dc4936477198c630a42be927f118216b4138811b0a4e248c4888021128228cc614857d0b5a149c4f784ab093a1f0c4828071007e00f44f987712ab1241661485ad0a4e434cca5890497af000c01e955922da15262a484f6979f163c74985c9096a19ba5aec677195121362c7887f0bfe53cc5a695ad269a14e4337454391822d7483241d3804619ba0b2c10106f222f42a1837b068e04e402e875510fa30040e9884d15be2c7454e8a83161e1084b9180130e8a29ac5388c63141e25dc4cd891d2b06333c6458675224a3f8433e8c950bf2024c629834310c2076c6cc8b6102ca0f8c492484d8b2222e488c86af05f658e445e884d08361084c2b987715c23bdcb659671198d213635888b90b2223b433a8db3231a0204a72969b0c61074e080837906f604e402e875510fa30040e98609163a57e45658a8314d6603414ac99b0df1074e080875510fa3004bf68379117a150c1a3813903a612dc2c795f91596318c60641d382020de42a1875510fa30042fc84b6820304e402e875510fa30046c6810103a6213456f8b272bf22b2c5358a65079e277c4d18bcf0c12277c20f8af12e72217c4318daf19160e5c14a98ba979f2bc45878a678afa5ce2426c1d3020236340488fe1164e213457841d382022bc40e98d8d0eaa21f46008b2715be2c0442689bf9bba2b2a426c05d163a04048998139012221345878b210afa5e2473e484d8eaa21f47f386af116e178488c41d39b1a2c9c3aa887d1802017409c810103a50c66a1a89e883a7173c56f8b1d15e2515cc218ddd1b862b2c4ed89df012226fc9c98a6b161e23b430c88c1239e147494b41018eaa21f48998d8d0272017460093dd0bf2005c080959915be333c5938b0115062b7c43e86751fc253d488a81d30632213486b95f891a326ec5874101a26617e43aa887d18020404ad146f995be2a0c6ca8aca820344cc3aa887d00ba300408088d10b22298c2fc887d0df2463438d8719001e388cb5484d905fa58e41948033065a22e496e85bf0c751be62c885f910fa00343588f910e36121426995ef2d221a3c37c887305f65cd237cc59114c61be45e885bf117259e431d410180ba298c89985f90eaa21f45339309231a5e0c0804a6780ba1d5443e8c0111a31fcc9138a630b223bda09cc05d0eaa21f4600813906f2309c6c688d12c6e17e4ca78017012251e45658a671c2e2c74ca780911596165c30485cf0c8a19d45eb863d0c7622d42778b212d621a543d58a6d14522f3c3bd855104725d248ad4bd797ae5b2417f958c94cf04e41bc8d8d164d234643e813906f236343aa8c2711a217fcca78b7114ce2c9a5b8c8750b3a167c00781e92035299e43e87550272309c46885ff00ba2c741bc8d8d329e024456582f118022b7ca2b8a6716e22c848ed96b094cf2b2c1e7994f0c8a299c6ee88c30cea29ac9bc984d12bd299e3d087ab2b9a2c82468c75510fa300402e813906f2363446849d7916a428a468c87d0c8a2b7c5418b0103a633445418b01013a4a54587911508422c9c58e8645109a26644d288eb199e1fcc18c8a6715961e8445f87ab05e20e5c590823521250c6617d8318909b027494a8b0f1b2a3e9c2ea8acb05ce0c669c880911ede44946fd911683a702741a9842113e226846ca8343137623ac6678acb03aa2c3c3f986752722463c38d41398c8a04e40e983188b731ac44eb43239172489a18cc75510fa300402e8adf109a108451b8e93264e02040078d4325c612e4013853305be50fa0e9c75510fa3004322813911a201742ff85f903a60c646fb8b2715be2c745418b0108420c8c43b82e710e60bec17e8fa714ce2b2c69c800f133222fc3d5848d134a0e5c590823517a50c8e6fb85f90bfe0cbc02f85b906463aca77bc2fb11723ace5e8963929d5175677b8fa6863304e42fc85ff0eaa21f4600864511a2017418c800d0d62164c69c84850b96017c19085d4918f3f8446343198c8a0c6443a86b3039a009c25c85cb14c302040074319a0364f2c0c6827b05063ac469c41d3827217e402e875510fa074c4508319064e0c741408a6131964f2c006901a863304e402e81d31142298c8c7875510fa3004322813911a217fc2fc81d311420174531831900be0c7c2dc85d590f60c8e56f8a8316023e2c88a809d161e4a548b08eb286330cb4adf887905fa172c69c8485001d074e1e3805d0eaa21f460088a706460c640e985d525c64d6400689d7890a34e22eac9d7004e467c5d341d38eaa21f44538347027217e42ff8c010c8a234402e85cb10ea164c89281d31fce1c7c0ea8b1d16422a0c58085d5164d231e46388ec93af4c7c2998ba726b6282416f48d180ba1d5443e8c011b1a23d4a9b88711396102c19188d123864c7c29985ca939723d4a9b887310e223943f08cbb0fbe02242e592c9001a12e24a7cb6b159104e602e8b1d15e2) (ReplayFast.packedGroup 6 0x2caca53778fb233929bac18d03dd32fe439857d1efa32fc255893712be1eb43d783c7314e2e7c4d383970c962fbc0be97b6a6cf1d04570535d8a7204cc3374be590e621c49a695ad0a722f925d6ce63175a4b028e0d0a90f3d35b631c904b1ad944dea7a959c9e8f21b44544f4191d20a6c4764c8586fa3212726c6771c9913a63a58c771392373c7a384e89bd31aa43e788af11ba1b8c6a1c5392381298e56e9137153520765818ae126ba2b322ddcea90b7654ba122c3751869016e29d85c480a70fec17d8de9048a0024005805300b61654040832b2592228401385cd8972172202dc0530b9a106c6f48a630dda18c412288f7103a0bec1fd88b326ce62fc028896b00b655147f98439006632bc9ba95ba80b721fc7f940538c62091400580091bd20bec1fd88b31e82014c6a1818b0f9e1aa49bb96c500b54dde00580510656227c02dcd3d0dc5014e31880531bd2298c3768fe107f60bec12288f511ee013402d832b112a38fca49405387f60bec7a08631048a00246f4887f0b36551471f8d4300a6013419588a12bad350e17d83fb11660f0c985802326ed298e12282fb14c621fc2cd95451a861a9c58f4d4394c621fc17d82450b3655143188009103a0fec4598d4326ce62fc03e83c326ee4c2c3578b1ea6ef009c13c866b135d4d9e318824500120bec1fd88b32592009c011866b29cd350e2e682450b3621fc3188de911ee0bec1fd88b31bee17e4027843727fa10e41e1803500a64d9a531cb011a86298c7a0c2451bd20bec1fd8595010237dc19581c911423aa42e34a6391660fec17d881d0c623d0419598bf14c6380a7a0c8b31bd209143188d430016225458f88d1083663ec02d8a049a8718c42e68a6388362342318c2450016002404885912ab24e444b186311e8237522e6c24500120bec1fd88b3140a0134a3692c8848b37a447a88f7103a0bec1fd88b3048a26bc2e68a632a5a350c195808d317e3af41e1896b1c061e1c128800f012210e4657815926ee224c43d85992a314dde7249518a5e72bbc5ae8af89c9321fc2cc85f09a8737a453185cd012209144d788f511ee207417d83fb11660de444f88951c920cbcbe398bf004a008c75e83c312d6350c3c2825103de21ec38d800f0b324b2e7f08e1e9c930bec1fd88b305064ff40e6934507863dc4a75800d032605540128ebd08721e7c01a850c94c7298c12289af0fca1f3c1fd85cd1bd2207445998bf26160034356943d0382227c5ee4a6387f60bec7248245135e1f3c2e680911bd223d447b88b306564a0c44f889503821b5c007887b0b32123c7f08d952925173612289af1bd20fec5318c710fc60224c8f928311421b842e64a63a59609144d792f326ee563c6f489af11ea23dc9f287eb0a764c9c91b85c529ca21d4435859314c6227c80d983aa7cb2dbc3ea808927c9563e17d83fb054a065478f92c929d302245b753779bd223d447b89b3103a0bec1fd88a1113a0ca4c8f8017031e4ff43ea8255054a08c2979cde9259609144d788f705f60fec4599345078605549bb832b323e4bcc298853b0b2218e49938f9b08714dde17d83c302aa228499185930b224bcc97185cca64717142e3853b0e414b2e12289af1bd20bec1fd8027004609e43f2991f29d6228444a8591246e4d6caa242459bd223d447b881d05f60fec45988d52ab24b2c9918ea9049209d41228329065e003c44a85bb2a8a1ac4ac75323b1da063c13a800f29d204c4991832b0d56227c44a93770dc553a6007808d00520cac9648539113e62826f4c3fb11662384a748de92ab3197404854e987f622cc46f88e10a7a530c17d800926463c9c01491ab009a53a2991c02302624b226f4c3fb1166237c470853d29860bec96582791d5200a4c768131031e4b2240ec2fb07f622cc1bd932306520cac048808300f253ac13a8029103a237c29e88e0903b0bec1fd837b065601e419493230122020ca75818f001e09d401488b311ee20747f09559006209545b785010d6a37a2ac1d26527fe4ff2aacc2fb020625ac21c8e02903b0bec1bd832b00f2020c991809110fe17f400782fb0b3221ec40e86b50152040c98554eb85f60fec45994eaaa5b23dc56f4a6385f60fec45983290656298c9fe808929d754b49a254e585f60fec45983792c865824195991f010202243ea91ab020600c40aa82552689530e17d83fb1166237c4708c0718e21f94093973d03824c2aa1fd01b091e1c7aa19cc710dba4e7a84cc8af324141cea19909920e550d635b824d0f2d4f7620588de9de73bcc57953d18ca21ec446053cba74a4d6691d8924a62722bc350523f86260c3c08d8271247d4b76009851ea5830d640ef903299833304404854d0df549b639b8e62a02b1f3c35490148677294c5ba81df06b2296c50e87370dee218419e8ced0675494e13f82e2a3fb0d8413551f7915e1f54c1e51db98061c728e7c2730459467e3ab92c098831d846204eb983be0d2c174809d1d72376e6ed93f09b4b10841a482e91b4944fe38e8882866f027c19b913e9ec3008c12494ca8d4323e47b045858b0a1a844f951618b8a188c24b5117ab0263fa673cce7115144561bc8100a2230e0c8fb8ce799ce22aa86bd1790b913dbe2e485391d253bde9e88b308783633c11943bb878221cc1dd4eb38152029c319800e9cfb220438c88752b52)) (q (ReplayFast.packedGroup 6 0xcdc1b887c519123f947c7945d10ee0bfc981958d276200cc76a8a2ca8bb10141b888cb1f1e23e436883371a2e21ecc5f86b123565e54c0d91069fcb0dc443a88790b36537468b8ebd0119322646588d5080a0dc43578b6f191201f47f2832910f606e42cc800e9fcb2dbc46a8c8900fa1abc3e787d5066e21e417e800f2b1a1c643c184bf092d3a3e0ae8e8e99131abc7148b6f080a0dc4198832b2efa0bec17f800f2b1a475438f816b041658e23e2c8d5080a0dc43e286af16de38a4644833106565df417d82ff001e47540b5813502aa03c42378fe104163baa644c7c50d5e38a45b788d506e2048c03e81291fca21e417e82fb0642003c05793db0d123f848ea8c8902bd480eb74888aa3ab1abc01b8da923a93f963e28b6f025201f435788cb080a0dc4194887b0372553c0078fe1091e1c7c1058c8908dd1f163e288cb11f2101419b83711fca480c911c6a729b9480e616887705f60bfc9018bfd2761480e43c887700665e0c76a945d2e693f9675e988f0fd51f1629d853124063f9443b88790f8a4c0a7f2c027240600d43ea986b04aa1f8c2988025066e1b4446588d511f20dc43d08fe4a4070cdc3f187d50a62009c01288cb11aa23e43d086d106e2005ca3c993104aa00dc7f2887905f6412cb9a4fe5880a345c19498bf011a06841e1805110f65e143488b0b23be36dc58e46d190fa1d6462e433786e21b44382853b0a6214f4b488337080a0ca40dc800f0d62164c24b85c52b1a3f94a0a887d18bb23dc62e4fe586e210148e494de866f1b44382853b0a7a5a44616853106e21e847f283c707de480c0f481b90d660cb40cf97490fce1e143c48065244616442c78336a4470194911887b11020cdaba4c75705ba08aab48c0810b2a172a901cfe507de0f1c36887050a7630b429e853106e2003c3588593092e5a44ac68087064e005cad097490eae480aba4c7a10fce488c19b55a186e221f43ac98e318b9488e45a9784866f2c2c8ef888714aa294c6318ced11862d0c5988b1b161a568491183369fcb1b441b8832b065202040dc8fe5001d537e3ac86049fcb0dc4368832903720cac04091c90e0a14ec616853d0a621ac42c984970b8a56347f287e729be2f4445b88b52e233f84bcd54df8da2164c382853b06e2472429886b10a7a17141958081065206e424b958d0c0951a644391dfa8d2613a7f2c37102021812382c3711f9e2f9ccb046d186e20bf417f86d1001e477c3828fe5096614ec8e3992d010e0c84a6f4fe58e0a1b448ef887906e230b43f382dd1fca14f42e58087064241b27f2c7050da2477c61687e7238e0dc4c968029010e342e00b95988e0b1b448ef886d05fe0bf4007887306e231a49498705185a3af4b8887eb325a0a0c0438d0b0fd51c161b884b30a763af43f5992d0506021ca6f46d185f621cc43683710eae1d4c368853b22a61c147f28ebd325a5c0c04385c12ac65cd67f08b4a9fcb53a47f247058ea614ec25c87570fce4bec7438fe50e0a021c00b82908da31d6436897118a6214f4b8857238ea61d5c3f383710e161c0c11482d125f95c4617f82fd10f221dc00784972b1a5052368c7530eb21d5c17f82fb05fa21cc436887906e22f9cb8887e71d7a1fac007992d05ae021c00b82910e1664fcb9185112b0a4f4ca0a86d11a995c8e019968502e211bab88cbe70eb21d5c17f82fd06e23f94044808716de00a400b82d7052207ac385800f327e141c01b88fd08f2053c20b4b0b96322b54585937b8cee385a8efcfe506420bf40448b6f010e02041b8800f29be477c9bd569b8f061c62a6fc53b26f700a4685c0171a15477e43686af1c5221e4013853125fa125c38a8017045d3f9635791df26f65a444368e291fca537c7f6569186e20cacb8093250a76172a9bdc8790b2a5a6a7f6c37129a25cdcb8087f1101e4bf27f2d1df06e2534435788af0f9e2dbc7f687d51d52345c198966d2efa647c43c82ff001e4b642e584851fca1c7c40c820b26f605acb1cc13502aa11ba8efc37129a2477cb1c969116de3fb43ea8ea9066204d4c8f822108de055421d5691a3be1d4c3ab837129a21abcb4587f12d2214ec3c087010b963dfc43c969b8b266184bd751df8ea61d5c1b894d10d5e00d440d81eb2d365a2c3f8853b0b9621ac2c9858f23bd5a6ea6886af1fda1f547548d172cda21e439191530b9558e63ab87590ea658e41b8803710325a444578b6f1fda115468b81212efa380c17f800f0a0e3ecab48c7530eae0dc4a68968b0fe24bf429d97af0b9659e60dc96718b2a164c007563986e253440b5816d16de64b4b45853b27d914ae2958794ac0b00948e19668a33f07548cf514b901e1abc01280270f96215c295914aac0322d40788640aba722d4b02514b8f2a54bc3cc8867229556eea94843308e9452e854917c984b01b40d6834b05d23794612914aab530e042fe88ac87831d842ff8017078208c2acecafb0c922c62ac8caab28ca524c49d4f5598ea142445a86850b2e18e409388190d5e3d54526971116de5a2a19bceb70b0619dc4dd92951e820cdc5b0517d8d5e45f2ac7ca7f15322bb48d68b02aa5f1abc45b8fb68917122c00680270a7652faa8cd7852c02190240ec3751039539e1788ac6a893219c4389448a9cb21bc683886710e238b42f880a7015218ccac6549396ea385c2e98e58a7cb) (q (ReplayFast.packedGroup 6 0x49ec3f54217821201e419b804b018a47347c486af06e2085c40c86d10e0e1c8c0f4800f0a0e64fc1944217821201e419b804b018a47347c486af06e208a436887070e321c8c3ac81eb042e00dc0b68b828fd712ac58847c5968a2bf44a48d008e0f21b419446d1850606e410887f1001e21ac29884968453042403c8337009603148e68f890d5e0dc43f987810f06206c01b822910d621b424b9861065108a6357837104520ca443c993f2e81104e0f4819e845305b435783711ca20886110992e843f10cc1de41098d5e0dc4198966d021205b410f95810421087e084816d06e2012c062992d0a624734a68968b2efa0cdc10f80351032134c2b092fd001e3d8c9649934843f5df41b8966d25aa00dc11482d12fea45ea084c37100960314c96853106624734a68968b2cda1abc08482d10442082c10f871b0e3e4fa406980dd0fe600dcbf185e92541084638c82110e450f2e5a08b2f2b3a39da114c6af044a179c01b410986e211bcbbe92d502120caa112d4b9054e10cc01b421b968a2cc457e9461110e2edc848410988361abc17d94b91be9031601280230806020caec87f080970dc4202804b0f8a086c06287d516de1f5c457816f2c0a020cb5f83312efa0bec17f800f044a235409a822908de54240aa843b0212142c2f3422985a2088410f91d502a6034a112c47908e60b44110821f240a475210dc40506e20b7447c8cbb189a04b483c40c586e2012c3e286d1080a0cdc20988d511960314a6883312bb20cacb36977d130e3af47c4887905fe4c0cc9f821b2b1a089430092692c95031620988cb11aa0dc402587c5080a0cdc04180792c3a003c062822910d616645b8848f1fc21c7c0f58f1f29d62d2a114cc711f1208a410d886d06520a0c4c383cb235658b4a75810300623c1a1e5d7852e69086e114800f10f60bec10d848d05ca5cd2114c8812b1a086e38c929d2761031619b804b010631c47c480792c3a003c20988cb11aa0dc43e286d1080a031410d88812b1a166424b8531326664e406685f284370cdc20286d100960dc43e2841311aa232c04180792c3a0314007821b10d621e42ce848f06523f841418221042211bc39193211d5e2d2a10dc3370096020c6388f8900f25874007841311960dc43e2840504360ca443d82830e0e261c24b421b80960cdc0418c711f1201e4b0e800f05f6086c019803528625cd210dc321066e1014368804b06e21f1420988d51196020c03c961d018a086c1e5803705a211bc06582288797101402583370da20dc43e2841311aa232c0418c7100f25874062821b05f621b40b6977907965cd210dc1eb042e394c01b40c580f2003c0418371083611740628cdb06524ca4b42887910da1fac3008b0b0e46086cbd28a6e961712341728ff28fd756349628e8f14dd03161b882250642031406d860111022c2a062c371018a05649a78881228221ea209c04b080a0dc420987531d7a1fac43982fb198614f4c96802905ae11e423880cb02da5a1453782908fd7104c3a9837100961f142028d17065201e414181b9001e1fac4c3853b0a7a330c7bc88711162125cac697348f8b21dc35886b31dfa345a209c04b06e21f1414181c70fd6550429e841310de330a3e2c40506e20cc4194808310e6330c29e802905ae08cc0658478882710141b88283038e2cf43f5853d1ef1012e202833706e21e84209804b05fe345c194807d0506071c5b78cbb0052550429e8cc31ef221bc3e28b3d967a315c23882d1041632fe38d93e91041315e0a79685140d2cf623c847304164ca438d404b8096104c2028371167a4b54661853d27a664b40968ffb08e52cf62098405066e0234ab98129262e2cf462687531d79012e3688337009632fc3038c56997f22042098405066e0dc459e853d2ae60cc4195977d325a21dcac6812d0e3e082c23c4b3d880a0dc498b8cc310de21cc96a94dd011a3af489c8c4c8097220420986d1080a0cdc1b887a105fe166c68b832900fa012c1418b6f197600a429e8cc31ef221bc3e28b3d006a00c41688a0708e12cf64408ad51daa603c01b871b0416343a56ac881220d1f1645886d1038e0684202837103ee1c94110847108361f144438a55141a5a7c6db86cd0d2a12ac57b47c5860e2cbc59e8b1915f62b5434a82f1197d104e368833706e2232c3e286070826220462b800900160bfc2cd8d1710f61bfcbcb4c57880a0dc462b8dfb065206e4007958d0b3257fa6fdc88110f20bf4ac685f298af22042028371015a05640a6846f04420ca443c8dfa9617166443d44138da20cdc3e2875311f210141b8841318ae3f843a9832b05f62c2cbef8f8e98af62fc7f2441388261f1446a88f9080a0cdc1b8927d06620ca4c5f887918ae4f6cac2527d8ea60a0c0dc82110797553c46588d524fa18e44c3850b0f161e0c1e5800ea4fb3e6cac286af10f661a417f8037001e142c82544138da21f1400b87531196235447c8405066e0dc4435886d0e1259b43838329052262fc0dc8fe50c82315c2988413130e3e6c2ae8faf0052293c93e47c59196235447c86d1080a0cdc1b887c510d621b4440966d1a720ca4c5f828303723f943208c570a62261c7cd855d1f5e00a4285927d806e49f40074fe5964a3f847c78a5319da23b420d8a05084e5bb27c7d2031116391c644c35b15151f1646588f9080a) (ReplayFast.packedGroup 6 0x19a480452058eb258da8efc8af0faa23745dfcbbf0a7240525c6c8b9294e25ac0cd8b8c99571364ab48caaa3ab1714742863aa39f0034359901aa36b1aa437186e53182292c96f855f0f2d467645b86a9223638fc82283030966003a8bdd28d208901d605e80bf007601d28a0d3e90e3e406c5fe93aaa27322bc80a45538ea2154c604510796ae646a868c6930d32079283cc9b914d652649d39358a00b21f48025073955a38dc55849978696265a251c909094624924cbc2e919e2265c5cd506185f60f0a7f9c3832b2d3fb617891b51fb93f9643888751ed31e5c2af879c97ff20645ff4f6390ea16642cb8f338f2e1e7c298850c887f23ec77f8a8310fe3b3c54e8ab5087e3c7e0488af1161e15f48d6443f91f63bfc541887f1d9e2a7455a8363035a004c58f85f932a659ac24c843e9e0f14e42e44f01810a04cc2e34ecdaa4a23d4332931a9d5f17fc1bd808701b1394643f84d71daa552a727c2c10e9639ec3d090729b0f106cb1f4d0f81223f8263fcaf115962c7c17898b8988f0c0c9df4669812219a40298ab515e219140488669188e31fc47a8d0f161e15f46fa8a8300da2b7c6c38b229bf7315c4ed4df596462b7c1c185fd24ca375e9308b1e9b0f315c4ed85ae9a570f0c1de81550871343e0488c472b4531fe63f8c47308131fe63f8af0996f08b441c871a98ff02443348fe110fe311c02988b30c8a2c3c2be867d0cf62b7c55a842106920ba463f89db13ca2dd449d8c57132a35fc978869116460754b9687611506005c4b28ea5012a06841e39069045a237c58f883900c931fe2d785ad00da610cc728a8298af0ba42108b75127623ac97886910fe61fe40ea8065163d311e0488b0f012219a457888f718de3ddc29e83f51e02106c1bf866b025a11e416e8b1f0f422c8c3fc88f30afa19a447b837f0c8a3f8443f8ecd1aa22c725dbc65f01492ea61df8d5b1743049c0144b8387ea2eec7bb88f7119e1f547804b3daa520efa585c0a515ea2c4c48f86451776578257ec3f51b0d2596174942092934de4b1844c7952e2bcc57a86930e5a1b1a22eccb726d106d63a581f712ee1d440da85fd1506004c22e8adf06d259ac6e7445d8bfa2a0c3a881f7133625dcb358357040a06847ba97d0840744e40b841b58ea241844a48b1f0e96286c0ec83070d7607dc00c899b12ee077c2638de310be218410182b7057a1174541801306ae081492489650369117643f8375186a32744cd89df109a0294ca78af1175221fc64e83752bba03640b7816d08ba11a404980a702064b54a448b6d1595080e58f8a1b03be1bec6f1886110be21fc1ba8c35193a07dc00c897713be2bf41ab8a83109a0294ca78af11616068410184e30b592c2e8c9950695fb077c4cd8977040e2e6c1008013084e06845419193159525268308751163e1d2c0fb8a1b13362b7cb358351285a378a465c57d24f616b49d1806b00c64a1a401c59d188d1fae45b82511bad1f16405842911d51e0676194a90f311c4634e8802836f06dc8e796548da3053409a456babfe17acbb243cb8dca1b8c0e48c7e85cb1fdc54442d19ed200da114c5650d19089676a9752842f1d4c911410990f24ba2046c10910fa1d6410b964304360234357853129525a6a046c109042e590c10d83710eb221f445586af00960cdc046853b044a21e417f800f092e135430142258fa2009cb2187a12592017c578994f161e15f42d789df14d6587a046c109042e590c10d887d2fea012c19b83711fda0234194919d05061fc2046c05f329e1e8417f808d00461fc4616849915e216d44ef8a6b161e4da4593421b90fa1d64bfa86af00960cdc04888b52a9e393c43d800f23aa142c825853d2ae63fb210bc1090d5e012c19b83710f42100c5f3932507de47342988217116a0b945e8859f21a2553a10bc3c7329e005cad081a1163a2bc458784ab0afa16b44f089df173e29ac84888c30e7a2d0a084c04b018a01e45f3932507de14c408487592c6e5c443ac887d0d5e22d41728b7117a1042603c8be70a620fbc99283c7066e012c06291cd0f42085c45a82e50f42042410d8229044a230cbc28a6b0af2277c64885b128d2611a114d851168a2cc44a487c528d2217c5d0421b8f420424c28805f044a2d14598946914aa283410d42258f420424c2888c314d6283c6489469165e086e84881a12f5d085e1f78be70a2a0f1c18381f70212614410b946914aa296c5068c63134a29044618b4316622c6c4a48ad71ad642442be97b510c21a5c34c97b704c2099c1cb839d105e20cc07280e7053615ac5b14217968a2c642be83ca82132bec57e8f3328d101e61b8810900f2085c00782fd2a71085e10b810900be0cdc02580c5239a3e2435787a109aa123c269848d044a0a0c190968b05a21b44433887d0f3e086c8259785049e50c210dc1a104360c941148af08da30684357887b116e22d438887590da11c463578e290e3600dc1058ffb1ca51b46192821b04522be457d8aef158a4574a3442d18d5e1e04388887a844b085c269848d091e135402580c5239a0dc411287f30f02206c3818715006e08ac16b968b20964a82112c3710e0e085c08486af0da21c6c194848d09a60034357804b06e221cc17d879f149a3ecc112972305a234aa368c217091a00340f5940d05f63eca114c3cb23be221c6808a551852))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x32ec098812d024e4c9432287a111ea066423a8c3710da207223ac64508ea3f84744832513e627a4b7f8937173e62dcc4b84c688eb0b9ca32992512d60efc1e18453086609544568009016655ca0ccce970ade1f243f08b9301563aa415488391976191447a90050272066416f82a1053a4b94b404199868e21f47f0832508a60e0446794650332519423a8dc513d227c461489f3134213346b798a319f113368628ab688eb29e45428a89084e1a54c178fed098264620cccab115da29fc84384cc815715bc154884b107232ec09681270fc23aa45c98e970f9219143ef87a111ea21fc45388a5186e0d1c2fe84751d9e0b5422988cf0a2628dc05596a90e3a1c640cc81ee8a2751942898997955e628c4cb451398a2144c55b8abb1efa2aca289cc511d12144c2be84cd18622a12289cb1516222c4c6718a9a815728dc2898f23006e057c2f480ab231e1c6223ac87f186e15bc3f08ea917261f2423a88f510fe22942fe8c37070a229a23ac645216d0aa62b787e11d522e4c3e48645055230dc23a90b78cd25194828ce97163a2c3c5908af130861a542be98a6932f2bd45798997152d123e09392e5077e066c12a44758ade1f2474b848f055230dc47a88a5114e1f847548cbb025a2e4c99286450f4211d41c085fd064a3f84c578d9705d2376674498b72abd11d6453838508ea3764b4288a50c0610fe21f8b1c9bb363447504d9b98a23a2458e8c31926e2e7c3638c31312d353e5678d51158932ae5908ab5153a2c7456f8d4f1595123e1548c3711ea229c452856f197604b409387e11d522e4c74b87c9264a1e84247838508ea180c6558bd5086651945908b0f153a2c748b98af0986330c455d8a9122e62aca618cc31154629d434a84cc986306b46188a8122e62a22655cea1006a135c683871d0d6607ba247c8a5114e17f4064848f10ee21e4828908f0606363400784d31d421fcc5ea8fe10d12366c0af448f99560034358887b091e3632655ccab216e21d43598dd9001d42de43d85a11b19414643b98db1956406c38c82ad280930de47a856f0fc23aa45c98e970f9232ec6008e9d0c8a04e48288c3705ce5cf40d08c511d12365c58e84ab142141466cb8de18afa2c3a61bce8912c230dcb9c42a98ade32ec09887e11d522e4c74b93250c8a1e84436887d10fe3f84192881d11ea42dc42d87f30ade1f847548b9310fe3a5c3e4887d197604b409393250fbe1e84943887d10da378441282af05524142943c3251fc23a5c744866928ca25844ec88f3084e5b9a85bc56f0fc23aa45c9887f064a3a5c3e48fe110fa21b465d8131025a049c99286450fbe1e8447a8573006a20746f086692d0a095c828c4751d9242da6f0cde108f241426f0c87d10fe1914c5783251fc237841c090518c564144873d7ed216d37861a3887f10fa563c1c292b708ea106cb4296dd16172c2c543481d80a64a1c1958de12f9620746a88b1ea16f21fc7f0887d217223ca7a7c4272db937861bc832a8adf3d3c47a88dd11be42dc01385150ade1984332853510a63784c9080532fda1fcc47a88dd10fe198483ecfe111e5378647a88530fe621fc1928fe1078e191474b955b1eee117c16e8465115a21f483e8de1159d41f683e8de1159941f6a32887f0d26258449d8c3713b2262c47998a3314e16bc252805f2aee2ac454c8ac7069641f486990e6aaef21fc2ec80932ae755dc301555b82664c7c334840ea16f23d446e88df026600a413e90b6a7572c1433b8b12a16f23d45d34f4f91ea237446f81331e9d34de4cd8d369e9f3d3c85b80289e9f23d44538133004e15bc332853508be4c7c3348e9d081d3a5e47a875b0fb23d3c9d5886910de229c46e88df026609f422f80290a7214d474b821d263d4eae3ec875b11ea1b8c6a18867275622926a1cd4311b94eae7a7875b0fb21b9413d86e311ea219c9d588a7043a072c9df800d08be5d344724f4f8fb21d6c47a8f4f0fb21d6c47a886f11ba15bc5d353bf9e9e4efc372554185f60fec45992830786013409194ea9997165c665550989661ba25d4c53d264a2ea2a6fc8670779533e2558a7ca9732b2c20f97328b5722bc2d554a7915e1f3c35491092c9e331a6c6cd8d0e314a7617e929ca73f0ddc9cf546191c264ec46f51dfa99e488a712c09d06ae38946e24671a3be19c28fcc6a706f2071cc86823304fe47e222cc901114d086e1ba80910d4e5c2c00b942d16ae071cc868c2d321264c410d8bdd215a5be4439980f08b22082a2ecfd116ad47e60e391f899bf22bc66f542d801a1ab4c625421b1825e0c96f540d8d4e071cc868c7111ae4e7a9edc15d0d1d4f4e3af8dbaa1ff22bcc544f8d880a32ec3f0884521fe3e3284cc7c9213140b646e902d11bd4efec91827b05bd4eae9bb87d9284e23d43ad990f26b33d3cc9182de9c3b1a9c70e4cc7998e238a5f8d4c3115e1f3ca598c0717e204ccc8e407d80fa003a9a7c7e5322936ae35390451b2a36ac2698bfca64362fc19553178aca1a3a974c8f718d924663a5836905820f3c20f891919d54b1643f8b572ff54a7643982fb05fe5b8ca5f528786f6556a811c6a90f8e408a93ec129225311cc23c82a105c119c645786a90f9e301c46e813300520a043389128a4d31aa4457879d3182292ca9286690315488e35788af0ea262a485787cf00a6549437188e32df2) (ReplayFast.packedGroup 6 0x52cc590447595722a848d68a86828b144c05587610e4a3a5c45e84b715c22a5455684ab03be0d2c23a9033028912de74b8b1d156a02ac3b08725153a0ba4a5d81df096d175e5888a9b16262b7455982e903be182a24dc41501561d543b087251d2e23d4431849b064a1a844e589e3155615f40ef85e32e2a37b456e85d70c170d4425bc4b71b41178e555857d0156105424d87550ec23a5c47a85e300a6182a555c49b15e1278e589857d15e9272e588857d15e51a8654d857d152d1746a9f8b0489370aa442f8579082a02ac3b080190eaa1c9474b88f509361a842ff899710ca326c2c184e316222a6c5598b130ba20d2c8fa49978bfe3a5c47a887f1bda22a42718675192a38b406185c70b9219948a946a189360aa442f841501561d543b087251d2e23d4350886510fe23d405587551d2e1c943b0885f0552126c20a86a110ca28bc9d988af0bf222a41a38b1f2fda218c4638b9b229e2a8a463d3d5133922b62f685f32ac6056c79785c890cb2b6c5818a99160a2b1c74f899d096e28745588de3276622bcc49449b882a02ac3aa87611d2e23d463488672002126c350877d15620dd464e840525aa16fc4e5477d91ea31a4433900101561d5474b85f91cd228ba350c86310be160c54d8a811ce62c4a24dc8f518d2219c8008ffd01561d5474b8307145e105405587550ec21c942ca849b15322c145838a7f035a0d2c00981df178a398a24dc58315362a0475c8b1288cb02ac3aa82e909c61d843928e9711ea11947fe8c6905523a24c4a886713322864800933f05d2131c213834d093643d2232c4e305d202ac3aa8e9711ea11943228fef312a1a82232c8f51d2e02ac3aa859505d2138c43297eb0efa1d8446384651fde22b2463c2e9118e2a5c80e8af4918f0ba490586a193d25a92232ce9701561d843aa84150b2a0ba427188650c8a231c3be88f51a9e22b4457902d0a6a265c213846506962a64a338aa088cb22bc35083c705d202ac3b080190eaa43d419f89e3214e024c02f92eb0702034c232816d2a0a5b02463c7a10f9222b66ec899690cb105405587550ec23a5c5dd8f770c8a1e843e48845148a0d1c1c08d9a8efb02ac4cf89d90eaa5a922cace971639138e74b8b1d09c6144e0558755163d138e0558761117a138c55a8ccf152a077c1a59033158605141548c1c89c72ad405587250ec2138c23ac99d143a31dc4cc8a0d0d262a540ef94ad035a0d2c23a820489c702ac3b08725153a12de4ce8a1d18ee2664506869303be52b40d695db08eb138c879441581561d5447a877d01490aa647a88b31d9a352a055c8f50156219c45888b3114a144c2fc82a91e8612da154c0ab116223d443388a50a2617e47f085ff114e22cc1548375118e63e42c18e2715050aa605588b111ea219c45285130bf23f842ff88b31d2e11d41548a9f159a2c0c5428415162111d65488ab315622aac53b84158b063892154ce97015622cc45788f510ce229428985f90bfe22c47f082a910be421c34a8414855302ac47a8867114a144c2fc85ff1162229c15488b3068e22bc438886f159651947f0842708ea29fc54c8745002606b443289990b2a43d2432ca0d131a1b24363831309321e8402f85cb1d52199416d8ba68b2b25d4102940311e511d621394651fc216545408a751512160cc17874508ea13046c684c68b2b36242c18b0e855323d40558867114a144c2ff85f9114e0d1c74b88af116622c4433886f1fc2165415497208b2b006c563858315910aa600d8ac7152629e4154801317d623a43f985948a2723d40558867114e22cc289837b2e5a5a02289c8f50156219c4538347115e22cc4588e970a263a741ba81391b2e209609c860b159615f474497ed2cd63fb2305cc5116222a6c5408ac915de4254589451391ea02ac45788b311623a5c289860a903b15f4578460b95e22a0c58e8a9d184a2ad22f1cb1115362acc5408c2515dd144e7a185131bc22bc22ebcab30afa2aba289cb1d28ca613428945958e361c640ea84c10bae55ec4f6456f95562b1456692ab1525131e53c8a7f15122a1c1788ce0882b2b445518e25151108560198031104902ae47a82150ade32ec05588e1081254dc98d87c90f423a5c65542a98e8a2a4a10ac56f0f9223d4055931b042a54dc74b87e111c23a0c154887d014a32ec20490e6855321f443585c70b96226c2ff801725c60034ba2421591ea15bc05588e11d0654dc98d87df1d2e08542bc82a9042a15e42b78cbb11ea02ac470840926361f24a9b9465024a1f7c20a84c720a2182c58744c791ea02ac98d856f197623842048fa2882b1054320863d0aba143c3588e8c842b15bc65d88f501562384204931b2fda10d43e488a5114e0d1cb96953728ca04ac09283c71d2e131c30185950d223a24683930f006e08544c58b75067e0cf404981d502be178c38f4215899a085434a8ae51512355c57b4595a8ca144e43289952d71131e2b78cbb11ea02ac470840926365fb421a87c9114e0d1cb96953728ca04ac0928e830fbe3a5c3be995505523f8434488750b26165400780af02be131c74484751595131ec358dcc88eb21944b08fed134227640ea8b9d239e3d3cbea42a98b964b8c9ad8e8c8333641c56240ab855215bc3f08ea9172602ac0cc866905ba12da0ccce970ade1f243f08b9301563f8475483250552)) (q (ReplayFast.packedGroup 6 0x2c3c541806d087e2c9c591857904c2610c6fd85b089e31d44278443fa8a64e120bac58f0b2e02acca78175156a2b7c5418af1161e4e1c5934175956a163c2b788fb0b3221d43ad8175034221fc21f85e10b36388c38f8ecf15e22c7c5418a9d2cd61ce41748c788f473b3c00d479b953a46b458e456f956a165c43f8ecf0b1e02ac2bc994f0f3615bc1a58a9c8f3721fc767858f15062a7478f8b1c887f21fc76788fb0b2e163c055994f0af22294454875b068e2ad421f856f964e1e6c1ea856f14f110fe47d887f114a1d6c653843e8f375194a42801b28aa307a125c24b08620f14a7683bc8efb374c575460ba17e192c5cc894a8bc7229492e88a88baf2a745908c551645145e58e8b210f462c8a289cb23163e2c8455a8c55153913c658f8adf16422ad47d28a9c8637098443f80ab115e1aa43e782bf0ea20c6c05284f10ce223dc44e851309e62d5c2cc859b0a2e5be48848a4b1fca1e5c2868823004a14bc01882af02060f44c3845178b322d5c3e788af202a4ce4a1d8d3d1d4e062a289c7cf0d5222bc9e0901522ea1e52279c5ed0be6056c7cf868d0aba1e52278c31b057e21fc055805317e2227c44e926f287a2d5c66f85ed0be60bfc983431b857e1d443e788af10fe02ac2fc858f19be0c6c99399531f02014cc8e431b8ea21aa4259917900aa003c0cd80ad0f3a1e5c01896f2857f1f3c457826110fe42bc15f84750bf2163c4558cdf06360644b8c8b8f034646d223ac6a90f9e1b8c85788af31525be40299008857f1aa43e786e3215e22bc25984b1090e62a4029926884c3013c3af963708ea0afc355801704c258543e790af0dc612c4243926884c3013c578804f08ea02946f0826101561d7cb1b8475057e1aac00b9615163e2c8434d859916462a0c5e48ab500da1cc42d884990dce1b8c0d087a109e6264450e8a290eee13bcc14849684c302ac027875f2c6e11d405282bf0d56005cb0a8b1f16421a6c0fb86bb13b62794511899516462a0c5878bc909e6068437287a118e25b6c3bb826102fa06cc4b3810b09e2249a279c96515690afe02780ab08ea029443f92e90ebe58dc15f849b28ca2c8c56f96b9156a2bc4587898b0afa315a271c75f0d5a56da263cbb30f362ab224dc75f2c6e005cb0a42bf8936013c43f805325d22b7c5788ccf10fe1d7c23a8b1f009e02ac0528b0f156a1aa485a92e915be58dc5418b23164219ec33e857d00da173c3988c5713b628ec2d782bf0c9642ec4ff44b79166548224dc04f10fe1d7c25b95b7001d11d6027887f0d4e11d425b849b2b72003a24dc47500a6013c43f875f0cd21a9cb1b80ab001a13547c897c109361a9c91187cf09623514806853e8937603c4108033145911d6353887f25d21d7cb1b804f015611d438f81d5002e47e456f9465093512de4598c4688eb11d443f86a72dca38ea23ac04f0d4e1d7c26a8bdd038e56e45ab800f2c6e21fc0ea8715041a4a4c8ef84b71166519423a44b790fe21ec62382e708eb11d424dc49b131a5ae224dc9991766368223ac0ab158642245b5446585fe56346c64415916e5d5a154c4f32a3d0516175896081573a5c58e849b028a02ac3b08e970032119423a8c9b09c61d541548513082a1c9447a869310ca19dc2eb4145828a2bc224dc465028a2bc447a8c6910ce400223ac4650b1e265a232c51311ea119423a93b300a602ac3aa8e97115e126c20a87610e4a12dc744851703be3a2426383570bc6132456384271fd9178e74494ad1432287cc4a89d91cf2539a28bca9b15322a4c26486772f8512de05588f508ca11d49d988af00a61d84392877d118e331223ac46500a6051424d80ab0ec23a5c5798a9714fa2b1441e869306ae628c7f64465828a126c05587550ec21c9423a846505522a5c57a8a7d155e625c41e869306c6004c1748bc288cb051424d841501561d5474b84b715722bd451793ab08c912dea328475028a126c05587610e4a1a4c28b8a9714fa2abcc4b883d06c612da28bc0ab0eaa3a5c51784750d26519424d87610a2e2a648f78a748a2f02ac3aa8e97145e11d434994650a2e29dc2cace731561145e05587551d2e28bc23a869328ca126c20a8725035a11941a58517150219dc53f451783be12de0098bc288eb051405587550ec23a5c55b8a9f16522bcc5428a2f1d722c0a0a2c51701561d540a2849b082a23d42f1859508ea5c541c08fe1096e3ddc46e94650c8a1194c5c8ab888eb165428b8145093602ac3aa87611d2e11d4305946517763ddc322947e8c173a5c05587610eaa126c28b84750b2a1a4c0a288f513e6182c50c86451fde3e72305ce970936168cc2198a68bc7145c0558755028a126c3b087251d2e23d445988af28ca3a244f98a190bc63bfc9c084748bc702ac3b088b30e4a22bc3aa8e971d12126c28b946513e6286499f84151fc21194a5e8f4f1571145e0558755028a126c3b087251d2e23d40298375213210147c68e8911be239496a864500be16bc4ed8bf312760bc499f447588ea2ca225bc7df108a30f464c441d883a3fb20a2c415161e12dc47a81450b2a12ac02980ab0eaa1d8439285e3152a2b8c561851714f5178e0a28053082a168c25b88f501561d542ca849b0ec23a5c7c588252966191463f44b7828a165424d841501561d5439288f51bda3f8458f8b010d2613245cb8e4d0c8a) (ReplayFast.packedGroup 6 0x22e593871b20361c7c3f9800b090a022c92086452d3223045358a0f11d6536cc3b8b1d0e7a4db2165c03510de21dc3588ec909b2476a151c2cb05c600d4151909f14110b2e4d982cb04fa32fc43788771d925cca07dc75910fa651407d8900845f2a6c55981d5156a0c0c59384c715be0c0c6d189991336318c1ef88c308425e8431040fb846208bc8e782d903a101963ac887d06064994452837f00ca12ec4808817102a03ea25dc0650fe62a6c3ac887d114a49941bf834713222acc2c88303164e240440a8bd512c612ec38f8b15203512ee63581e903aa2e4c3228b11147622e425d97669477164451d86432dc65652588c0fd0c5e2c425c9c5910b8e41ac8ea4b139172639a25dd7ed1a6e29aa07dc0fb006d01963ac8a9b12c612ec01a81eb213e01924b1c99115661d6446644bb95361d6443e88a524ca0dfc1a3830313222acc2c88b2712022c4c43788770d62463c07d84390976438425c865b12c63f3225dc5c50b92191402f906b1fb25d9ca328a6b133612ec5908ab50f56502a07dd18f0d6621dc437926506fe03ec51d867502ba2f2c7d14b13868e164438d871903d2084c589803309b22c565fe93e49627164401b95ed1daa5e0c269800f1d625b2c3d092e328ca5b642e4864500be5d9ca058a65099a56445584ab38bfe0e0c9324a9b943e02945598a9b0eb200d40f580650e3a1ac490284d895372a6c048920f014a1d6454d8091172600dc5149115060621f4589886f1a0e5e0c58a4b13812202943ac8a1f15362e4c01b8a29222a21f4c35954f060648148ad80df162618f25c9c0a510fa287c5558ab315361d640488303145244549078033172621bc5884b938e3213642468b15a2b6037c31d8b138c8a51945908b1d0d2a2c9ca2b903c96232dc40198a3b231e3a34a094ab3953602449b14aab8b2e17f405492a895372a6c5144a1f814a21f45148ecf143d2a6e052887d1d9d287e0488a1f28ca0c0c59396b114d6263cb5c4a818e36084c42d4a7995b22b149888dae94eb2ab4860947a9477167c005803328f928be5b383df17663822514c091120d18c627f8630943f024456580a5222a285685a8b6a920f42d4a834303860602ac04889072f19280601a8d3e92c321dc232c2fd08c9241e4b089070cc22e4c69388f7187a09fc4cb837511ee0c0c0528c6f13ff0244b40499788f211c40a792cc92c3241c3308b930606029443e809113fe265cb3e8d2711ee5c549498c35187a1e8413f85e10e4a11e406694d112c127fe181809101560e041c1837b2fda5c124e5c5f123a203524cbc0ab0606265a483c0ab0606241c4cbc0912f19264643e932a920f0c0c05280911162241a4b0d4650036347a483c8f718de330cb4048f5afda3012318c63126124634ca1486589aa3e42318c55f104261f4018918f1b510c0e1818631015652e2412c12f05020c9c2074631860654b44964303964202ac59188b1104a18c432e8591015623d42fc85ff1126219492195df20d63e6c8e9868f293a0c0c04592ef120e008c1dd8a2104a90c0e32e88b100120c0a483c08b25de616a432c8b1104a23d4449889d0bf219742c880ab2ba203dc07f80fd10ca438431c86751f361a3cc078561302e423c7c8800e91eb22c432e859101561714ae880f710ca23d487097bb0c7123d6458865d0b221714847936126bd231e76a868e90cb12d463895268607164407f83032722474c7cd868f293a2f2a412d55901223d6c47085ff2a4a2f1c77845e1870665122cdc3c312d609522ccc4b71d521f9498e431b855607ca125c1750bfa163c2cb859b0b322d5c43c88710af221d418d86ed0bc23bfcb8a838111f64374b1e8ab509c6006400d85d72cee2b2c054824b04a200dc0f9819f0dba3f922f0c1750bc220945dc8b22904b178441280ab164520962c78597156a2b7cca78b270a87150c54e45e1b13e0c6e0ba831b240a2c7a2a1c2e909e30d747c3431b8636163c2cb8ab5163e2a7456f835d05d213c4ca78f87164d13c654e8ab515be0d742c7859b0b322d5c43c887110ea21fc0558b23058213c43a882bf17ba0684711818f1c764fa42a18bbd00360f1c1de8aca89e32b7c0558b2305820d742c79843163a06b4278854385d2108465144f181562c8c56f8b5710e20f1c1e48acb234e2c843f58ee104a20554938862b1ec50d8e1ae8b6907be2854535431b82ea163c2cb8eff2e2a0e0447d994f164e43745918ab5163e2a74392875130862c743da854282eb163c2cb859b0b322d5c43c88710af221d443f84f115062bc45878ab500da05d458f831b153a0d8c8d68b1d0ea22f74711818f0e3e178445288ab11ee118c22b8b27077a30bc565431b86fe15ba0bac58f15e22ad4541806d02ea2c8c278859916ae15e437687310636138c412963c863705d459187f90b1e2bc455a8a8300da165c5ab857900362b2c18d994f164e16bc4ef8a6b11d6231470a841b078e3b84590431b8af22a0c2c78af1153a46b458e831b0bad20965789843163a16c434989db120e24ec3d08f7728c907fe0ff91968adf2d5c50085e124c913c655a81750b1e165c2cc857910ea2b7c5418af1161e2c8c036843f164e15bc54e874b058246b458e831b216a13c45ee81a119d625d44bb8c29147e16c4682882e89e30c6c0ba8b23153a1d2c278456f8b2e163c0ba8adf15e2))) (q (q (ReplayFast.packedGroup 6 0xcb2069c07f00aa023c45a87d3239a1f1c35480f510fa1d4407f8e2f082215a4046837527fe4cccaa7800f0a161b3c6b6860300323e4c34781510262034a2b4c7d3011e015403f887d01fe1d4407a87cf0f8e24045c989a8827b5a1c565407f80fe2d1a07fc8b50d52164407f8f7f0b3d01fe2b48b25011e2b2c02a87cf0f8e473403f835b06b20d5409e80550f8e31d48b146cf916a16743674c758f42295463188c3078e2b7c5418079153901fe3d087c7011e222c52a8c63118219145298b751e960f1c02a87d3239a1aa417884271c2e2dac9288c8b067a19d478d81d526f231d42c895ef1a3601fca27901a98eb2c8c5788305925e44ba07ac59700ff22d4354807f0a161b3c26a95f71b06179a03fc8b50d522204665868b260101563e7805518fe2c9a02ac6a9168e01542c887d3011e03fca7a88b5239a21f43a8887b0822065c18280f500fe561c2e395e518ea1a3a63fc08f0f422b2c55a8b25069e485a02ac7a10f9e023c02a8acb156a2c9c5418af100da0d34a124055811e0154b404411916a142440c91c127d101562088055168d31d68e680f1116a580431e87832d52406202ac7cf011e1f1c3e887d325f622d48e686a9164a1ae443e83830bc256e45b8890110f605bcbcd86750d9e2f7480d800f041e01dc02a80d288232ad43e78b2718fe1e840478c75082131fe3e38b2298eb29ac6489162968f1f1c591808f298d167e345800e827b0d64552835506b62b9c0628a8a81ff164445a850b096644da047c08f01fe0242047cb25011e19d447687c7239a04f43e788fd0ad203dc45a87a10836167c1e383bb077e1e2c43c86410c8a39941a38f03168d167e2b487a1118629ac64887c722c62c8a07fc08f239a03dc45a87d301fd15a63e78b2681ff1644a7a864123a6142c3c58b8f078a0f0c8ca8e3f02ba460c2f2868e811f04f48e680f7116a1f4c3e887cf0f42561c04780ff0fd60f1ca948b27164a2d1c7a540ff916a473407b8803171e1f4c3e7894901fe003c99281310b3e15a209ed1cd01ee22d43e987d1266a31fc3f5878b027a190c401954c827b1f4c63f8785239a03dc3e893350fd622d417d896b195e00dcaa78c75027a3b5c2b08e3f1db2386cb9e937506ea1b7489f4c7f8d525d64bfe413d8d5204f43e8862b2e7d03fe4a488b92a9e1424321812701fe00a47eb800e98f315ec9c94c6f8af638c44454c558e9a2a92040c1311d521974040827529d5311e2028cc311be04c4933828316de14f4a71866a8b4b217c46085a50d892d6e3a18b5a986f562cade4c31854255aa617c35914b6294c19d8a1d16ea33b4a6c94ad0142217c4308ff9219a3c6c4994c258d4e1d4c02591a8983f0cdcc864c1d85f638f2602c6771c3d2f26042865f0b8d213634d8e4c85ff021c1bd85ff003253cc7008eaf029a2f2442680b319360bfc25a91c919fe0cb2426c84d1bd92f26757837b0bfe38040a6918b2b5a02ca5e3d0e11d0e4b8c3ca4bc585d21a4c1a5872d207d077639681df12ea266450c820124a20774660967e978747ac9784b9d86a20ba45ce4bbd91662ecc1fe8b9120712ece47086671e4d2e760d68b6497330ba40d690a4972721f460498e50ea21a9c2ff8cf51b5640ac8a04aab8bfe22a24e1c87d1385029e053918e8dff17f41c0887d11561bfc9ff8c351556496c45c908f2eae563464f96b522c2360c00891170fcd1bfe8c786ff014e57fa5b2c26b07be3cfa5a6ceed11723944bab8b1589aa15aa588c40308dd29d60ae8a068d7321fc2fe86b9014a2aac1918f552fea00da504c04f043926ce4558f73014a1644a2785c50c8a1d6c392830316462c7c5938b211c164e024b1c08723c520fe03295028c631d841bf92b511f60b741e080351d4118861bc8591169a17fc043934d10da5b44b2c832c8aeb2c04beb8ab50612286225dc87f0bf25112045ce190116308a191c30300ca58f2165cd9311d908762fc887f209222ac1bf8900811719d4260954a80cb2a6c181887d0eb22acc0328017011644546dd837928f25a643f389013262087411981a1038653d416583c707de0c9c920849930560b6458e90ef0d990b2e16582ff1cbd0b2e07d81c329ea164400786310596490496a84850c72603c10842cba9ea164404485c100522d942ba9606843b164416b846729ea03ec65f820b065237dc1988873260618c4a8c40fb90ee397c8c7408b90fa1d6454d80650bf22acc00b808b06fe03ec0f48ecf087a07dc10e82330342074412e83032d322c9c16582d996461cf458e42cb96462c8458e87f726da282c5cf8a0d144629b451e88eb24b25a8c46098010f4e0a4c08f8efa843b2a6c43e808b06063b3c1598b27043a2ad2117c34d1505087618196990b4642d45918b21163a1cf4184980281f7473cca0408b95362acc03280170bf21d6443e8303045e473c07d88a1011608740458017045a0b4c8e782d904aa0b2a171cbd50e390b2e00b822d05b253d42c882cb00520b8c38d901b0e3e1fcc5ea848d0646412a171d18f26b65dd2165c017045a0b64a7a82d3059632dc29894e110de41aca6042cb9ad20b2c43788770d6234ac91387f30e3a55a442942cb8e36406c41f84af2c0d087610e82a3a92a07440138ba681172c9c8e780172d320a8c11681a11dde53bc0e88023011621bc43b82cb1a56519453a8a2f15bd) (ReplayFast.packedGroup 6 0x407675481c90cce31c42e1901e998f22cc2cc82fb203a3aa432e88d50392331c197901f8dd2526c6d5501d916616644d787d91205405645c83c4a01b1acc43d5009b2361d3c51b8b8e9ff333b47f6c6771c213f96c4c88ea8b371b9c375886f0d5a1aac3f487dd07e6003c2cd41b783d206da7e0c1c504591736797989b0b99382eb179017084261dc70596469f4b0ba4210911f16cd3e7e09783ba9f2709e41dd4f8d8c9e249a3fac7f523d93e2e0818b8e9f0f160c9ab4c398f6a4e0a2caca770b2a2a420a2c693095630e40a24f7f8c9231ea338cbf10ce13df61a5835714ed3d6e2429044919719244654f4fb1ea50b46c6408b9e8628640454f43941a318c36288c109325fba79fc6490ee1346629c935a919b109468c44bb8ec212ec5dc88cc9e4f21fc2fc8e689e470cd44f94c238f6638648a7919718453c763278f1c9e3f4f7cb6f4ca78bfe329a78bc38520093c0e45c80fd16d93bc62be8eed89564a7a766c5610ab618e2764cbd514de1c7275cc09111721644a314a9b8c622a6a75ac0a50272024454d96809d670bccca44eaf91022d542f94e9783725d22053c88116aa57fc2f680a9014e08925aac88110ea2d545ab4e8d8a6a15ca741c4d509ae22047594e718d0248ca72fc2f106b22d6a726ce4d02a60022726d80b02a6040a0d7c923278e06bc3664e3d915e31a2718c13b02d138be3a9817a9c4f221c63293a4982b0d3c17492509013202460a4e2385d20d3c1f38f1718cd386e8be8e9b2151384e3ab82dd1c13522c42b4e01884247f26fdc67d27ad37de036843e9bc3371c3724bb3915e2eca559cab305fd37667cc8a609ba717fc9f042bf857e4502274c36900261a9c63b84e920624e2a5cdcb9b10c2378a6e3c1a112c937162ff901e9b7717e476d4dab8d5629826d4cbb32a8e52ca4bdc97b19e112462fc887f1772511476784c70921368e2ff88aa9b372184378834099ff069c67f89b09b2f1974bd84d938aa20a3c4974d89a6060cba3dcc73d0f7206ac848402d8afa186c30c8bd701d200b427b4d6f9f820704b384d6d8ca6355e03589dc9a9f017cb954d4b9116295463186512d5631ba6a2d3a727a2248c94b925511d534fe9269883170d34de2128eb49a4f1ffc68fc42311d50d861b08b5118ca2da23b8cc290ee249ea682c2ef00ce0c4a67fc85f10c60e22675c97103c9338e35886b32f2933868e683ca998721bc0428c710dc612d42598cc30051104e439886f0376104a66fc53b0fd9331619b91a89987555c03d4cb782b65602655c0ed2e55327e872807a993b3eac30688c0993359c443d4bc386922f0a517c307145d182e035860a92f70d5c4bd44118b9e104263fc6931b8d31d62c89136910b2214a3445b9801a16e25f6d4652d71138e00684e2975b1cdc5d6408da22a02325b8c59716e1246e07c891a8e4f1c9c5f64c3196ae5e5a098c2fd02612f262c88bc8976f203ca974baf85f65cea09cd115027116762ce9430820f384c5c740f3a10a0c0a007c0f3001d03b6076800e81f303e4007407780ee003a03dc07b001d016602c800e80a30144007404d809a003a02bc057001d00e601c800e8017002c08341038016040a057c00b015d00260048102815b002405640b3801202ca5a3d56f15512c5e8e68fe496232d4c444873715492b762be8647094e38ca367c371162119e633c80a120fd1a8603f87c70d421b3a2cfccfb0b3e2b72564caf525e62bb2350c7cf164e1f3c03f8a2b0d4203d43d0994f0ebe58dc4608a6b13be2bc45418b0f175e49ea538cb8f1c7d28ae350875f0f8e282403f87c70d9d280e58f89e396ba2c024d4c05f24f51a8635087cf0f8e42ac3e787c70d4201fc07a87a1003626a4476807f239a3f84892887f0bf23e0436d919d159526a6ca78a9d11d623048618a6b13360ba41a58b9b163d1b3e5918fe1204d1a863e391cd01ea01fc08587cf0f422c9c55a8a9d2be22c8c5878b1f0ff210b421786a10c9a1b3c492917f16c11b3e15e83e523e51a8621688c11ce223a4536856d2312290488e89248b3f4b4c56d4569829e04d222cd353015d035604285ff01a910466b097d4833f3e2c53d8357152904c60e0819e81ff3dfc51540f581fe1aa407a87d1266a22dc03f87c702624b14965413185f622dc354825103823b84b4e8d2a81ff03d417d87d1266a22dc3e987c706ea0cac3909257077d03d603f91cd0fa21f1c07f80890262649c1ba8be710f20cc43708f810bf203d2098c7c72fe503fe07f87cf00fe1f1c3d084592fda10443af8130882324049e98411114d11663e787c714061f445f3837508b20b9c07f87cf00fe1f1c3d0859f0e4a1d7c36e833100be653c4608a6b153a286c4ef994f15e216bc93d885f0ad1167e5f383751156653c4608a6b01ea126c2fe859f2be2017c19881a115062a74a6b899b12ee0d5c10280b70681116607f87cf00fe1f443e387a10d526424208919b08b22f9c195805f1406167eca788c114d6286c4ef8af12be216bc93d885f0d4215a64f18b170ff2378a22cd90908b210461ba97ed02636094098841131aa192458b903b15911046af08af4826323044758a6b14e242344cd891d2e2e1fe45678a51154103fe03f87c710fe03d67f097a681a711e4618847280ff1f4c8e6808f00aa01fc06980a5176e1644af7808901fe1b842e3886d1136)) (q (ReplayFast.packedGroup 6 0x19245794a758c26416c0be979886bf09bcabc818086bb12d45d3429f9daa29d2117c37f1ee502f61ae829f131a0f541af8adf017a2c742618e7f06962a743b08dc5045d130e0d081ad20da2a7205ec35f053e2b7c47d835d134a26341ea875b1b8a41245418b011d82109c04e834d23963d4c5fb8d7b230a05f44cf81a1129a2764836929509862a74486801312aa636405e4a63884e44021afcc6306be34d459148ef805603aa1afc29f15be318c1ea88bd118a504429487a106ba168c4c682eb06be2c7c58e8b231e1644b4a218b210ebe1aa410e86e51602068418a811d16ba43c21afc35f06b912461a6902a86bf21f463194110f4226341ea8b1d0ea21a9c37290a703422a0c1a68e7e86bb263463183d5071e0d74052835f15e2124458e88ef0d4e2c8c785941116421e8452cc8b50436630cc4448ef91f62c744e183811d1512461af8c631a6a2c8c47d8c631a6a2c8c35d835d014a0f5424886af300d12461ae80a518c634d424886bb10fa0f541c79411300e1e8440788b51c363b0a248c75516450d7e14f8ade86bb318c45e994f1c190a7e4d28c6305d62d9c20f8d590f42472cb3d823506ba0d7c35d980511de0a7c2488af5014a1a4c8d68aee8923107c4d28c6316ce0d7c35d9805092222d417585912772428a248c2eb18c635645b387a1134a107c8e5823506ba0d7c35d9805053e59ec21e84910d7626341758307071e298c8da8a5889230d741c784912a610a7e20f843d117a0e3c43e87550d5e203c8be8fe70f32441424687812f06009c8a5829f05be653c24884d891df318c1ea85a324fe2c3c052860f916a1abc842435f98c62d9c17589a5083e44046ac85292cf6044c4c6834912562fdc8e5896902fa608c0d9435d98c635644d2841f2cf6044c5b3852923960bac880898d07aa0d7401e892b124e248c4b48983127e25445918b690c1e39fc1af80731efe169c075802b031227ca307c17d036635640898307071e07dcc0a92f522ca00ac3ff80eb0c1e23ba1aec311062a0d740be8b2312562da484b506da56a1d841bf82dd0bfe41b28dac693235b184c4f944838eae4d1a0c0c6c1030112062408482a33b193c6334d0b917253d431291af23223252310c7610c42342a8cdcf9514c146661e78c66a31f4f7c1e1518daa9e22e4acf8dd50c81462e3a7817aa3071d5c0bd51738d5222d489f9888a2df35bc80e93f6a2c7239498a9161811231c26d4c8af1b51456e34c82f71275425e4b481b29fef425cae74c23916e564c46e4117aa9e04cc09796010a165caa05fc117023602fa47ac07b0b911c7e00686b70abd08363d88c2283230a048cc4011916a1aa4c44871f0022240432e81a3104a238a008c6a9116a6224c608dc10b221c7c008887d278221fc281892d032200a4a7a8bc90b8e0834390958683232b2c0e281c928863fda008c59110f60644b8c81a30b92240400888a48e3f17e447a86a9116a6224c6085091b8213642ff8acb0a061644106913f28862ad40e481c10e3d44fe0dd81c50e3f00a4bdf9586841b1aa445a9889318214246e08f9b25b23b0c411887d0ea2270c38f9741041a0e1247ac6a9116a6224c6085030b222404449865d309621ec47186751f36486c47a8ec2a26f22c4aa793df0c8251445d24d538f7e354cb264b1b963a4eac33b993d163544ae20280d30652080c018956aa23f1aa403f99012229445eb318794995752446555115814a22d4aa78bd0a1eb22dcba850ef896629c22c9c5930b8e17140428b6f2a4511d63a88474a1cf021c81850dd8d5e105286dd3ff00ba39ac1c250cd8bf239ac79399528b9b163c2fc887f2a9617cc0ad85cc978b2f1450c50c59df2208a860c07b0b8d42fe17d80ff04a22e2c3f5455f8f2e1e742af850c85570ef47b88d2b05561c6a2ebc5d7163d026e1bc8f72812f026c04b8b6282e323dc1ba840508e211e40a7845502e142ee01a8bfca16f5f142ed43198632436a856c6a7235142ae530832aa14f0e046d150a590ee1acc3588a613195427e1c090dc9a33163c2fc8e931a3217226e7c87516ae1c6438d84d72e4925ce4b98dcea1331ac43598a60a12b075cca3508d9d7a5182844c583069a0ba49ab50119d524c9413f899692c70dec2ff94f312c5287e57190171739086e3a89010832f361400d4059a8a6024456580a50c8a1d6402c819700ca1a9c2718d071e9a39bc43f819700ca1a9c98787591a0e00dcafb94a110ca42b4af4820b0c76215c3ed9942832f1d642cb887f0d5e5fd44078d072bee574c01b4059917a1914a29821b01222b2c2138b232166514c0488acb084e02943ac85970c8a21fc35797f5116a332cafb863d0c72636c284850300b200dc0cb8c032f01086e0528759002e21fc1bc911531ea2404c98821b2bee287c9bc86af2606332a6c2c87f0d5e332c98184650a1613546c2993ea10b203c3cb507f80fa5caa5d2cba512d618f4320855d006d2e9607e8ba4a0a31fdc9a0503f87ca44ac8d04e2b8e6e291c71540d3880a034c1945037884640da81ecdfb207324bc92a916ea06324140e491830b920cac2599302920b0cb44828330a05b160c970502b80e60004c5850279172024443e859110f5407e82286e70dc6063441b8e3a920b21dc4829302a03b3aa4205901c9b571ab46d5501d8cce3aa463881c9203a0cbc43b95092605) (q (ReplayFast.packedGroup 6 0x438484095ef010a313c65c457590ce21b443588690f9a2934761948b04e62164b628856878321f4052886710da21ac434960b089a29a4af980f70c822e940979080836706cc43f887d014a168c4368e8907822c9c58f8b1d21722c843958c1b229e15d450c842120aa0dd456f43c19c0a06cc43f887d014a219c4358b05160e2c0c58698930e56174433a8deb143251c447583c12a39174643e887f0ba10f063b092b515360dfc16e8dc50782005c6864e05836621f4b1e41b390fa0294433886b10d202ac181865d0366224c91b90e11c0a19043eb93228c6318c495a837f05ba204c1e051739f6a0034971463590da21ac8b981c50376525c31a80292f0e5caa8f5c75b0fd20f2a55bca612e06219c43688691a565a749a144f1956e47945708a9f09e22cc250fcab91542287c59c51e387de087a8efc7410e9a2a7a8edd8051cc947563b288a6a3a3517460e51cb8d621acca4844bd918260843da84bca3830fbc9d0518ba606462a8dac16d0152035a8d6ce4d0be54366b1280d6808b26941788b6b1c2e109c72c921324a215447f5802f008a010c4c189f31d820e7c13190d8a20b0574a24419383263bf435581cc81a710140699129220a21cc9ee518b9dfa0caa8c2c8c5247648ba8b2c4050b56062ca66512f872e0e7c088813ea20b11e413f9128a08f23e48b8874f187a411c5d3510186f61d4443e8cf500ba503448050a3a462222a84bc1c706e20b743ae9333046608ac84295d92ed6005c0658cd8a10b0dc43ae81c705ba08cc999840317be1aacadf8efd002d41b643a902b8d5a1aac47a4cd785e6335a7f4d54f2f7e5caa7c6c251049203e4077850100513dfe0188d2a9ee702ac5924f539d42155442d4e8b8d5e1c64c0998eb1a75386e2cf8091244d362677794950f2d339e373848517b932de3da8b1c99673c4c4f48c2918c649fc9b4923b243a52ba5d4cadf1d9e2c8a58cc6511fd12bfe02785f919cd2bee0158c5294eb21d4a1f4a63a03a172c25a84b3238636224d8cdab0b9526061fa886710da3de45d488de92cf003c014492d8e822232477d67928311dce47d90048c2712cc8b745ef8f8e24d4357880f0f2e3b0c3cc88670a5a52a47f345a78afa38ca250d0af269e1f3c37188af318214b4b7c8ea92e350afe15f887d0d5e1f3c37190af115e014c2f79420857f1f3c85788af0d5e292c3cb881b26ea21f435782be89231abc26a87230bda32dc2f9442991d623a40a48b610cfe19ec57f42c3a65a0b0a1cec6a932290c56981870485470dc466d426584ca193c326892a84cb231446083e30f7e24aa0d9cbbd1259062643e8139120263d2075c37f11f60b743b08c411d3a08cc0c682a280e7142c5c7404790fa1a9c946821b0dce1e840d08a2e80831314659402b8312263463183d5118a00ac1a784a08057318ca0883d5118a14a4020826f134a0bac4888957288607dc1af89f300e600ac000817d072e0e7421580ea80570104631941104de0f5446285291256260c49389671222255c4d282eb0366362cbe9804701d600ac0a08f52831302f459240738082318ca08826f07aa23142948a751f1901868c591832a162cba020c18118c60f5446294110a522634175831500c21aec08e807325f201044d289f3084e1dcc8e5407398c60bac4d28a628083263417583d5062a318c462811d282239fc4d285a7008206241329101073a050430980eb12aa24fc03941898082169c08e8529122225040394061931a0bac1ea831518c6231408e8e7f00c2169c020818900e70d34039418998c60f5446294110a522694175893d12822544488826522020e74215861301d501864c682eb07aa0c5463188c5023a50442948e7f017a27cc0c4836700c22cbc8fd93f883130bac6319411300a1db44c683d5062a39fc05e830703125294597418998c60f54462811d282214a44d282eb196a26c4488892b12ae25044c1902b2fa619244774181817a26944c68c6307aa0baca0888c51e1644b429481890b4610a432781811cfe0c54488892b1282260c81583671649060621489a518c60f54785912d118a5044294864f1256260c745861312d20bac4f99823030110a61839349092210a463194110f6a0f54462912d1e1626944c0497d8d526222248c38f060e22f463180bd104e50443d087b507aa23140c485a30a5244b478589a5131a0bac58c92ed165e5a3c3548e2f0dca068473f8315023a24444958941130612420c4cc63017a3dfc57d912f12fa25449d28e1b07aa2314a0889a5131a0bacc118f7303120c527bfce1b18c650443da912d07aa3c2c46289a50852608c4c0cf7302265e64745817d24ea26027b9cc6328221ed41ea88c50a5244b478589a505d62444495835f12ae25a44c189f303663a2c023817d2fb123be63193a507aa2314a0889a505d6169c03389f301d60504477442998c60f5446294110a5244b478589a5131a0bac73f831506ce0474488892b12ae25044c1902b0313169c03389f311de10a42158189319923be8e5967b11de062270dcc6307aa02f446294110a5244b478589a5131a0bac304927f0c9e5674488892b124e25044c1982314ea39fc18a8367205529d663183d5118a193ca088529134a0bac53a8e1a9ea745948e54e8b87aa0bac1cc97990526459270dc35f13e5383657c87b515e52fde3498b0295df) (ReplayFast.packedGroup 6 0xb3645c82cd323613545c7438781fa10cc0ae8c591172561c20985910b7e170c317817b0f0238bc00c83872f491e062c888b901fa561c62c85c30c5e16fc32f942b27c228ec53887012d1118be0198cef2bc61aac58944138cb622e498681c9266e37cc2e18dab1c5e1b9a063c8b5018e4cd412493df20c10ede439887119550ed63d987b112450e9ea2c8a3c84af3f8cc458aa681db135c26a886f01da298404489810382247c69786e900621c2c8e68131076a60ca076c4d709aa219c439887110de095c1d38a070ea21d4c07696250bd240c42e4838d096a1b7c5f440ed89aa095c1d3887310e25cac1db80ed0b96049c317810481db095c26b84d5096a03b43c043a790e621c4a4881552e55095e26b887310e221bc0e09567123e0cbc5319239068e00c40ac815d086e0f1c1d396231dca1e042fd973d0b96095c209838c84af1264439973d0046130420d886f04ae1e24c8690710dca1c945938a1f112e2a3250fc8891e96296c4e484e711d620a4591498190de29842e0891f02b20574772491f806e29bc15381308f0300a40e4887310e221bc197968d14c609dc14283cb31121c0c3c088ba912f135c26a80b510e202242e385e901da0e34ab340ed90ce21cc438886f2e560494076832f0dbe281a43fc8b90b222e9243ec1c1232518c695793a71245177e19c85da85c321fc0d98fe105c26102261ce3715bd0b8643f8b0105c22c9c44b8a690986132e2ff8a82898706cc48f8a1f0b06432c4c082e910fe3f8426584c30142027c7a08933121a1a7c2648e808987260443f81b31fc2247c70c889710fa130c1a58b21153a18c481444c3930221fc0d98fe1123e0ba450f85831c32130c170887d0bbe1aec349963d13e64ad44cc8619acd60d022efc87f03663f8417485831c3213242ef89e918c626344f789f31182231481f861916ba14741f392f8898729a448f88971302287c2c182e903660b8443e886710d621a43228b210b8e171454180850932130c58e86a121ca12d42af807b14ef091c01444c38d761a4cb1e893b256a130c50590f3153929a648f8981143e0ba40d9887f1fc202741a685830bb24b4c4f489f113e626843778340923f21f458f48979302287c0d982e110fe21f4ca78b1f1fc2225c57896a513d232a43b848978b0602d448f8603112e4ad45644a1f83662c3a4c0c87d156a260482f81b310fe4a824c0c1b310fe3f8447488fb06ea06cc43f8fe110fa219c43688690fe642e4bcd88ed07de1134c7b841b10a2380c23981290e4201342808fb685c302ac43f81b31fc221f41708e1e921f243c4ab42e1930223dc05581b310fe21f44338869143e1fcc85a953d1fde29a433483f500a62e0c7b0843128c2430c170812d164611e43fc838116162c12534c87f03665c42527d02f0ebe19c24c0c8f70836109c4c08aca943f21fc0d9907c91372fdc5824635956218d453b489997e62dd45cd426784ce59fa102c1df00260d5c4ef8977143608141038ee704ce232a44bca9714fa2bb431ac7390c69225659680ab1661224e2558bef0d8a09bcbdb47dd943e2ca231ac4c903be02741ab8e791c9627c443092348ba32c346d28ab08aeb42d42cf43c1856654a4238428396363eea0d1c65d2e3653a40d141b390fa0294433886d10d206cc1e083030aea17443d087dd050a09e41418b270c6a0ca4197889906ea33bc2598ab68c6b42d4433886d0c6a0f0ca834635956a037c31a8cd3159518d685a886710da358a2e8c575078206cc433886d10d262240e4827505021744371875b216a358cb4145d18aea06cc4349889038a0a0413a81c910ce21b42e883c32d01174643e80a5036612cc2ba8869311207140df81c927be5a022bac3c1036621f4052886710d621a4a7a85d10c6a62242ba944f2ba212d425980290e425efc07b80f10b8e06ec565889311362af4c9193bf08763cda31ac1b30782174443e80a529ea0c0c43387a10c6a574425a802901ee2b2c21380df10fa2c9cb568c168c6b06cc1e085d110fe21f405294f510ce21b44358869248217144498897113617fc37395df20d619d47cd864123a600dc298850f02ba05440c8800d179611cc5f545d190fa0294a7a886710d6174431a86412ba214c4bae463590fe21f405294f510ce21ac4349323112e226c99986352bde49045c4804d2ac23ec431c463590da12d437093308ba321f4052886710d262240e08575289e574425997bf079515d64358869278a1b8a1e0c1b310fe21f4052886710da21ac434807f12fa0f04a7a89f92522558428180290aea02240e08fe92f7e525cac3457590fe21f405281b310d601fc43483c129ea4a4443395610a0627e44be86350052072cb40955501ee4f6c1e843c1836601fc4be886710da07140e48275037e0a045c0918f2d0106ce43f887d014a219c436886b10d238140d983c11022137c2ba80270f9a15cc2e895612ebe1e74bc58acb318252dc13b8273112a006400d8c9b065e4cf45278a60912b1d8442e88950455174670281b3078254143f9886710da1e442e880fd30211746b7283c08aeb38140d983c12a0a21f4052886710da53d4c0485030f2242040149747232a5e721e0c1b31c0a21fc43e80a510ce21ac43483c10aea53d42e895610c721e548b98c748ba321a40d98e050aea57cc43e80a529ea0f04565842710ce))))) (q (q (q (ReplayFast.packedGroup 6 0x25f258dc6a919c12c4e9ad86650b8d2c2e17e900c95930ddcad74ac194c2171a55ec6af15492ade04390e72ace59c2552c8190f3d2a6e01a80311b992a363468c9494e741240278c6111ee0e12534c8d52ff22dba143c8e3050e3aa251ec03510f650149f44973833e2c8c8198a8315be2a74009897294772a0c580809d1f9123be43c88ee932f32ec4728ea905b6265a39fca3b0e7e29ca51dcaa50e5a2cd250fc4d5202524160438377038e2412502d31f174e55fc2b949f981260d124c0c86b112e59c21c5c4b50715247e17092d1002e2094b0a474b953a1d2c591491b8e722c7a464c27f1f81225e0f491ce91231a9c170901e904b071c4c88379185a1704482478d811236acc3f80288a37209437443a782b6351a199c72f06661fe476e88e886671cbc6d683331a12289a199c72f074e30840a48b610ff23eacb6d851b14d6286c6488d770666222228dc8c31182047c131851b12490e9e34d87f91eca4cb414983a730011e263fc8a5b14824cb44174781a7be4632317c6a7311118963f990932169125635586ad1df911b617092e887171f6c37541a983520f94755438783720a8a13cd05514a906ce08f90f0833b367c901408f9606027464b40618b2222e401880fd011e01840068387033a0bec5e5815d18b2561c32186450cba0fdc24a906110f609d41708707068e0e2a0cec38700c2003407e85911172067432e904b18b2463427f95850c5e54943f088e2833b0e1c0ce8061001a023c07e8031117209e4236867502ba2f2c43b81b28a1f191408b8b26836706ccc3191b107da23a441f81ef0eaa312a236c8b9006203f41c38279082606cc0ce808f00c20034019859118b2190cb6f86450cbe3a1424a8c9908da2c9c28785ff02ee057c20d88eb2c521fcc85a87551f21143ec0285910b92017c56f88c9156911b605785ff059a3d1c48091333075104e2c895f72dbe552a13cc279070f01842c888b91122142c35a904b29ea0924baf8285240d09e6047819d164a5b1c07e82790cea2c9c62c864523b509e6b0b9805164a5b1c47698991e9608561ef8ade833b0184006808f01fa00c42c888b908663c0c0ce8bcb10ee21b410a8c592b0e5b7c322865d0cb60fc4b06827904e60e1c0b6814d147617dc23684710c0a23ec44e8323082511b61a3846d07160dfc4518ba708273634b1e438b964e045c5358c911ef50e1e2198f03011e22e407e821518b2196cb068eef2b0e09cc0ce865d006616443218e8507e21914030800d00622f2c173815f2b7611bc0498347059a28ec450801711fa0e2c8c1822d03aa0e1c8518b44870f045c535899b06810b3606480c30b9108560ce84331e06018400680fd0b2222e40a882152096463427f85cb0b8a18bca94960d004609cc9f080d108dd085634388b900c200340ce81510cea10cc07e8031179621b417388771e06023c019838f0c8a1974a7a865b07e2583413c82732b7611bc1668215280a08641bf88fd0ae64d92166c64511420d1c21e860506fa4dbc4458a5518c6263408b8b3f15825994598948f2c561eb491f421582a211bc1a386750062164410a82cd11fa3bac68991830b924dbc02f888b14aa318c4c681171dee2b02166d47311f632fa10ac033042a0b3447d963c859b23f40bd942284fb54046ff419d8866018407e85911172142c82594c129ea0924b064117b00a2302030c061117203f408b9587049231645c791af08663dfc992819d10d25f220cec0fd022e316432e88b9171e561c8d78433033a23fc03082491efe09f499285910c86023c43d86af0f1a05ec42a963c833b03f408b8c590cba22e4ac38b8f235e10cc03082491efe0fdc0ac86450b2206cc88d972b00be2c9c56f8c451569045e0308b8f0b2222e40ae815b0c4a045c8254061971e03f4019859111722c4c0ae90151236067403081b310f501862c888b9171e00cc589815d0c4a03f480a891b033a0654ae88caf0d0e19d42e5887b18d61fcc16684d91106018438e42cd878e023c07e8f03140a021c5939805118629ac648946b30b9018633a80610eae5612030c7250b2203f445c95d10b96017c1e3808f04ae1dac16683f530da01845358387110e294c20998071661104e6c5869515820ba47fb4387968a362c59740618e4a32440309126859b095c387859111da5c34c3740618e4a263c6488317111e0182047c0fd0066164445c8387059a023c5c78781235e405443494f52b0e412c0ad81170a1e246c298818f3111045e45c80fd077e46bc28183d1022e00a2047c8b90826023c5c089f9049253d2209c4b30d5600341c382cd01fa00c445c8bcb05f6104c3179586882722e46778e2f082518be00680310b2222e4a7a82552096172c90384ff2a4a04bca948418870f03f40188591117206cc510838729ea561c825815d0c5e172c3c084ff0a1600a412a812f240d1e065108a71123518be2c888b9096629c4ae84387836603f42c888b9070e12cc5c78a712e3a46ba1c3c591117206cc51080fd070e46bc43b82fb19de1d7c209c0bb0dd20a147c9438781fa164420d815d18b218bc3a8875b2c365a24b1742cd917203f40ae95870b220e1c3c0862f02f616440ae88b901fa561c1c387810c5e38bc2e4843318b2104c0ac814f059a596c3024781917203f40ae958702b21644a27971d0966023c5c795572e55) (ReplayFast.packedGroup 6 0x318c4d2909d0b22107c33a89d6808f0b8456f8011117a240404880c70b2222e40838b1f0eaa059455a82e908ce337c023806488cf2ad400888bd12021d5456f82e1153a119c946889088cf10845ce8b1c820f2b7c21082e1002222f448080912c1e031e2c88061117219d4aaa95052236009c3e697b91292041c06393df0c8a2ad48d78d59083629ac4cd8d7f188a024c6a7401185c219d4008859d16423f842338acb0e4e0242233c38f26c62b7c008859d16423f8423382e10c7e2a7474e8ab5069202f43078999014a3ef451d463f802216745908adf079e3f8423382e106a2183c58f89b51d3e0acc4cc863f10a9183e1c788b50d5e45f474d81d5215240cc30789990c7f1e84a37459d9fc2004456f84210b3a2ad40b2974a8b3b2b7c210859d0022119c170830713fe453c58f88a7194e0e12317c6ab27be5e3a2cecfe100220b843b6859d014a3ad460498e50c0516767f08adf0b3a2b2c20f801105c21db423388a711d6453c3f9883f163e45c4c6f86a7201e2a022cecfe100220b843b6846715be19d445c80910b220184210862f006a18fc475914f107e2c7c9468c371442167478f463f8eda2054b14462f95be108401b82d318063a82008c0110eda42d43c49226800f001c675401196421e245658adf1fc236bc82f863f00fe086c008862e8c7f19d43c48fe115be2b2c45e8daf0fe6417c357846705c21c6c31f88b51d151fd67f088b50cea47a2312d8fd28b642a4312463f916a0094afa85030c7e554482547898f12119c56f82e10cea3f8445c80911646164445285ff0fea2c84aaa911b129219142de95e3163a13844608b1f14d61abc4cd8c1d14751fd67218b228f13119c33a87a116461e943da8b21163a1aa437286e30f1200467f086a9116a0044c6147899fc2157e17080910b22041c71f446795be119c2af8755163e0b8433a8fe1012260e4393c0610b2222e4aaa911b2a0a1f3412497b9020e1e648c7948b31c1157e580872505c222f433a8b230abe2c7c7f0963d01221d7c2c88a9d0fea2c8471f8a2b020d157e3ac8751153a2c741b18ab51fc20bec3a887590122409c2c88f6b2132429445185c888cf2b7c33a8acb079e3f840c1841f0eaa1d643a88b23153a2c741a88e04880f0b743ab8f530e310a1e1b995128337572458f417b82f6066c115c4051ffa54f471e82fb00e608acb108ea904923c94aa084570102345a115c2fb1ffa1f3c5b787d51f9e0224382845725064ff49a2417baa7a2c940cd83f500e63ff471e88af02f6199c754866511aa092482f88eb08363354792960d2c363e2a0bdce3d03360fd4039953d2c42062c3d08b0f02f62c8a039c8af0b2219742d580f7236e01cc43f417b9c7a3ff4115953d110e2ad452a898d0ec605ec00b88af15060d9c2af84070e4e042c0348d7b16de16ac75482d715960924143846383423322203c40708ce118c9e14727910e29545068a5b148254d458f87f90f1232a4416867d163a15b449787271245157e4438a55141a2c7c58e8cf1153905ee71e8b231c7a06542af8b1f195254f471e8fe1163a05ec6cb455f963e08ac3fc86bb2a7a57246bc8b24845754f471e8e78833738f4bf841958b1e3ff42fd8a691626066c75486650cba23640ca858f115e0924baf8f610abe52a42838bcb1c5a5d9443690c483373ff42c78a692a7a58840cad68106fa163c5898ffd2a7a22bc76588e30b8a171c2338c3d095e12d4296807b0f3a63040ca819b045621ec44087629d970df42c78b131dba3ff4a9e88af0cce3aa4332871f11b20b5c77285c300f6134476580370d1a5a4c7b69779295203042fa4ecb8152394c0ae91bb0bea220407a44d189a23b2a772c2d706fa163c87d91b5020a3b9425984870f3a63048dd88810ec652dc1154ee5ac4a157cb95824310da00dc7da85f096271aa435a86b700f62c4c47a4edd915e19745e48fcd0b56140c61e4ec3880a012c4714e798e4a61446cbd53d115e1aa43e790af0dc612d42598c3d1b2e157c0c582751d5116a62d48888901b1994754865d11665494a86880c8e3f1994754865d115e091c38f4c3b86ca30ea725c1f5296e204c3cb4c3b8e8606b461d41538296054c06d4a43a11a237a0eec1ad05d20d2c1878a43131a1f040ee4e2f916e009c16d82490e3e5b32702c7b505824a3a6f9c8b705c2446c89298f69ac71ff45b04d0d915e02ac47b8375080a034ca59812d28c1305e9938c171d25337e17083831b45138e9c6892e81eb1234686408d86ea23ec47b875f038e58dc00b823331e20b5c61690ad011a337a04dc2e10ebe138c1bc81c70136358c00b80cf2202505cadf8331260663cc3738285096203d43f64dc5978623ac6c9c1d50fe652826c5ca4b28e91b5635586ad10ea21bc3f486d52f0e003c2e59325077d358e0e3875f06f247e4c774d1385423a82214c925085134362689116949f35045274ce1b27e2e3a669c2fb2451177e4318bf319da177a64dc6a723461b922f7c74f0bdd31666c9892285531f648234237847208dc1544c4b8cea18ec7f04c1b91ee400260bd96522f12fdecad917897df14e45f5d1530b992e5655b807b0d562e5255bc5ff06f62ada4b1c01912c52f2e903868c974b1a34cac41418282186a5cdc0871d5223645644b3face2172a2ddc5bb2ce10e4e2c7839283a7009c0e9497d80fe)) (q (ReplayFast.packedGroup 6 0x63cc1ba8a9d0e9607645418205287a1d4410d839d09324a746ca88510982017c27041d986ea192446087b5163a385459086a90f4223141e385a303b217f44f18b1f0ea2086ca16839d23164a7425896be83b30b8445593ff1406168c0528b0f0afa2c7ca29882720be23a433d81d913c229b493d93a30b5a230446288eb0f7a046c213835f252e48bc176869f126d07662d180a5161e514c2be8b1f104e417c474867b0ebe2a7439882e11482287488e81d90b5e11744ef87a10f4a1eec5358b2111d6231494b86a908360f1c21381ff159617f445b8ee12cd62d5c37d84c109e5076658f87310ebe2a74413905f143a0764520911d0b46029458794530afa23a433d867d11d60d7c2d689df14d648ec462811b124a10b45b0435f8ebe2a7424e84a7008e2ad40da8a6b118a4a5c08d87f4840b168c0528b0f0afa192473b8b1d163e1cc4541843d104e417c5ae8b0103fe277c3d185af176202341028a9c83ff2a0c58f8b5d1602209c82f857d0c9239dc58e873105c229ac9b4927f1c2a48ec81488eb0f7a0f1c590841b10061aa42d789db13c227945f98c77132a109c56588b71dc22d5c9628e3f156a0b9c4b283e703fe0d7c49d41ff963e2a0c0098f7d29ae07fc37d48038c9201b403587f5884e46123d1c2e118da2a7477f820515051e2699d802324f91ce69f092e28e4f04a40bb46d3a16a33ea30aca2312761854828463f81f20efa317c2e10fe633cc85a46259c6e2baa267c57d00260d4c30582f10c4a25e43178dfb099d18be33d8e16899f15f45b0892f12664f1c4e08be30d2e26f4267806309c1189633b92c68c432fbc866421d8eb20872307c693178a378a270cc2b0b61137e2868798854b0a94c69446b98be5b848244401ac8a222a17ec2fd271d0c8e3ed98d680cb01947f080911596015450a806500aa00447f080a5012205945658eb511f60b84636801a80cb0154590801105c201941ba832311f63a743b99427153a314458f8675163a20047318a131fc10c8e0328055002222f433a8fe1224a0c8c23584e10802137c4399303096657bc6778b8918e9137e20084e106ea0b8423588ab2666247cc9383cb0c1e29842df85c119de2e24771863b2d7600cc01884df03de32fa307c37510a20cb499286e1248110061ba88771b562144adf84010db23ce2270c2e111720bec1f797fb1b562142235c2e10ea2060c45c8f750da65fea191c05508d501967f080551642004417080651d9e2c8c19188b920ae2b2a191c01100ca0dfc02a82e11d9e0c8c3af92d1002e3d14a7a90b50b2219d465c98792a0d01962c88ab500aa2c8400882e10cea2a7400d8acb11721384847855f163a019447d90010e8a3ea45cf8a6d022e1914acf95de8abf423c17086a70ea245ea270ca9d00362b2c00880550b2222e459082e10cea2c7c40081df11d6106c2708b1d1442157c64c8b8f09664114307838111464f92307c67500aa2c842c88a9d00362b2c45c8b1f1002077c2708b1d11d6106c1708a210abe32645c784b3208a1d6c591869b136617fc39c86f71432318c76895de8abf22e443b862e89c31a6c6f5872d236511ae0328b1c80ab0b8433a8fe1116a01542c8846b00fe25f4354855f1b82630443d8acb0a064c0c89f801a80ab00447f080a501222b2c02a813900360b8476740559fc2024405286af116a138430780550ea26272307cfe101222b2c2708ab51646029435782e1117a2c74b408d350eb229944d18b6b0c1e1fcc312871a8c1f3f84052875901222b2c1ea86af05c22dac3fa87f330f51386591867500223f840488acb117a1384981911f163a1ed430783c717ce230c2818a65134618848f3863a8c4319d40088fe1117a1384981911f16462c743da860f17ce02943578091159639bcafa44e1814a1abc04888b50b3a200c9bc807f0ea25134371446b963a11ac5658fe1116a004417088bd0cea164427086af10f6188431f93030a164de432d8427180634ea31fcb1d00223f8445a846b0b2213843108b230f6a2b2c17088bd156a0f54a088a6513465a043ac8b6b0fea1fcc32d8e8a8c431abc17081651d9e1d547f391bb147a1362270cacb1fc200441708675163e060c2708b2318021e8a235cfe100220b8433a80912aaa1644124846b163e138459188fb0e4d11ae45a86af21ea142c55285e708d5019659184e1163e1ed47f080110cea2c840328a9d142a2b2c45c80910b22188455a915114162e7c5118a6d20a25cbc460462186ea429488c460f963a2c8c2708b1f00220dd445e86750122188445a86af0b3a183c981872510a20ca45e8805f034215e457884ab18664242310cb1d1646138458f801106ea2c8403286951a422bc4a2b8f108c1f029409c809106ea0b8445a86af0b3a4c0c1948bd1222a063453a459dac824de2233c97f16c100460088fe0820f1e945138a6b1939031e412809a808f019c5bf401180222b7c17088bd1202011c56580c70ec2041c0b28ab5017a2664a048b6b03aa1fcc8be95a7107e2c82083c011117a24040638761008e2b2c0528cdf020e2ad405e89991475041e0638011117a24043b080a519be16440238acb15be0b8433a83790c42005ca7a9615020e22d47cc93792b0e36ccaf49712820f2c8441f8dae818f011c56582f115be107c00888bd12022a7400d8165014a2c7c74f88eb1332) (ReplayFast.packedGroup 6 0x197403988d72b99151e87285c70b8a01ec0428cc3096a1ab4aa945438ec2337a279c6af183913ae11c8b8689d33c34c8244e3982a24ba270c36b0e6e077c4448b7725cd129e1b7907688bb3b640e38d392352537437387a10a7621e443993032e6e12cc243848500be62fc00b933d31ba19047618f910fe6579c2a3845d129d125624a95be88cb0ba48c3443f805e26221eac37d1eb90e0e614885f2cde16b42d78481094e011c351869f16650d8e5298b7514aa40cc0eb804486bf11bc424847286930164170834910ea21c443c8af11932449470b8acb31ee46c21a4cadf00b20b8457898410cea01942f88c170126398218dc0370d1a17c479791910b8e17249ae896a86332d3c53841078d3619d433e867b020e38b450d895f09821bf42c4858b17550ad645b90e8855b37ec8bf892e840b607454241ff957601b454441f1af0663aa0dac33106521e24981403b80760cfa0cbd191292255d4503866d077505060a08c0524c22c120c4c7f31c3506063cb948110b1050656d8b5d15c504fe0d68964821b36243ca9253046503a617484212919031e0f881f306360ab47e840bdb17e1faa04dcca91651023601e810f01d101fe0368f3e80bb46c4c7b8b571c7d01662d1805d00b20e04046807f0ee6029203fc05d011a23ec2d1805928a63bfc04685a300fe610c58e80bd05c22c04032813f0eaa4d4418c408d964606d405e80590b46026c0468b008137024456580a50d72065a046c5a30122173c032979a80ff02f402e80590702168c04686a900ca031c591809b19522c3c58f809100fe2962063c2e1021902f602e805907020b8406380bd021b23ec84140c7818e01945908b1d027e043481a413f8b46029458f94530311043602e88fb00b20e0480240c780b2017405e88fb1dfd02f62d18b2301360602046c0590bfa01741c085a327fe3b6c052875b021a2c3a02cc05d0b4622f400b80bd156a031c09f8b0f01222b2c02c9457142a0244052837505c21abc6c28ccb31ea02343ac9931260657dc2ce40598b4604fc58780911596031c0528b23017a2ad45418141163a39dc0ff8059160201943018e2513222a7202cc0a500b236120ffc0c70b4604fc0c0ca29161d05062d1813f161e024456580c7014a017405e8ab506ea270c9ff8603011a361450a413f818e043604d8b22818f017405e8ab506ea168c54182e1104e509c0808ecf163a610c62880a5163e2a7458794530d26004c2be9739142235444ed89e1034206943df89c91eea4a2494c8acb2016275205ec0170b462a0c02e8141018e2c3c0488acb07aa02f44a58999060e168c587809128ca2b2c036843d069a3a949248e59084e3f744c581d5134631047608a9d1a4a043409f816912a6256a063c05d028223ec541806d0b460b842be927b018e276c4f2875b18da2fcc4ca82e912ca24ec0d0869120461b9c5ee85b91f39050659183071506168c04d8b0f01222b2ca3280bd133204e61a6981d084e4924075d14324c5031e00b8a8305c203ac3cd405d8b462b7c02e8ab502722a0c5d881410122031a0a0c5a3087e2c3a09cc1390bfa01741258ab515be0b8421082e906925d3c5e18b651f4a443c3608b1f163a01740c08b23156a2b7c17084211b8904e656f85a316020194abe8091137d031e6748aca80bb2b7c2d182e1117a04e40a0805d018e1d443538b23153a026c587809112022b2c67a8f4f1506339c0d08918828304e42d180a5161e026c56f8b230eb62c7c0a080170b462a0c0528b0f0afa514c35d96152cd60d4c54e891b0026182c0ff89751332271450c82071b42543c6608dfb056a0bd426292dc83ff10842be8c2918c64e8c46088c504e2453c97c41418b460294a298b0f016a5c2c0a0877113d104e656f85a30272029458f8b0f28a62c7439586931aa615f42d1973913be29ac8bf8dfb09c618c20c4cb0100ca2e5a09cc5a330862c7456f88bd027206245918a9d0136469c5878b210122361456581d980ca37720c0cadf104e168c45e8ab507be060458e984306c61cf45b487b5153a29ac507898f0d8a2404b1e88610bc261120c0cab515be209c2d188bd03b2026c587809112022b2c4e18181136e408454e8383176236920ecc5a3014a06d604d8b0e82830194b52409b8c12168c0a08adf01362ad40da8df7150506d604d8ab5028219242be835f117a209c4808adf05c263942a1409b917a209c0a089010c9215f404d8ded13c639dc58f8b931639026e45e882702822b7c324857d0b462a0c73b8b1d01362a74922857d0c9239dc58e82e10ea213a44f0899d14da543c46283e111950506324857d104e168c17081ff06ea076453589df12ee271c0a08a83040a5ce44e193ff0ea21a9c93d85ad287a180c02f8499011a34bc6ca8a9d0e9611940d083570982004c428820909d60fbc4159506828307fc0ec8a6b09c205043af8751153a2c7c0da89e289c319242be835e83ff19242be81ff06bf39dc58e41ff83fe15f4304882705c205043af8751163e278c00d85fd04962b2c28986a90d4229c445b80f509e50506324857d213e2c0403289e3190e2c7c96989bb1e821fcc80c84c123b232cc4f48b6113de05020ffcab50c9215f45418205176239dc2d7845d163a27943d087510d4e26546f041d98c9223043da8b1d1c2a2c8435487a1118a0f1c2be88270b46))) (q (q (ReplayFast.packedGroup 6 0x11a4454456185c201cc7e8831b076609247548b27116e137c1df8133005219141e38c990f261abcb388e3f1f2a00cc3c3805f1bb25e5403d85bf0ac2325443a94831d220ba4c7445618ac22c4a3c3d67116ba5caa26fc31b116e0b840398fd119321abc3c996711f2a0ecc1278249001e013407c8029006e2d3c3c3853509bd1e1e45b82e100e63f4464c86af2ce23e54026831b0492003c0148b4f049e03e401b87930766172c29984df89ba112e34485668767093c12488b700c25554a7a80370aba474cc2a83b927350c6e0398fd1116e0b8418d83a510ee63fc5c743a5916e3e549ef9014863701cc7e888b705c20c6c1d283b19f2a01341e243a5874a0c6c0398fd12ce222dc43b82fb171e1e7c24385c50bfe4f848358f9e874b0c6c03988b725ca0ec41d28b6f0cdd0e967e888b719aa1e5c99a95252a5221dc35a804d1fb10c6e1d2831b076314f42978798863701cc45b83a525ca0c6a1d2c0731fa259c445b82e10b9643bc8ac431b80e63f44b3888b705c200a418d90f529961134743866f0b950c6e03988b700523f44b3888770d523c94337844a80e722dc170807307620ecc0aa8f951be659c49ef804d001e38fc18d927108960e945b786650c56137a225d1590b950e9618d88b700e60ecc17083b11f2a37ccb3893df009a003c0aa9271074a32643578e3f2c790e9679587990c56143496f852f0b950c6e45b82e100e60ec46f98c990d5e3e549ef8b0f2ce238fc007980b009a0ecc1d2841b2a7a18a4428831b1a32112c7678f2b22b238bc3cc98270b95112e4dd8fba863754f420d87f310fe204464a828311e501ce20d88b705c201cc18d911b0b1e112c22087f320f9112e18d87eb04a21adc45b82e122362e44225862907e62c5c5c58f2b103258f2225c31b00e6094435b800d116e18ac9ce8f32863701cc45b82e108960c6c7ca86b5075e1e1c21b92710f3e1234283868d2a951e1e0398ffa8637106c18d82e12ce243d435784fd81565a521d1cc4515bd0c6e225862b05c259c45c783a300e6106c45b8b2709fa1e1c2fc843706351e1e02a88ec89fb2e3cb38807b15025cac0e9815908325102225d671074601cc587841b05c254f431484330f1e29c487a87870d221abc228952908962aac27e8c5f01621a246018ac08f1f54f431488b705c23e5435a8507075e1e7c3ce8aa510221a84b1e478780e654f421986292ce20e8c45b82e1171e29c487a83c30d221abc12487870f261e3c59f972b16ba2da468c80b096d317fc25c8f8296bb59c45a780b10bfe3c1c5404b4f8bf23dba59fcb0f08360b84bc3979500f600a456085570ac22cfc2df8b12967f0b8429f85c1162730c43444ac1992a21d4a418e9121123eea43ac57131190e8e45b82e105f63e541d183ef10a21fac0288dd8874722dc170841b074621d4b3887eb07f2300c85f43a3916e0b8417d8f95223630747208dd92e5605645609271162609241d192c8962722dc830879929c24cd2560c8b70f26418499a852f0a5a172a039c8b705c2164488d80730b2222dc3148ed70a12196ca7a86432a52092443f83c310ee607a039c8b705c2164488d8061083618ac21c927100e63534320850b21ea2a043578061182e1a3a039c8b705c2164488d8073164e53d4bdc90f5171a1abc9928fdb0c4623b403285f9278217b220cc13308312a06b3885ff21811cfe5908b1f16021a6cbeb46b98d6e1ae2399cb2701561cfc44a8b290e662a7a534c123024e3a4a52cc065302d022e396808a946742e40cd4a2ba66a647a4f5ca6b13d64a5458042159186085455a42539496094c1dd4a2993762c02513c41b20f9288e4598f3128c1286e790802894331ad43c3800f0785284e5918adf163a2ad45909147153928466d589e29147228c5194a039df234aa4ffc1ad241230ec187811b278d278e2e58a63096a1b84b8d49d78f8e1aa42c3c7970f2a522cae544418d6e4fd21cdd1c505de161a01dc03f0075097e20f92ff0882254c492825f0735011664582f1008a00047f549c79b561b648a449b190ea407425a89b0938b1d2410446c390be1b0c68049c1810e5b424dfc8e3078e573a4dac6ab2a1125f65de88d512f92656471897d99aa0924754497791021c6210cc4d511021c8c43282192f9925d6961912e92cf2204357841b0c52206426b8bff0e3207543928b78929f38243ca494b885a32b2406c3ef05f60cbc195837103991ece3d983d71e95058e20293128173199c406409982c6026405c4949ab6a17b249bcd4507c2444a1edcdb907b616c429284a512462434177907a923f4cd425a86e903820c9c59f4919899224bc94d851e919762fc94148a38b2601ea1efc167191d06161ef8bc305d206122c3c58713e521fe157913a909339649248095175520fe17492128a6f296c50e926c81c3093c1248f8d006e13f407089668a5714dc295482d805630fa415c2dd06e211c2412c00f0c61200eb388c730b390c168a183048feb1a4c4048d3e8f474fbc179833c8f374fbc0f24789823648ba3b8c69f12191d8625286c319ae24ea37ec5b12f6a01c2360c88b14a64e4c6a58b868d730c042a246a380b22c9a318c3bb077e219c30546218d12057a305c66d04a911761b8845c8c07203c42b459dace22b02039cbbd0cba01cc5c791368b171a9c66289052a9116263108c1680e7) (ReplayFast.packedGroup 6 0x17140978dd285070a0c5de40558186015402042cb85c222dc88d80730082043413fc27f07662e02141c8d91d5209241dd427f81863f846888040845336841a0943915b5015659380551a2107769698fba8187010403988b705c2163c88d80c303ba003c08641dd8b1e17e47c0802505c212cc24285cd0be617b45e480a90451043645b82828187030c45b82e10b1e446c0208073021a00a45a781dd04fe0a0e5c78def21e909fe17088b70b1e030c0868029169e01043f98f950d6a12bc28082fb09a23db49f08037015231ac64a41dd916e01347ca86b50a025f9a086c0c3116e0b842c7911b0bf201cc124810d0b8a3a4c1d88877171e121cbaf410d85c201cc2c785f9018604341fe8249004e22dc0ee91af171e2e0433741dd85c201cc2c785f9018604341fe8249004e22dc88d83ab074a19ba086c249116e0ef41dd8877171e5d7c5c0848d2359030e45b82e10b1e446c2fc804100e61dfc02d87850f0646e464c8c1d21ea0eec086802916de3cac8e6827f164e030c32281dd19c2172426a805f20d6074ca418627192a0e8c166963a83bb17e42c782e1090a17b431381d2818717e42c782e10b8a3a4c242906b0be6030c06096191151043601192e52645010603988b705c23f44b38831b0492093c1d9804110ee0bec5c783a9021a17e414187a100b600a47c084b3090a17cc2f685cd02b602141c981dd0c8a3aa424c82e1164e2f1c5dc821505a21f7453584f118a21a4cb59405b8a7a016a141c79516b214047c08028821b0c6c02083b9171e21dc17080731fa20ecc12782492ce222dc086879516b214042838029006e3e042ff84590d12057c09681290b9504d645b8994821b0c6c02083b907522e3c43b82e100e63f441d9824f2ce222dc1418037021a121409a897d16de1a242e582cb025211640af413580822e3c08684850636093c1418037026a0ee443b82e100e63f441d99671116e0cd42e585c50bfe11643938620866b01045c7810d090a0c6c1278283006e0ee443b82e100e63f441d982492ce222dc29e8335005217fc096844a821b04d4086841088971164310410d80822e3c18d878b20260924c9f84af0052093c1418037026a0ee41d482fb10ee0b840398fd1076659c445b80ab177a25f462586890596116400b815f0252171c450889d021a531470f42cb8bfe164a141c283026a01045c7831b049201cc7e89671059612142e58ea908232c9c02a984085970c6c3c5813500822e3c17d887705c201cc7e883b3116e404cc9f84af059622f45e387a105c21a242b38215108e210c53588a5133617fc51d42cb964e02ac34496a685070c6c3c5813500820ee41d48b8f05c201cc7e883b3050602ac4be87d518961a24b5384d31c3d0a0e18d878b026a01045c782fb05c201cc7e883b3116e2c9c2088e8719c2134c350828305951046593805f0f4221dc5878fb7010a112c20885d115b5112e170993f0b82178c423844a882313047898f05042904d618d804107720ea45c782fb05ce21dc17080731fa20ecc587824f049259c445b953d164e015434481dd0bfe116409a805f0b824f84012812902be00dc283879519c2130426986a11a763b3c62884110b063a0458e9835247a2c7a208cab1160a2c0c54c889b1cd904d6170804110ee22dc0398fd12ce20c6c12483b3171e0ea40ee85ff08b21a241dc824f026a172c20887950a02141c0149849006d10460398fd12ce204d42e5864505c2010443b88b7063609241d98b8f07520bec0ee85ff08b21a24a9e8b2700aa0ee4587824f0f421e2c29e8ce1005204b40af803709a61a84b458ecf18a210445588b05160629fc54c81df035a25ea208c5831c72104209ac8b700e63f44b38831b04920b841d9804110ee2e3c1d481dd0bfe1a24a9e8b2700aa0ee41738b0f049e12bc2de8e87090e12145ac80291d9e23ec09a81ef02d6431c01b8567109611c41a38b010b06104426589f1134218620eed53d05c20cd42578e8716b2077401488fb0b8e04b4452884528e50cd62e28f830a7a14bc3ca41ddaa7a0b842578e8716b200a447d92cf108a2292020c2e100e63f4418d83b3049e59c445b8f95193238fc357879309be0efc2b08a81008216742e285c726b614ccbca8c1709ba0cd46b484610d12077219ac8b705c201cc7e88c990d5e15847ca8a810636010460b84dd2ce2171cbca97871c7e17149ad853309be1e4c1d9824f2a7a1a240bb81dd8ace057c01b404180e63f4445b82e10ac2137c18d8c990d5e1e4c2fc8041015654f46258e1e808317e459382e100e63f4418d83b3116e32643578f9509be0efc1e386912ce238fc020972b1bb23f6421e833509962ac47dd8b051606209c76781dc8997027426543358bf22c9c02a8335161d01062fc8b2700aa0b840398fd106360ecc58788b719321abc7ca85611502137c34880392ce238fc04980b1026e01048e0833596022ad41748786808363e42c185d90f0e26ec4f682f3066a10842169017143a2b8439580408ac301cc45b84df077e0f1c1708fd12ce23e5418d83b3161e092432281331d5200a459385612e562d3c04989eb118907760ee8a988f0f160c9e785d88ac30c6c1278561006e0b840398fd10766092475488b709be0efc09980290a72326435796711f2a3764bca807b0b7e3f64230815f32a61a22230c2e108c2)) (q (ReplayFast.packedGroup 6 0x429c19a8ab5153a0d2c35381d5054a063407c83bb0dca41acc898bce824301843a881750d4e0cd412582e10abe59c42c78a7503da410c25a85b7114a22ac090952908ae4d52090c0610ea205d417083350496157c353858f14ea410c2db88a5096a0a9443c80d501660aaca92890081ab0cd41258175117216442af40b38156092c0ba806100321d44353833505c2073c16d889109662e3c059858f0bf2646c72890db0ad63a0ca72829f0d1a05440ab80d504a62f7a059c17500c21d441258335039e0b6c44884b301562c9c00c86a705c2450454d81d5054a07bc9ba8c9b17be20dc80c84d9006618ac059827f01aa048409583ba839f2c3c0558b2700c205d43a886a7066a092c17090a711f61dcc82483472282075455a80f995062c0404e8ddb05a1018607c8755049605d402082e1039e2c3c45c859100c2423c16a83a507523184347822927be3ae2114c17501f2073c587806105c2010412587550b2222e484782d5074a0ea4630868f01562c9c0328da317aa0cd435885b90e36577c0ea8645045223021d4c17504960cd407c82d505b616440558b270eaa010417088a1075228dc2dc80650b8a191428784f1199e29ac54a8ae5155a1d145078fa88753092c16a8335070a05d416d88a100c20b8402087550b2222e484783a5006e02ac5c793df171a23d48138d6926b50e9645c8035147a21dc35893df109d0b6e6538f1685ab05d40308bd5117216448478755049623ec16a885b1d42155450042d582ea1dcc030859111721d5412582d505b6114c22f9355006e53d476682e2839f03e40558b270eaa0cd4125817505c22c7455a8a9d05d206b41a581cf214e2b7c2108b64839f182407c80ab164e2c7419a8ab504962a740d682e900822c8434a875502ea28bc56f88fb1cd641247f08b0109961e1a07cc041039e0c0c07c90b52541073e15780f9808242d419a824b01f22c3c5098335049605d42c788b9211e073c02083030fce01842fc86ff059641ac79784132bfe3ba426a94f50f02171207cc041066a092c5908b23156a2c74bd982e901f10cd6125817505fe0bec02083351eea0fbc1ba877301f642d481388e911d619d47f0841b192a17e48c8958307750cd60298b270082059418dd0b52ffd0b4603282cd9c222c02157c041164e01948eb424b82ea092c170875906fe31840208559164e019476791d68497092c15781750eb241242fc858f05c2240425d86a722e2341c5a6930f1f0600dc259928d30620b340f481bb2b36569a166d787076d0b2e2fc858f169e2fac2e442af849600465938011308109fe10a8011045329ac4cd84c711da08a41749898849705d40278041060602ac2ba417595e2016459388b300a602ac048804105c209fc1258d5511ee0fd43148a430d4e1d442a98a3d2b5205d213fcaf100b22c9c2ac824b95be2bc402c8b27008202ac36941dd80821b4a07ccdad0d2a1854505405193762bb2020c04100a203be593807380b22bc202ac4a316c1014602a807316ae01447bb80ab008222dc1708b2315be03bc47188df0cd2498458f86af256643d40f784d5092222746c640ef80a23ddc56f842111d60ffc02a807316ae02ac17087f320be1abcaa283a9299501ce0398ccf00a23ddc56f40738082343a028c0550082024445b82e117222dbc0618051184601cc43d8a2316ae02447fd407396de014461181270f9e2e44055887901de1e141dd82af03ba03e401985650ac601ca07cc783171e010407c882283bb01040488b0f01de2dbc0288c23024e2e443c283bb03a3106c51440ef96de014461180410cd201545c880c30156024407781d125962e3c45b88cf075e18a4283879e83a303bc5c78055172201040288c230cd22dbc09381890186024445b90c7091a1e7c1d78d552b4503be5c78055172201040288c230cd22dbc093818901860b84ac480ee83130a94ad283ba81df2e3c0208051184619a402a8b9116de030c3e78053015622dc17091d501de12343b2879f114a0ebc2fe8b83070903be43c80ab0082024417080ef03123a3c5c1983e831321e4346807281df01043e78b8f10f201545c88b6f01860742028c05517222dbc06187cf0082024447b80ef10f22e3c0c480512b4607467c484d0831303bc5c7804111ee1f3c0558783031260fc07cc4d501f1062602088f7031103e67c4993e81df01545c88b6f018622dc170887b16ae23dc02096f0818722dc43b8a1880a323545b78b9100aa010445b82e10186093c01b80ef01f22e3c87a83bf00a215a207cc8f701560244ad1983f09aa03e2086c4c3160103e617080f88187010404888f71722015405588b705c23ccc5e5879f09261234aa280c307765b24ad140c381220b8406180311d1e4b2c07cd6c30e31030e53790c7259601ce17085ed289617f46a340558082024445b82e122361684029824a808301043f980c300e616440e8805480e722dc170911b00e6043487a80c327be010407c8b0f0d5e541453887f303ba0746a9e859e80e722dc1708073223609fa039c073021a22dc1708f950772074497282ca83a30744165cb6f00a90746020878301861fcc45b91b72541043645b82e122360104039810d1f2a0bec16587850f060eec142932517220b3425784b3005258343f881d1025e2f4c4098837107220d42e381f5114e3fcc8b442cd8b96) (q (ReplayFast.packedGroup 6 0x289a02ac05515bd035602a8adf01aa19a45788bbb0d45035602a800905c2035456f8ecf055d035606a85ff00aa2b7c1bf88f7177640447bb40d581aa2c9c02a8adf05c20dfc61a40d580aa018417088bd15be08bca0e405380a602ac593805900c2002402082e101aa3b3c47d80f915762ae45578a910d36400431a88630b2903e647d82e11d9e018402082fb1eea0fbc1ba8e69284e21449fe9629083611cc1dd814b01210356004805301562c9c032805500c20104890405381aa014c55a40d5808200240308a59164d02ce0c798b281230334101408b88ce08f202ac0610842015427e8b2680ab10f40308009008201948d8400980c2010400480b3244a002406a806118a20354020809100c2022cc4880b3020e2b8c1a88b33100a201c80b80ab00121f7459380f90bf2163cc028e8905c23d0c4cc89b718a6543c15d91b105ea19d464a954b01260d0c02a8b9f14da23043228e93264e4d343fd40558d8e1b140fc8447244204ec02a410781aa010404880610116624405980f9001202ac59398051d1220040ef872d15ca61dc7a1835113320d0c82e9862811702cc07c8041001202440558b27300a03540308e89020e33ec572808b1529041e05980612fb502ce07c809111f602ca07cc0dd012102ce048800900c23bfc2c44091812217e42c780f9008242d406a800900c202cc593873300a6041c0ee8ae3155a183c54a41078012010407c8061244902ce020800901f2018473a409181222c3c07c8041216a0354004806101662be457a8a9715e62b647798c7e81f30024030804101f20c0c45983f511ee11ac52140d580120354027810700c258f2083c10700c2035402085f905c23b3ca22812a820f03540278b270bf2018417081071d9e150c1a4410781aa013c07cc061001258f206acaf100b22c9c3348bbb008202ac18d40b38afa016459380530a25002606a80090166037605580ee816702445878061008203bc02980b281ab002413080ee8167207428940adac4a575a004c04105c2163c2fc8009001a1aac25990e51f02172402f80ad156e4b44822875b00320354059830311661664638889f0dd203740a98437017503760308041001a040c67b80ba81ab1724013805b172902ce1708ab70c8a01840208b270cde26cc1c080dc815b17e4004858f096617247c086ab00820b849f091eb216a02b463592be815b002425986ab0b1e0b842fc8f810b924f84bfd88b900a643940068041006210dc0598c9502ae02b2059c03105c25fec45c8f8100a617240209191015b19bc0e9805b04aa1ba419383ba8013018406a800909360bfc05980ad0066056c26d954a816717e42c780b2801303542fc80610012654c8bc8bf70159002606a86ad001206fc6f382e10b1e288445c85f900c24b440f980350062136c3468e2c80130024170858f01aa288445c8b0f171e1ab4aa28b2700c217e40208029096a016c371875b216a2c8c55a82e911d22c840838b1e81bb01841d18e5a80130b842c780d5144222e45c786ad2a8a2c9c03080090bf201047c0917917ee02b49688f01010a00642e38645025a2e9406e8347070218ac1dd818f01f21e84372875b1c162c8a07cc5f90b1e0b8455a8fa515bd035600485f90b1e018402082e101aa5e54a4885c90b8e03e4011865f02662e9401a82550776106c21c81752092115c630417580820e8207cc58f01aa5e545a780292d5e163c06a9795169e00a407c85f90b9258945c782e102ea3efc4598bce82eb17e41708a73179d04aea3b8fe481f30354b12858f2f2a005c2fc85c70b922d3c0048b8f00c2010417088b90bba26cc685841319324c34824976b08ae0a8436c822d070903562fc858f00c202ce17095fc801317e42c7806100120134c0590d6801329a42c782e1144222e4726800902ae3252030c2e102ea092c19a80610f4202cc07c86a70ea2086c37284b50966292c095858f0bf206441dd80d52aae1c845d085c681ab02cc125833500c21e8407c86a702ea1d443728a4b05c2086c259812b03220eec5c7858f2a8a03540078188832339441708437140d06262fc804d179d04ae3538c9b2282048654d81ee81f301843d0833504960104c028b2701563ddc85a8a128167010403080b3300a2c9c3d080ab216a092c19a8f77142502ce03087a1066a092c0ba82e10d4e1d4410d86e5096a12cc0c88281039654a4a928c9b08323a4a030c335049605d402082e100c21d4406a80b3216a048443888b3164e2c8c55a8a9d0e965ffc174834b214e2a0c07c83c72a523954762851500be01a415b82bd169e10a207cc0610ea21a9c19a824b025636547ad817505c201843a88041049604844598b2701aa02cc85a8b0f2ffe429c19a8ab5153a0d2c0cb81d5031217e407c419780c21d44125812b1b2a05d4170804101aa02cc85a97ff214e1a9c19a9141197e4fa4018819715190626095817505c201843a88041049604844598b2701aa02cc85a8b0f2ffe429c19a8ab5153a0d2c0ea818901f241ac0078bce825705d417080610ea20104125812111662c9c06a80b3216a2c3cbff90a7066a2ad454e834b039e075407c88eb0bf2106c09541cf82ea0b8403087510082035405990b52ffe429c35391cf197e4fa4018868d015a3252095c17505c201843a88041049604844598b2701aa02cc85a8b0f2ffe) (ReplayFast.packedGroup 6 0x1b74439992080a72c7402782e100222bc402c8b2718ba03cc587857d0e4a10141ba8f110d261a5400880f3009e2c7c59085591a19013e052801100122b2c06d8b2700e6013c052801100a61564020404f80122b2c02788bd014a0024565801b002217e4735821c80832c9c0328040814b004417080a51d9e014a052c0092f4e03a400880f3164e0294004867500ca060c50490fc81d303a40808af1020e00440048acb05c2306c853900111f6006c3af963c820f002456584270bf2519455a801105c22a0cca98c17069a45e42e1809305960cfc1178999133a00ac50e8b272a7a3e72080cb0f02022c7c5808b210b0613244268b1f002210f4170891b0e622ea454e410181d22c3c008800915962bc455a8b1f160254f42c18b2700ca00ac4f48d6081d32c3c0088009159601642be8b27015623dc5918ab5163e519439880e916021324a238b21149e3fbc58e8645317103a602c8b2701562c7c0048ab5002223dc2d18b0f0afa2b2c1708eff1762051458e8c6d0ce2175a04dc0590136225206dc5590035035606692d51485013e593804f00350186190919a80ab5d941d395fe80931de411b877680830024bcd401181aa01840088b2300122b2c56f8055153a012405a804116021be44cd89b914a22c9c4cf89d9013a5fb470b8b6b21665a547f087f3115e1abc96d91f71142227c0d1862f28ae3602030c05500a5010606a8055009202d41c280091596015456f8011164601246eb804101b607546d78b2305c21fcc85a86af1c761d2c03040db80aa01240088009159602d43a589728083010459380090022012405a805515961d2c4b981d5142a163c2fc82e10d5e124445794aa8083002456582f100aa2a7456f801116460b04024836900b23f547a88af080230154008804100aa035402480b5070a02ac0b28b2681ab2b7c0048acb01b603540748b2281ab035458e80db160200245658adf083e012402a8a9d06d20b046998d27191634dc5b0892f020226e451f922105724f1c2b68e7a8203036c0048b01009202d414a40d580122b2c56f841f01aa5a5406d801081d302ac0ec8b2681ab01540048acb01d2035459140e993861d440048acb15be107c02a882712020afc85940db80122b2c02a80db01d2440c5788059164e02ac23a8a1481d3015456f800901d22b2a06dc00915962b7c02a80db01d30104c4340db963a00245658adf083e012402a8a9d06d20b8406d9465156a0f240d68ca305822c8c0558755164e318403940db80122b2c56f841f00aa012405a82e102022c8c3a589731eca075459080610bf2317c2c782cb092224044578dd880c32a7458e80091596107c7b28b210dda2bc4c218d8500c10356080801a80c3133c587405595be002456582e100aa173c03080d5083e036c5788059164e02ac59180e90256041c2be8b0f06065fd47aa8037026e03aa095cadf0092015405a806101aa036c5788059164e03a41a9800915960bc42b78759002e02ac20f8b1d05c21a4434a8b21115e5fd4ab881d51b4223ac4cc87f3131a2194ba08bec820f015456f8049016a035406d8af100b22c9c074835300122b2c3ac801701560b8420e81d52ae25fd450a40e995e2016459380ab0012621c56540db85c22bfa06ac049016a0de4004805501aa2c9c0278bed1316268c5ba80ab16462b2c56f8ab50792519470b813918ae185c76040d580aa016457885f90b1e00245658379156a00ac56f82e101d1018602a800915960b84130875f164e0164578858f0bf236ec61383472fda519457d8ab480ab0154008c0ab0021015602a80092fe501560048acb00aa2c9c032902480ab00245658adf083e02ac59190b3115e0b84bfa86af16021d6456f80091596225c2618b0f16e236bc43d86af0156002417087f30c5e07c47d9404995be002456582e1150601540558b230092018458080d50eb2178420f89bb1b5e37748598b0f0fe618bc33a86af16e207c48644061809201540558df515050126029806115e201540558b2315be2a741608a8300122b2c170837b01aa006420f80490bfa5c2c9ff8b1d30860bc41a889791eca2c8435788af1b0a2c3c2be80f9141e277c4cd895f0f723684a8797070d2e07540498bff01b2036c871805f02c205442d984470bea392432389b70e063ccc80189a52fd103e64dc9221088e322c6fd8992809300245658adf083e01540558a8301aa1d2c1bd8061153a2c8c580945701f2012423a830311a10126643841f15e20b0458e98431eca2c8435789bb161e04ac4ed89e113ca268c8ad8b9f148234dc6d78d270f7200bc49487f316c2260c4ab91f7047e470c78888610d2e44bc083804882572c3c6e185b10c8a017c6d78ddd0fe619d4c16937911ae4c0c19541078ada443207ccb0100122b2c20f8f6516424b6c46840d580122b2c02a80ab16462c7c8ab8ade80c32a0c17f805280ab2a0c593805915e201544b1805280ab2a0c593805915e217fc1709110808302ac593805900822bc2029c0092d0101060048acb0082014c0cf404180122b2c020805385fe006a020c00915960bc42c785f9084e0b846298c63182e191456f80ab164e570c004c055020e23ec07c8b2700b2035402982e90012018402082e116022c7c5908af1153a1a6c8008e731505041e00482af01f3015406a8009008202ac18188cf216a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d3429c84a12e7a049c0e080648b370cac19781c703691666353874f0b721b8a191c8811b19087617d88b307f626bc2898323024e124205dcb8f043a64fc22f844b0c5202ea1e2cb8f074e00dc319866d0789165e5c7882482030b740809748848b1d4c353881703d60b4c38e8857048a1b8a2cac3a7096e237c20e95248b274fc44b280a288672e3c3a786a70b120d4c2c88824816745c43a7858b2a5241c4059843308622f549ba82e32ad23ac422d885281671d3c2c58b8f0d4e1b8c83880b317fa164cca88f148b27162c5c786a71b1a219c6c583bf001e0f2a059c035102a4dd405994df0e3516463568e98852708d4669408b8526022a2c5c6ab09661b8a2c4c6a70ea63cea261c58f209d04863538905010e184c8b7901d069a130c1c9886703821b7c090901a8adf1d742b74575a52e453a2b7c1c719ca271c3754543889a150a2b5c46b2e5515a619583290ac762fc2894561aa4a49aa1e2c46b0789157e1d8991a8ab307744754555875214122a9c4ef08e9150e20e80288a2741844b580b28a2300c4059821e80a70ec444088b3135e0bec585887b089a1074358802908d60cd40298efd19c614340fc450f91f20fd4284955d11ca2054746450d8832104401b450b8752237c46e841d1879142647c84828a0b11d4bbd84868a07375474296f708e513fe0ee88ec89fb1accbab44fba0b6249a278c74718a90de61bc8a8e89bf0f844924351a90e00da0d1c35506a2068a26dc82f0a4620c2164c74130b10b0e16182c889a3163c45644cf90c2177a07ac4d501e913262648c2e899715f469844c78ea6162a099c023026501de14f8076869b35bc1a643338f4a0cca261cd6f14c512ee4368960894f4dfc61b42e191020b82251c8b30b310b2e44082ca856b008c15a44a18c1219ba24dc6091175124e304868c89231824335400b8c12002a081c6090205123e3048510891b182428641058c120412245c6090d11121e3208b0e88eb18e458744738c7a2c3a236d5e9161d11ae9ef8b0e88cf5efc58744618c462c3a22fc505161d116632d8b0e88a7197c587444d8cc62c3a225c62d161d03c60788b0e81ef03dc58740fd81fa2c3a220c637161d10de32e8b0e885313fc587441d8cc22c3a20cc687161d104e2848b0e88231a1458743f789f62c3a1dcc50b161d0ede2818b0e8767553c58743b18b2e2c3a1d7c591161d0ea64588b0e874f22e458743a5916a2c3a1d1c6b11102003426a8d8c805b1924016433997e60ce21d0c2570e7d0e7645b8a02871b0d3c41f42198d62086207ac6b501e90e1649a859a870319245eb437f8e965bd2117d303045d0dee43b86d486f32d1c0c141338266123a1bac5fb17c90da62fd94e4825b5ea4096406596ae019203bc8b700ed0d4e3ae9830869b40744f1434b8e9a129a1a4c36f1a4502661a9809886871d34609421f843e3dfa0f9c3fb03e50cfe1bb940c866b009c98643258d6a1342190c58f13010c0e45791e086031a9c60f42ff8d521282170c6b12b110b6e17d91e285ab21ac6e742d190ee4a72165c6af17fd0afe4388f62857714b424542b986e264b215bc8b323790abe3578e2885571abc2f342a1916e113214fc8b7088102e618080b8852b1f4c1ce41318d5a04c213fc88110c90986353990c84af5f840774253a65e03ba125d4ff030509162429602848318ec587423d8c862c3a06ec0dd2e550196b128064846f1abc4bb419d833a222c1ad8a86845f00a403e8be92e020732004c0092d8d08a60048256843b0024498421b80124fb2101c0092e1107e60048ad483e7002466341f18012596a0eec00930dd0766004941483a7002483341cf8012545a0e5c0092c4106fe0048600836b00241c641a380122a9a0cfc00915d1065e0048902832300245a0418f801223f20c4c00911fd060e0048b4482eb002430241718012181a0b2c0091ef505860048abe82a70024441414b80121da20a2c009166d04e60048762825b0024597412b80121daa083c0090ecd0406116837d002d03ce0dc96d281df002459240eb89ee1872074c009168a2b5c5988bf9155103860f8871881bb5c6443d40db8e824b5a027c04f2b6503568168ada81a70024aa4991715d10336c028214815712649f340a5971e18fa03bc79701c21e52032c0772e5501662d685af00d64772029c3f704824182027d5ad0a722704a0c95b1266a5352020c05f010a31c447185c320565b54371401185e246fa004c0092f36014c33a8059192a024c0048acb009e0b8400880ab163e2acc05280410bf2264454e8a8306ae39644ce8a4105963cbc09b842705e22c8c58e8245164e1ed42e791250e7a450c6298c63196223049be80eb0c9a54ca02cc01100ca01647f040a58022013c0298375220602940328b26815701040049610814b014c027801111ee026e2028073a03a458a02cc0f3164d01060088053009e3c9c055804080a703740298011009e0dd417080ef01e631742029715064a1c9457880730eb201647888693163d0166008804f05c203bc62e80730eb203cc02997151fc22bc402c809a80e7004402780ef080a0b8412288f701e6016402983751a1a0354069405980a603bc008804f06ea0b8447b8c5d048a1014236943301a6648406692d480a70044027837505c22bc402c8b27015623dc62e840502e2014c23681b52256) (ReplayFast.packedGroup 6 0x1872006c0731d5200343eb88af1b5240742dd86650cce10dc0cb80e5010e1a2400c8177024256b42fd935b21c212e4c60808127e602a443689ca82ef22bc17d8f2504920cd410f862b0206123435940e580e60034072866702ee36a40cb901d1d5210dc0778687036e06f417393030102002c21a8b1d15961d0470b888f0cea294c0af8b7501265c1a072c073001a074475487d70e3e298423d85bf1b52065c80e80ef0d0e1b54072888b14a62dd4bf68a8315965f4458f8c8b05e221220e8cea90fae1c7c530843709163aa43338da9032e02040bb901d0daa02bc21a800b02bd020635a88af2a0a3edca6585072f210036039901d0cca199c754843701de1a1c00680b5010e1a2404085cf2b5a12e40e88adf163a2a7456583632791074645982fb2d1a1a3419a4081824222cc0e8946c801b01cc80e86651d52003404085bd0b8612e40de848510da1342040c00d00e640743328ea9086e02040db81bd26060d34bc941bd865e06f4116434d8b3e123c019855d145906de80e86651d5202e41a6408180e6407418d800d1d5216fc040979301cb005c440909909a213549818a61037a073c3ab81b6810301cc18d801711660204c1d400d80e640743328ea9086e03bc07285c3097200341a683ec845b08b419743ed8dee2b7a1a6c2fb2d1a08b60e1820281cb1a1c0778073086e407407281f302ea005c2dd85c9024222cc04040e59116296c50e8a3281030bec84c85bb10f6352475480b901ca020453081cf0eae08b438b87131c12125a0f9c1f315bd01ce03988af11c636a43e48196864f0c9c5728adb1c6a2b9a193c327160e2c246d88ac6864f19dc4dd8ddd2eaa38d456941f383e619dc1f641f3960e390c584418da2c20d32039c6dd00e622cc1d48121afda28a2039c6dd00e6238c47081971976022409088410f4203bc0f9886b2ce254ac47781a1031a477c8e78e891b6e48920f9c6dd00e6238c470819719760224090883710821f843d080ef03b21b4c24c86f4824305d436c40738dba01cc0f9819702420c9c1d48fdf23611b7607795b315be07cc36e88b307521bdebf68b1d16422b2c34a874105e25a5c70b8cfb25c2295433e867b0c2e201c4d2839f126608ec82d46dd81de56cc0f988e111c6065c3d086dd0fbe210441b8499097209fc37acb1d29922c7a0f9c0ef0d0e07cc0398197064e1f64437887326ee166c04483cb0dd31c943a7888f14a62dd489a46dd8b1e172c04486a08a37470c1fd8d6f0fc612d44d8851b0b951b6610d85c709124b8a368d1910da2351a36ac7c90e3e36a446c8ea905f6528c0e7808104051b4e043934d0b964b8c00684851f2221b4b0281cd30a50c9e3ec901d1ade5c6c1a68a1111c6009401383271f851acea8294f68d472384350ccbb032d1a3e0ba85c68d1b1444081468988162b22343c0ef0d0b0d5456f41a3834659140cf467182924eb22d4c6070b1212d4754966686cf1b8c3748725034216a20ffca8903fe0d9c95c452d886e0ea447183af0b561f5407b85b70aba0ee4314963e88bf0ea446e88e1050a11d45f0847287ef10dc1d483af08360fdc476867508ea11cc0aa96bb0b9614b48708c3d03165a1474243f7886e0ea41d781cb0c5210c47bc845707ee05d42e3805b145641ac239855d090d0fde21b83a9075e143423a847307ee117c07b8a2b0b4231c4a15956c8cdf104c23a466d8eba6322335c08904c21d4c61684b5096600a453081e91191132e3248d5f099513d63bd8779100a13d2334d3032a722982331c8770d6e1ad48554661874a630428283308cbf21e4a9c96708cbb0e941db879c8cb70bf41959671283e4c0a321c32910ee21e443986e92df21412320c873090e11d40ab8e568c7f01dc8e0463d874e0fbc2e892b30c5200dc07e8e028c7703dc3178fb908d518e60b682dd10ba2e9c642853502ba055412046379c26377a31ace130f2918ce5d5893329122514051462f874a0ee435a87948beb1d742fa462d85ba1d5c313c8811fce452c80786028c471acc722455789ae155a227c8f9089e5a1421d88e51d1a517a310c3b7222d186630a8f690c1d185643b86b508d60f0a309c5d1076e52fc243847502ae0932307c2492ebe18a4225960c8c13104c31446078d4e3882302cee703c61a7448641e39dce1bdc37a81e3098918069cc88e9231223aa0ddc1bb03d21ae21f8c2d707e20924c4245ffa56617f440c8629006e05b405480fd02bd17f695986af074a0a7c3ca841307720edc31480372a5202922fcc7ff1ac517d62c5859100f643622abc5571cf9174635788190ba117b62f687948be70e943ca82a10bdb0edc01445e7875e162c2c885a08bc731e475b8b60869f03bc1a78ab487ab1b14366869904da5eda053c881014e3a0c2f842ab85ba32ec47c83d4849b00dc12682aa8bc315b441945df8d020c122eec7e902de0fcc1af44099102135c9f48ed516aa07544fc85f687ab10241ea45d188261e522e6c3b708e916e647c82dd260a1f7c65d8c3d07a916de07b84868b6718a41df45a1874e11ac239457594d615d22cfc00d0d6213545ab849686af040c02642cf80260d5c1034273877e21e423942398e9e0b8a072c273059e34aa071c9a707320e5c07280e30ede08e449188f30cf624ba2ced3750e390d763ae82dd06ba1b8a250d5ad09664c0c2c785fb2b5a)) (q (ReplayFast.packedGroup 6 0x4f1c01d89bd1ad50c364578b6f0bd90bae19e89f319f243440fb812a85a703dc3f542c5937a4b8215bc6a711021d4c2048ce7276109ce3258d56843f0ea42af41bd8c8a49aa092c8b318e2235c07b827281f30724c3940439b5a3d943fb937d0292010a072c3b30b41022e3a9860706424a32006c00d01dd017635487cf053e3d84b388ea90d521f3c93583c72a4a12d42e5805f06cd003656f805d037a049410f800d01160024a328acb04ae0f24a2188890eba29544c6830f2f260684857405d80ba06f40928827043e00340048b1f04ae222452a8a5314be32444c68b75123a45fc6fd938d005e262405b876d01ca0ba4210974301f249e4162427ba54e2c0205bd837163d017645981bd011604943ec821f001a002421b83af016e49ac1e39525096a26fc2e582e700be0d9c43486ab0d5a01ec2d083270cea017210fc00d0012022c0928d91034206f410f8acb188635d210fc08b0e9e1f642c58d9122e200344599525171e238c75480b90b1209ec13a91071b16087c758862b1d9106f60068ab4824b022c0cb8d41094652e2090c55b0919039e47688e908361fcc09a40b7886e22cc5de81970f9249ac0f895248117022c8929840811703bc05b808b001a033e7d1800928ca2b7c58e8acb156a5fb414083c91112295452f89a5123a0e642a7844501ce185c97f89bd1fe902de006808b019e0ea421b920f01a1022e07780b7177a065c3e4808b1166033c2e7800d001204842fd812503790a063a08b1c837b2ef447487f3053e23b4451841b11b225f2092c5fb0cea19ec33e80d5163a2ad4bee8b1f11120ba4349894b14aa294c6f8893b1266069c82d4121b0820034004888b14a62dd452a80b7177a065c413876d011619ec33e8a8301cb2ad456f8fc9012a0ba4210838d28120c7ca8840b7816e03ba06ac8812eca17c426a84fd2c4902dec20800d0012022c0678675163a1d044448a5316ea60ec7e480b71102024c9dd40b79506002458e87411112294c5ba8a5b13922ad433e867b0cea0c6cc1d8fc901aa209c4408093071a02dc2fb84c10a3d0356004888914aa263455a8b1d257a294c5ba8b2115be60ec7e486ed05d20e34a04809520a630ec003408b819e0034459843701a2106428680d50cea022c27f40d5886e2ef412781970d661f241db85608117003406788b3086e034420884190cea022c2e385cb0bca438415b81770b6e065c0728cbb07fa0eaca91887b08d634b4c3391b08117033c459800d086e034433a870f0116130c04280e52a4a12bc03d84fd2361022e02f800d116610dc06886750012222c52a898d20d605dc24384ef30be4af4c31800d0012222c47488050d2a23b452a8a25141a10dc459838f0e82207c174842f137e022c92f40d188be11cc23a85fb20d6438410d40cf819e035409040cf837a10dc1d480d5024a00349de87c911c63a9c28d840f1d2a09dc140847b0b96171428281750772033c068807b0d6e2e2c41d82332d0106f607780d5086e06f40ba83a9024a0b4c0068009086e06f42e08085197610dc1d48ab515960bac4df40d581aa043421b40d59166049400680d50f9249aca9283ff03e2122c0f88a29036e106c3f98fd108162e3c18685c70b9605d4870853322b22edc12783ad09ba5cac2b38350861b3f4403d830c88171ad42808794861b05d4393906b27c245ac2e2815f21c214cc8ac8bb7049e43b20f8c3b7090e05ce31d80fd2a090356077817303e2172c24c800d0012222c51481b711ce2954506907330c6617c34a87410d923e843d0926b078e16ec1868ccf01a907c60068173116607c404280e5078e017c0048a29036e239c2dd41f1801a00244458a5316ea28ea0b9c00d116604940978cbb01ca102c2e385cb02ea43840bb952308ea05cc07e846b2d5219d498b95eb03e246c43ab85c2881722cc09780e5078e003402f840b21c211d433a80090b75102e004840a8b8707a438e45bb911629544c688ed276a6262205d70d15690c9e0ba906b02ee1712097c0f702ee172c2e2808502e904960cb840b024a10dc7548667064e2ecc13b81b714521fcc47394cb0d5e23c2092c40b032e16ec4578bb311ba2dbc09781250b9643846258fa28b7700348aa83270751102e0cb8bbd081607cc21b440b832e2ef40f98197177a58cc205455d81ee31c22a3c2d91a11146e09781250a0f172c87084868a071e14127975a88f743849ad879c88bf0ebc8758474881b22cc2e28547096a1b6ca93440b875e117a1f6cebd0e71010e0458bd8801b00341fd97ed2386199402195b3145200348e186650086021c28d83fb07520ebc169c5cb21c2483c23a428b82fe5eda0e8cb2d15a62cec5458b0905e21a547c3404383a236a40cb88270eda00341fd83c701de1a1c16997ed28d629545298a5f134a2dd448e8fa319165f4456f8acb0cfa0a2c72c82f11d825444021831f8e222eaa169c1d1001a470c45783fb2fda19941d783b7189e11d20e8c00d07f6470c332851b01de0fb400683fb2386199428d81d10b1e0c6c21a840d08160ea4c1d8881045a096418f85cb21c205dc257864108ea11b4101850d17aa0b4c5c2431f863e426443d422d91022c2a0e8d7ed02ea28a40dec3af00e6171a0dbd2d3160105de2438dd508e5039647086a111c5020645986a3135d01ce1d483af0a0a140c2e2401990c6) (ReplayFast.packedGroup 6 0x1f242108a2919162b2c54e8399135e535ca878b1f0c8a0cf49738737271a16b443082f506722d8423e890882cb03e401d8011001a09d40b280ef0d0a1db4413888b15e215f456f8b1d05e2090a13ac0ef069e1db44138adf15e22c7455a857d05d2222c121c42114aa294c4f986930a3d05960778acb308200ec00887c9135e191407c800d0cf619dc33e8adf15e22c74580857d06aa0e6458f87290d2622244a58a55126630a411d89f281f3003401d801101f205941218acb00361d7487f42458bde091496c4167901e059a121c6a90f9222bc5f882ff1f2e0edcb7c971b20ea090a07cc0f901dd090e2268028837b0f1c4b540f9801a03e40b297ed15e206f456f416582ca2b7a11ac64513b90596008803b08421f2445788eb11da1fcc33a862f053e0394226841d005217cca9282490c2903e607c8009111629544d2803b00221f24457880f0d5e1e5c11a81652fda2b7ca328acb18922ad20b2c011115e00ec3e4880f0d5e1e541db862f02e64acc14f85f3171e54941df8c8d089a039207ccadf001a00ec07c801102ca2bc4bf681bc8477218c9408cd6843b2dd428d41bd963a2b2c58f835505e2367c349894b14a648b45ba925124c505963e488af02e60fec4d79061089a1074b5e40f9807600443e488af101e1abc2e883030c5e1e5c1db930323865c6c226846108960c342f9824704ea090c21a832f006e3bf4bca872702bd004600880ee810315f461481648023020401d801101f25fb4bc98adf15960d54178888b1376294c58088810a0903e65908081002203e452a898d1852003457882f70afa22cc01d80110fb200346c8874f0d4e38740d0821d093216b43228adf11c637e455a40f980761f64445946b068e00240d188db314a14e43364081964208ec34d86910ace0ea401d80110fb202043a78e1d0932350c07c81bd111651ac004833f034506f6bf6886110be00ec3ec8a55185226942d692270c8a1dd456588e3078e0e5a07cc85f00761f6407c800911162954614898d037a2ad2040c08115c506f642f87d91b2238740d08499234216b41e381bc81f30bec1fd89af16921914226841d13ba03e4014423b84760bde0408ade8477159c008803b0fb2387424c874f001a2b7c2108355111629545298b75308223ac645880704762ad4c568c15127108ee130823b28ae12ec10f423b985216b44f9864505e226bc565416791025282008c01101dd014e34a87af00a505964f785af011a45b2008c01115bd014e0d586c68023333c008800d16422b7c01d8cfb15e22c7434a8adf0cfa19ec41388e7100e4954499893d13aa6534578835511160d542be869514aa296c52f8a0d185227cc759928b1392247466b84a50e822b746de86fd2f6a014c95897b6828753ec79140b794aa294c5ba8e59008a024c05a81f8810335f458f40538f5e49dc3634011b07602040068b2115be00ec008800911162b7c67d85cf100a201c49c814714a62dd47e440118b9e2c745788b21060e014c5658cfb05e20d5434a8805100e239c49c8143028e004472c85811332266c4d08a0d134a26e452f8ec1073e0e549e483cd0ede08ec8ee91ff0d95014e1d883a9045a014c1fd8cbb01ee46aa040cb2115be02dc5808b1d0d2a0034578808102ca0024a32922c82cb0204bf68acb163a23ac58086810cfe00345788adf100e4954017893312e21a1c0b2816714aa297c614891d243d059e4fb8b010d2a0034578803b104e22f40b2922d14be0be417b891d121a059c25291c318de145432b4081963a5ffc58086810cfe0034a2b869515e22b7c403925511ce00bc499895912e202040048ab502ca48b452a8a5f05da30a44c6891d07b6487c036830b07bd020604089b919221a1c445408187f60034a2b8af10076209c45e816702160204175c64501b5059e4c289590dda2c04a2b869515e22b7c17587430d0e0594916840f14a60bcc0b38b7503ca027497342eb93ee1a5444392e114aa28346148d8f1246195c3d798b507921b1a01dc0ef15be00ec9224197a966113420e94b480770c6c457819700761f3c5f88c071bd2237455a875328862b2c5df952480772b7c67d8b230ffe1fcc58e873b001a2bc456f831b0d5e10846ce835514aa296c52989c916ea0c7c44082eb03aa1c8c260949f105200ea175d7d107322f6a01dcc29141a47c46b5803b10be21844de896d05d50c7e39d8d9d14be24745298ced16ea29546148a0d06aa10843ff87fd15e2515c5808e710bc624bc18f4595a16a06da2c9c8b307f6237a25bc4b70b2a11346384567801a2bc22b0c2490739156e0d6857d0d2a22345ad8a5505da0bbc5068c29103e1b2403791dc8ab30dac8bb406f8afa192c037454f8f4232ec36386c502162dea28fcb751bf6146e90995108a0b2dd49138d93067913fe3ab818089fb191c02344ef868e0d3ca6e81a289bb2bdc34a8af2891b2c149bd8ace88f715f472f44478a4a27f2207c44727b21112003cd05000d102e34a8b7287ff4c4467d4145832205143fc855887fb220443c89488733220435788af05f60fec60e839916ae09447b843c9868e49da1d6c75321fd0eae2b685291065061e35d876d0932127488486a5034200040c38592873330748e88b570c56094415f43678afa418a1a8c4ab01b613b4bda856d0cad028634080a11b910c7e2bd921f0592))) (q (q (ReplayFast.packedGroup 6 0x294c9cc8b7500b62ad41748c15002a2c046438b6102be294c6768a55060626f486f4015956a00340ca8b5114aa1cec5788cff14a62dd460a9399117a0054474815f16a2294c5ba8c1505d24e6452a898d1852283439d867b06ce01bc2be831e802b296c4e48a55141a07dc39d80b50ffa17e449789f521622484c21801501b65ed40d7864706a1016e02d890716462c740398fcb16a2294c02d9681115e03aa0d2c3b10d5e220409fc87b025612ea075cb7515062b2ca63981d16d62c043f98881025603aa02dcb2300b62c72073cf650fee106c1498bd880b701cc7e58b5114b6290452a8a25141a016c1c78d2101ce2a72081c58f21323cf2073cb210a2e102c02981a50085016e0398fcb001a016c081813f032e19dc58e8b2315e22c042be80e70836308458f896710c261d2073c00d07ea3b84073413f80e604fc081c05b00e63f2c690800d0456030c89296570cfa19ec33b8a55163a2c8c55a8a9d160226349cc82e903a224bc34889fe80b7016c0818283032f00341fa88b305f6065c094844d083a00a41248f2520c2115c990428380b601cc09fcd21110e29544c68b1d15e22a0c55a813f1539040e02d98f711da106c08180e79166003417d8b6d1e4a62fc40640c3886e04a202dc00d07ea63dc073967116de030c0e8805a84330b3454141d1801a01cc095817b0746105209cd03b20663964178842712e902be337847301fa00da039c073110a295450680af2c2503e6006840511660bec66d85631a2d02be0e880af01f22c8c5658b6b0fe61fe458f804b801a0dc420288af0d5e012c761862f089a4c0cb04830c81f300340e88405115e01cc44280f90c8a3b0c47187a130861bd207cca551852299c57840af801a07441b88405115e01cc0b8801705f6336c07c8d17317e311c8e0841b08b604e402580af145218f209cc1392ed608c20e8c0730206057ca32834f034f2c74591809f159503d61d883b901ea125a05bc5cf1c2e2dac2138675016d057e0af8129801a0fd409485ab05a60eca0afc00d07ea22bc226841d16de00a412482d72f561862094c00d07ea22bc47185ab0b6e0ee4209878b171e18a457e410395e20b6455a8a830afa610cbde40af815e2d5c77081e901a30b2c31440af91021abc86e887b09aa0152049cfaf2e5501ce0fb800d00e622bc0bd86ed0d5e040c0af858f110221ec173809323762c8c09483f7086e163c006817b0d5e22bc06880af08325aa428695811b064862094c34f1116294c5ba8a55131a283416c834f2a6a4e649288933125e25bc58e8a8315962ad46bd9033278e1e6a049c00d00e605ec0af88810b1e1abc7fe83f521ea1354268809311aa16f407383250cea18a42fb91910505024e039800d02f61abc081815f1102163c1fa88af10f60d3c4458a5d129a294c5ba8a55141a072c2d587a1034e2c8c16c95350d5e22042c790f509aa0b9c21e939912ce49444948b6112ba024c47487f305c208640ea81290682086c24c8b1d02d202545414169937a1b12049c10b0cea17dc54181690126606436841a7801a0fd42c788af0a5a03420afc17500b6025c21b80af875e17142e390e10aa9016e0ba800d02f61abc1fa81a7036e28a424587f308363f447b0897d026a59c499185c50b8e16ac02d92e3077643840948577090a02bc0af8502834f00341fa88af086e14b422f4103801a01cc0bd88af002e10141b8822b1d8610dc75486670cca0b5c148960903860ae443682330b7e1c2c2688097836e28a4473979a80e7069c081834f11162c8c5298ced00e615e41d79671224a54542ec8c0b036e05e46088f41012e0b92039c2bf02ea171c15b81d100e50afe2ca8436856f072c2e283ed0b8d040e006840506e2197c08141a78b1e040c1a78b23120e222c52d8a4114aa289450682d9071e0adc7548ab504ba2c8458e851722ce069c02142b796423d9420d8b1d001a0fd445982d903961e8475e8fa10932086c83593e13101040e5918907001a0dc420288b30f860a8c1c382fb1d52144c288880d14c23f3c0e58103057e2c8214bc93316c22434492864721a50a2699682970695001e213857d0dda2954529898d20a63acc5ba903319f2102415b882103420a24003433f984a0032188c4f11119019e006843d117a019c682831104da0faa18fd2e116c224bc49989bd035e1d84682430b9b5a414433a8552858b15f4796409f9116294c8a1873b16ea49442138e1716d6396493185f9013e174c1624303813e4a5217fce171a0619d417cd14d08e90afe6d68f650cea106c23a8d5b130d07460e882bf20ae2d2c33b8b0683a332240e8409b8136003217bc58316b50afe5688e35158d0746569842703a109d65918af1163e15f4a78424398520204869890e847724244a18b61014611920d1c7110ee227ca0b2c04706261af436140f987f61fac0dc88ca81d71abc25d87190e3621ec26b82a5057d023617d81b50ad100ee2be8c290b5a12942d7836713de27cc178823b12aa274404680ea802354dc1fd82fb0b2632ecb9e81270a2500360778adf02ca004407c803b0eda209c006834f111629545298af10afa2dd41a78ab508420ba4a0488eb13e61bbc28f416581de05941218ade82cb00ec008816519ba068c1c786e905fd090e00680f9007600440b28cdd0346222c52a8c2914a62bc42be8dfb16ea) (ReplayFast.packedGroup 6 0x12d41db9138800f2c8c1a780430082001c00d805d016a2c8485a8ab515e22a7417481b70afa320c9cc953511d2173c52a8a530cfa30a44c68eb320a62dd4497823b135601bc0334043869e0104003801b156a2a7456582e92732320ca9a8a5514a62dd4928892f1266244c49489ab12ae0ba4578857d13e6010c00a4007869e01b40fb804100ba02d400a8b21216a2ad457882e9036e15f413a85cf11021a9c3a98dfd14aa294c0038c29131a414c7598b752a6a01bc9cc925100e501b655a82e900822bc41a780151bfa1d1c52a8a53263254d45ba939924a22d84499891312a626b4021806b875a531a021c945185201bc4c6857d05d21f3c1c781cb00ce19140d180810b5a19dc0c3404196460104035805d216a2ad43a59443036e595c4748acb0b1e296c33a8a1d00860dfa035c04100ba005400688af0f9e1aa40ca81b714521fcc473841b0f2e292c88484b5187a04d4bcd4041802a05ec483800d07ea22cc1a7801502f6017405a8b21216a2ad40db82e90e8e173c2c785fb111254d44748041081a172452a8a5b14a619d433e80b90966414c50e8b75008600e411d8b1f0d3e078a02ecb23002a036c7e5805d1116296c50e806d00d603e41d4800d080a2c844838dad1eca530c17d867508360efc09298bf039651b42a140f9801a101448385951166530c07c82fb08ae0efcc5f82fd220e0dfa035c00d00da101402e80150f9e062c03581970a860724a5393032dca18ba035c015001a01b4202818b0c8a017406d8fcb1116296c63b8a83153a2bc43a5857d1c66277424c806300d644240d08add1f8e55bc24e82bd03ae2df2036c06d0332017406d8fcb1116296c50e8015117a0dfc1418907043e0ec45c784d502e20152036c19900ba036c7e5888b14aa30a455a8af100de3f2c4458a5316ea296c5208a55131a30a45908a83216a2a74578874b05d249249cc806d315654d4829910b052d066602e80db00363f2c4458a55131a005400688af0f9e069c0cc8543083a2b2c0d7c6a90c1e104c15a4199831604a41e38198834f00543e7805d01b6006c7e58a83156a2bc4565806d0afa08d40e5405d802a003402e8405203a062c061818d9166241a061d01d001a10140c688e280bb030c02e8907116605d42ca83af086e0c9c2e340c38186017406d90bd156a2a742eb8b1f10be3202061c58f00ba005444080c3075210dc0d38b4b0cea11cc23a906b2322086c2fb84d71d09069ebbf81ae8187036c7e5888b14ba25345298b7514b6290402e8ab52a6a01a62788fcb16422a0c85a8a9d05d230549cc98ab00261e9c5b0892500d202fc5da405d81b6017400a800d1b2e1c94b2b8a5319da006c5418b011596027494a80c280bb036c7e5858f002a00346cb87cf156a510c56583f500ba49ac3f98ea911d223ac0a582490cea106c44095810e065fdc1dd40db802a003406d833f1db2531a06dc8bd034e036c1158282824b23540924283869e222c52a898d18522a0c85a8ab5160231f457881b700da3a944b28db9243a09b4223422b81b6069c1a781751116296c50e8907045642f41d0422b9166005400687530b520c843f28c710fc6538c991812f21ca361c514417b8f9e22bc00685a902f50826006843d0f4231c4417810b051a3ca477d41d188ae5bea0d7c00d07ea0ea4239855d24d5069e06d85cf069e2c8485a8ab505d2069c1298b1f111223a434d8c2129e2296c0a4842d143a3b9c404893320b624e20d3cab505d22a0c06d8b21069e005400686a70ea6069c578888b17622954614898d1bca241c6d68f65034219d420d86e51a5e12642da85b10c8a15f40928f78834f220400a80db216a2c84006858f11d2241c7b286751166128c946841b0b52646c3f188d5171e0d3409240db869e00545418ab5034e094c06d898d14aa359a0d3c2e9150600543e7800d1112295452d8a531852263450e8b752732305406d94c7163e417c1f8815f03963b9ca9a87110c8a3aa44998af121a6243206dc7cf115e00343a985a9215e371c578405b87223d9200ac0151645012e17886930f8a4b84945857f0c65005658e804b002a241a022c04516d5012e457800d00b6069c00a80b5159603541ac8a9d035e2bc4a638b6b1d861fcc322804b0afa036a0d7c8af001a3ff40bd8b9b1d85035656582f101a9069e00a805b016a0d3ca3280d596a229545298b7515960354928842716d6173c02240d5af362c0433b81a6802b2c8c00a8b1c808722cc2fd80d4802b005402d800d008607441b982fb2326619468b81a100be459c0d78af683a31cecb2b8a55141a5eca021c05b001a0df402182fb2326619468b81a115e2017c0d7cdbd10be0b22021c015069e0e3c5a88a55141a289452d8a410e762c8485a8517156a207c5ec840b02fa010a00ac015163901ce11d892f1356019a00ac05b002a01cc1a78885035e2952039c01500b62d4452a898d0e760e3c006843d117a2a740d78ab505d206b403987fd194230643db923e835f2a746148a0d001a459411591930c8a4284578407396a2294c9cc8b7514b631dc5208a55141a1cec006843d117a0ba460a81ad187624bc755811b13560fac13493c7041220cc2729064802b00341fa805b02be00541a7822b05f601ca075c3b10a1a02ba00ac00d07ea016c00a822b05f6057c039caf1275215f4175401596a2)) (q (ReplayFast.packedGroup 6 0x248c6938dfb125d036e5a88a5b18ee290452a8a0d0e7609b415e86cd106613944e240d18182495496940c3823e1b1cb75826d21e101d652e894d124a249c4ad893f1c6201d2060cced0b0626ec9698e7118160a6c51c40bb85d249449cc80b996c217e4650915e80ff1ed4591407780fe2952036c0ef15e20d3c58e8ab501360a044458a55185226346318cb500da218403b409b800e2c9a036c06d111501de42f869900ed020640785fc80ef1a5c58c816480e70f9c633811d176901be07b8f2b02e501b652a8cff110e29546318cb5141a389cb2689231fe24b8417791dd17464dc2023c047110d01ae87b88ec80cf4dc4a7c826f051501764458a5319da39c436040499116011e79f8a54802b11d41dc80e480230ee42cf400d924e127c4864007801a01740038e3d0029001e024805d001a001c04d80c311f20632003c07301de01740068049080a011c0038c69002221cc0409653068e2c7454e8b2115962a0c17884271b96397c5298b75194a40cc92481db21290176077805d0092003400388f9080a1f644728cd110ce00440b1804700d6166469e8e1c80bb003402480070022058c0338047153a2c745788b2108f62b2a008c00d02c623e44598010809303bc023800d000e23e402487d900de01b402e82a900d72a745908acb175a2c7a02ec007009201bc00688f90fb201b4a328067069e011c54e8ab515e22c84565857d1c562c7c70e849900ba29544f3405d8afa30a44c68eb320a616c42d6904109f901260068007009231a445980671c7a011c02e8049069e00340038c6911665194006800718d222cc71e8827008e10f458e8a9d156a2c8456591810e8601aa024c00700ce01dc006800711f20d3c0238b1d153a2c0455a8af10e8646040d6855b05d2295452983891642263467f8ced0d2e46843e48679078e01244728677071e19141214077800e003447c834f008e2c7454e8ab515e202e458f80bb164222bc3e49681101e1abc95983f51dea0a7c03b81ef01a20efa05dc7430ab502e6578857d156a0ba458e8047153a06b43a1834f001a10f445e869312762e64b408a0b13160e3c36484ad247d0206006840511f2594c7e7899680df003447c8047115e301c9de8bbf187901b67ab800c80d7163c34a81ad14aa296c506898d1be231dc36380531cfe17ec3d683d3150624ac00989892279017658e8a9d16422c0455a946506ca0bda024d681008f003400a80470fb21d7498282dd00dd011e006805d002a22cc634804900e60b14023806a80bb0124580801500ba0d3c0778073163a519402385830cee01b47d6406b963a2c8434a801500ba2ad4174834f01de27cc52a82811119011e00680151c7a011c0b180ef00d601ce03380148093003400a82dd00ba01243ec875d260a01be00688f90fb23d645d38f4d0a6a21bcc63405d801a0b7447c840506e220ac6268a4508aa053c65d844e8093005402e806f0092003416e82ab06fa003463485fb00e644141d488b310ce23e4b428493089e38b423c8ccd11a6130a039c00d18d2219c47c847108ee30f446984c3072614cc060885922ea316a024c0ef001a00540378c69075222cc47c8ffd00ba5f741a7888d14a62dd4a3290b915064924024406f80e601bc0778af1156a2c7402e97dd069e223452a8a0d1d12003400a88f90a164a2c2a74073801a005447c87c90a1601be02e80151ee601ae57897dd069e223452a857d00de27cc03591e480df2c7c3498b1c80bb003400a82dd11f222043ab805d18d221bc9878d07080e00dc3f9813700de0da40ae967280df003463488b30752011c0778049869e519458e8b21309a2ad456582811506109c4468a55141a26344d28a2513e6207c6bd8ca511e6012430b87ad09d60e7a02ecaf101de003400a8757069e011c47c805d055616e42878509291651945ea8639163a15f4590806d8d2a27cc52a892c80bb011c02e8067801a23e4033405d963a15f402e806bb29a2ad2033c3a90a161f8465d85431a51017626686950e8212ac0ff4047801a23e440787c90905010607b960c802b03bc003c01500ba001c0208b23008e00341b98b21120e01b420e98a4808f00341b98405120e22cc43e82fb232662942898d170a2200941ab404180ba00340038373080a02d400a88af0316030c322804109e2221c52a8c290086150c83a81c909320cc402f85b515e1010e278888714aa30a45788a9d0afa0d642d7805f06560bec565979b0cee0d8a020c8af01860034202818b0d521f3ca07833f038e3b6443c9303273e4424b7c84b116b2445c248961b0aca395c11e40079646019c021834f164242d455a8a9d11d24e646418a5514b6294c52089c9143a2dd41bf8c15002a5a04003806b039619143a58a9d315630a455a82e900822bc43d3806f28ae2c04bbb8eb30b0a011a037c3a9001a173c1d8821f110224e45c78a211942153426a84e7093202ea036c1cb00d712dc6d68f650cea106c0924067956a0ba40208af1008642d459081f7069e001c00a8dfd0e8e295452d8a53131a290450e8b750f4e241c7b292510412072c3228543213609742c48b1f0706078a021cb23002a001c033804100865a02033c7cf075200340948543083a06ba021c15f00d501060038015008201744838437075e0ea40e5840d18e217ec0974041886e00340bd818b187a) (q (ReplayFast.packedGroup 6 0x21dc35586ad070a00e40d081c50dae06f458f90b92cc2095c33e81e2837b11ac0de821b88a6116401441bd8436179c02f850d037a369a176c88b14aa263463182bf0dc61b9c3d081a11182191410d805f19910b362c785fb20da3e04b94406585ba1d7445b86a90f8e24d416685910b1612d47258b8f2a520d4c0078065077e005c22b823085d742e40db42df905a2b2a169c3a5129d0b3635487c706b90b2e45b82a11435057e3d088b7101e1abc959879502be522c27f42c9a4aa3d2449742c7874e220447688e908361fcc92a827f0c46248c5c7846b0a2a2cf215fc12501dd001e00384ca856f001c25042b5800e0de2156c00709350aae00384488553001c5e3429d800e3a4214dc0072c4d0a660038ede852f001c3be4293800e0dd2062c00701890a4600390d4851b001c20b428b800e644a141c00729a509d6003963c84df001cbd6425d800e516a125c0072dad074e00381d28487001cbb6423b800e4bf211ac007238d08ae00387ec831f001c0c74189800e06220c1c0070305089e0038aea843f001c5474215800e2d0a104c007167107fe0038b0c83df001c33941e5800e1fba0edc0070fe1072e0038b308367001c3f341af800e2aa20d6c00715ad069e44488e91bfe29543068ebe832b0e9c1d7806f032a068e3048486824b049458e4195916e066403795292c1a0efc1248b8f00520ee42298486824b026c0ca8125156906661d384590f9607c2092c7291112296c50e8a5314aa1a4c5068c63031a2dd417480730249065e03783bf12d618a428684130479065600c8b1e82771ca44448a5b143a4fac52a924d0d262834631818d14be24740ca813b084a4edc485840e832b1ca4349880927d61fd401783e31312089c633418d8f82230c13686c6831719f421788ec830f1ca44448a5b143a29540c383d92339061e6318cb10e521a4c4048d3f030b109c9514181931a291c78c84fa824b30543fa40bb855a248c036c3e32339006658e806d156a006405d809b024a168c3da8b5f16a2295452d8a5318c629045ba88c307ce44b43da873b06c207dcafd915f10661ffc3fe82c309c62612092cb1d156a006404d8d3311122954631912d141a02ec03685a30f6a2d7c09281b3118505a61d381688177006455a809b163a1cec5af8b5102e6193c52a8a5b14a6318c5208b75225a249405d417b8c0220c20b9c7bb0c9a37fa0b4c5d1285d006600c8165956a026c44581639922053a0afc85329161e520a7cadf084209aa09ac4210309043e3d098050d5e0e9440787970f2a522c6df818081031e5c74d8855053a0b7a020c45301d5006658e808100322ad404d8b230eae0b74087811500da168c14088891bfe29543228c6306123e140208b20821f222c52a8c63026a230c4608cb514a62dd452d89c9141a01b42d18b0103660e3429282810612030c9238b2110be13048cf810e826b0b743ab87a1300a0e948a585d10ae6180a094c3b90f3d043e4448a55141a294c6768b751ce24e4c5b0990302d102060408b1c80830e9c0204081821e2c8a020c08101d61f2c7958431049e0102087c01b00322ad403685a3111629545068c63013632d408788c111861d040d98125a49e2a72087c7a1300a203c2fe8aca819f004c05f40cd960619dcc2f4019963a222c003809b00322ad452a8c9118c6043c09287570312085406687a10d5e203c42980cf29164e22092cae729b609aa087c09b156a0064591874105ba1d5c52a8c63196a3c745298b750dda01b42d1810f1102045446088c31f0a19341e38309124a0ba41c68c1516422d844b3880f055e22dc7e8854104fe00fa08ac7a10c4e6012087ca5314aa0c24074c0c1160102960038624807f029401b401980322c7200ecced0b06034433889ba80332ad400c809b23be007201ecdfb0251007654e8dff0c9e222452a864d18c632d4491892514a62dd452d8c7713de26340d692090532217c8fd8c1519922d8401e867b0c3d006655a814f0032477c3768889192238044448a5316ea2a541c681348033001c0a78ab500da168c1258aa92c562bac44480e914aa297c1c78a0d131a27bc48e801d0032001c5758edf26e5007600e85270a521474364934b10be1a6434b924b0c3a255401e890c803322246fd8a5f123a29544f7898d141a04940af83dd25ee374418786c9007e043c08a886305da0064222861b08fe108c33d8b6282bf37ec82c89230253495468f903c824b04a4092414f956a1bb421e91df1112294c5ba809b071a2a7409ac7c1111229546318f1d0f7e24ac4c482c7124e24943d58a5316ea296c63b81ad04023aac60a81d7117e2d8482d867b0a9504a608e811f062d04964fd8658803f02e45af87b516a2295463188c314a64e645ba8a5b14822694506873b003d02e65af87b516a2295463188c3023e4e6452d8a410e7654d43268125124a03e46fd80b8824b2d7c3268b5114a64e645ba8a5b148229544f78a0d0f6a1cec136826926da36d4417885f10c21a5c92880b91266273c4de896f09ee434419e834111ce3ffa07cc88914a62dd452a8a0d124a48bc4b682f1084e40cc90987a303c9007e08f87b50186218434a869924a202e44a9897f135a27d432a801f047e0fa4213912f1cb1039621392510a3501d6009807481b72d7c3da8b5114aa318c461811f2a6a457432680db245e) (ReplayFast.packedGroup 6 0x29545298c63131a2dd42788111225a4e6460a8e2315962a7417583a705be2bc412985f90c0223a4aa186750f421e942ff8b2081174da4578402b869e2ad4114888b0292006421e8a5514b6294c631898d005629045ba8111225a0ba49cc8c1515061d1c78c82eb07624e6401c87530d4e07dc4408e2302f62b2c57883a732364a340458b8f19de287c21483b9045508a64458149003210f452a8a5b14a6318c4c6802b14822dd40888747225a07dc60a838d1c4605ec11482ebaa6a05cc5c3422991022b2c57883a705bd05ee8968253247617e40bd411180722c8a001c88912962d844e7893314b62874773905b02e6290452a89ef066608a43278c670222181430e800309ed094e89693ca84531cbc3fc939902f50836106812e83531a048264149813608a401c971f02922ad458f8b2304a62a74b358a8316a60ba40d48a5514b6294c0398c63143a2dd41a080950ff2378c773869d121a249c3dd88c10a42550a0a4cab5007208a4b8f81491116295452d8a53143a2dd4676905f163e2c8c1298a8316023b9c174809d273249241a08ec70de20e6a0a4c03903ee08a4b8f843d0b9e417c58f8b2304a623a45a98c2105d2052452a8a5b085a01cc6318a41225a05ec3dd817327c50b3e1d885cc8453026c167822900722ad482f8b1f1646094c54e966b11d22c4461082e903520cec0a48a5b085a01cc50e86fb1982465c0b9893885bf17ec2c78a2105d619146ff8e150f420b7c59042eb993e0e4a16fc31914e2017c23189b4859f026c55a843d059e00e40c7834f06fa07dc82f8b1f1646094c610888905d210b420d8a5514b601cc6318a41225a05ec28a83c109b505ee4928efb02f50b4e14d8208859f00e4bf842cd88b212d41db852b0a7d00e61a78038858f0f6495242578e9a2a72052c0a503fd09565768e3715b109163f981e284031d3c2c5907109b216720f1d2d33179074629383e125f107163d08dfe837b4e3405d418191163244135416b8e9e528438e886705f105960f597708267222c5298b75303904be6318a2511821ddc3228552810b204c908408192b638c203dcc97151101de5b592511e36498a024cac3159e1564549403981de00e40b2403f901e020201cc2bf007200fc024807b1642026c55a888b14aa294c6318b751e3a5adc032838d182a40e2032c3b526d6248a024c09b156a209c0248af10c9215f4445807713b9012604d8ab5057e1bb4413888b05d22954529802b16ea33b4565838d182a012458080c10b064e4c18185851d662d8a024d1712a521a9c1a982dd0e9e22046838085261e123c3148037143e06f40b58433106e56ea01fc09b156a0afc01c874f0d4e00fc578888b14aa294c631802b16ea33b49d28acb009201ec0c08b211602515cb5b8e71071a1b02024c09b111629540158acb15e2318c9d28a5316ea1d3c353804916420194b5b8b0128ae0e3402e403f80720afc01f801b00f604cc565403f875e0afc8b8809b156a1d3c35382dd06a600fc08584531642222c52a8a5318c600ac5ba96b7159630541d380f7025e11cc33a82c6837b45c4353835300461d3c440827f010a188c2cb406591024c3c28680648303220468383a30c520f14018841900c904ce1d783a7026602cc3f48453025d04ce1d3900880f717bc525906e80cb0e9c68383b10c5200dc07e823d08e604cc29781ee8093203c3e385fd048a41ba01fc74f0d4e203c03d403981de059401c8af1007e2c7c55a809b1602515c4458a5319da39c452a8c63274a26344a598ad207e1b0201fc06500722bc401f8b212172026c55a8b1f2cc223ac4458a5514b6318c50e93a527a25adc49182e91296291c8cb8ff103c2324a01fcaf101362ad458f82bf104e1aa43e3888b14a62dd4174894b182a00fc324857d009245fc84d9068807f22dc2e783b100de498c20d803f102614340758181029d00fe03783d1116e1e5c3ca85f30c5e093c20983f3007d060611e852f2a51053e1d3806f047a0ee42098b8f0b65019655a809b159600ac52a8257111100e6077806500722c7c55a809b15be2a740b185588073019401c888b163e2c042648a9c8147114c0144039956a019400d809b159600e458f825716422a7429b888880730afc2e7843d104e1f1c0638b1f04ae2a74b35888905d206a452d8a532e8631dc50e8b75085a10bc66083412cfe24a410082cf128e068405186b9136a00e2042c75d0f8e02142c58b8e815b0e944eb4065956a026c032814f04ae3c3a032cab500ca026a03dc7c705a5019615f82df00ca054c445807b096a12cc5c7808503a20bac3f483af015902163ae87c71c7e1644b38407b80ca222c15f82df0eba24d4175962900f60ebc20d817505da0dec2e286ab08b2074203dc37d0eba24d4445815305be0bacb1483af074e106c51085dd0b16074403d84590b95019615f82df0b1e01940de84b5096602144458a5518c612cc25a82df03a21e843f488c11e960f9405681c50c9a2c7c5418b2100020bd40c040ad81ee02b20e8cb8f2a520b743ae8591174e00e40e283a708d60f0c4b583bf296e074412a41c594b6287458f90b92cc2095c590867d0d36078a056c3a708a605da042c5fb010a1d743f483530b2202b2042c5fb06fa02140b783930bea19143d082571bfd06f615f875d059a222c52d8a1d05be0194176869110de))))) (q (q (q (ReplayFast.packedGroup 6 0x203c31b42898012203c35783370c69037602480dd0eda1bb456591df1112294c5ba882701cb0bc407240dd80120ec4440880f074a1abc3ab930f0c463f9c13f95752606524423680dc80ff01fc09e424384862b1202dd6a315962c745918b2100b64962135cacb22ba2c8a084c009076606e40844253875e0e94357802708b2184a125c1350115090e8ae8af884570e942e8422980121a9cc874223911629546148c630b5a571a10ed25503c5082644581fd98ca022a0fdc88b14aa318c09e87a11596297c48e97ed03120124b58880f10aa0acc7e98ade83bb04cc58041d38d4e0c8a0e5c01924fe192446082710afa2b0c9d389dd122200844a089d3070201c20e2c88918ca5a8a0d6cad323322b9a0d4c04715f1067e91d8144830f2b2c5918adf18722c7209accb7164503d6ae2800881c7011c53e40a19112295463196b0813f00241b9829281030064566818d245d012609a80490412090c14d8009009204d4113808103a633741258cfa809301240c3809f159e2cd48ae80f4813f027c024c187026a0204bf68049159e2b8c17883cf01422ccc4458d711e961ecc648864d01c5028600488270eda337428f8aa114a6279a024c187033e02840cf8bcd0012067c09a97ed030e020466e8049152605ec529974309c22264430886305e60bd419c880b1bf613120cfc009026a5fb40408ac305e25d0c54a8cdd2d410286445841f14aa297c0508c63123a4e0c63d917f030a1f149b98529170d061e0c381352fda399c0cf8acf166a4cbc75d419f830e027e09a97ed1cce020435d8c2115a64cbc04f4191874a161a0c3d7e1026a2c7cbf6818901021aec8a788eb0fe602b465e809f15c9060e00483b90cc1060600484b509661b7c0894135826a4cbc00481350102425c0bdc7350e9a2a82022c889030a173c05a804482c7009c35483a5239a0edca5f404594a62dd452a8427008905860048be7005207bc0e480090c860cc20a4c0090fd22f9c01481ef03920a54c8786eb10de21dc111817680f701ec551413591125fc4004808114a62dd456590972cd640ca092d123198210fa089d30314c22fa204bc6450389020604d809701022ca45708acd142e5f7404fcc211112466452a8a5f0142318c48e9383229e4dcc29492f88103025c040809f159e2b8cbcf8b052fba22248cc813514aa02846318cb1270626ec3df90f0813f025c39488890d26296c50e8a55141a318c0c6808115962c040d4809f0fe9028620f93b6813f2b7cbf693b6812f020404b8209035a072c0ff86930e520bc44448a5514a6524c4f94097963a020404b81130919025e04b808102262b3c5828af501420bc4213888b245a027c52986950439044e04b87291112296c50e988314aa28343498c63031a30a4040802e812f020404b8009024a0dc45658b1f01022dac1d781530e5220040898b20805f2c045789457005d0206040809a80ef109c1788b7500ed051600c927f0f1249ea040cb1d163e222c5298b7514b628742e786930e52620c4048acb01025e6c1789251127104d61e788892332295452f93b70ca2318c48e8cb11bba36bc4668c59088504be2be864924f6456c0318058824b2b2cbb08a5316ea2c7c9608a9c8103061c58f400198c660147448117286e006463188c307ae0f6450685a301021b1436396eb05ce1204bdb8923127600042c64113963a00241d285a302260f1c1ec866310f60b9c58f888914aa318c6588a5316ea296c50e92510fe9044e4448a5518c632c44d28c67118614a487881131d81047600480872b66114c22c82b882230e9422c850d059d02060049055164100e61d282ce80330c1c004c34f007200240c88019033e05840c180810dda077415f82e91b4a09ac35d898f133604d44db8c6316ce35648968d27191649443dd811d170d002655a809b025e1d1c08880190012049435d80810dda222452a8a5f131a247409a412f82220064004803929b6060208ccd2705d5044600c8ade81eb4cbc4444081807200640a28081003200e414c82d2810300e400c800901024cbc0b188888103006401c8e5a80e72c843d28b2280d70e9407a40698cea04ba00cc01901dd00ae4458a5d129a296c63b8a5518c61d240168013005602fc4628119023a0d22015cc87002600ac034892514b631dc2fc8b61051223aa034c88b14ba2534340806a80bb2c247f68a8a805f597c02e402d8f7a0af4461826d1f8d00ae3dd856d1bfe14941a1401b8a9200b200cc09b069e2ad400c8039111629744a68a5319da2dd452a898d18c610f400d8b2315062c0489682e9273230546438fed1e3224a45b0895d04a624947188af10f764aec1d788c100be05d4939401b803200e44458a5316ea296c4e48a4114aa263463180b500362c8c54e874b160244b41749399182a388c643892916c2250412989250f7623042928521075613b40fe81fb06264fec9f8401b803200e44458a5514a62dd452d8a4118c610f40fb8b23160244b41749399182a1d1c6438073005e2d844c4892505861eec2f04019869e2ad4445817b02920064015801b007210f452a8a5b14a62974631898d14822dd44a684f1022244b45658a83153a4e6460a8e2305d601a41148af104a602048a242298762220453883b9143d01a654e8069164242d4650940082f700ac00d80390622052400c88810072) (ReplayFast.packedGroup 6 0xebc83a878d0146172a05bc009074a0ebc35386e50dc6162c1e5829503820b445308453220e5afc34740b1809200ec06882571112295463180b1016e022c024803b016e1d3c05886a70f421b8c24c81fb0b4e2bc205bc889016203746ff80090c8a00ec024874f285a0ecc5298b75159640cc72c8b6b1c2e07543f98675028e02dc0b540dd9112294c5ba8a55134a012401d80811596037463383d916422dac1da84271cb20bc43b78951225d037659088bf084e2dac17896fc81ab00644448a551852319c3c485b481a300243a786a704c211740e39085273e1fa2058c009009200ec050917117ce1d3c114802901120bf4b3880810d4e0ab405887a11bfe19142e58d1b09665702058c009014245c45f3874f045200a404482fd0602162c98196bf00120204156874f0b164c0c8839671045245c4014808902ea171c093972b016200cc018824504010286004917117ce1d3c114802901120bf4b3883010d4e114c2e5865b0b8e12cc1b9930308ce05d4b9585e9064502063a78229101e17bc837893521524b640b390bb0e39011600c82d9300a422c9888a3101a900ee01d8045120d015601e83e100c9011601d8045300a015401d80a080ff002432283af1f4212640ec405580fa4d9c1e78f4a808b015421e88270076601402486ed01ba477c8ed888914aa294c5068c630102230c1ec83d7008a0394324864d030a2bb40688922808b00ec21e80dd23be222452a8c63141a020402a91db104e0114072807f01c5039601d80dd23be030e06191da808b476c8ef8045018760144448a5518c6230c5068b1d16421a546b580c281bb0a0402481f7087a00ecc0286ed111229545068c630102230c1ec83d7003260144448a5518c6230c5068b21163a3e8425480f880ab03c48ef8055087a209c01d980500921bb44448dff14aa294c327864d141a318c5ba808111860f5c49180dd030a087407240dd801219142d195b314aa318c06e8b1c81e301243ab832105020772053c00911021d5c19083712b5a56cc2fd80870a72029c8da935b1daa124a02ac82700aa477c01d9805111a29545068a5316ea318c2d1843d1e9637fc04083c70c8a03c401d98051bfe012437680e5030e04bc10240f180120ebc04394cd2ca6172c870864080ab35740048371034a0ebc01d98050092045c4618645078e015407d80872ca60a1cb3692d50b964c0c8708177090a190423a821101e24c5a0eec00900920dc421e803b300a22246ff8a5514a619145068c6316ea020446183c700aa03ec04396532cda172c98184851a0506966ae80090b9e10f401d81170c8a56cc02a91df111229545068081030f222403b8a52825f222452a8a0d0d2a030a040d805022e230c08f8ad1159a1a54b75808080ab002400b804906e21d5c16e95d5046607540d0888b14aa294c5068b7500760154819807d8e822b3202ad03315a24db4566403b80fa00ec16c888914aa318c0c3403b80fa015401d88270eda5fb460780490dda2dd44dd80e5158d00ee02a807d0076477c4448a5518c6069409b968714be24745298c29104e1db402486ed03ba5c9c63d8cb115b204bc79f41dd830a192456f88bf1a3a107c6ee84430aa20a3c51c4137958a3bc4566403b834a0124440807d104e0154357876d0eae4c3cbf68d07006e04dc4458a5514a6318c5ba822f191615f4324936904465c9c35f803a834b012403e81dd0349075e0eb823e83bb0024440880f0d5e1d5c683917d0c4609fc0c48ea126062984109820b065901f603e81dc8513012437680e515a5077616c888914a62dd402a876d00921bb4565915d01c901f602a807d0f420774104407d80fa012441380550eda1bb40ee82c50476477c4468a53018209bc7768b0284df0304576423b901e1d5c16e82932296215c433900f1fcd0776024812d23be01f4413888914a601543b680490dda03a2096c0090eae0b74144914b10e61c1203ec049104e01543b6812d03ba1e8403e91df111237fc529864916ea08ba03ec0090f9a3cac440880f0d5e1d5c9878d070c4609fc11d803716ae01f4655422f80921bb40728ac480ff006452a8c630c92193c3268ac515e601fc54b41fb8c922bc2096c0090092209c3b681dd066e477c09641dd809218b40d2d1df104e1db4096c22f1111037600c864f0c9a2a74541807f996201d202ac0dd05b2222452a8c6300aa01fc09640d589560f5202ac05501ba03520c1c00926060ee40c184030c81035656581dd163a0354591413f8fe6191425e4055801203741d280490d5e22041d88055057a00241d283370349015600483b10092220406e83a50d5e04fc00480490762220406e83a50d5e01540fd95c0848f00241d883a50d5e2204ae041fb874a01ac15d84be80ab00241b883b111020e94357811d04a621ec5f3831509aa01ac0c185bd00a9037602480dd03f6477c4448a5518c60a6a026c0090c5e4c0c1d28795076e1e5c159802904de091c026832e857b3e2400895c0856718bc1d280f1286a119a14dc189021e04f20fdc0dd00921d5c0fd40dd8eda03748ef888d104e08be5298b7500921bb40728aca81bb002406e8049074a1abc1b8875705ba452c5f3888b14aa318c14987a11e561f34460829b002e5754a3c90a917a60ee4117429b801219144458a5316ea01249cf966903722b2c1d982fe8527)) (q (ReplayFast.packedGroup 6 0x96c66c816f2f4600a208ac00905ba1d5c11d914b1e562f9c041816f2cd21b3c06b82af3251041600480330002008c1a380df05ba1d5c19b810510ae1fcc5ea800911de0454004811d095e07640f18458823b00240439303290e5cac0f1846c822b00245f38d731ca5041600488ef010e02a415c857302de5a1436740a9801214d429981d8809741fc00440338046012c0048023006603c400080d12dd20d1c06f82dd0eae005c08a95d502ca08cc0d080a902e202dc08e803702663abcada810482672d5ca4891cb1629047668386911b7904160b88b5703f23abc28684d52aea001c0ab8d4e8153002408280a9063a351c0ac814d19b102a6004812d066e2d5c16e875711021c1405380a9006e1c3438a949110f612bc1568429092d04160048b570eae2204082887726060c7468384d5006e17dc747815119b10416004812d066e2d5c16e875711021c14054870d0e2a21ec2fb82ad0a1902a600480a716ae09fc42b8a610a6a5b3c2e540a7902a15c442b40338002029c004875700460d1c06f80a916ae22040198105260502a644080a91d0658945ea8f908067008c1a380df0066026a06fc00903d23a5a019c00901a20b743ab811500662204011834701be2f5401b827f1d420abc0f58efd2e920cac0e1845104b2486206fcb571102037c082c4d504fe34542fb40df80123bf4b9580df02aa11b4729808b078e29944d18ec1159500ce0048757110200cc40a84d71a0e155cc3582d504fe08dc73e887710ae589477e972b082208d408240a781a2029c08e41318962387200ec0010dda209c09b888714aa294c63182c71e7e2bb4579826f003a32c4032412f9e7e2bc2000c001024f1a14011411386d62a5a07cca8506da2b82027c04f001103c61ad821e8003000404d40e581822c12071c6c72cb902de1ad8a7c8003000404fc04b004500060048001104e07dc84b809f2fba221c52d8a1d139202d458f8b1d2f362c040cd93eb1d6e154448c409f8072008a033c27b163d0006011800100970d6454e40018012209c0119097007202d400097dd110e2954631804715e200242e78023068e545404085fb013e4d3404395ad10ee19148da90e1022e2304a828a4d0f420b4201cc35b1505000600480190002425c0fb8acb0b9e02d4bee888714aa296c5298a0d18c628745ba8b1f15e22c74c21979b0d26202492691310096019c4498427028e07841a2400180120ec484b81f71596173c0118347023a067452a8a532fba005c00083a5007221b47cc8e6f00124c0c1dc8877074a0b747d981290f2a293415882a70f960a344208230807300243828459240200e2040c0090bf61c149a685392b5901360048371042d0126004875308b900ee0048261066e044a011c09b0012012401d804d01e2222c52a8c630102090c32488c100461e8413084f1035a1eec341876d24fe09c44f7915d016e072a040c081009a03c44458a5f123a29544d28c630046039434180e32dde22fc53c91312ed2107c22188cd04be1112072c3a5007601243d0888b14aa269463180230d4e039445f95f881e303c4040c023010103c6004803b00921d3c11480230d4e1e84130807383124d62026c0230076012403980f9009a03c4089c00904c230b4482828b0a7612cc00b8029260619ac142859a809b03e40398023009a1e94a5c8ae681f301cc011803b00921db402680b101e313c44448a5518c604f2058c0090ea630b40e38b1b09660224058404d801201cc0268023007601243d0826109e222245298b752fda0a24475882900465fb44dd8a5b139231dc520804900761a9c54e8adf1596393c1b140b79112297c48e802322ba2b0c5498d27058246946fd82ea80e7008c03980819aba04f2039c009009200ec8b8874f0452008c3d0826103122812026cd5d00e6013404080232ee6230cad58ea280e701340408072809b00241d7802300765fb402687a1239a022422985cb09661b84058d3032455013600483a500920ebc01d80230d4e0984129822b01ba12cc981855f11d63e8c26c87f30cea1e5c152871d0dbe073c0268277050611ca040c009075e012401d86a70e9e08a404091710052022422985cb0966222c52a8c630162070417e93af20e102c6004930308ce5cac0bb88673286090476a85eb02b6373203bc009239a100c353875300f21172011c0b1016e222c5298b7514b6290452a89a518c609ac01187a111862b2c59183d70e8e450c03b8e1716d640cc72c842705e24df40a389330bf225bc4a9897f0272075c89740779b5a3d94578937d08560c12011c0b1016e222c1358a5314aa269401d804915962c8c82b8b21004601dc541402380120dcc130818f0d4e0e9407283c701e2008c0b7912881e3002411583a506e609840b0802702c60edc894816d049903965658b6b084e0bc43f9953a80ef04cc03b40e38f761ec459d40b7801202dc058803b00920c042788889016209aa05bc009016200ec024830109e20ebc0718dff0c8a02dc07286db0b9602248e6890681cb002405b80b10076012418084f11112038c6ff8a5518c6230c1e3864501ca0bf40448b1b120d039600480e50a7612cc370811281cb00241d783010b9607641d18a60816f02c401d80b70091038e3d080b7920e00241d783a504a62f9c05b80dd03021a2c17e8709011229dc09840dd8012) (q (ReplayFast.packedGroup 6 0xe7428687910479013e004804f00020bec06f80ad02f61a9c3928229008601cc3d087db010662941a3820901ae3992056c009009e03d4353874f321e02b400082fb01be010c03987a10fb662941a3820901ae37fa080c00905f622dc35480c7322203fa07ac009015a00040278043104e062406582b7307606dc45b87f313ad02b6004800105f6013c06f8043015a1a9c3a7990f00e6020e00483a70f8e1fa41fc80f701060bf48d540e181c20022078cb0501e215ec73840f1960a2bd4599857b272624da070c07707663902056c043009e0624b9888eb0fe602b485c40df80120ddc0e3849501e9013e027809a81032bd46fd80de806754043248adf0c9a2a5c579803315ea01e6bb781bc80cf20242ba404f809e209c05a91df00f2020403c804f23be010c0c48001110e2954631806701ae23040af811681af002402186452b660432033c009009e041c02180792c8a477c4438a5319da2954631818900020bec0338d71022e0f1c45b93f327fa0ef46958f710c56344a033c0090c8a56cc0334079809e477c0218189110e29545298a0d18c628945ba80d72c8a01e4087980701b32c8406c8b1c81bf0f8c3fa40d980321a54460811f00020e3c7d096eb031a0084495922f13a6260c2108ccf19f614643d18d6481af5404068d83b0002012e03b804a809f013c04d40c595b22bcc57a83550275013e14080c5009e209c065c0b50101013e004804300020bec027810c818b026c0fb804300f20a0405bc019300a00041c78887242a29545298a0d18c62dd402d811707c60f8458e8b2106aa10843d1869526da5bacbdb4079800201dc140804a80ef0024037807880970024000806f074e0bec1d9807720c225ac701841b191a10e4475823d02b21fcc025409fa42a001c7a5404b8f260ee43c5804b0be501e612887eb0d6e4cd43e5865c80ef00244438a5518c600041d383c7266a2454c0387cb0c8a07c2021c09b001201e404f800107de0bec03b87a930ca0dcc05a81fb0085027e004837300020bec1f78077065621f477e98a508521ea40138329032612c41d98497074e063c894951b02da55ac01b847109a63f5cb3a4079801201dc1b98001314a0bec1f7832b10fa3bf425887a930ca02d441387db1c3a05ec03c8081910e04bc52a4079801201dc00083ef05f61ea41b998a5065621f477e84b10fb63874013832903260e9c1d9887b0002054c028817b2ac901de04d800900ee01e4690800130ca10f405a838f110a29545068c2918c6016c5788b1d0102002400c8d21087a00041c78a3104ea18f43d092151182424408f922f03562a7203cc0790135020616c8001071e221402481a914aa1eec3de807d9852318c0a24079801201dc16c800130ca10f41c7888514aa2834631805b00fa092c03c407d80ee09d203cc00907de01e431e4077813600240009865016a0a044438a5518c62834413843d00020e3c02d812f00ad016e00c8117300e2c7408f8b210d2a06346cc922e80af002400083a707de01bc5b687eb08360ecc4768675029d014600483b1074e0fbc17d8196809307f44434035801248549e68db68067044c56c4025852e0db414e40018002049a011ca9706de29f2008c3a50c410006000809e8017006464480b701e20b64b748f8f0f6a295c52a92150ca6194450683d506b6533a000c0090002008c1a3818f00160044353804d098e1d4c1308c2d038e2f74024886d00ee031429d848500522f9c25382d7265211c2008c0230072004401a809b00020b6444380330016008c1a3826b004900d600082d9110e2954631809b1596109c70b8c8b16462c042ef8af0804b002404388ef004900ce0008906804b002419b86af04a61c1415c8453030500460118039013600240008023068e002c012888514aa2894631826b00b60ec400880330f42381c03c4033876e009c1d286af14aa318c309813f0f29004625f8011048d009600488810b1e021c2fd95b32b5a02048da853910ee4c0c1fe8be705721354112816f2ca100761ad829c80170004bf8400786aa4d9a000c0230d0e027c011803900660004068809b05ba008c1a38105037e045400387f317aa23ac20d8e53078e601c5358c91110e2dac03e4007800203440828023068e00cc0df8115013602d406f8035004a0144298853d003a05b4065800701ae57ac0ad800a803b002401a800101a204140118347006606fc08a80510a7a14c416e87571e12009406f801d0d6264ac00380d701b20474234886d02020cc200ec009006a0004068810500460d1c01981bf0136014429e853105ba1d5c78480b501be4c0c77e811d2bd6015c62580e1003a385c03e411d8012035c23496d08203083c38d40e1890e09044378867118d014601a82dd00021d5c42b8535014e384c011834701be00cc08281bf022a009c12c802501a2026c05a805102da032c00380d72bd6525c005c24105020072003c09b300a017c070800b000e312c51a40e18012026c0118347076619045908281163a09e444340cb80123bf4a4380d680a31d5c01b81eb24320b8c20d95692852312c47640358012000406880330136008c1a38105037e0454c0280df0eae2f9c01a823503ca0ae40f781c32b32017c77e81010e0e032c35881eb06be10ec070841b02ba0554120800700a100d60048be705ba215c2b980352d0a) (ReplayFast.packedGroup 6 0x164179920c819700040258039800610f4578803900062bc421e807d019609d203ec88714aa318c324807d1181032e000800701ea044c084806f029e506c0d540398196001c01c40cb9d126014000838f111237fc52a86530ca228346318a25118605940c6826316522cacb2496da816f22dc218824f037901f62be864900020e3c44389151c662954138852700f90076327864d0d8e06340b7817f02fa24ec2c186110ef62c1a001c0b7003a000c0fb80cb1d12001c06996971bfe29545068c631186047c91296eb031a1b1c0b781792ce2001c0698e89163a0186003817500c1032e13a876d016e00740fb8007104e027c08c80d32d2e294c08680e4816f02dc74480010362068400e8003110e295452d8a0d143a038a05bc001023a044c07a81c1019207c400e88b702a63e52020cb2d16520ccc595401d84ea0074020983a81573a240038b2b2c9203e40d340619bfe22243228a5501561712020c01d104e000c0fb800700020104b4b80d314aa37fc631864d0c9e230c0308b2915c245fc6fd938d2fc9018656f813b163d00760018007000206c40d0801d1d1201846db96e880c3222452a8a0d0d8e2c7200ec001023a06143e580ca800701843da8b290f7a209cc0287a103ee001c000801d2ec63084210842f15c202dca9a80028193060c0e44061964660143d080070192035c03080d28233221c5298ced0205035e00380cb01a5032606498050eda07dc4448a5319da035c03080e50206043609d80cc8207001c53d8fed15b50186c02800102c622dc0e081b10392054c03040df9da604da06bd8050f42032c58f81f715be04ec58e40cb8b1e00040b188b7000e047408980f505ba07040c281c903fa07c404284af0a0207d41928629002e073c7cb8230819360143d081f7000e000404f8b35165a02dc012813b15cd02de1d788b7023a044c07a81c1030a060c0e481fd08b207c40088ef9015e12bc7d8409f875e000445b8007023a058c0cc806f02a2061401483bf0112114cb874041875e22dc08e8163033201bc0a8802912d60102003c0070135021e00c8a9680e3047c57c8b2d0ca212ac105404f95ea0ccc57b404982fe05ba021cdfb0231001e08180070d4e027c043804300020474027804901161c9453584ef122d013e0278103000e1e840c384f10086040c00387a1030e59144448a5513de318c043809f03f6319c1388af1019615f491d87a500e1001e043809f00860324003409f8002040c08e809f0d4e013c59180b70e4a1d240b58a9c816f035c0438001074e040c08e809f0abe013c5918043110e485452a83c71852318c5a49399016d035e0438001074e040c08e809f0abe013c59180430f421ef40c39645080229546148c63273200ba04fc04f0192027c460854714d5027e064804f0086021c58e8b230e76027c723921514aa30a463193990d0e02de56f83e1005d027e58e804f16461cec322804300020e9c08188810762027cb22888914aa289418581c71641027e58e804f16461cec32280c900020e9c081811d03ee02dc35780eb242a093c40d83c701e604a42358192810f010c04f808703c6043204fc0870086027cb22804f1a42222452a8c630192035c46040c9809e04d2043c087020600041d780df0d4e04ac2e580c9096a1b840ae412b88b2114c0ae810f005103261d78087023a171c2e581d9096605340db80c90ad5037e021804f013e591400084f11112295463183af074e021c081811d0256037c0b480fd0236485446083c70c8a07842e593fd21c234ac7cd847482d30e9c0b6821b075e141a06fc087072643ec1d184590971027e081804f0002047406f81c3026a027a08dc7a102d2145a05ac11d074e0ebc43d4071816a277408d8021124e274c49f838100e1040e021804f307d036e52d8a1d06fd00561d380148033006406d40b9803202e200fc019003d01d600c80748013040c00440e781ce0022046c08d0011082e00c83d4840b15bc00442038c7a0022100c63f001107f6331800883f308b400441f18cd200220f7c66b001107962cd800883c70adc00440f381e6002207fc0ff001107869f9800880c301840044091812200220eeccdd0011076648f800883af200c00441cf905600220e5cdd9001107264068008838f13cc00441c3842e00220e0c387001103b60768008837f2c2c00441bd99a600220dcc203001106de17e800883630a8c00441ad85b600220d5d1c1001106a66d58008834b2c6c004419d94c2002207dc0fb0011066e1e58008832f50b40044193a0c200220c8c3370011061e1308008830b1c1400441838f8600220c0cc0d001105de5d7800882e328ac004416f80325eda0b6c335001105aea58800882cf64440044165803248ba0b1d4a3001105860ec800882bf4c2c004415dad1a00220adc1cf00110566a1e800882af53440044155803253f20a8d335001105368e48008828f4cdc004413f9db2002209ece03001104e66168008826f3364004408981120022043c087001104ce00c81b0825f0cbc00441278656002208ec2fb001101c600c8070822b0fe4004411387de0022087c1c90011041e0e38008820b06e400440f586e2002206fc3770011027e004804300020bec4e083c7013d001e1048007009102b60a980e0809f013c04d408380120ec41d3818905f61aa403780850322)))) (q (q (ReplayFast.packedGroup 6 0x47c328816504d201c4022882e801700040048007000610f4578807d074e07dc00680b70406002c04b80ea80130074004800d000e3f2c54e8b1d00322c8a00ec0090096003400f81f30096601400f81f7001200340038001023a0e3c21e81850a2a221c52a8a5b14a648545068c63144a2904676811700ba193c0b2939521160b9400e8fed210d007e0fb804b001a000c0008031001a001c004804b300a034c6ff864f038a168c00186ed003e0f840218b228063163c440811d022603d40e08185036203ec093819d095e135424b8221042213e429786291042075c237803101210026025800d000e00247e581c5300a015a004c0030096002400681b30002016c0018009075e012202dc3af023a044c07a81c1030a032422c81d703e2170421480a90a7d002600480008097012c000811d000622dc01a805a80c30f84021405b910e01565298ced0081014e0c786af000222dc003811d016e080c05782ab0cea32bc98b8fc511da3d7c72e404b8006001c000800d00960ebc08e88b7006a1abc4438a5518c623044618645078e05840ba82a908be32bcac0401f800e034c570801f15cd012e35780b5075e04743d0811b04064acc07e804b08b2114c0a885610051012e45b80af090e32341db8180801b014c00698050096221c90a8a5518c6045c08f80550c9a2b7c32483e115ee016601e892280ab014c003805509d200340614057910e29546318a0d14a62dd451280d880ab0034c029215110e2954631804f822e283451281f7000b047cc028b21163a4db434a826d2dd6248c0b789cd000a05f427a404b80960034c028053110e485452a8c63022e193c590805515bd012e1d78003001a014c00080090093601400380d316422c7434a8060801b1db400680630002014c025400d8002000c357880f0542014c003800d036a013c00381b5000222dc08e8795053e06e40e6819d0a02051a006c0530092000408e8003116e00d43b688270dda001c0fb80d32d2e29545298a0d18c603340608adb255e108413293b70a3e25a443082f305ea3664099800c8093000404f804880a7014c4438a5518c6283421e8001071e016a029c76d00a6018c02b4053800601640339805087a00041c78887242a29545068c63022e047c0298059000e01a44438a5518c6045c3228001074e01dc20d8175189e117a03bc0010006019c1d38007110e29546318117300a2834089811d037a4ff4097805f00ee01fc542808f153d01de0038a89160e027403d4069800601640339805087a00041c78887242a29545068c63022e047c00480538c9a2a7458e8b2100a60592004c58f110204741d380b5001207e4358846b02d1019e0008113000e04743ab80f5038206140c182dd032203ec053862901be18c202cc001104e000c3768007023a1db445b86af101e04b47e5888914a600d402c87a11bfe1914074819480b30a84100829f0c52072404482ca806b1abc440858f037e03fa012c01b1c19000e01a8025300a000c003807909d202ac03b888d04fa3d2c52a8a5b0c9a193c1f08a1d1246016401e8b32806b01e401a8003000e13a44468a55141a00945908b1d00ce363c57840678006001c274888d14b628746489805242a01dc1f08e8916422bc40338b1e806b00041d380251d1260140018007075e01e4274888d14aa00d4744980516522cacb2480691c3100d60038001023a06d401a40778006001c274807715c101e60128003000e10f47e5888d14b62874b1a8077911a29545068c631d1260140018001071e09f490a818d2dd600ce08f8164804b09d43b68025006601dc00388870036294c53e8ff915d901de02b80d0806700943b68003000e01dc274976114aa296c50e8079006609f4633827100362b640408af280f3034403bc00100a21db4012806380362bc2027c7cb02e100960008025009e000c024876d104e001c274976114a6039408c8a5519da296c50e89c900ee09f4633827107c6318c003806300b2149c2918bf480ef0004012804f000601243b68827000e13a4bb08a5301ca046452a8ced18c61934031d38d01764abc9538b0280b337ec3fa4049916e04741d7819900de05440248192809f000401c80250006001c274804f0c9a2b7c58f8b1d00f22a72027c003000e06d42748001116e047413e8c670f420f1c0fe8ef91a5601269fe815a8073163c45b811d033201bc0a8896b032603ac12480a2804b001c0018fcb2ec2294c676802502a600e4020c0071fbe086201cc001116e04747ca8113000e0ebc0378077029e072c04940258006001c7e5843d004a319c0038fcb2ec22a74000838f04fa2c743df815514ba25340678a82804b000402880071f965d8452a8a0d087a168c326864f163a2a745418b1f149201d2010d805022e0074577401b8afa1924000838f110e01f448a8e3314aa0f8c1f08c2918c627bc93d88c10a4e008448889d312ae492c23f801a8007000c0fb800700720164c028e890092209c027802500820a5c44481c51bfe36d41f183e114aa294c328816f141a318c0bf85a51275012602c8e89300a00e400181f7000e034cb4b8dff14aa28346148c6311864894062811f0b4a2c640c68db700924b8202cc2750eda00e400181f7000e209c065969714aa30a463180c50c9215f493f88c104e23cfc03e927b1c1e4e9c031852725f2) (ReplayFast.packedGroup 6 0xc00880551111002e00088b70006005410187a10fa247346ff800b01ee19140d14019823a013445b86a70bde1d3c3e3880f054a24d410187950e3a3cd45ac81208023000445b8007023a441c01a991b037605640b3825103da06d40d6803702262c5c3f58123036d0026001800100120044444962f003204fc06d4019a02e61dc19994da802300244448a5319da000c0038001023a00440a98e3f004a01740a080010006047400881531c7e0094004888914a633b4003805d02e629546318c29071e10f409f8019004649fc9b482710289009645b811d0766059c12880c703ce009c09f81511a550086324927f26d2074470740118022002444480211c3e19ec33e8a5f123a2c8c0b98adf00da349c930901729322e1a010c0110012222452a8c631852000c000838f087a04fc010802324fe4da4138819f0035008e57c8af521f254d46109399085e008c49940218006000409f843d002200244448a5b1482295463180070b46052c0d28a9d20be2c8c541810b272a05cc03a40118b9e00244448a5f123a29744a68c910006001c00083b10042009470f867500620044005841b1cce308483c8c8b1a4e2a1c01c8b6080231aa445b83b70fa2004499c823d1fae11aa018c007166a2a2c57394db271a00e49314025801200842d183b100061aa400088b711122954631838f087a04fc05b80c701d614340b3864504ba37fc63387a104e22c8c91d815501aa042c24c806b005211ac1db823c804300947b380030d52001c000811d0042093c013815103ca3be404491cc804f1aa43e8865c804b000405b802115e1008e54b800714fa22245298b7514b6287441e8c811dce1bec34e890d012a366a010c001116e03ac3228dff0f42000c003811102564cf406e400b82a222dc08e813d077a03dcb5e4009801600240108023111229542d18a5319da318c013803101e222245298b75004a2c1cc3b8fa7013a23ac26786f325cd0096444903714aa318c9d38a5b143a1a6c8a78809084a0112011c009000e0084005888914aa318c6148003000204740a9802301c10086004800b1112000c0108024808b24bc5b083b51bfe3d2c32884de8073001c000811d007100962e788271112297c48e8a5d129a29546318003000e000408e8025074e0ec48d88675004e4e9c0188047206e012480b80448093296c50e8a550d3620041064047800e00c4000811d166661dc9c68045a4c600e64668099078e017c0f24031800e2a1c6be8a88804f296c50e8a5515c62b94b50869b1aee20242178142804b222452a8c631852000c35d864924fe4da4138801b274e383c293805925f1008652a8c631852001c000811d03ba031c0b38b570042008e93f83c713520792010c7c7116e1aa4042806f010603ac286823d0a5e0542004c009001660ea00fc027021e051a006c1070eba08141c587e901120572004c00300020774006800915e1003600680030016007600088b7031233f44eb400d8006077400588271112296c63b800700022b8c54a8a7b15b200e48bf80130316252c0ef820704ce2fea005c00d0016000421e88270006006c02880ac8037222452a8c63185200041c786490afa49fc0238dff1c1e35b429381548017002c006c003000204fc4448a5b143a3e72005c00b15e2000c0068019800204fc004400d80062224000813f087a209c52d8a1d18ee014454e94d7163e252c0c580130249002e0038a828013054c08040058afa09ca001c09b000e0034004888714aa318c0028003022e0064324800a8033001c004888714aa318c001800d2d460f1c0028001074e023400083a7000600244438a55144a003421e801915e62bdc0738af8803300344438a5514b629040018c63022e5a8c08f8001071e19440b2826900320072001c005001a001c004876d0006006c005c02315e6021c57c4003800a001c0018009110e294c6768b7514aa318c0068001023a002c00f81b50062485446083c700420ecc05e8126804319140038045000222dc0038473015e11d4c5f92b3076e055c0ed401f801600040028003110e2954631800d0226080c3d088c10c8a014c00ac113116e0ecc12887eb1dc2110455e86288017000c00088810762071a002c009110e29545128c63141a294c0fb80050016045c00a80210c92137200ac88714aa318c006800b009e5a8a005c00b000e00340048887000a034c5298ced0eda0054012805d020648540368060802b0004001801f0012001c4438a5518c600140058a5319da2dd41d980311182191400a80458cea4a1458085d5150500c60068134803f1abc08e810503d21512005c005001a001c0018009110e29545068a5319da296c5208c6300020e3c21e8af101ea01f4084800b300a5a8c08b811f0ca20594134826d21220076595908b30022cb200cc88714aa318cb51826d300a2834848400b80020e9c00380b704061e844608645015e515c33a8bc1160100160fb8009110e2954631800d0016006408b800515be19241ff4005910e29546318117001a5a8c5068a2500090066003800b01a607dc006800300121bb43b6801900362bcc05c8af88033000c3578001116e221c52a8c63023a04d490a88c1078e1914075881b03d6093c079896b05c211aa005c1f7001a00244438a55141a296c5208c63185200041c7843d15e2002cc0296a3022e)) (q (ReplayFast.packedGroup 5 0x2c0c381390a760574003801703dd008600e82d90005007600a800b0d4e000c392810717be00040c387db02ba003400398bf022a1e8409f954903ba08a4adc815f04120e9a00dc00701a651ac5298ced14aa318c7a58b2115062c0456f8d37013a0f845789457219e351200ac2810005003e1d3811d12d604f464684728017002c99780028017000c0bd800b03ba003cc1d4013811206a43f4819a801f002c0018001027e05ea005d7dd0005002613f94a117ba07540d0810705690016000813f0226001c08e874f22e200641148029001e022405981b7025e1b84b3881750b91000e04d800500061a140008007027e3f2a002c00b003a002400980150009004e0048013003a002c444800314aa318c61486bb104e006c036802500422bda00dc01b15b10026009801d0016000c004801f0076008c00ac06d111229546318015004a2cea011c88914b631dc52a8c63000e00041c78ae514f62a540118ae6804b00f403283b52559004e00e800b087a004c0138005805a05cc4448a5b148229546318001071e00147858e150fee047c012402d80362be2002c88914aa318c0038001071e2cec5448af702e649fc0029368804f004c21e801d104e006c578402382e63c2c70a802d0065004e0018009003a002c4448a5319da008c00e8007111229744a680030012000408e804d0016296c63b8a5518c62a745918b211506062c009802d1e164e6405f82ea80470004020800f82261d3c1149171005202240db811d009a1a9c883888103a60e8c30580ed001e05da00ec01d0012000c00580230006000408e83a70abe009a015c7f303aa42da013c88914aa318c56f8b21206e2c04c208af10d0219fc9d3804480470c6c00fc007000204743a7800d22e208a40da815100520224093401d801200041d38003023a157c00e801f004500969ca81648047002c4448a5b148229546318c2916464e6485a9395005d007e00480030e9e08a400e8001074e04742af804d022610f40058007111229744a68a5319da296c63b8a5518c630a45808b2115062a7457894571d6e027463c8d4b2cbe176c16483b5124613044ac88c31c62501c95d81d500be1c7411c81b71d5a06b200ec00900020e9c001811d0abe0134050800716462c04541802b153900160028154802b01b400f400b80062224004800b002a00440038a5319da040c036801d00ba007e9cb8042802b00440008015003e29546318c2916462b7c6939397005d007e00088b70d4e001c08e80b5004606d400f8025022a02240f240258d4e47340d280290e020b32011c0b10f42061a00ac8b70d4e1d3c0ee87c7031200fa005c0090016) (q (ReplayFast.packedGroup 3 0xc0008015027e003e3a681ae800b000c00784f1000e003c7e5800b0022004c4458a5518c6000c3928229000a1a9c000811d00e61e843e3808b074e157c00d4013800200440058019022600140018725032e08a40038013074e0ecc0af80f708d61fa409881488027001c0078fcb000a002c008820903f6222c3d08a5515e238746149006800b0044007800b00061c940038001023a13c48b8801302a2049c00281b48023003c8ef8002801f007400580030e4a001c00080210d4e04fc0838187027251ac3d0853b14aa05440ae8c2918c6017c4608645002e62fc5ee933b09120a2c007801124f6095200bc001020e) (ReplayFast.packedGroup 2 0xef0006001400087470429000600380050022002c0018725002a1a9c00980010532029447588810fe60022000c00500060004006800e8027001c0058015000a004410f822706da000c3928001023a0e9c2af81ff0532007c04e82911116294c5ba8ced11d600ac9734011800a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h58 h59 h61 h63 h64 h91 h100 h112 h122 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2817 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z3756,Z973,Z973⟩,Z1518,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨Z457,(R u121 Z3039 121),Z457,Z457⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1649 1),(R u63 Z2401 63)⟩,⟨⟨(R Z627 u69 69),(R (R Z3314 u112 112) u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1260 121),(R (R Z4124 u48 48) u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1884,Z2625⟩,⟨⟨(R u1 Z802 1),Z3521,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1420,(R u57 Z2074 57),Z2728⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2856 u127 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z990,Z3792,Z990,Z990⟩,(R u63 (R u27 Z1541 27) 63),Z2303⟩,⟨⟨(R u27 Z493 27),Z3097,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1144 71),Z4042,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1698,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3351,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1303,(R (R Z4142 u48 48) u112 112),Z1303,Z1303⟩,(R u6 Z1920 6),Z2645⟩,⟨⟨Z845,Z3579,Z845,Z845⟩,Z1455,Z2112,Z2753⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2896,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z3829,Z1032,Z1032⟩,Z1601,Z2327⟩,⟨⟨Z554,(R (R (R Z3179 u58 58) u61 61) u64 64),Z554,Z554⟩,⟨Z1181,Z4061,Z1181,Z1181⟩,Z1746,Z2548⟩,⟨⟨(R u7 Z700 7),Z3417,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4162,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z1958,(R u36 Z2661 36)⟩,⟨⟨Z880,Z3645,Z880,Z880⟩,Z1478,Z2158,Z2771⟩⟩,⟨⟨⟨Z424,(R u57 Z2927 57),Z424,Z424⟩,⟨(R u6 Z1063 6),Z3866,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1625,Z2363⟩,⟨⟨Z586,(R Z3207 u122 122),Z586,Z586⟩,⟨(R Z1212 u72 72),Z4095,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u36 Z1800 36),Z2586⟩,⟨⟨Z739,Z3483,Z739,Z739⟩,Z1388,(R u71 Z2002 71),Z2691⟩,⟨⟨(R u27 Z913 27),Z3712,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1496,Z2198,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2823 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z3774,Z977,Z977⟩,Z1523,Z2276⟩,⟨⟨Z466,(R (R (R Z3074 u58 58) u59 59) u64 64),Z466,Z466⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,(R u65 Z1675 65),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R Z632 u69 69),Z3319,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1274,Z4128,Z1274,Z1274⟩,Z1892,Z2629⟩,⟨⟨(R u1 Z811 1),Z3550,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1424 u91 91),(R u57 Z2081 57),Z2735⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2862,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z998,Z3806,Z998,Z998⟩,(R u63 Z1549 63),Z2307⟩,⟨⟨Z507,(R Z3101 u122 122),Z507,Z507⟩,⟨(R u71 Z1152 71),Z4046,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u36 Z1705 36),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z670 70),Z3376,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1317 u122 122),Z4147,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1925 6),Z2649⟩,⟨⟨Z856,Z3596,Z856,Z856⟩,Z1459,Z2126,Z2757⟩⟩,⟨⟨⟨Z391,Z2900,Z391,Z391⟩,⟨Z1039,Z3837,Z1039,Z1039⟩,(R Z1613 u64 64),Z2335⟩,⟨⟨Z563,(R (R Z3184 u58 58) u64 64),Z563,Z563⟩,⟨(R Z1189 u8 8),Z4081,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u36 Z1754 36),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3432,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1376 27),(R u7 Z1973 7),Z2665⟩,⟨⟨Z889,Z3656,Z889,Z889⟩,Z1482,(R Z2167 u122 122),Z2781⟩⟩,⟨⟨⟨Z433,(R u121 Z2936 121),Z433,Z433⟩,⟨(R u6 Z1071 6),Z3875,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1629,(R Z2376 u112 112)⟩,⟨⟨(R Z601 u5 5),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4099,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R (R u36 Z1823 36) u44 44),(R Z2592 u122 122)⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z3495,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1392,Z2011,(R Z2698 u100 100)⟩,⟨⟨Z928,Z3718,Z928,Z928⟩,Z1502,Z2205,Z2801⟩⟩⟩,⟨⟨⟨⟨Z141,Z2835,Z141,Z141⟩,⟨Z981,Z3780,Z981,Z981⟩,Z1529,Z2281⟩,⟨⟨(R Z473 u66 66),Z3083,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1122 7),Z4032,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1682 65),Z2488⟩,⟨⟨(R u6 Z641 6),Z3325,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1292 u58 58),Z4133,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1902 u69 69),Z2637⟩,⟨⟨(R u65 Z826 65),Z3568,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1430,(R u121 Z2096 121),Z2742⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2884 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3816,Z1002,Z1002⟩,Z1562,Z2313⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u121 Z3137 121),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,Z1725,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z677 70),Z3384,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),(R u36 Z2653 36)⟩,⟨⟨(R Z866 u2 2),Z3603,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1466,(R (R Z2141 u44 44) u58 58),Z2761⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2904,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1048,Z3854,Z1048,Z1048⟩,Z1617,Z2346⟩,⟨⟨Z569,Z3193,Z569,Z569⟩,⟨Z1194,Z4085,Z1194,Z1194⟩,Z1783,Z2570⟩,⟨⟨(R u71 Z721 71),Z3441,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1380 27),(R u7 Z1978 7),Z2675⟩,⟨⟨(R Z896 u66 66),Z3665,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1486,Z2181,Z2785⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u121 Z2940 121),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1077 6),Z3879,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1635,Z2380⟩,⟨⟨Z610,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z610,Z610⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R Z4115 u48 48) u112 112),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1860,Z2610⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3505,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1412,Z2040,Z2706⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3724,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1509,Z2219,Z2805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z2844,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z986,Z3786,Z986,Z986⟩,Z1533,(R Z2297 u61 61)⟩,⟨⟨(R u27 Z480 27),Z3087,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1129 7),Z4038,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3335,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1296,Z4137,Z1296,Z1296⟩,(R u6 Z1912 6),Z2641⟩,⟨⟨(R u65 Z834 65),Z3574,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1451 u61 61),(R u121 Z2104 121),Z2749⟩⟩,⟨⟨⟨Z368,Z2889,Z368,Z368⟩,⟨Z1019,Z3824,Z1019,Z1019⟩,(R (R Z1585 u91 91) u127 127),Z2323⟩,⟨⟨(R Z550 u44 44),(R u121 Z3150 121),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1172,Z4057,Z1172,Z1172⟩,(R (R Z1742 u66 66) u100 100),Z2537⟩,⟨⟨(R u7 Z688 7),Z3390,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1336 27),Z4156,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1949 70),(R u36 Z2657 36)⟩,⟨⟨Z873,Z3616,Z873,Z873⟩,Z1471,Z2147,Z2766⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2909,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z3861,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1621,(R Z2355 u48 48)⟩,⟨⟨Z577,Z3200,Z577,Z577⟩,⟨Z1202,Z4091,Z1202,Z1202⟩,(R (R Z1794 u67 67) u100 100),Z2577⟩,⟨⟨(R u71 Z729 71),Z3469,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1384 27),(R u71 Z1994 71),Z2682⟩,⟨⟨Z902,Z3697,Z902,Z902⟩,Z1491,(R (R Z2193 u44 44) u59 59),Z2790⟩⟩,⟨⟨⟨Z450,(R u121 Z2944 121),Z450,Z450⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1639,Z2395⟩,⟨⟨Z618,Z3305,Z618,Z618⟩,⟨(R u57 Z1235 57),Z4119,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,(R Z2618 u59 59)⟩,⟨⟨Z792,Z3512,Z792,Z792⟩,Z1416,Z2064,(R Z2722 u61 61)⟩,⟨⟨Z952,Z3743,Z952,Z952⟩,Z1513,Z2252,(R u63 Z2811 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z974,Z3757,Z974,Z974⟩,Z1519,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨Z459,(R (R Z3050 u91 91) u127 127),Z459,Z459⟩,⟨(R u70 Z1102 70),(R (R Z4024 u48 48) u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),(R Z2404 u48 48)⟩,⟨⟨(R Z628 u69 69),(R (R Z3315 u112 112) u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1261 121),Z4125,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1886,Z2626⟩,⟨⟨(R u1 Z804 1),Z3524,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1421,(R u57 Z2076 57),Z2729⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2857 u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3801,Z992,Z992⟩,(R u63 Z1543 63),Z2304⟩,⟨⟨(R Z496 u3 3),Z3098,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1699,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3372,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1307,(R (R Z4143 u48 48) u112 112),Z1307,Z1307⟩,(R u6 Z1921 6),Z2646⟩,⟨⟨Z847,Z3589,Z847,Z847⟩,Z1456,Z2117,Z2754⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2897,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3830,Z1034,Z1034⟩,(R Z1609 u64 64),Z2328⟩,⟨⟨Z556,(R (R (R Z3180 u58 58) u61 61) u64 64),Z556,Z556⟩,⟨(R Z1184 u8 8),Z4077,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u36 Z1748 36),Z2551⟩,⟨⟨(R u7 Z701 7),Z3424,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4163,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1965 7),Z2662⟩,⟨⟨Z882,Z3652,Z882,Z882⟩,Z1479,Z2161,Z2776⟩⟩,⟨⟨⟨Z425,(R u57 Z2928 57),Z425,Z425⟩,⟨(R u6 Z1065 6),Z3868,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1626,Z2365⟩,⟨⟨Z590,(R Z3209 u122 122),Z590,Z590⟩,⟨(R Z1213 u72 72),Z4096,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u36 Z1803 36),(R Z2588 u122 122)⟩,⟨⟨Z745,Z3488,Z745,Z745⟩,Z1389,(R u71 Z2003 71),(R Z2694 u100 100)⟩,⟨⟨(R u27 Z916 27),Z3713,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1497,Z2201,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2824 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z3775,Z978,Z978⟩,Z1525,Z2277⟩,⟨⟨(R Z468 u66 66),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1676 65),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z633,Z3320,Z633,Z633⟩,⟨Z1275,Z4129,Z1275,Z1275⟩,Z1895,Z2630⟩,⟨⟨Z814,Z3563,Z814,Z814⟩,(R Z1425 u91 91),(R u57 Z2083 57),Z2736⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2869,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z3810,Z999,Z999⟩,(R u63 Z1550 63),Z2309⟩,⟨⟨Z513,(R Z3102 u122 122),Z513,Z513⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1707 36),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z673 70),Z3378,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1318 u122 122),Z4148,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),(R u36 Z2650 36)⟩,⟨⟨Z858,Z3598,Z858,Z858⟩,Z1460,Z2135,Z2758⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2901,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3839,Z1041,Z1041⟩,Z1614,Z2336⟩,⟨⟨Z564,Z3186,Z564,Z564⟩,⟨Z1190,(R (R Z4082 u48 48) u112 112),Z1190,Z1190⟩,Z1760,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3433,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1377 27),(R u7 Z1974 7),(R u36 Z2666 36)⟩,⟨⟨(R Z892 u66 66),Z3658,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1483,(R Z2168 u122 122),Z2782⟩⟩,⟨⟨⟨Z434,(R u121 Z2937 121),Z434,Z434⟩,⟨(R u6 Z1073 6),Z3876,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1631,(R Z2377 u112 112)⟩,⟨⟨(R Z602 u5 5),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1223 57),Z4100,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u36 Z1824 36) u44 44),(R Z2593 u122 122)⟩,⟨⟨Z768,Z3498,Z768,Z768⟩,Z1393,(R u36 Z2017 36),(R Z2699 u100 100)⟩,⟨⟨Z931,Z3719,Z931,Z931⟩,Z1505,Z2214,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z2836,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z982,Z3782,Z982,Z982⟩,Z1530,Z2283⟩,⟨⟨Z474,Z3084,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1684 65),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3328,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1293 u58 58),Z4134,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1903 u69 69),Z2638⟩,⟨⟨(R u65 Z828 65),Z3569,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1431,(R u121 Z2098 121),Z2745⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2885 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3817,Z1003,Z1003⟩,Z1563,Z2315⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u121 Z3138 121),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,Z1727,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z679 70),Z3385,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1327 27),Z4153,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1944 70),Z2654⟩,⟨⟨(R Z868 u2 2),Z3613,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1468,(R Z2142 u58 58),Z2762⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2906,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3858,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1618,Z2348⟩,⟨⟨Z574,Z3194,Z574,Z574⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,Z1784,Z2571⟩,⟨⟨(R u71 Z723 71),Z3443,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1381 27),(R u71 Z1988 71),Z2677⟩,⟨⟨(R Z897 u66 66),Z3670,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1487,Z2183,Z2786⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u121 Z2941 121),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1086 70),Z3881,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1636,(R Z2381 u112 112)⟩,⟨⟨Z612,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z612,Z612⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4116,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1866,Z2613⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3508,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1413,(R (R (R Z2059 u72 72) u100 100) u112 112),Z2707⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3733,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1510,Z2220,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2845,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z3787,Z987,Z987⟩,Z1534,(R Z2299 u61 61)⟩,⟨⟨Z481,Z3088,Z481,Z481⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u36 Z1694 36),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3337,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1297,Z4138,Z1297,Z1297⟩,(R u6 Z1914 6),Z2642⟩,⟨⟨(R u65 Z835 65),Z3575,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1452 u61 61),(R u121 Z2106 121),Z2750⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2890,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z3826,Z1022,Z1022⟩,(R (R Z1586 u91 91) u127 127),Z2324⟩,⟨⟨(R Z551 u44 44),(R Z3155 u127 127),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1174,Z4058,Z1174,Z1174⟩,(R (R Z1743 u66 66) u100 100),Z2541⟩,⟨⟨(R u7 Z694 7),Z3410,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1339 27),Z4158,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1950 70),Z2658⟩,⟨⟨Z875,Z3617,Z875,Z875⟩,Z1475,Z2150,Z2767⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2910,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1056 u69 69),Z3862,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1622,Z2360⟩,⟨⟨Z578,Z3204,Z578,Z578⟩,⟨Z1204,Z4092,Z1204,Z1204⟩,(R (R Z1795 u67 67) u100 100),Z2579⟩,⟨⟨(R u71 Z730 71),Z3470,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1385 27),(R u71 Z1997 71),Z2684⟩,⟨⟨(R u27 Z903 27),Z3707,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1492,(R (R Z2194 u44 44) u59 59),Z2791⟩⟩,⟨⟨⟨Z451,(R (R u121 Z2945 121) u122 122),Z451,Z451⟩,⟨(R u70 Z1095 70),Z4019,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1640,(R u63 Z2396 63)⟩,⟨⟨Z619,Z3308,Z619,Z619⟩,⟨(R u121 Z1249 121),Z4120,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3515,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1417,(R u57 Z2067 57),(R Z2725 u61 61)⟩,⟨⟨Z957,Z3746,Z957,Z957⟩,Z1514,Z2253,Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2820 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,Z3763,Z975,Z975⟩,Z1520,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨Z460,Z3052,Z460,Z460⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨(R Z630 u69 69),Z3317,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1263 u91 91),Z4126,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1889,Z2627⟩,⟨⟨(R u1 Z806 1),Z3545,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1422 u91 91),(R u57 Z2078 57),Z2730⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2858 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z3803,Z993,Z993⟩,(R u63 Z1544 63),Z2305⟩,⟨⟨Z501,(R Z3099 u122 122),Z501,Z501⟩,⟨(R u71 Z1148 71),Z4044,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1701,Z2511⟩,⟨⟨(R u70 Z667 70),Z3373,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1309,(R (R Z4144 u48 48) u112 112),Z1309,Z1309⟩,(R u6 Z1923 6),Z2647⟩,⟨⟨Z849,Z3591,Z849,Z849⟩,Z1457,Z2122,Z2755⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2898,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z3833,Z1035,Z1035⟩,(R Z1610 u64 64),Z2329⟩,⟨⟨Z557,(R (R (R Z3181 u58 58) u61 61) u64 64),Z557,Z557⟩,⟨(R Z1186 u8 8),Z4079,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u36 Z1749 36),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3425,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4165,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1967 7),(R u36 Z2663 36)⟩,⟨⟨Z884,Z3653,Z884,Z884⟩,Z1480,(R Z2164 u122 122),Z2777⟩⟩,⟨⟨⟨Z428,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z428,Z428⟩,⟨(R u6 Z1067 6),Z3873,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1627,Z2372⟩,⟨⟨Z596,(R Z3210 u122 122),Z596,Z596⟩,⟨(R Z1214 u72 72),Z4097,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u36 Z1812 36),(R Z2589 u122 122)⟩,⟨⟨Z751,Z3489,Z751,Z751⟩,Z1390,(R u71 Z2004 71),(R Z2696 u100 100)⟩,⟨⟨(R Z921 u3 3),Z3715,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1499,Z2202,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z3776,Z979,Z979⟩,Z1526,Z2278⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3076 u44 44) u58 58) u59 59),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u6 Z635 6),Z3321,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1277,Z4130,Z1277,Z1277⟩,(R Z1900 u69 69),Z2633⟩,⟨⟨(R u65 Z821 65),Z3564,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1426 u91 91),Z2086,Z2738⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2880 u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3811,Z1000,Z1000⟩,(R u63 (R u27 Z1552 27) 63),Z2311⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z3104 u122 122),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1155 71),Z4050,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z674 70),Z3380,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1319 u122 122),Z4149,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),Z2651⟩,⟨⟨Z860,Z3599,Z860,Z860⟩,Z1462,(R (R Z2138 u44 44) u58 58),Z2759⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2902,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z3840,Z1043,Z1043⟩,Z1615,Z2337⟩,⟨⟨Z566,Z3187,Z566,Z566⟩,⟨Z1191,Z4083,Z1191,Z1191⟩,Z1763,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3437,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1378 27),(R u7 Z1976 7),(R u36 Z2667 36)⟩,⟨⟨(R Z894 u66 66),Z3661,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1484,(R Z2169 u122 122),Z2783⟩⟩,⟨⟨⟨Z437,(R u121 Z2938 121),Z437,Z437⟩,⟨(R u6 Z1074 6),Z3877,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1632,(R Z2378 u112 112)⟩,⟨⟨Z607,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z607,Z607⟩,⟨(R u57 Z1225 57),Z4113,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u36 Z1825 36) u44 44),Z2594⟩,⟨⟨Z771,Z3500,Z771,Z771⟩,Z1394,(R u36 Z2023 36),Z2700⟩,⟨⟨Z937,Z3721,Z937,Z937⟩,Z1506,Z2217,Z2803⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2838,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z983,Z3783,Z983,Z983⟩,Z1531,Z2287⟩,⟨⟨(R u27 Z477 27),Z3085,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1126 7),Z4035,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1685 65),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3331,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1294 u58 58),Z4135,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,Z2639⟩,⟨⟨(R u65 Z830 65),Z3570,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1449,(R u121 Z2100 121),Z2747⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2886,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3818,Z1004,Z1004⟩,(R (R Z1582 u91 91) u127 127),Z2317⟩,⟨⟨Z527,(R u121 Z3148 121),Z527,Z527⟩,⟨Z1168,(R (R Z4055 u48 48) u112 112),Z1168,Z1168⟩,Z1736,(R u121 Z2531 121)⟩,⟨⟨Z682,Z3386,Z682,Z682⟩,⟨(R u27 Z1333 27),Z4154,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1946 70),(R u36 Z2655 36)⟩,⟨⟨(R Z870 u2 2),Z3614,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1469,(R (R Z2143 u44 44) u58 58),Z2764⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2907,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1053 u69 69),Z3859,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1619,(R Z2351 u48 48)⟩,⟨⟨Z575,Z3198,Z575,Z575⟩,⟨Z1198,Z4087,Z1198,Z1198⟩,Z1786,Z2573⟩,⟨⟨(R u71 Z726 71),Z3445,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1382 27),(R u71 Z1991 71),Z2678⟩,⟨⟨Z898,Z3689,Z898,Z898⟩,Z1488,Z2185,Z2787⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u121 Z2942 121),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1637,Z2382⟩,⟨⟨Z613,Z3301,Z613,Z613⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4117,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1874 u5 5),(R Z2615 u59 59)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3509,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1414,(R (R (R Z2062 u72 72) u100 100) u112 112),Z2713⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3735,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1511,Z2221,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R Z2853 u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z3789,Z988,Z988⟩,(R u27 Z1535 27),(R Z2301 u61 61)⟩,⟨⟨(R u27 Z484 27),Z3095,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1139 71),(R (R Z4040 u48 48) u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u36 Z1695 36),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3339,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1300,(R (R Z4140 u48 48) u112 112),Z1300,Z1300⟩,(R u6 Z1915 6),Z2643⟩,⟨⟨(R u65 Z837 65),Z3577,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1453 u61 61),(R u121 Z2107 121),Z2751⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2892,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z3827,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,Z2325⟩,⟨⟨(R Z552 u44 44),Z3158,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1176,Z4059,Z1176,Z1176⟩,(R Z1744 u66 66),Z2545⟩,⟨⟨(R u7 Z695 7),Z3412,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4159,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1951 70),(R u36 Z2659 36)⟩,⟨⟨Z876,Z3619,Z876,Z876⟩,Z1476,Z2154,Z2768⟩⟩,⟨⟨⟨Z417,Z2911,Z417,Z417⟩,⟨Z1057,Z3863,Z1057,Z1057⟩,Z1623,Z2361⟩,⟨⟨Z579,(R Z3205 u122 122),Z579,Z579⟩,⟨Z1207,Z4093,Z1207,Z1207⟩,(R (R Z1796 u67 67) u100 100),Z2580⟩,⟨⟨(R u71 Z732 71),Z3472,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1386,(R u71 Z1999 71),Z2686⟩,⟨⟨Z905,Z3708,Z905,Z905⟩,Z1493,(R (R Z2195 u44 44) u59 59),Z2792⟩⟩,⟨⟨⟨Z453,(R u121 Z3027 121),Z453,Z453⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),(R u63 Z2398 63)⟩,⟨⟨Z622,(R (R Z3311 u112 112) u127 127),Z622,Z622⟩,⟨(R u121 Z1251 121),Z4121,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3517,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1418,(R u57 Z2070 57),(R Z2726 u61 61)⟩,⟨⟨Z963,Z3749,Z963,Z963⟩,Z1516,Z2259,(R u63 Z2814 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u63 Z2821 63),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z976,Z3771,Z976,Z976⟩,Z1522,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨Z463,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z463,Z463⟩,⟨Z1105,Z4026,Z1105,Z1105⟩,(R u65 Z1673 65),Z2421⟩,⟨⟨(R Z631 u69 69),Z3318,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1269,Z4127,Z1269,Z1269⟩,Z1890,Z2628⟩,⟨⟨(R u1 Z808 1),Z3546,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1423 u91 91),(R u57 Z2080 57),Z2733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2859,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3805,Z995,Z995⟩,(R u63 (R u27 Z1547 27) 63),Z2306⟩,⟨⟨Z504,(R Z3100 u122 122),Z504,Z504⟩,⟨(R u71 Z1150 71),Z4045,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u36 Z1704 36),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z668 70),Z3375,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1312,(R (R Z4145 u48 48) u112 112),Z1312,Z1312⟩,(R u6 Z1924 6),Z2648⟩,⟨⟨Z854,Z3593,Z854,Z854⟩,Z1458,Z2124,Z2756⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2899,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z3835,Z1037,Z1037⟩,(R Z1612 u64 64),Z2334⟩,⟨⟨Z562,(R (R Z3182 u61 61) u64 64),Z562,Z562⟩,⟨(R Z1187 u8 8),Z4080,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u36 Z1752 36),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3427,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1375,(R u7 Z1968 7),(R u36 Z2664 36)⟩,⟨⟨Z886,Z3654,Z886,Z886⟩,Z1481,(R Z2166 u122 122),Z2780⟩⟩,⟨⟨⟨Z431,(R u121 Z2935 121),Z431,Z431⟩,⟨(R u6 Z1069 6),Z3874,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1628,Z2374⟩,⟨⟨Z599,(R u63 Z3231 63),Z599,Z599⟩,⟨Z1216,Z4098,Z1216,Z1216⟩,(R (R u36 Z1820 36) u44 44),(R Z2591 u122 122)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3491,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1391,Z2005,(R Z2697 u100 100)⟩,⟨⟨Z925,Z3716,Z925,Z925⟩,Z1500,Z2203,Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2833,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z980,Z3778,Z980,Z980⟩,Z1528,Z2280⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1681 65),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R u6 Z638 6),Z3323,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1291 u58 58),(R (R Z4132 u48 48) u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),Z2636⟩,⟨⟨(R u65 Z824 65),Z3566,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1428,(R u121 Z2093 121),Z2739⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2881 u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,Z3813,Z1001,Z1001⟩,(R u63 (R u27 Z1553 27) 63),Z2312⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u121 Z3136 121),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z676 70),Z3382,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1320 u122 122),Z4150,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),Z2652⟩,⟨⟨Z863,Z3602,Z863,Z863⟩,Z1465,(R (R Z2140 u44 44) u58 58),Z2760⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2903,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,Z3841,Z1045,Z1045⟩,Z1616,Z2339⟩,⟨⟨Z568,Z3192,Z568,Z568⟩,⟨Z1193,Z4084,Z1193,Z1193⟩,(R Z1772 u3 3),Z2568⟩,⟨⟨(R u71 Z720 71),Z3439,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1379 27),(R u7 Z1977 7),Z2674⟩,⟨⟨(R Z895 u66 66),Z3663,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1485,Z2170,Z2784⟩⟩,⟨⟨⟨Z440,(R u121 Z2939 121),Z440,Z440⟩,⟨(R u6 Z1076 6),Z3878,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1634,(R Z2379 u112 112)⟩,⟨⟨Z609,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z609,Z609⟩,⟨(R u57 Z1226 57),Z4114,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2607⟩,⟨⟨Z777,Z3501,Z777,Z777⟩,Z1395,(R (R Z2035 u8 8) u48 48),Z2704⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3722,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1508,Z2218,Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z2839,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z984,Z3784,Z984,Z984⟩,Z1532,Z2289⟩,⟨⟨Z478,Z3086,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1687,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3333,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1295 u58 58),Z4136,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1909 6),Z2640⟩,⟨⟨(R u65 Z832 65),Z3572,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1450 u61 61),(R u121 Z2102 121),Z2748⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2887,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1013,Z3823,Z1013,Z1013⟩,(R (R Z1583 u91 91) u127 127),Z2320⟩,⟨⟨Z529,(R u121 Z3149 121),Z529,Z529⟩,⟨Z1170,Z4056,Z1170,Z1170⟩,(R (R Z1741 u66 66) u100 100),(R u121 Z2532 121)⟩,⟨⟨Z686,Z3388,Z686,Z686⟩,⟨(R u27 Z1334 27),Z4155,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨Z872,Z3615,Z872,Z872⟩,Z1470,Z2145,Z2765⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2908,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1054 u69 69),Z3860,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1620,(R Z2353 u48 48)⟩,⟨⟨Z576,Z3199,Z576,Z576⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,Z1789,Z2574⟩,⟨⟨(R u71 Z727 71),Z3446,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1383 27),(R u71 Z1993 71),Z2680⟩,⟨⟨(R u27 Z900 27),Z3696,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1490,(R (R Z2191 u44 44) u59 59),Z2788⟩⟩,⟨⟨⟨Z448,(R u121 Z2943 121),Z448,Z448⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1638,(R u63 Z2394 63)⟩,⟨⟨Z616,Z3303,Z616,Z616⟩,⟨(R u57 Z1234 57),Z4118,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),(R Z2616 u59 59)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3510,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1415,(R (R (R Z2063 u72 72) u100 100) u112 112),(R Z2721 u61 61)⟩,⟨⟨Z951,Z3742,Z951,Z951⟩,Z1512,Z2222,(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z2854 u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z3791,Z989,Z989⟩,(R u63 Z1538 63),(R Z2302 u61 61)⟩,⟨⟨(R u27 Z490 27),Z3096,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1696 36),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3341,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1301,(R (R Z4141 u48 48) u112 112),Z1301,Z1301⟩,(R u6 Z1918 6),Z2644⟩,⟨⟨Z840,Z3578,Z840,Z840⟩,(R Z1454 u61 61),(R u121 Z2109 121),Z2752⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2895,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z3828,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,Z2326⟩,⟨⟨(R Z553 u44 44),Z3178,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1178,Z4060,Z1178,Z1178⟩,(R (R Z1745 u66 66) u100 100),Z2547⟩,⟨⟨(R u7 Z697 7),Z3415,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4160,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z1952,Z2660⟩,⟨⟨Z878,Z3620,Z878,Z878⟩,Z1477,Z2156,Z2770⟩⟩,⟨⟨⟨Z421,(R u57 Z2926 57),Z421,Z421⟩,⟨(R u6 Z1060 6),Z3864,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1624,Z2362⟩,⟨⟨Z580,(R Z3206 u122 122),Z580,Z580⟩,⟨(R Z1210 u72 72),(R (R Z4094 u48 48) u112 112),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R (R Z1797 u67 67) u100 100),Z2583⟩,⟨⟨Z735,Z3479,Z735,Z735⟩,Z1387,(R u71 Z2000 71),Z2688⟩,⟨⟨(R u27 Z907 27),Z3710,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1494,(R Z2196 u59 59),Z2793⟩⟩,⟨⟨⟨Z454,(R u121 Z3028 121),Z454,Z454⟩,⟨(R u70 Z1099 70),Z4022,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1647 1),(R u63 Z2399 63)⟩,⟨⟨Z625,(R (R Z3313 u112 112) u127 127),Z625,Z625⟩,⟨(R u121 Z1252 121),Z4123,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,Z2623⟩,⟨⟨(R u1 Z800 1),Z3519,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1419,(R u57 Z2072 57),Z2727⟩,⟨⟨Z964,Z3754,Z964,Z964⟩,Z1517,Z2265,(R u63 Z2815 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
