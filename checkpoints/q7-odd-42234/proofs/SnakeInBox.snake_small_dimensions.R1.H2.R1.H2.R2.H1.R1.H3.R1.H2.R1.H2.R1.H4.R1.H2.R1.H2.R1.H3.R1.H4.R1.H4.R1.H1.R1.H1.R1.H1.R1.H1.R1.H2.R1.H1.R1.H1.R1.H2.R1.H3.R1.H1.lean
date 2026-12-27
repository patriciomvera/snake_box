import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2466541 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792478765) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 3342685) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844155546) (lf 138552827412566) (lf 855787295844155546) (lf 855787295844155546)) (lf 972894631594852500)) (node (node (lf 385041) (lf 203416228479026) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 1187973) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238779568160) (lf 51133398294605)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 16107233392) (lf 62126769446957) (lf 62126769446957)) (lf 127008023109831) (lf 1843297)) (node (node (lf 1286173) (lf 3178801) (lf 1286173) (lf 1286173)) (node (lf 12819259543) (lf 136350717116456) (lf 12819259543) (lf 12819259543)) (lf 14027448519) (lf 7449927719))) (node (node (node (lf 1335443) (lf 1080994218401956012) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3457381) (lf 1351717) (lf 1351717)) (node (lf 68723839311917) (lf 16107044964) (lf 68723839311917) (lf 68723839311917)) (lf 122609976533143)) (node (node (lf 1695903) (lf 208915598770236) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 14362386518) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545760) (lf 123709890977997)) (node (node (lf 118208171548823) (lf 3260687) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855234388183685070992) (lf 1187912) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 123710025179297)) (node (node (lf 10805813397) (lf 3506491) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023593) (lf 12482838586) (lf 66524816023593) (lf 66524816023593)) (lf 101553310987325458780586000) (lf 7584145481))) (node (node (node (lf 319495) (lf 132507192090799) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3457393) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472885) (lf 1008925627905638552)) (node (node (lf 5570207763) (lf 901182) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 16912523388) (lf 11879686309) (lf 11879686309)) (lf 14161600707) (lf 8265136760400524181660)) (node (node (lf 101715094462613) (lf 3490073) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466515) (lf 16107315312) (lf 1466515) (lf 1466515)) (lf 1053962173398221003) (lf 1859683)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184565) (lf 12885721152) (lf 136902151184565) (lf 136902151184565)) (lf 5839151171) (lf 13282196226605658472488))) (node (node (node (lf 630789) (lf 13577312605488510795824) (lf 630789) (lf 630789)) (node (lf 3288670245) (lf 3219847) (lf 3288670245) (lf 3288670245)) (lf 11732417495893935505438) (lf 121510733439131)) (node (node (lf 1220629) (lf 1157563659344150720) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1105992) (lf 7449600047) (lf 7449600047)) (lf 112163408068740) (lf 6376087583)) (node (node (lf 10404224882845128286226) (lf 3227941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995733) (lf 128653061865496) (lf 103915996995733) (lf 103915996995733)) (lf 14832771277) (lf 1053968771877191842)) (node (node (lf 53330676293663) (lf 3391829) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576050203) (lf 117661971955796) (lf 34638576050203) (lf 34638576050203)) (lf 51132995624981) (lf 130307900334251)))) (node (node (node (node (lf 286727) (lf 68726792429645) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3408225) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 128657491050586) (lf 35738222026805) (lf 35738222026805)) (lf 52232641470487)) (node (node (lf 647175) (lf 15168323762) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 11275378728) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 68725718605853)) (node (node (lf 7822122132367603810436) (lf 3178761) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494649641645491191824) (lf 16912539772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1035945575865442438) (lf 1585320401457348688)) (node (node (lf 6241361947) (lf 3391797) (lf 6241361947) (lf 6241361947)) (node (lf 104465954128022) (lf 12080185396) (lf 104465954128022) (lf 104465954128022)) (lf 14966972619) (lf 127008828350631))) (node (node (node (lf 1089541) (lf 7584211051) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 3342697) (lf 55528894308389) (lf 55528894308389)) (node (lf 95507501207548606221221916) (lf 131956831289446) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 999917878962077846)) (node (node (lf 139273) (lf 1711436585126035516) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 15033475168) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 139103053766869)) (node (node (lf 14429708439) (lf 3178773) (lf 14429708439) (lf 14429708439)) (node (lf 3959857203) (lf 14362484822) (lf 3959857203) (lf 3959857203)) (lf 113813212455107) (lf 141302345474265)) (node (node (lf 14832345237) (lf 3211583) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 123157785346106) (lf 12953526453) (lf 12953526453)) (lf 132506252353743) (lf 6912811049))) (node (node (node (lf 1368199) (lf 131407411994799) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 3424627) (lf 11342766243) (lf 11342766243)) (lf 139100905971869) (lf 1794139)) (node (node (lf 5570256915) (lf 7382745150) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 1187975) (lf 15906218149) (lf 15906218149)) (lf 8338874188302428700867) (lf 9298167940976408625308)) (node (node (lf 119309428007061) (lf 3244315) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286643) (lf 16912621692) (lf 33538930286643) (lf 33538930286643)) (lf 7315497035) (lf 6778806307)) (node (node (lf 12819112095) (lf 3424585) (lf 12819112095) (lf 12819112095)) (node (lf 106115288604825) (lf 136352327729216) (lf 106115288604825) (lf 106115288604825)) (lf 102157552558725185994768402) (lf 61030211084331))) (node (node (node (lf 9887797121271134814212) (lf 132507191877809) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 3441021) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953575599) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 14362402902) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 123710025195735)) (node (node (lf 102815008792731) (lf 3227943) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 98967321215016) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 59930162520133)) (node (node (lf 87045020344130017658339344) (lf 3539285) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11584834534455803985946) (lf 126458065109076) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531274456545771540) (lf 1071986469458690250)))) (node (node (node (node (lf 548899) (lf 132507057873101) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3539297) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 15033204832) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446259734)) (node (node (lf 9961593105864873607174) (lf 17181909208) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 12483338298) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783081) (lf 11275477032) (lf 106114751783081) (lf 106114751783081)) (lf 5436416069) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3522869) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (lf 16040845519) (lf 127008761233574))) (node (node (node (lf 565253) (lf 7449960551) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 3457387) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472891) (lf 136355146301546) (lf 139101174472891) (lf 139101174472891)) (lf 119311441764505)) (node (node (lf 1187977) (lf 139104127525053) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 15436128358) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 18143619768329) (lf 3162391) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 15033573472) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 141302345441489)) (node (node (lf 2214846491) (lf 3408193) (lf 2214846491) (lf 2214846491)) (node (lf 12953526441) (lf 131953878499386) (lf 12953526441) (lf 12953526441)) (lf 1080987069898670224) (lf 8121000009))) (node (node (node (lf 79791760605864921497911300) (lf 1080995317645164718) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503532199) (lf 3375481) (lf 15503532199) (lf 15503532199)) (lf 9298023808193998979228) (lf 12765570287955625001034)) (node (node (lf 12013707411) (lf 141304224686305) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 11275395112) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 6510338135)) (node (node (lf 7969822190145161576584) (lf 3490077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 105563317338136) (lf 33538661720085) (lf 33538661720085)) (lf 6241755205) (lf 7181459523)) (node (node (lf 14966579355) (lf 3244363) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405299277976) (lf 14630469704) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14295916691) (lf 61030076801067))) (node (node (node (lf 1286277) (lf 1153054011731837104) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 3383707) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299262110) (lf 999920078253801626)) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 15033491552) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 120409073885339) (lf 3408169) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 116559507521576) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436465223) (lf 6778560549)) (node (node (lf 123705863954585) (lf 3490135) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559963) (lf 138552693194836) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237843) (lf 1071985919098699946)))) (node (node (node (node (lf 1597573) (lf 139104396091597) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3309923) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860061) (lf 136354475212896) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881943)) (node (node (lf 1302663) (lf 140754200232120) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 1089608) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 105180088500219139439820828)) (node (node (lf 87421443301523) (lf 3326221) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030833321) (lf 12483436602) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 141302345490653)) (node (node (lf 10805813403) (lf 3359035) (lf 10805813403) (lf 10805813403)) (node (lf 31339638497305) (lf 131953475846196) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192783) (lf 8121016421))) (node (node (node (lf 1613957) (lf 7449927727) (lf 1613957) (lf 1613957)) (node (lf 810740302977712260) (lf 3211631) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (lf 136904298930389)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 16107217008) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 139103322218653)) (node (node (lf 10330428896601853558792) (lf 3375385) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12148170915) (lf 15436226662) (lf 12148170915) (lf 12148170915)) (lf 129207314800843) (lf 9445746397716005191840)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (node (lf 16711622825) (lf 116561118134336) (lf 16711622825) (lf 16711622825)) (lf 6107603027) (lf 8121098281))) (node (node (node (lf 368657) (lf 62129856946257) (lf 368657) (lf 368657)) (node (lf 15503581351) (lf 3473785) (lf 15503581351) (lf 15503581351)) (lf 4362592303) (lf 12765570287405265141786)) (node (node (lf 14161207443) (lf 141303956250817) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 12483354682) (lf 4228243499) (lf 4228243499)) (lf 97926090784102505085681668) (lf 52232909938767)) (node (node (lf 50029725442067) (lf 3211553) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363446580124630417428) (lf 119856968712216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 15504007363)) (node (node (lf 8191210140627843104918) (lf 3211601) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399003) (lf 15704342600) (lf 34638710399003) (lf 34638710399003)) (lf 14698569923) (lf 13355938164155175485482))) (node (node (node (lf 1679517) (lf 1153054011597390000) (lf 1679517) (lf 1679517)) (node (lf 828759099802173576) (lf 1106053) (lf 828759099802173576) (lf 828759099802173576)) (lf 35738356228129) (lf 53332555817045)) (node (node (lf 99516339626131) (lf 3326211) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 15436144742) (lf 1450033) (lf 1450033)) (lf 98531217785703672605851654) (lf 1008928926708973726)) (node (node (lf 837756402579759250) (lf 3244331) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819308711) (lf 11275108392) (lf 12819308711) (lf 12819308711)) (lf 7449731147) (lf 7449927779)) (node (node (lf 7084274890716363292816) (lf 3490139) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 126458199326806) (lf 105015911211163) (lf 105015911211163)) (lf 119311307415701) (lf 68726792478821))))) (node (node (node (node (node (lf 286725) (lf 68727060930661) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (node (lf 846779546229620890) (lf 123159932829786) (lf 846779546229620890) (lf 846779546229620890)) (lf 990909030104334484)) (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 10200743941) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779502624) (lf 68725718605909)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 16643981319) (lf 62126769446953) (lf 62126769446953)) (lf 963883583311200390) (lf 53332690051153)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (node (lf 12013854871) (lf 138549740404776) (lf 12013854871) (lf 12013854871)) (lf 14966989007) (lf 13208364209366475784230))) (node (node (node (lf 1597587) (lf 1135037413930401964) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3408231) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311901) (lf 16643981412) (lf 68723839311901) (lf 68723839311901)) (lf 999917878962176198)) (node (node (lf 1695919) (lf 208915598639164) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 14630469637) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595480224) (lf 139103322218715)) (node (node (lf 14429659287) (lf 3293455) (lf 14429659287) (lf 14429659287)) (node (lf 8855301943827497320592) (lf 14227767313) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 141302345490641)) (node (node (lf 12684894365) (lf 3522875) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023577) (lf 116560715481146) (lf 66524816023577) (lf 66524816023577)) (lf 101553901283135817486237712) (lf 7584145449))) (node (node (node (lf 581639) (lf 132507192058063) (lf 581639) (lf 581639)) (node (lf 10846892702916925472774) (lf 3482023) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139101174472877) (lf 1117012018962530456)) (node (node (lf 1812127763) (lf 770110) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 139271) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 9298167940976811344028)) (node (node (lf 119307280507029) (lf 3522841) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 16643981329) (lf 12550824099) (lf 12550824099)) (lf 1679437) (lf 6913040483)) (node (node (lf 86441664369572614550798358) (lf 3227975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101716973658265) (lf 126456722931776) (lf 101716973658265) (lf 101716973658265)) (lf 5839151123) (lf 1925227))) (node (node (node (lf 368669) (lf 141303419363565) (lf 368669) (lf 368669)) (node (lf 3825541157) (lf 3375485) (lf 3825541157) (lf 3825541157)) (lf 12953575611) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 1157563658807279808) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 14227767303) (lf 11879702699) (lf 11879702699)) (lf 116561454579844) (lf 6376054863)) (node (node (lf 10404368998033204142098) (lf 3309861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 131951596797976) (lf 99517816152213) (lf 99517816152213)) (lf 15906513101) (lf 7315693667)) (node (node (lf 53328528777241) (lf 3424597) (lf 53328528777241) (lf 53328528777241)) (node (lf 32439015923739) (lf 119860995244116) (lf 32439015923739) (lf 32439015923739)) (lf 46734814781461) (lf 130307900137643)))) (node (node (node (node (lf 548871) (lf 68726792429613) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 3440993) (lf 6644097059) (lf 6644097059)) (node (lf 35738222026797) (lf 131956025983066) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755446358086)) (node (node (lf 385055) (lf 2039929) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 12080021509) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744829) (lf 53332555767885)) (node (node (lf 7822230220957683957892) (lf 3211529) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 10200743953) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 12986944728738600452128)) (node (node (lf 2214830101) (lf 3424565) (lf 2214830101) (lf 2214830101)) (node (lf 101167016493206) (lf 116560312827956) (lf 101167016493206) (lf 101167016493206)) (lf 16040714443) (lf 131407143297191))) (node (node (node (lf 73733) (lf 7584211047) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 3359083) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187765) (lf 136354877866086) (lf 106115557187765) (lf 106115557187765)) (lf 999917328870719638)) (node (node (lf 270353) (lf 141304224653533) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 819205) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 7895918115861830975622) (lf 3195157) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187619) (lf 14630469649) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 141302345474257)) (node (node (lf 14832607389) (lf 3277119) (lf 14832607389) (lf 14832607389)) (node (lf 12416622761) (lf 12483067962) (lf 12416622761) (lf 12416622761)) (lf 132506252353741) (lf 8121098341))) (node (node (node (lf 1630343) (lf 1080995317913796814) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 3506547) (lf 127004935774371) (lf 127004935774371)) (lf 7084401006900703232156) (lf 52233044189211)) (node (node (lf 82814444134824463330082835) (lf 141304224751857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 10200743943) (lf 15906349229) (lf 15906349229)) (lf 1613893) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 92369177608216) (lf 33538661834789) (lf 33538661834789)) (lf 5436448837) (lf 7181492323)) (node (node (lf 14966595743) (lf 3457353) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184553) (lf 138551351017536) (lf 136902151184553) (lf 136902151184553)) (lf 14430150867) (lf 59930565173323))) (node (node (node (lf 1286289) (lf 132507057660081) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 3473789) (lf 97318121824421) (lf 97318121824421)) (lf 12953575583) (lf 120410684874907)) (node (node (lf 46731190542357) (lf 3195139) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 14630469639) (lf 11745452199) (lf 11745452199)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 120407194837147) (lf 3260711) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 102265856147496) (lf 846777897163571364) (lf 846777897163571364)) (lf 8707854109071898132676) (lf 59930162520101)) (node (node (lf 87046200935750735069642768) (lf 3359063) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584825526706189451290) (lf 128657088397396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1531270608053633044) (lf 1071986469458690218)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057873069) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3195235) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504349) (lf 126458870415456) (lf 33539064504349) (lf 33539064504349)) (lf 12617996332616565440534)) (node (node (lf 1302673) (lf 17181909176) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 12885426181) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 12080021521) (lf 132503030849705) (lf 132503030849705)) (lf 44535120437257) (lf 1585320401323032608)) (node (node (lf 6241361941) (lf 3178809) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 12080414772) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 130857387475110))) (node (node (node (lf 1122437) (lf 7449960527) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3539307) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 138554169589866) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930391)) (node (node (lf 1319057) (lf 140754468831452) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 15704342533) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 139103322218709)) (node (node (lf 31338296188951) (lf 3211543) (lf 31338296188951) (lf 31338296188951)) (node (lf 11289668610479358230546) (lf 819217) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129207314784459) (lf 123709622460577)) (node (node (lf 2214846487) (lf 3440961) (lf 2214846487) (lf 2214846487)) (node (lf 12953526425) (lf 136351925076026) (lf 12953526425) (lf 12953526425)) (lf 1080987069898653840) (lf 8120999977))) (node (node (node (lf 684626317392527492) (lf 1076488969238724782) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419427) (lf 3408249) (lf 11745419427) (lf 11745419427)) (lf 1564735) (lf 12765570287955625000986)) (node (node (lf 14161191059) (lf 141304224686273) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 12080021511) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 53332690001951)) (node (node (lf 7969822190145161560200) (lf 3522845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93089501971846011145191444) (lf 10201137176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497029) (lf 7181459491)) (node (node (lf 12819095703) (lf 3260747) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 15033172040) (lf 1531963) (lf 1531963)) (lf 14698602707) (lf 13355938164705535475786))) (node (node (node (lf 1417349) (lf 1085498367919390896) (lf 1417349) (lf 1417349)) (node (lf 828759099802173604) (lf 57349) (lf 828759099802173604) (lf 828759099802173604)) (lf 1581121) (lf 990912328639266970)) (node (node (lf 83418980732527781374738436) (lf 3260675) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 819207) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3457321) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 117659019165736) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 59930162274341)) (node (node (lf 123708011454623) (lf 3359067) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648923) (lf 119861129461846) (lf 103916399648923) (lf 103916399648923)) (lf 119311307530437) (lf 1941613)))) (node (node (node (node (lf 1204359) (lf 139104396091565) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 3342691) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977645) (lf 138553498501216) (lf 35738221977645) (lf 35738221977645)) (lf 119311441649815)) (node (node (lf 1433735) (lf 2072701) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 14227767301) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 105181121531399715726917660)) (node (node (lf 10268893331) (lf 3162383) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607917) (lf 12885426193) (lf 132504104607917) (lf 132504104607917)) (lf 50032947060803) (lf 123710025212065)) (node (node (lf 10537361557) (lf 3391803) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 136351522422836) (lf 66524279119913) (lf 66524279119913)) (lf 53331750395977) (lf 6913040457))) (node (node (node (lf 1105927) (lf 110620845065368920025317422) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 3285391) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021021) (lf 123709622493337)) (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 16643981317) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 139103053717709)) (node (node (lf 10330428900450345598984) (lf 3408153) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12148170899) (lf 15704342545) (lf 12148170899) (lf 12148170899)) (lf 129207314768067) (lf 9445746397716005126304)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (node (lf 16711622809) (lf 117660629778496) (lf 16711622809) (lf 16711622809)) (lf 5704933443) (lf 7583899689))) (node (node (node (lf 630801) (lf 62129856946225) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 3506553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4362592287) (lf 122610379350219)) (node (node (lf 12013756563) (lf 141303956119745) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 12885426183) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 6376087639)) (node (node (lf 50031738724379) (lf 3277089) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 123155503644696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738507) (lf 15504007331)) (node (node (lf 1318945) (lf 3342673) (lf 1318945) (lf 1318945)) (node (lf 33539064487963) (lf 16107044936) (lf 33539064487963) (lf 33539064487963)) (lf 14698569875) (lf 131407546245323))) (node (node (node (lf 1679533) (lf 811091) (lf 1679533) (lf 1679533)) (node (lf 828759099802157192) (lf 139269) (lf 828759099802157192) (lf 828759099802157192)) (lf 35738356162593) (lf 53332555817037)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 15704342535) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 1008928926708908190)) (node (node (lf 981871590655615122) (lf 3260715) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819308695) (lf 126455112319016) (lf 12819308695) (lf 12819308695)) (lf 7449731143) (lf 6913024071)) (node (node (lf 8264866511433774596240) (lf 3539291) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 102816351084699) (lf 128657222615126) (lf 102816351084699) (lf 102816351084699)) (lf 121510330671253) (lf 59930565189709))))) (node (node (node (node (node (lf 548869) (lf 68727060930637) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 3342687) (lf 2885984291) (lf 2885984291)) (node (lf 855786745484361882) (lf 14630551642) (lf 855786745484361882) (lf 855786745484361882)) (lf 990910679573102740)) (node (node (lf 253959) (lf 1859763) (lf 253959) (lf 253959)) (node (lf 58827831894059) (lf 10201636888) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 51133398294557)) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (node (lf 91880723694654925561987088) (lf 16644104312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1035941177349128326) (lf 53332690051105)) (node (node (lf 1946378261) (lf 3277107) (lf 1946378261) (lf 1946378261)) (node (lf 12819161239) (lf 102266661453876) (lf 12819161239) (lf 12819161239)) (lf 16040730831) (lf 131407143526599))) (node (node (node (lf 1597603) (lf 1135039063399170220) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3424615) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 16912449636) (lf 68723570810925) (lf 68723570810925)) (lf 999917878962176150)) (node (node (lf 927837191354318982) (lf 1711436585126035516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 14630821978) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 10671546515) (lf 3326223) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497287824) (lf 14228267092) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175256455500821782594) (lf 123710025113761)) (node (node (lf 14832378013) (lf 3277117) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 117660227125306) (lf 66524279021593) (lf 66524279021593)) (lf 123709085573325) (lf 8121016393))) (node (node (node (lf 1122439) (lf 132507192058031) (lf 1122439) (lf 1122439)) (node (lf 10847144904496058220550) (lf 3359091) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 139101174472861) (lf 1117015867454570648)) (node (node (lf 3422740499) (lf 7382745150) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 1187847) (lf 15906250925) (lf 15906250925)) (lf 14161633475) (lf 9298167940976811278492)) (node (node (lf 119307280507017) (lf 3162395) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 16644186232) (lf 12550824083) (lf 12550824083)) (lf 5436448843) (lf 7181475939)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280873) (lf 128655746220096) (lf 136901614280873) (lf 136901614280873)) (lf 6107586627) (lf 61030211084387))) (node (node (node (lf 630813) (lf 132507192107217) (lf 630813) (lf 630813)) (node (lf 2751766537) (lf 3391869) (lf 2751766537) (lf 2751766537)) (lf 106115691405487) (lf 122610245066955)) (node (node (lf 46730922074131) (lf 1157561459784024256) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 14228185172) (lf 11879702695) (lf 11879702695)) (lf 954875284410613892) (lf 6376054815)) (node (node (lf 10404369013426501148690) (lf 3162407) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916265447589) (lf 136349643374616) (lf 103916265447589) (lf 103916265447589)) (lf 14832738501) (lf 6778806341)) (node (node (lf 53330676293661) (lf 3473749) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455804051498) (lf 123159530176596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 51132995510293) (lf 131407411962027)))) (node (node (node (node (lf 286739) (lf 110016382146554406048989228) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3490145) (lf 6644129827) (lf 6644129827)) (node (lf 35738222026781) (lf 136354072559706) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755446358038)) (node (node (lf 647199) (lf 25233924152) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 12080685108) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691389089) (lf 68725987057749)) (node (node (lf 7822230220957885309060) (lf 3227913) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 10201735192) (lf 106114751783085) (lf 106114751783085)) (lf 4899528773) (lf 1585320401457348640)) (node (node (lf 4093911069) (lf 3473717) (lf 4093911069) (lf 4093911069)) (node (lf 104465954029718) (lf 117659824472116) (lf 104465954029718) (lf 104465954029718)) (lf 14966972615) (lf 130857387704518))) (node (node (node (lf 172037) (lf 7584211023) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3391851) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187757) (lf 138553901154406) (lf 106115557187757) (lf 106115557187757)) (lf 123709622509781)) (node (node (lf 401425) (lf 141304224653501) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 1089636) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 14630920282) (lf 3557187603) (lf 3557187603)) (lf 129206509478091) (lf 123709890896033)) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622745) (lf 126456320278586) (lf 12416622745) (lf 12416622745)) (lf 1008921229322190992) (lf 7584129097))) (node (node (node (lf 40134926082057) (lf 1080995317913796782) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745435815) (lf 3539315) (lf 11745435815) (lf 11745435815)) (lf 9298023808194401632412) (lf 51133398278171)) (node (node (lf 10134659219) (lf 141304224751841) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 10201653272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 7969822190145161576596) (lf 3391773) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 98966247473176) (lf 33538661834773) (lf 33538661834773)) (lf 6241787981) (lf 6913024067)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184537) (lf 14227767368) (lf 136902151184537) (lf 136902151184537)) (lf 14698586323) (lf 59930565173291))) (node (node (node (lf 1417361) (lf 141303419117745) (lf 1417361) (lf 1417361)) (node (lf 92919941079177) (lf 3506557) (lf 92919941079177) (lf 92919941079177)) (lf 12819325103) (lf 999920078253867210)) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 14630838362) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 102814874558611) (lf 3309863) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 105564391079976) (lf 846777897163571348) (lf 846777897163571348)) (lf 1695823) (lf 55531981545509)) (node (node (lf 87046201075363972919820304) (lf 3408215) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584834533905444192282) (lf 131955623329876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12544200348022960848916) (lf 1071986469458493610)))) (node (node (node (node (lf 1204357) (lf 139104127639757) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3228003) (lf 15235063971) (lf 15235063971)) (node (lf 68723570860085) (lf 128657893703776) (lf 68723570860085) (lf 68723570860085)) (lf 119311441748167)) (node (node (lf 1433745) (lf 140754200232120) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 12885991488) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171377) (lf 68725718556749)) (node (node (lf 10256524826167014998022) (lf 3260685) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607919) (lf 12080783412) (lf 132504104607919) (lf 132504104607919)) (lf 5436416009) (lf 123710025212121)) (node (node (lf 6241624093) (lf 3211577) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 126455917625396) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 1071983720075411622))) (node (node (node (lf 1220741) (lf 7449960495) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3309933) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665309) (lf 136355548954736) (lf 103916399665309) (lf 103916399665309)) (lf 123709622509721)) (node (node (lf 1450129) (lf 140754468831420) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 15704563818) (lf 7315365933) (lf 7315365933)) (lf 6644392003) (lf 123709890928797)) (node (node (lf 10330320810210796666888) (lf 3227927) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482931) (lf 1187940) (lf 1482931) (lf 1482931)) (lf 120410416439491) (lf 9445746397716005191888)) (node (node (lf 4228128799) (lf 3506497) (lf 4228128799) (lf 4228128799)) (node (lf 16711688377) (lf 138550948364346) (lf 16711688377) (lf 16711688377)) (lf 1728595) (lf 6778593321))) (node (node (node (lf 756683911430455428) (lf 1974385) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338427555) (lf 3424633) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244511) (lf 12765570287955624935450)) (node (node (lf 10403111059) (lf 141304224555201) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 12080701492) (lf 7449485359) (lf 7449485359)) (lf 55531042054213) (lf 6510338127)) (node (node (lf 1269787) (lf 3522847) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 116558433779736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 106993846205060452603936802)) (node (node (lf 14966579351) (lf 3342667) (lf 14966579351) (lf 14966579351)) (node (lf 34638710399027) (lf 819272) (lf 34638710399027) (lf 34638710399027)) (lf 14430134467) (lf 13355938164705535475754))) (node (node (node (lf 1679493) (lf 9445818464107209818288) (lf 1679493) (lf 1679493)) (node (lf 792726454291169416) (lf 1105925) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738356260913) (lf 999919527894007962)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 1106020) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 120409073901723) (lf 3162411) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416606375) (lf 119858042454056) (lf 12416606375) (lf 12416606375)) (lf 7449747535) (lf 13134568224772871192612)) (node (node (lf 123708011454621) (lf 3391835) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 62129722712165)))) (node (node (node (node (lf 1335431) (lf 1135039063399416012) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 3391845) (lf 15235113123) (lf 15235113123)) (node (lf 35738221977629) (lf 15435874404) (lf 35738221977629) (lf 35738221977629)) (lf 122609976631447)) (node (node (lf 1695879) (lf 68726792364093) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 14228168788) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 105181121517887267174711324)) (node (node (lf 118207768879251) (lf 3211535) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607913) (lf 12886089792) (lf 132504104607913) (lf 132504104607913)) (lf 58829040083011) (lf 123710025179345)) (node (node (lf 12684861595) (lf 3440955) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119897) (lf 138550545711156) (lf 66524279119897) (lf 66524279119897)) (lf 62128917192781) (lf 6913040425))) (node (node (node (lf 73735) (lf 132507192090855) (lf 73735) (lf 73735)) (node (lf 810742502202318980) (lf 3309935) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557138605) (lf 136903762026649)) (node (node (lf 1812111379) (lf 7449862207) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 16644087928) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 139103053717661)) (node (node (lf 10330428900450345582600) (lf 3424537) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1532083) (lf 15704662122) (lf 1532083) (lf 1532083)) (lf 981897982156300482) (lf 9445746397715736690848)) (node (node (lf 6375596059) (lf 3195205) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703145) (lf 119859653066816) (lf 106115288703145) (lf 106115288703145)) (lf 5704933395) (lf 8120770601))) (node (node (node (lf 237573) (lf 7584211025) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 3539321) (lf 1384489) (lf 1384489)) (lf 4228341807) (lf 122610379350171)) (node (node (lf 14161240211) (lf 141303419248833) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 12886007872) (lf 4228243495) (lf 4228243495)) (lf 97926681115943859833552900) (lf 52232909938719)) (node (node (lf 50031738740763) (lf 3359011) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 10201366552) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 15772442819)) (node (node (lf 35736342749209) (lf 3227987) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064422427) (lf 16643981384) (lf 33539064422427) (lf 33539064422427)) (lf 8043744303020015894674) (lf 131407546245291))) (node (node (node (lf 918828892453732484) (lf 811059) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 1187845) (lf 1400875) (lf 1400875)) (lf 35738221944865) (lf 68725987057755)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 15704580202) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 1008928926440472734)) (node (node (lf 981886983952629915) (lf 3309867) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416508055) (lf 128654135607336) (lf 12416508055) (lf 12416508055)) (lf 7449862223) (lf 6913024039)) (node (node (lf 8265006124671624773776) (lf 3178845) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844221098) (lf 131955757547606) (lf 855787295844221098) (lf 855787295844221098)) (lf 990910679573217476) (lf 59930565189677))))) (node (node (node (node (node (lf 155655) (lf 68727060930605) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3375457) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (lf 1761367)) (node (node (lf 385031) (lf 1728691) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 11274616837) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 68725718605901)) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494582086001678942224) (lf 16912449543) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1035945575395639430) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3375413) (lf 4093878299) (lf 4093878299)) (node (lf 104465954128038) (lf 105565196386356) (lf 104465954128038) (lf 104465954128038)) (lf 13893198023) (lf 131407143526567))) (node (node (node (lf 873787397950718084) (lf 1957999) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3309929) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 128658296356966) (lf 68723570810909) (lf 68723570810909)) (lf 972895731106496662)) (node (node (lf 1187857) (lf 1711436585126035516) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 15033171973) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 14429642899) (lf 3490067) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 14362001425) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 123709890961617)) (node (node (lf 12684861589) (lf 3162431) (lf 12684861589) (lf 12684861589)) (node (lf 11511308769138242289688) (lf 119859250413626) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 132505178595533) (lf 8121016361))) (node (node (node (lf 1237127) (lf 131407411994831) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 3391859) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139100905971885) (lf 1117015867454554264)) (node (node (lf 5570224147) (lf 7382745150) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 1105937) (lf 12684992677) (lf 12684992677)) (lf 15235375299) (lf 9298154428528259072156)) (node (node (lf 119307280490633) (lf 3195163) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482805) (lf 16912449553) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 6778806339)) (node (node (lf 10805829783) (lf 3408201) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 131954281152576) (lf 136901614280857) (lf 136901614280857)) (lf 6107586579) (lf 61030211084363))) (node (node (node (lf 630829) (lf 141303419363505) (lf 630829) (lf 630829)) (node (lf 3825606697) (lf 3416479) (lf 3825606697) (lf 3825606697)) (lf 106115691405471) (lf 122610245066907)) (node (node (lf 46732801122323) (lf 3162371) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 14362001415) (lf 12819243183) (lf 12819243183)) (lf 116561924366468) (lf 105784551419033653416149022)) (node (node (lf 87421711769747) (lf 3211559) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 138548666662936) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 6778806309)) (node (node (lf 53330676293657) (lf 3490133) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455804051482) (lf 14227898452) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531274456545771588) (lf 129207851638955)))) (node (node (node (node (lf 548883) (lf 139104396091627) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3514795) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311931) (lf 138553095848026) (lf 68723839311931) (lf 68723839311931)) (lf 1540278906820018198)) (node (node (lf 647215) (lf 141303956054201) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 12482723845) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 53332555767837)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 11274616849) (lf 132503030849709) (lf 132503030849709)) (lf 5436416071) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3506485) (lf 6241394717) (lf 6241394717)) (node (lf 104465551376534) (lf 119858847760436) (lf 104465551376534) (lf 104465551376534)) (lf 16040714439) (lf 130857387704486))) (node (node (node (lf 303109) (lf 7584210991) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3441003) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187741) (lf 131957099724906) (lf 106115557187741) (lf 106115557187741)) (lf 136903762043093)) (node (node (lf 663569) (lf 141304224522429) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 15435874309) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 18143619768341) (lf 3277077) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 15033171985) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 141302345474209)) (node (node (lf 1302559) (lf 3375425) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 128655343566906) (lf 16711622837) (lf 16711622837)) (lf 1080978823360118928) (lf 7584129065))) (node (node (node (lf 79791760533807327459983364) (lf 1080995317913600174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 3252619) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 52232909905947)) (node (node (lf 10403094675) (lf 141304224751809) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 11274616839) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 6510338139)) (node (node (lf 7969822186296669536392) (lf 3440925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 102264782405656) (lf 29140480991253) (lf 29140480991253)) (lf 7315529805) (lf 6913024035)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (node (lf 136901614182553) (lf 14362001480) (lf 136901614182553) (lf 136901614182553)) (lf 14295916739) (lf 61030076801099))) (node (node (node (lf 1679505) (lf 1153054011731837136) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 3539325) (lf 101716705222823) (lf 101716705222823)) (lf 12819325087) (lf 999920078253867162)) (node (node (lf 46732801187861) (lf 3227907) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 15033171975) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 120407060603027) (lf 3375401) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 11274879016) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465227) (lf 7315693605)) (node (node (lf 106113677910169) (lf 3424599) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545656852) (lf 1062978719843958954)))) (node (node (node (node (lf 1335429) (lf 139104127639725) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3260771) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881991)) (node (node (lf 1695889) (lf 16711876792) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 589829) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 68725718556701)) (node (node (lf 10256777031044682629126) (lf 3293453) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751766697) (lf 12482723857) (lf 106114751766697) (lf 106114751766697)) (lf 12101424440460528091144) (lf 123710025212113)) (node (node (lf 85837127663781805736280084) (lf 3277113) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524816023605) (lf 128654940913716) (lf 66524816023605) (lf 66524816023605)) (lf 53331750412361) (lf 7584145509))) (node (node (node (lf 1351813) (lf 7449927759) (lf 1351813) (lf 1351813)) (node (lf 774711505958748292) (lf 3342701) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139100906021045) (lf 138554572243056) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043033)) (node (node (lf 1712273) (lf 140754468700348) (lf 1712273) (lf 1712273)) (node (lf 90673421238059478307651620) (lf 16107044869) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13356277955) (lf 139103322218701)) (node (node (lf 10330428900450345598996) (lf 3277079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550840499) (lf 15435874321) (lf 12550840499) (lf 12550840499)) (lf 129206509461699) (lf 8302034753247350751392)) (node (node (lf 6375612447) (lf 3522881) (lf 6375612447) (lf 6375612447)) (node (lf 12416524441) (lf 12885491776) (lf 12416524441) (lf 12416524441)) (lf 5839167571) (lf 8121098313))) (node (node (node (lf 237585) (lf 7584211053) (lf 237585) (lf 237585)) (node (lf 15503515811) (lf 3449251) (lf 15503515811) (lf 15503515811)) (lf 4362592315) (lf 12765561280206010400794)) (node (node (lf 12013723795) (lf 141303956250849) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 12482723847) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 6510338079)) (node (node (lf 32437539397651) (lf 3178785) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782356) (lf 117657945423896) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 15772475619)) (node (node (lf 14966841503) (lf 3178833) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399019) (lf 15435874376) (lf 34638710399019) (lf 34638710399019)) (lf 14430134419) (lf 13355929156955920744490))) (node (node (node (lf 1417373) (lf 1153054011731607728) (lf 1417373) (lf 1417373)) (node (lf 828755251310133384) (lf 1089543) (lf 828755251310133384) (lf 828755251310133384)) (lf 35738356260897) (lf 1810525)) (node (node (lf 117108257235091) (lf 3293443) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 15435874311) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98530627489893313900199942) (lf 1008928926708973774)) (node (node (lf 120409073868947) (lf 3195179) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416606359) (lf 123156577386536) (lf 12416606359) (lf 12416606359)) (lf 5302214727) (lf 1892455)) (node (node (lf 123708011454617) (lf 3440987) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276699) (lf 14362116182) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237781) (lf 68727060930667)))) (node (node (node (node (lf 1597575) (lf 1135039063399415980) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 3424613) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311925) (lf 15704342628) (lf 68723839311925) (lf 68723839311925)) (lf 118211661586583)) (node (node (lf 1433759) (lf 208915598770268) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 14362001413) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545776) (lf 123709890978005)) (node (node (lf 10671562903) (lf 3244303) (lf 10671562903) (lf 10671562903)) (node (lf 7084346957107568115856) (lf 589841) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 141302345490649)) (node (node (lf 14832345243) (lf 3473723) (lf 14832345243) (lf 14832345243)) (node (lf 35737953443865) (lf 105565599039546) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192777) (lf 8121098343))) (node (node (node (lf 188423) (lf 132507192090831) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3342703) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 136904298930329)) (node (node (lf 3422724115) (lf 901214) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 16912449541) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 9298167940976811344076)) (node (node (lf 88520954929301) (lf 3473689) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 16107044881) (lf 1466531) (lf 1466531)) (lf 1053955576194228418) (lf 9445746396616225063072)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 123158187999296) (lf 106115288703129) (lf 106115288703129)) (lf 6107619411) (lf 13282196226605658701896))) (node (node (node (lf 368645) (lf 7584210993) (lf 368645) (lf 368645)) (node (lf 3288670247) (lf 3187075) (lf 3288670247) (lf 3288670247)) (lf 4228341791) (lf 121510733439179)) (node (node (lf 7748434236364146507923) (lf 1157563659344281824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 589831) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 6376087631)) (node (node (lf 50031738707987) (lf 3195173) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447603) (lf 126454038577176) (lf 103916265447603) (lf 103916265447603)) (lf 14027432133) (lf 15772442787)) (node (node (lf 53328528793625) (lf 3375445) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576115739) (lf 16912449608) (lf 34638576115739) (lf 34638576115739)) (lf 1744981) (lf 130307900334283))) (node (node (node (lf 253969) (lf 679987) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 1089553) (lf 58827026571307) (lf 58827026571307)) (lf 11806208975238779568176) (lf 53332555816989)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672361) (lf 16107044871) (lf 62125695672361) (lf 62125695672361)) (lf 127008023044291) (lf 1004422578034032798)) (node (node (lf 981886983818403986) (lf 3457325) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819259559) (lf 131952670539816) (lf 12819259559) (lf 12819259559)) (lf 14027448523) (lf 7449927751)) (node (node (lf 8265006124671624741008) (lf 3277149) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844221082) (lf 136353804124246) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573217428) (lf 68726792478797))))))
set_option maxRecDepth 524288 in
private def p2466541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fa689c1b900ba0004539845702c2045c4a38a611265340e1ee8453026606e4087805d005e00b40008a731576340c549811712ca24cc54588ed128e05841ef8cfa9a070914099810f1a05344627f862a9a1f1aec4594d0d94ce2992685c8fd14ca228a681c453005e00b4015847b08ee223467eca5314b223f4480898912e60d741348a8b150e0cd41d58388999b18cc42fc8db11210f7654f83dd1576091409981b9021e01740008a73022e24c4499893511d223b447889571302251c48f816110be058a657c62f112d26461dc8cfc90bf017c02e8a7b005e00b40158991150e340c5578caf152607b43678ccd15160ca41ac898911fa25c4464826910be0b541844ccd94fa29d453d802f005600a45398cb112ca096412b846b188a02942b685010122189c3178a9b1966278447e897111920b541344caf87a600bc016802b08e6079c5538ccd15160ca41ac898911fa25c46578268999b18cc53a8029066a32c41d7838904b2095c6664d03950e04b402f8a7b005e00b401587771a062a9c0f386cf1526342c545832906b2262447e8971119209a441588390611342e1da8a7500520cd4658896505e2096c010821106d60dbc21f848b0212342631788949a0718cc66a889093230ee44c88aaf19fb09441c58ce309fe31024c8c05d14f629cc67e81ed0d9e232441b899099ff20e44644cb3806200b46594cfd8772079c553863319aa225266bc633077229d4014833519620e241268249199b11c462286f10c4932d616b8ca092cf0f0444946d98b96189a1eec1330372043c02e800114e6045c499893511da23c44a3891f02c21b641ee8aae8f031b3c46143dd87ba1e024b2c33507520e221eec25119e62a2c194802f005a09441ee478199722a1a3bec6f50c551b6653d8a73118623042be899087c733fc55542d78d96230a12fc31d094d091609981b9021e097c16b824487bb33cc67e42dd8b9a340a16bca87047e0174001800114e6114c16e824312ce23b44a3816107be0f641c683b9157600bc6798a8b19f20d52122c10f0372097c5438245047e017453d800114e633cc5458329151e058466689470ada23b466b42458266097c1f18a87047e06e4087805d14f600bc0168003000229cc6798a8b06b2261c483899913d629141ee8245155e25944b388e911da255c4a3816102c616fc65a86d90d9a337c0f682d708120f921eec77d0f020f72683c53b0ce934160f38aa711861b2c36d8aa31a071a7c3374991907202424b5c90513210f8e12f81b9000600045398117126e23d44b58243048a0b741f14d01863a09e267bccf713c133fe3d88a9699fb2a2c67dc35919f3262467bc8fd14a6223267ac44300f933ce19a83ab071533c648189e699df0d64676c9e719d7283c4c74ce994ce278266cc3c5112d335646b8ab7199720ac46043538cfa228a12fc23f026606e4087835304be32e455d8ccb0ada08fc02e8a7b000229cc66a8a8f02c20cf44a38cd9071d323e45b8403116a1ae42b48c8e99ab32c45458cd50652261c483899919d22a4c204845707c933a66588a8b06520ed41c6845311260f944678415157d332e6588a8b199633345498a8f081233544c488fd1362339e22b847e99cb18e44484ce394ea00a4670c341067e009a66fca7b000629cc0488247123e25a6527896899bb233c66dc3b511253366476845319af247404882df118133566588cd399822a2a668c3e5199f241c4cc4ccd867a33241c74ccb94fa29d41da838d08d611a40524cc994fa29d4237846d0149331e1d4838a998b241c4f58cc38c1615ec45f4cc1865232a6017802d06b10f861da889486a706e416b8ca907c20d4c1f1c78111810f76464860911010d4e0dc82d719520f741f1823f0266043c02e8a7b005e00b4001800114e62abc123896712d225ac47688f111ea251c48f893702c6024408b86d90b7e32e455d8cb115160d4c4c3890713d6291465a4cbf904e230265ec3c1197723644494cb98f7a2a5a65bc91f1387293c4e14cb58c1613a43c88741110132ce2dc85ea990f321c4c44cb1866a0ebc1c54caf83ce0c0c5538ab7195b18cc655c8d7112132a602f805d000600040b08289194f252c4bdca3b12f53296194841506a9328e402880700d132262ad8c889943172c317862485a30b441444c9f939a297c4dd4c958b1e325264ec29f0fe1326e1258790993320f43f84c9794c628ae5388a2a992b0bd40524c938eb6009a648c7450fb1323e15f807c991b0a642024c8b871e0e1c1dd812a9913157445943f3910e0fcc3374c8794ce294a642cb5b01da2e42626cc4d0025320e6388674990303842f44c7f83560ffa63ec1770cdd31ee4808a2098e731cc4f54c7989e22f4a63bc757111131d6475801298e7241c4ef4c5d802608ac62e4c718bb617640134c6f8d5a01f2636c43b18b131ae1a18345004d31a63f587f10596157403e4c67923a319603488ed1221239e473801298c71d7429d87ee98c31d743af802698bf004c62ec06911ce297c4874c5b9236297c4eb4c59902e205403e4c57866e10ac1ff4c41910a310262ac80318a7107c4504c5189aa2f4a627c5350991313604888eb14c22472625c91d0121312644f8c4791fe29a2622c5d50bae009a621c1230c4d31061288790987f1e241c74c3d84620dba61dc035019e066c0bc809300f9) (q (ReplayFast.packedGroup 6 0x2594679846908d6092412880a5155e29d401488c1118620c436586db15662a8c29c8c8299c720646a94941805a00ac1d1894080bb09140aa810f00ba114c6928a8b1b122a4c1da8d7f07122a3c193888719c6224c017802d11b6233c5538abf082a0d6c6a08d8b988e262a6c4c45302aa0e5466b840707b22a3c6c3c33d07fd35a63468d691a5d360662389e280bb043c0dc8245000a01746c08d858722224a6c0cd811aed360e388859f152d360602e8395073e2a2c5438cb104a22abc4618cd50da22a9a6bcc63907b734bc54d405d805600b409e893d11fe26cc6bc8d2d1516335c49d88fd131200bc02e8a93076a35fc54783db06b135fe2318cfc9afb09443c7405d805600b409e893d11fe26cc02e4d7b99ae2a2a6bcc05d1aef2a4c46d80619a862a9a02ec48500ba29ec0008a731186230437186db05aa0f72002c2450372043c0008a73022e24d4478891f000a018453e8a7514f629cc6b383a5073a0e8c5438a8b152633cc128824d12ca2abc23580a50ada02446bac839118135ce2c7887680c3114c0308d7187220e741c4833515150186000805d037229cc08b893311da251c0b083d908a609140878cd7151625940304d67805a00ac4a0400580ba06e40008a73022e24cc476894702c6058454f8245021e2aec002845307b234945458cd707220e641ca8a8715262644557889311b623645538ab70d9e344e41588be99af00bc016802b027a0d74385cd59127501866898a92800b2aec02e81b9000229cc08b893311da251c0b18161126a23c448f89cf153e09140878031005a359c1c88cd7112a18cc3178aa7153619e42dc85ef13be278448388fd13e628240308a7b000a29cc36786510e1615bc0488527106a23226b7c2f1014935b64f187131ad723fc5054cd79ace29ec5398cd711b623645538ab70d9e2314416882f0121335e1e98a93072a0e7c5458cd7150d35a64f388a3120629b266bccd70f022a9a6b3c031005a00ac09e893b127a23f447f898913c226cc5058cc1151632c469282f11ace3594319862f154e2a6c33c85ee9acf359c46d88cf154e2afc367867d0e19359e1e98a930902103c55f88cd08e22a9c0eb86cf19421c3433c8a9a9acb0ebc44a4d639ab226c26b0c6d51abf1c446aec575117d356e1e08894928304f44a0890314b622326acca671311355e2f58cb30b6a2a8c6aac6e90c4928765338a1c9aa7206c03e4d5194b6353e50789409a9b20c43c14d4b91fe29524a2ca5f1289352652a8a5713651dee461857d11810f760488163123a0f565308946848b06e4087813307ba09140ed877b154e0f546a3c4531a8535161288aaf0f2e2aaa6a1c6d111850f565538a9302aa00bc01683d515760ed4692838915160c9c443833d19c62a3c4d48abf082a0d644c588ff14d2224c6a0c8d91142228c55b86770cfa1fdc5518ab30a7619ca4d4c8cf11250f565498aa707aa01740008d4102c2251c47689a90da2230c45f82e108c1350655f888d14a623f44c4802f194a259454543d582aa0f5469e8a8b19f60c9c1948a8f08620ffa67dc02f005a33ea1eac05d14f600bc016800114e6234c4468ab714a61b4447e8989118622fc170882d012224744b288ed1516251c1ac835d07aa05823bdc1db00ba29ec000870103da255c474891b128a05840b1877b1a731b6c662c45311851dee549802f005a1dec55d83b511b634942508a8b080e34e41ae477b8b7e29ec539877b0db61174048888d198a294269fc82d117d1dee2df877b152534f622083a909411dee36d877a99930c74252477b805e00b44b28a8b06520d644c3890713d629143058881119213a43a0877b104e1e345574c8f8dd614e43384245848a04cc0878c8f08f611dc6644d3b877234ae1348a869a0b10dc1ff4cc988a600bc016802b1992223455d8d2515160d744c488fd12e209a422b8a87151e0ee467ec33d07113326229802f005a00ac67e4c8f9a56079c55383dd026606e40aa802f005a341455d8c8f157e33246968a8b1a72107c1ae4d39931e240c4f38d2f19ca2a6a664caa711ae2adc42d8cc9151534de36d88c290b700bc016841f06ba262442d898a9993235c55b805d14f6000453983af1a66103c54781611992251c2b688ed123a024469ac82f118134ce46b8ab71a4e34bc54d8d318c72225a697c031005a34a2693c9e113c6216e47e88ff136229a4460847f10b62282647c02f005a23346938d2f15160d641ae83270652101c5478a7d0052323a697c8cd1a5b0ebc4494d2b87ba043c0aa813303ce2a9c0dc806100ba29ec018802f005a29cc6828abb1a4a2a2c6958abf083e0d744c4898b131e23f447f8903136229a44f388c1118611fc45186090dc61b6c16a85eb01221a6448d8a5f13f934ae0878d25151600bc0168d2706ba0d642038409064e0ffc5474d298b6e17aa693c98f1206279c4668031005a230c44886090c7217ac54d4d25866a0ebc1c44d0587ba04cc0aa8031005a223452988fd13c2230c30486db0bd62a8c54d85cd1a09348e20788a29a4324044b94d1f9102261c5388a449a3b1bcc29c86749a07137c2fe43dd87ba114c54f81330372043c02e802f005a00045398d031a262a4c08b83b512ca24cc1c48a8b11da0c9c1ac8947131e058c48189e7196632bc54d4d1b8796224a68cc68d0bdd345e41b8d158daa) (ReplayFast.packedGroup 6 0x2a7c44b863d0c7e0f6c54d8a97154e278447e8a091a322afc4658ab70b3e018436884790e21346620f8d6899bf00046228a8292832a2c42d83911576000454188970c6e346454f485b9576216c0008a8311e30eec44943db8c7a0f6a42dcabb19be2a2c0878d6d1aae250455388db119a235c5498abf156e23c442d49419aae000454189411526233c46c8abf156e272e3688d3b112d250666f8a8b00022a0c017802d1aba18f454d8a971a5e272c4a089e711fa2afc4818a091196263c55b835d0b3e018436884770e2135de22b8d429adb2aec0008a83153e18dc6aecd57112d272e018802f005a272a4a0c41f0d1a00bc01689409aaf00041dd8a829aab295c4f74d4598e6182a6a0ca7113d534ee31e8a9b152e34bc3468d338b3e278c6b587089a570f1c4494cdf99be34660008a83078e043c693889700c318fc0304cdf953e00045418cd5878e311631b889687c702442308921147626aa000c00107c62aea510c5cd111126664988a5f12ad15ce2b98d5c84bf0ef412f4925806200b468c4901866e10ac1b548fb940a001604888fb124900060878001000a0e4409989011125262620a83e692030e44017802d12022a2c1ca8a9311b6233c46c8d7f154e2afc55b8a8f0da20ca420a835b131223f454b8a09127f167c38849019a4a32c42298d7708a60e7c5438251155e351c66a8aa688eb1b4468940058002043c002811308ea22444808cdb15252406017802d127e079c5538639153634b45458d2f13ca279c48089031442263c1ae8359080e107c43e8abf006200bc45a87f30eea2aaa49fc031005a00ac09e89391276241c47e89f313c234b45458cd7127e101c55f88b70cee17bc54d86390d522a9c55189718b7e1b343294475805e00ac23a8aa711b6233446b8a93157e2adc4cc8c451516349465883af1b1e114c11f8639153634cc697847d13c223f44b882691a8a2a1a622c02f005a00ac20f835d10b62624229845708f623f45478971067a0e241c783b9047e34aa4ccc8cd157e236c549802d005604f449d88fd13c224fc5458d791b1d24fe20f8cd688eb11d4447899903ce24fa4ccc999127f2a4c46788d9127d26666a38d2507122a2c19e8cd708122a3a23ac47503ce2a4c46788d9076a24fe55f8ab71afe1b445478999127e2a2a4ccc02f0652105465289871316241c47f899914d20f9c1f588bf1142114c13e882710521fcc1c48ab312e722143f5493f998a259223ac02b005a04f449e88ff141611d454988d9156e1b446c14475805600b409e893f120225cc49e88ff141600bc6c78a8b19ae107c2048abf151e232c19e8ab70da2230c38888bf08a6116423a859910560e2466f8d3a9323174c6aa4001953e043c00081331b0a271c319862f154e2a6c54b8c4515260e544c88a8b1a4f114c6924c45806200b446788d91a4d26464e38633154e18bc54d8391072a0e7c5458a8719620cd44c88c45155d349e55f8ab70d1a167c669cd6d0bdd32d64f08a6714113116018802d19962adc4658abf0d1a17bc4f089e311fa23fc5048a6911821c4c451889f104e165420387f310e609ac1b549c78722225a000ca9f000a043c0008c450c6618bc5538a9b138e114c6698cb51525334e69389e71206263c1da8d7f1a4a334c5474d27806200bc01685ef0cee1a3455f88b71166101c22087f315160d742f5898d155621ec4808a210ee932d62298031005e00b401581e7027a24ec69288fd1516272e4c489e106b221fc2f549c78c662a9c3178a9b152e272c5498031005a00ac65a8d270bde278447e89c711861b2c38386cf0a2e2a8c27485d30c55349e017802d0cee1a3455f88b7080e11042188a8b151e0d741948cfd93160f9c47f899c996b00c4016802b027a24ec47e89e10bde19dc3468abf116e101c2208d7a988b000444849cb806200b401581e7027a24ec49e88fd11fe27844d985ef090219dc3468407116e2afa02ec4b70a09000654f810f006200b401589cb000218cc317888f154e2a6c54b88f11526233c46c8abf00ba2ada478c45308ae33f4547400180022a4c1da88968003272c0df8453153e043c53a8a7b00520004539845708b22a3c08b833d126a0e3c478891f012235046b38aaf04ae311431387891111272e54f810f006200b401589cb1526236c46788d9154e2afc55b8cb50c5e2a6c54b805d8d1a167c2f789e111fa271c50485170e1213a436586cf00ba18aa65ac031005a00ac54b859f196a2a6c34685ef13c223f44e38a090a2e1c2427486cb0c51272e54f810f006200b40158d270c6618bc5538a9b152e079c09e893b127a24fc47e88ff1202278450589cb0bde1a3433c8abf1546232c2e98ab70b3e1c4428b86cb09d218aa693ca9f000a043c6c68a9b152e364455388cd11ae2afc55b8d5713be241c4f98a750052349c46188c1081e1b2c4138829151e189455985b51106174c6228aa3193a1a0c28c86569b2300c4016802b03ce04f449d893d11fa23fc4f08a0b0bde1a3433c8abf1546232c2e98ab70c4a167c36587109b1f0ebc44b4d57806200b46ab4d8d953e043c65a4d8982ee10126b8c441116d359e41b88be9a831b2c36f805d0c49320e178847092830d74122cd8b114501762e98aa2800b0914087800500ba2aec4a084531ae2359a4a0c15512822a4c6b383a5073a2a1c5458a7d14ea))) (q (q (ReplayFast.packedGroup 6 0x1c32429c41511451c566a08a068dff214c38a809701261bf434f86fe935721443f448fd96221eec59048f58206054a429ce8116921c542e586cb0cee02dc05a80b3012e02545648a811d322d147338b411d360e447448b1d1d3a1c6459888f51146227c20387f3093a21cc2318b19082a2c5419a836d111203f46498c6110a523d658e8ac5016e02d405980a7159201bc036806b1502299447e8a09117e230c384870d104e0b842298573036a21cc24e8091124223d44d5846107a6113c19a89651112049c63088229d3b02d40598cc509493a6e74d8e99111a2d1274dce6716823a045a48e990d9619dc05b80b50166025c0498a5311fa299445f88c31146227c4138453080e1fcc43a871911c21bec24e865d07522c5420a8e7a9ccf3a647338b449d331c5431788970e2a18bc74085cb0d96025c049806d00d60ed41d78b1d08a222fc461845308ae2c6419e8e991682224446b86fb0cba0ffa74cce1510562cf463b8b389d2f079c74ac41f1d271c344518e919a1a2822747c0b30162048c746c3bb02a13a2e19e83fc9d1302cc058839107462c34091863102a13a1e09186d89d0b11dc3864e839caa222238ac7151d031b2c7388e79168139fe31b89409cfb33141ff4e7b9b0e2c6273cc8bf104e39de05b80b510ee22ac4394e75816e02d446588769ce7379459a4e719cd62c82737c3ff163139b604a806d004a1d743f88889067a0a82735c7ad166939a619f82a0996f32dc0484e678f6e2c82732c1e70e19398e07683589cc3167c3844e5f90562322512ca57144939760768cf799ee17a272dc12307660542726c9f3148a194444088bf0a321d043e788270fd22cf2725c82b10522ce459e87570fd1387e22b88c29a7b0e8c4464907866a02cc69e8b1d1186115c6828b188e2b1c54037806b0d921ba436347158d9619dc04b80930dfa1bfc38a86a30cba241c7268e1f16922d1458e8e4b111a294c47e8a651186371c451845308ae2c542038b191cb30cd41ff4e578776190272ac02100461d82729c9ed14ce291a700c0ed1c0131ce2db84f109aa182c63985e699272b2454087591925392e05980b107220e8c0a88b0c9c3f394c5928b291c9a2d1448386771c962c3472a888d074a2c4470f8b390f322cd272ac0b50166294c47e89e114ca38840768b150752129c203844111462d22725c0b3016205441e48e4a9ca7025c0498e529ad70e8c0f3888d0e1a29566b58a549ca71c6437e4e51880e228a726ce4d0e322242481c359131e240c4f38e209a8b35147104e4f84520d72726c09701261bf2483cb250cee1b2c0878b290b6e18344f5890713be179c59084d51669392e5888e498f7a2c82723cd4114a13916049806b1c8703740bd4e4189aa179a71fc453021e349271ec0b7016a01bc03688cb117e208c71dc82710e538ce05b80b51c6538e620383549c6f16dc2f34e35877236ca719cd6d10ed38c62ed81789c5f2c843cd87b516722c44714c3b91c5138b6354866c9c5733141c44e29816a02c46d94e2787720e2a6f3cde7168138961e288929c471b443844e218b6e17a270fc0b501620e446d94e1d84ae1e5270dc2570f21386635188b69c2f115c4604e15905222fa709c53f0ce9384622b87809c1f33e41ae49b78ec22222482c905136d38365a08e0b9052381a704c8271c0f1b4445f4e058b6e1a342f488a79b02229a701c1e7009a0e7c09e4e01875e2c52623cc47143d37fe1d78dee9bb302d40588dd89bfb0ea42534dfb872222326fcc5c111cd37de6f28b449beb1a3444f4df383ce115c2404df18b7616f462f4def866a0daa6f5cdeb162137b646588929bd71ed45904de98ff222826f3c7ad164137963d88b209bc722fc413878c9bc3114c1c748eb94c223aa63ac1e7090d23b647684d118e9377e0f28c6798ce02426eec7d90faa15242924ddb81d20d5a694c0ed1a5137661dc827a9baf0e5c194840906a93756365866e921f243c0344dd388a623026e8c41f072e37244514dcf8b6e373607685e891d30e7444648e791d2239a6e5c4f10c15312662489e29b9329a447fc8ff14aa22326e3c41f114537161948dc381da0d5a68ec5d31a393706048883b1246280c51e4dbf85060a1c329865102b6057c291851f18bd36f622b88c4939b297c4e644e5897215642724dbb84220df41b74db98b9a19ba687c8d31b6e33d440c8d0e9b6f22dc45a86bd19c536d61d88db384a209e267ac44519e936c642282550f1d36be1d883869b5b322429e4dab8f762f7268cc5011a3136a62b4807d0d72208a6d3cc110c662fda6d2cbd30c662f3a6d1cd911b462dbc3d78bd49b471eec3d68b789b43211443b4d9f816602dc5948b310c661cf26cecbf70f2e2fe26c8cd911841366e54c87b5155936666ca881b103231bc03e8d97888a22da6cac8b3116a110c6374d938732013409e4d9197b61ed45bf4d8d9b062f5c3da8b7a9b071e6c3ce8b6e9af71b3c6064c6f8d5e31ba6bcc44106d91b6631886d89adb209c45f4d53834a15a46a94d69872e22326aec31310ed355e124838a9a770cd41b74d1990861e3266fc2570715272e6748a5292830f1c44a485b8eae1e32030cabb10b601846c243db920e27ac305406190b62aec4a0839100022a0c0308a9311b6233c46c8aa7157e2adc1ed89cb153d0f6e1c88cde80c30e440008a8319be) (ReplayFast.packedGroup 6 0x339e5bb8c1717520c0c6734eb7827204dc0f38b77009a2f4a721c33d11120ff4201846f1c853ad628185810b1e21ca759c46f19293ac635e86bb00f93abe35b86b900f93ab633c86cf1ad5125e24b848b070d3aae03c807b08953aa60eb84709d4b0dbc1b581a702113a8e235811f07113a765d7840f17893a3e2b185ac9cf30c9c4444a47948e2202738c4d517a135be0248d6e9cd700d401c86009cd32e8c5d08ba71caf16e47204e538586112a726c70b06ad38f62e5862f0bfd38ce58280a49c1b074c3154e018cde19c4262853e99271d0c3a28c2699170674339491b94be246a638c4b90a7d2d0601a81a719c52c864408e530c152b2601a80390c052786194835491fb20c470346ff8ff2227a053c6d1012f0ed474e40938126393204ac33d071d024e0538095110e2a045648c710bb6324c5988c6b0c0e024c36888c308a6095c6454095814e02543548c93166223f43ab8c6b0c0e1bfc33b8889012e14ec33a8ea518c622ac1fdc8911cae224a04bcb35164a16dc3ab86071592025c590850309aa1e342f3883d13c102566498b3111fa1d5c0538c6b0dfe01ac037867716921b242e6888907f61d5c303809500da2a0456480971642140c3c6883d1c022d021fdc75700da01bc29d86751d4a0fec6318c99104938063688e611412299c532889f117e1fcc4138e6899272c8463586ff11fa029c3518b490d3e2c942db8607012a01b456480970cee324c41e8b41166a2cf64018b3c9b3f36042f349e394ae278a649c7570f1a140c01285d90a761fc433a82a107f6222259ec4d5161b31242f349e193c2299c5048b410da2398247ecb0d18d6224447e88d7167a2cc247ecb411c5223f2586cc6b161a1ca45988c93167b1b4471e4b0d967a2c346494a1f94ae287a649ce7116812c364498b4918d6029c33b8eab19262cc434f863f164a2c342db889f14d2295c4f18e010bd1324e63586d11c652cf659e80a70d462cc463586d11cf12cf663580a70d462cc47068b3c98d7029c37f8b290ba631ac3158c9311120e0c6cf87911671324e59486ff014e31ac2e9862b1926393659c8d9f96421e6c59a4c93812e01bc64987571d5131ae5948b211b3e2b2404b8e4d098614146358e6b168139360538b290ba61bfc6708888927b295c49e4ce19c9a338425f86749ce723644484d9f965239cc5a280a70dfe19dc75187010d3e18cc6cf8b251d1e236c5868b1d16923ab46c78b149d5b107c07683951b8e29a452b89e313160d5c43f85e89d472ca47398b45014e174c37f806b00de1b243178ca10c46049c3178e8f0ba63a8c44b806b15022b2404b83af020e017430049c994ae2722755c0b7016a1fcc43c4ea1831a1c3273bc0fd06d939a644487e90fd614ec7504c6b814e174c37f809500da2a04564809700de13fc73b888918d63a9433a853f101e20f473487ea9cef1e1473b4ea38ba6324c27f8ea29d53008c06a8e129d4f1f9c2024ea5812601ac7254ea3911233865408ac919c13936049806b067a392e1a081789c8b0cd44444df79006227a6f3c33d111133ae26a85ee99470f2424e4b1994ce393253ecdd30939251e06a83fe8d8f079c38940a78dfe02dc059806b00de19dc59680a7128e1b04363873d11a229f446a88af11562d045a28b1d19462ca458c88c1012e01bc4158e4b167214f42628cea928f2cd46fb8947014e22424a3c9470d662cc405386ff115e233c58e8e451bce2ca2722c9470d662cc459686cf119e2c744658b41115e19dc7224e4b904e392a722c5bf1642167c3848a0914ce27d43298d4302aa39126f3cb190f022cb24a3c6ff016e029c059806b00de1b1439e8947166a235c6f34e7b84961e3a73ac453070d39be427878e9c9b299444f4e4588a6115c73d4ca3816a02c4651888d0f3e1ee41c88b391b662c42651c6db0b7e294c5288a6714e227d46514b1988a62c62675c4ff0c452c66049806b08ae2c6419e83ff02f6391406a86249947393432988c3064e055422983df1cdd29065218a4094fb233439e49cb9396179a4f5c7150c15279e36788be8be3172c31140a78dfe17c43808729014e367c4a3ce731689247e4f38ceb06ad029e2f88b2d00d601bc0538b450c721b1c5908b350db635b473a87ad1681177601080250bb9029e59686db014d241e48f8090814f17c459685bf0e522b140538a7d0cee241c4468a5314a2299c53889e114ca27d452389eb0ca2194c45f88c30c161834170857b037e12c40618091123a29844a38911139e3a8c59286b3169238cc44f88a31682061c6514ea39c42179c0c2854702c2149c1ef87cf1101241e2f88729165a19dc75186b3164a2c841c885bf016a02cc7528a5713ee194c461815508a6129458e8397120e2c52752c9e313de179c286860a9d470e442f8872900d601bc363863b1d3a2c341d18b1c8be32cb4035806f0d8217c43624e9f8122248451d8937022939b628787088be32cc42f886771d3e2d143178b2116521b3473c86cd0b7e02540368a8115922d042cf87091416282452b8a6713de27d43058651117e38542788519104e2cf459c87571cda22243f88ea198d639a274fcb3116421b3c45f88271cee1edc5a04e9b906222fa74cca0b0e2528365078a0c9d131fdc44f4e81804605dc7094c97992e1f52631c8870a76318c1fd86749ccf043c3084c618e2a)) (q (ReplayFast.packedGroup 6 0x307a57ecaf90d8a17f257cc601035217f257ac33b0ba22222578c12707112bb615c87ea95d327d433e8a4294f3008419d8a7895cb214c44f880317252b8620a880315022b766c588a095b3011c024838c95ab19cc566807902f12b4602580490f292b363f48a5f10492b1e1dd8b4c950308a46524a7f87762d7253cc0fd14eb0dbc1b682c7046d29c6194839314cf08a41aa4a618a76132252fc7e9057e1fc252bc1e7073e121a527c88719c1009e55c802694972a845254a49953a2922523ca95148d29165608a4494872aa45214a3b957a28ea50dcab51435286654c8a18942f2a3450b4a15950a2852509cab11425283e5568a0e94072a2450149f9952227e24facaa513e9029654080a493e729fc4f940458066011201dca77007526b601489ac949b0b8c747405580660152029c03300a5013e054804e80a302a4028404f807a013a028c03d00a1029653c80a4803f007c052401d803a029200dc01b0149009e580802694972ba40134a4995ca009a523cadd004d2916584802694872bc40134a3b960a009a50dcafd004d28665708026942f2b540134a15959a009a509caf9004d283e57a802694072b4401349f995b2009a4facaed004d27ce56380268137026c01340998132009a025c04b004d01260248026808b0114013403b8076009a4d6ca75004d027604e8026808f011c0134069935a01a2009c9ad00250246501809091ef280c47b494f9476253a48aca3b122923e651d88f891e728ec47949d39476274a4a6ca4f1299172652785c891df293c4774961949e258249aca4f126924b6527892c921b293c486475594c21d524e7ca61139d25de530897692bf29844af492b94c224aa4d3ca5f134d25d652f89749263297c498495594ae25524f8ca67148d065e533819693bb299c4fa499b94ce266a4a9ca7112a5083e538820e937329c44f941c39372070a491c9b91245268e4dc89a2928726e44a14921941e2482065ca0f0195261650789f892ff283c4f842b794860ada440ca4d11012576525888092ab29244404953948a22023aaca130ea9254650d8754929f285c3aa494d942a1d52493ca190ea917264ee85c88667261419942b792fe0ada107c95d041d070e4aa81c2832f25340cb492392a6065a490c951032d24664a781968197249c06540919246024248ac921012101a648c80689227244c03448f9922a01a2009c8f9002523de47b801291e723cc00948ef91de004a64ec75f19393b164468c189aa702cc6a94eb580963ad206ec0db01b93a062ed8e809b33234c6cc4dbb867e36ea6a6c74b1a993ace0258eb29d470cfc7624db187663a8a682c3371a0936ae3ad8db099331ee46d54309815a0c22183c75719310c16056830683d302ac0f441ed815607b20f5c0ab03d503ce01680f2848702b4182422d805e08b208bc03f022d045601f81148083010412142478082091a27bc04309ed13e602184f889b700c426d44d98062136226ec03109b9168605785a099371d6c64d404f8056013a2d1c0af0b450146015805081e300b40784f23919e3b72747c0b51e4502de05b8e8e80bb012c02e45b1816e16c2281c04b0a05141e02585068a13012c284450580961412271c03909c5015602280548b6702dc2d945ad816e16b22d7c0b70b5d041e01a8106821300d4084410b806a042a190c0b506410c7e05a831e864b02d419241f9816607e20ffc0b303fd0806059820080a7011402942d1854e0b420fdc0b303f532560258c948257011c095410d806a0432191c0b5064508f601b823c83fb02cc0fe425b8092096a270c03909c1139e01c84e6847700dc11d4237806e08da11cc03704713b460598ed09db700d476d4c718ab231c2272c03909c93c8e15c83229e430cf47634f1f83ce0e542404f1d83561b2478dc07b08a13c6641488c09e2f14e43364f1588623862789ce6117993c462c8858310ed3c3e438858510f13a0e2318e829e1b14e43ab88470fd13c2e6a18be09463290c5184a6594ca2232784c1a50d811f8e3f186729e0f0d544c5ca5713153bce36d8be2945b299c516491d83321282488cef71066024448e8a6112223bcc40087ff00d129965328a529e0b07441ff4f038b561cea780c0e3026d354e45a8d53116d3bfe408881300f93bf662c88b49df70a5c1fe491b9236024277cc2bf05453bde3498ef5884e228a779c8a1113e109c212869100d13bc636b88c29ddf03a421383569ddb064c1ab491780d2280c48b4eeb8db616fc3054ee98fee2282773c67d17c51cce39988789dcb21c42b188769dc7072c2524ee191463b7e68689ec91d723ac009497392e60ff24dfca4f137d26f653089bc9dbb10c445a49ef94ae27bc3064edb819e066c08542198432085c1fe4ed98cfa227a532ca6714ca228276bc6cf1d35316e2d18c5b01213b5614f83fc928f0d144a34ed38ba62222768c1c5033207ea767cbe70f362f32741c3b1067a0e1c7418bef04a22fa45e687a119762fb2766cd1317d93b2e29b84c89d9316fc5f14e8387620cf41c3825118d32fa43d28bcc903f10141fe819d18d1207640e807b103d037606e8e829d8f09441c34ec584ae0e3a761c07900ee2082760c5cd0d5222dc6dc8ebf8cda0b2c0ce8c8900f93af60e981d719413aee4468e470c213a865348a0b0d263a844514eb98dca230a70dc75b1c35) (ReplayFast.packedGroup 6 0x3e3e27487430e82387c45f88270f1a2ac459c8c931f122f0a7c6ce1f1f17336c5df4f899efa1af435d8f8798b233d445a41b383663e162298a2a9f0730445fb86cd18093e06596801f003600744fa4e6989b6004c4e04dbf865227c2515cf4d1185240e1e68894836706cc4814999937228ac6df87d483673d344cc8ba917462eac5d38ba50cf206cc6748e689ee73d8c0b041b397462ea45d385b90cf22c5c56b89ed1412182c30687090e1a230c45f857103660b8448a894b1e12194c4fb89e31cd13c260d980c3030605824cccf4d13322e2c5c88b9315162b4c5898b8f0cf216e47848ce913ba179c329865109a205740af88c3117e11741ef8579189627c43a488ea9e132e2c5c88b8d0b7219e45898ad313da2824306870d118606cc22e84571eda3dcc5c3499986523d344cc8be717c22fc470f8bb917c616fc5718b2315362a745928f0913ba27c43a387490e8a2fac7be86770ca619440ae815f11d6230c45f845d0af2312a7bec8b3116e111462c4f0997c616fc54e8b251e1126667a689991edd3dee22e8e9e9edf230c22b8cdb178126667a68f6f0b7226645bb86791ef633a42f384d516dd3dee5bb8b730cf22b3c58785b913da2824306870d118606cc22e84571eda2db47b9c3b5025a190444a4f4f867e096a4ccc2290b723d344458f4f1332306c5548b311c3e2efc7b98f0993da182c30684e9021e0ed41c48885110e0cfc1a08ad91ef633d445b8f0909413dee64484c90ace15944594f73965e2a9c577832919d235644f887470e923614194835913c203bc0738407082223bc45b89130cee3d424ccc5b9065219e47be89ed1412182c30687090e1a15c403081b31ee60e4c1cc89990ca627dc4f18f7b12a926660d9815b02be07a44cc81149ee702bc2b88043045216e47c087470e923dec4ef89e9137225ac329865113c2056c0af85451ee53dee3a487470e86010c2f38e2109aa039c7bd4f81815e08a42dc832912aa257444089f719e225ac32986511c4229c44f0815b0a8a03b42088f7f83d223e44ad4f7d8cf216e41948ce91ab227744f88cb30bce388453886530ca21d0c3a387490e8a135426b80ef01da039c0ae8f7d0c16350450387090e1a15bc4e9c1e90a4e274c4ad4f7d808615dc7bdc4f9002627127a7c2290b722a846008b29164e2b9c5fa8e1f0cf22eec7bd8a091186117c22e83b51eda0e647a74f7b99d23de62f38f7789aa2f3a7b7cf4d1ed3387c7afccdb17793d761948ce91ab227c41ac89e10e8e1d2407780e70822239c4878f598d163d4626b85e692073d347a88bef18322e046118c0d18722ffc5cd8bb31c3e2f24194867904522d0c5818b45157a2aec7b7839107662d9407689029ea33da47a68f5108e63d641c883b3111a294c5288a5b19d235644ee8d41141a230c45f845f08ba3d741948cc11ebe2ddc5bc8b71161e2b3c5b98b750b7e3d927afc8bf1ab233a47bb8be716462b8c5f18be116aa08a42df860b06b227c42bd80e30e8e3d7a7bbcf7501da0d641148c1117ee301433c8e209eeb2b2c5858b5b1eda2d627b9c41118bd3d667ac8bef15762af45a28c1917022c0c5a18c23181a2ecc61c8bff1736387c7b78bc89ee3255c0f44f6f9c3e0ca42dc86790452230c45f845f08ba3d3c1cc8f6d141628244f18d5512aa27742f4860b0e8e1d2432980bd0af631327b6c5b90cf21c243868573122a256c0f481830316194c2f48f6b93c627da7a7c8c31ed6282c504898b13ba3d3c4f04f6b9186117422f83290e121c342b981db189612844e7840719ea27842a189871372254c32887470e8a149a7accf591ed32dac3d98baa9ec70f546254f599ea23d647b18b7717062de45b88b6916e62dd419485bf1ecf19e45448b11117e209c3d58b7f1ece282c4f189550eca179a7b3c7090e1a16540ed886f094211146714f658cf2294c52d8ce913ba27c450685e90ca619443a387490e1202f42b78c4c9ec70e6c7b0c7b317253d664468a5314a2296c6748d5913ba350450688c3117e117c22e8f5d065233047ac8b7716f22dc45878acf16e62dd42df860b0cf2194430689f10af6179c2f484ad01763d7e3a48c4c9ebb2e2c5c88ad316262e3c5c686790b72182c2f4870d0ca618342bd818b017a04bc7adcc4b125603c27acc88d14a2230c22e845f117e296c5068d4114a6277419487b317ce2bcc5998c1117ee30142df860b0cf227c4328857b0e1212d43e785451896273c2934f578b7e18327aac70d1ac21a2c6334f519ea23d4e7a983a1072e2da27a9cb6d07362e1a7a8c88d14a635644ee88c308ae2ee45b68b87177e2f045dd8bbd0b6e0ca411483550cf23d3e1ec865294e310245384f4d9e96300c36d8bf49e971b3c3688bf29e930a443f64f478c0212dc3134f45983219f46064f439e5e130c3134f4196da1ebc5e3481f853e207a79fcabb18322c0c5a18c3516ca1c3438481e303be16662ce859918cd3cf6082843f06d93cee17782f3043d3ce612a87949e6f0a7c77f87ea9e6b3bfc3f44f3381461624798c7f114be0a82797c04b008e189a796c1d102f12c065808c2f0ff23082795c59110a23ca604f86fc9e4f00dc01a836e8df31d7c19c88888def1be405086f69e4b027404c86fc9d1f173c3ae888899c307540954b098eb21e32582c339111208541b5405581620152580c7f71006)))) (q (q (ReplayFast.packedGroup 6 0xb2c645806f014e38f404b8c3b1ba92ca62c48c70814f1aa445b88b305960f4c0358b29014e112a645c6a9116e22cc16585cd15923b0464581a700fa32243398ffd819e3cb2645c2cb0b9a1aa456486030ace138403e84b91915025e1658ac90c5e38f42fe81a70ace112c04b807c805300a45b48dfb9bf63d845cd4dfb97222e3c3678fc0805337ec5bb80291fe13d463408f509fd720f43c640299ffa37ec5f28c030b72306c0148feb182140766f088c09fd72ddc7f5832907a640744c3898f1ab2254c67889b10e8a305481286771b9a409e8108b5aa04b2cc45548f7d116e22cc5df8407101e339a80ec2291fd60ca41ac8a7101da2efc8068b5a9fd70e441cc88950c6e2d6a738cc131056305a6fdcffd005237ec738901d0d9e3faa811c68f0d16319280fc39b1f970ca47e5501d9bf60e6c80e888d14a6296c5068feb1186115c22e845f1f2222fc4ee8ce9065216e433c90171eda27c432885e70bd21c3400580890f9e151c07789d2a03b37ec7bac7bd179939c67ba86cf17c630347388c049be3088c1138df09ce31b3c19482291ce2407480c9022a03b39c43678705204608a45958aeb15460e640768f5d12764072738c6cf0652407c8118229073203b41ac898f19e239c42f7501f8e0a178480f902396b2408631b8890a03f08a41cc8359131e353c80ecd9317a13dd646184571eea3d7c6064f759186115c22e845f1eea2fbc5818b430b7219e480b8f6d17ba282c4f185e72037135461150158c4e189427f84fb0df6027c12d4f759186115c22e845f065240542dc86791eea405c7d7863716b9405e33c85b906520e640768dcd13be27a44dc896b0ca60f641ab4f758452405c31b90191eea2d4c50584d513c6179a80cc39919dd405e44a83911f5e33be0768cef1b99405646184572027336c5dc50118b7616f4473500d8c6e240a7b3ce6116c53d962dc86791c813c4e7898bec9bf70ca45c18b7116ea40345c08b790d9e230c22b8b6d08ba117c22985b9159e2a1c5878f651bf63d9a0a6c123029940365ba86cf2019403e0768b4aa01b230c805c45719b62db2804ce1f170d401e2e388eea00b2e242cf8b98a007387c5e050019c3e2db27fec0291ffa2de47e38b811fff1ec45b74ffd80523fe47e38ffb98461ed45ee4b37966e2bdc6334ff98f663fde3de8bd49feb142c3844ff396ee3fc67f18c189fdf172c3188fed824618927f5c7bd17a13fa63a885c513e13f9e0f487129fcb18c42fe4fe38f7a2f4a7f0cb8318723f7e3de8bde9fbb243c7edc67b1fad3f663d28b6e9faf166c3844fd598562a945bd4fd38f7a2f6a7e8cb811f2a30d27e7c30308fd3f3609183889f9710447e4c22706a93f1e31788909f8b171c2e2815d18993f0e1da8bb687b70f6c5284fc19f52230a7dfc8c308ae336c5e14fbd8e2a39827ddcc171a26304a7dcc0ed0cf217a27d9cd1317b53ec670f8bbe9f2b0c0c1c9847e9f27058c079892d12913dbe2c785029ed31eec5db4e398f6e2dba0d9c5810b5900a67a683d3036600a46128b93180a38e47b78c229c732fdc2df832918222ccc5798aad16f22aac59a85df154a294c5288a5b1ab227744f88d41141a182c30688c3117e15ec25981bf08ba115c4838bc11f2a3e241118c1f11de1f3c7c9402987a606cc2ef8f4d1ed200a46078c1b173a30e455f8c01170616fc55282291c3e38e2014c02917fe1ecc5b9402980522da43d98b9a80533d347d880291f662dd43d98c0c9f6f117c22e8c669f670ca42df895d12fe254c52888c3117e114c4138fb317021e644468b210c1a2dec1c884e9021e1e347dac88507113ece19485bf12a629442ef8229154a2aec596c3290b7e230c22b895d130a25fc4a98987140e3ecc5904aa587362232014cfb11e9a1d140148aa5165a30247c48f9f9c3e2ef2014c74500522c445448f9e805321ec2ef82291c3e00a45e48a930736223471cca5314a2296c6ac89dd1a822834305860d1f2a230a059cabd168a3e2461840299186114c70f82290e8a21ec19485df1f6e3ee46ac89dd00523e2405980b5168a128c1cd8e388053230c0148abd073622345288fb514b53ee6461845f0e8e1d0c43d89ed1412182c7c887b5196d3ede4618c3115660e6c4468a5314a2296c6ac89dd1f6b3504506860b1f673e543064fb186523d345548b3116ee300c60c8e1f0b7e0e6c5df888d1f12294c60a874513e13da67a68f691c3e3e3e66d8bba9ed33e3c7b44faf912a0ed41dd8b509f1f3e3c7c64fad8c7a3eae1dd88949f1f3e3c6a18fa988ae3e9e66d8b869f4b043c1c44fa382be317a7c7cf8f17062c4454488c308ae2db47c48b7d1a1e3e8670a8b7e9f3f2df47c48d7716d93e3e7c78d429f3b18f44814f8f84520ca42df888b0bbe3e3c4a9895d1642281c4c3897f130a29c430680611f293e6e49689129f2b06fc7c8804308ba22fc2bd8915123624bc4ad8f9b0ca61c340ad8f949f370ca433f867b121e10441ad89e101760e640794f8f9f1e3e6670f8f9799b62f2a7c7c7490e8e08a419485bf0bbe3e3c6ac89dd1f2e194c0ad815f07b20d6c4f0802d07220e6444a80f30c7a24a456588e69f2f19dc538822919b622dc20389e107220e6444a863d16a13e561ec81e9073227827c9c0c30cb13e3e2df89ed1f1e182a65bc04308ba22fc2bd8cb709f13e4605780ab0e21) (q (ReplayFast.packedGroup 6 0x1ae08e86491ef240e436586d70daa1b440358bc9163a2c6c56d8e13117a1ecc823888d14a635647f0899b065222d445984070cee0f9c1f28c6b2055384e4468a531ab23f2c7f08a5b141a33a45498adb16360ca4460845d1236241c6258957121e408c2678c6b11de088c1ac80ed03d21c4c2cd8bb698d716f40738cf6899f16ec26785e680d704747bc90390da21b2c194845708122304090905300d61ecc538879d16ca2ffc4c38d591856174c0918ccf136218ac1f38fd109fe14040aa880f1032384a035c3d3208e01ac0368c6b20a1414e1948457081204747bc88c1104e40e436886d50dae1b2c82989e1130e25ac6ac8ccf14ba26c41f383e5090211fc0aa818305b602ac17c830305fa223461a8abb16062ffc43a891b0ba6243c33a854320ad414e08e8f7920721b5c36a86d108ae230436583d3116a22cc75586af1ca6414a82dc3e720560f92829c8270812115c1949053130e25ac6ac8ccf14ba26c41f3888d02aa2ffc7e885d310ea19d482bc57f0b59414e413840908ae0ca43248fe106ae039c829899d13660f9c1f2848108fe058c16d80ab0606252c48a887115fd414e1148d4b2077223461150398652230c22f845d08ae2f2458e8b1b15b62a4c4468a5314b635645068fe11f963d5482581e901da40ec1ab9039080e22da825c95712b2246c81190498ae61c2281dca9315b62c6c07683590446412a814d03505153de61948649161e2b3c5c08b6d08ae102444688c11186294c36b86d51ab2266c7f0835707ce0f94073902a823b361408e4f41916231bc162849e823b336c814903b20920ca41e990531e821b2c36888bd20b6415c823899d1366047445b840713c20f9c4c7815519e219bc2da85d3177612043828f78823b209c1e986ad0d5e41642048f1f08fe0c0c82e8ab9023a31ba82ecce315424084542505b87a6414c41388b51166101c75586af13c2112c6ac82c3057a26c44388827023a2f1c414882b178a2f0c826c7570fd5047678f847f060604727a0c3d320a640a48248827209a230c22b905900f21abc45b819d178222dc20389e1130e350481488c308ae0ca43ce8bc31e822eec2db860b12a613a43a0878c9e832a542e98ebf0ce61bcc7a0880f112214fc30b8b08a0b32a546718c59207d415e4c589e1080e102481c88b6a09b209c1e988b51166101c33b86af13c2112c4c782a505862834461845f08ba115c826905591e22d42826ca9315b62c6c386870903c616542cc8875178d4126114904d209222d4459844301262ab4637504d84520f4c80186cb0da2414c36b90472099414e035806d0126414622588b6a08f2ab45fb85d31d7e1abc6719046a09b08a41e988b511663aac357844b209a2f02827c82b1785413645a82c311661abc0498407117a1b44365882707a641346ac89b11e3e11fc18188710239413645a82c311661abc0498407044e088c41383290c920f4c7f0835701ce03b4438811d060620a4417847f1362266c1f383e5194f058c653828a823b01cc5b1811d17f9412e45a88b3080e19dc0768357131e33c45068dcd0bde1c34384901103c6152c4875049955a2cd46cb8d99208f3164822cc211052307a81fcbc510522f1a81dd029117e1b2c36b86d50da240fc66d903aa0871d145fd504181da33aa81dc8c108ae11741948a95163a2c6c56d8bbb122a174c81d89371d7e03b433b83592032263c2de8d4f022e04e40268bb6a07f40a41148cdb118240f622b8bc09b2f1abc6cb503b96a218dc7d750398d5e2a5467190379ed22f1a81ac5bb20671d444aa50299b0a2c4454490330d961b445b985d31d7e31bc35786ad06520f4c8148827117a3ff45b68409023a2d2c090c0ed1e3e358c1ab411d8ba618dc3128623024204740bc86750b0e12fc29f8f2f052b31643af82950fd540a65888a8920661b2c3688b730ba63afc63786ad1c2e2db467a88b5058a23042299028a06722fc8008ffd95122c446cc8b7f10523ff2818c5b70c1940be1158b78a04b39845b74ffd812e2df27f0c3290826029e077835680df00a403780a71fc13e8600f801b00913e661ab818507cd3e4e3ea85490fb139261ea897705160fac05e81628167294c52e8d591336241405940a7814e39245f74ec183d21c3a724cf7516e102ce194845708124092053c0a70d5222cc2e68ac901661b2c7608e49168902ce05383d31186115c7c980b30f6617343548ac9166a3e246cc8c1f1c2a3082059c5cd0d522b245a280b31b32385461a4f938d5222dc45982cb0b9a2b2458e844b1d7e06740d386730c061624638880f1e822f020d9c44519ea32242b386731ffa180a053c6a90b9a2b245888ebf0d96230c22b8b6d1f1236647d08b7c80df00a40378bf11f321b447e38c0080df01bc5b880a70da22f847c981b317cd40b60c2902b85b60f72812c35707ce11fc78f8481017a060c17d80f3125a241a7c9c3910732225431b8b5483672c9454e80a70d961b445f085d31d7e31bc35786ad204a26cc0d98ce31f2540a61da849e83672a7459288b5080e33d41618bb908ae11fc78f88c106062d544138bed0c6e21d40d986229d7f22dc4598ebf0cdd409654e8b25131629c45dc8d991f271ebc5f64f879c3e2ee26eac0bd1f25029e54e8b251c3e2ee46cc8bed1c2a2fac04bcf7d0d5a1abc7c3406f87a6173435488b71166) (ReplayFast.packedGroup 6 0x417a843c5bd01ce17a283cc68d10a629a44f1892514da28346a5898b0652105444689e11fc23f2c1ab8b031686088c07390048a2700a422b90790a263e2a841cc110f6a2f4a661c6e3198541562bd860aa0171b8c6b34513a0aa402a09acacf150e2c3c4458329099e246c625890713260f5449a83a701da37341ad85ef1c4216f482f8117040a0fac0b181e316de1c4c2898134a0ab115c841839919b64152842c7b5176d420e346885314da28345348d551316278c22b845d08be0ca420a8ca913c23f847e583570446039c076908521062c6c56d9004a10b1b442db860d1f2200fc8025083a0fe4034840cae7164e401283fcb0b1596401283cc45708ba117c229889b07a641e45bb8b0f159e2e045b6868d10a629a45368d4b141a22344748391169641bc83ec6cb0da22dcc2e98123071218ac19f834114062dbc27f87a516f541e622e845f0c9241e45778aa7165e30641cd888d20f70e6c194841514a629446868d591336214c450901f13c23f841ab85550446039c2f0890f122623bc4a9894512ea1d440b1828b07d541e622b845d08be114c44d83d30d1a214c5368a0d20920e441cd839916062d0c5e48b6520da41be38688bf0e12076c2ba84a1094a246c1618957089e06040f4506d957a114c36586d117fe174c09183890c560cfc1a08ad917ba13fc3d48c2aa0931a344298a6d141a29a46a5898b13c6117422f8329082a27847f08fcb19520d5c11180e7111a2c0c5a1900580d6133e36a904880d7246c2678c4a805300a4035900483671aa445988b70b9a06cc75f5005973a2e445b48f6117363ea4802906f20da2e1a802d005118541de2cc8708a0e71ed45c45005962a2a3436586d1171a174c75f867718de41bc5c39021169a079c460882720e622d420382c3090226d450687130b2a21d48025075973220ac5ca5073902e206c838cb9710522e62837cb15151a366404b8b991e322e5a836c39f169a40846a18b8ca0d73c3c2d64f619ec22da2834c1e71699419e48d8c4b2046419c82f8cf6a0cf03ac07284cf921e133c47550658e921d1c475420b8da240c2035c02907a601ac60d8b310416322c5f2420b96ee2cbc5538aef065219241058bbf08120e4c7f98fd106ae03b44788b5aa0c7304c4188c149fa30e4c20484570652261c4c78d59199e33c44d883e707ca2304461848108fe06f416d857d03060bf448d8c4b000a255c48783d5140a07ac0b186e701da170c71085510bd5082e5988aa9182236643d78c1680df305c4148c1480d70ca4014806f00d62e0c1058b6707323f445e58457024141868118dcd20bf16ec2de88ea9fa33f7c7e84ffd8186045a7cbc21705413dee22f8f7a84172e0c105839b18720e4c7cb420b970619241058c391ffa2f2c22b90211a86300282ec6cb20b7174c31b8fec9ffb19245c1820b1fa3336c61c420b968e2c1c4468a531ab2082c5e5845707af0d446eb420b911a294c6ac812d157e2d1c58384730bc6278455f8b47111a294c6ac8fcb08e62c1c09685e305be117422f8a5b141a3f8448686d51896408c48d890f12123d741d9845314b234846748329080e0f5c4f8849f04160be413485e709a6013a2f1c88d14a635647e58fe114b6283411183511fa2117c22e88bd12190f5e2db8c0110f611cc4468a531ab23f2c7f08a5b141a29440968abf168e2c1c19482df08a6117c22e83d7121a1b541d981231eba0e3411f820e80d701bc035802882431024090411d85fa243a035c11d00d6178c5888a8917023ff47a94fff9ffe2de27fecb791b321eac5bf45e380d60e4408e839b07262f242f18ffca0af174c82582570c561bcc7d04ffd9ffa2302825c2570a023e822f1c4530bc622fc7fecb45157a365c6cc8d95186a31644148c309eab001448389c5126a045407384f91e8313542f545e3968a2af436586d117fe174c75f8f411b2901ae08e83290c9201ac23985e31ffa3fec4468a5314b635645068ca91fc23f2c1ac80ed0f662ccc57982df08be117448686d51236312c4ab890f204607a4389859b17a9243682581e91ea90b7e194888d14a635641ac80ed01ce3f2c7f08ca914b6283452c8d211336230446186d70daa0b7c7ae891b189624244ab8981121e0f5481181e902c61c4c1f6859b0b3a0824027830904d10b7e16a82db05be09a41f681630f7a2524486804ea0a70a041f547658bd61d944a9505182aa19ba817c2db18cd3ff623983290c9200bc1148223044e308c4468a5314b633a46ac8a0d1fc22ccc5798fd106a222f422f845d1eaa412c0f480ed1eba15cc6b388330e121a2c6f889171ef327c42f584af124d3d764468a5319d23de21a8c88d11861b5436b88c114a635647f0899b19d2088c01783291eba266c6748227044608a401783290d16408c6f88917189627c441a883905b6249c25783e506a217aa7aecc6b1eba16ec2f384af13e13d7647988ef1296241c0b190508bc70ca45878b11150e2a245678b8116f222345298a1d1ab23ff41ac8f5d10f6178c3ba87f31b293ff65bc8acf150e2c3c81782251ffa3f42828c2db07d9411e112888d14a635647f0899b065231ac823835120b5411e4468a5319d233dc2f7901109ae243a81cc91b1896243c81184d70bdd3f464468a531ab23f8467488bf11821b5c36a845d1ef3246c4838c4b121e408c2678c6b11dd))) (q (q (ReplayFast.packedGroup 6 0x1efc6afc6d5099e15cc3488f7f0e211efe20a898b13c2088c540832906ae3f2c65489150122312c497895b144e319472480f303d21a44060871312aa16642cd874b0f7d348620a898b13c2088c19483571f9632a422b845d08be214c77b88a10d2242744878c6511f225d44ac892f03d203cc00380c11236255436a898307d626845068d5e93071f3414541318c9226745058a6910a619dc3b1898d130e263c6908d411a9e426c0988043007e00f45718139027603843828e3d0c222b9a098c77910a61a4420a88a11dee192478081308ef300b40158001027104c645f8d41082a22843f988530d223bdc22e845f0c9224443bc85731ace15ec4168711026242ea184c5330b5904c645f882708ae117422f8453082a0c2411382b11f8e3e3c308810f026209a411f838f1f7e22143c743098652243c48b8913128a260c51a8309101a08a47e38f8f0c22182c08881310b82058c13488ef04120faa85dd0bb17d51de622e845f122a312c4a58778a177209c2b68d67105a2fa45f6875710de1fa4854c5570b593c0622e845f06521b543688705122a312c66b894b126e319415683eb02c63ff4780509b88ae426c851cadb15c63e74565509b8c921d8c4c38a6910a61a4433b841511423bdc4ce845708ba117c84d90a920fe22fc851877915063e74549477990a61a4420a88a11dee117422f832918ca2444156880b07d6058c064800d001e254c3bc8754a147115c3248a9b17722d54851900d17c142a622b845d08be0ca420a86cb0daa1b4462589c921522a0c549900d153d27265aa905b17c11d8e53488530d2219dc20a88a11dee267422e845f065232a44f08fcb06ae33ec84e8223121e038457183eb12ea38f41458ae70f92381a275c76314d2352c275888d168513ae3b18a69131629b45068a63199e29ac5188d4b1aaa272427550b98246053a85bc833051513ae20a832906ae115c4468bc909d61a4c777818b16ca1c34859c3b320d913ae4468bef082a27841118a8106520d5c7e58ca90c9242cc33b869109d542ce581845d08be0ca420a84cf0122241c6258a2718ca39243ff90b30e1222fc70a859b216b20c43df50b396061b2c36888bd17fe3fbc5b280e311de1d4428e87d28ec7214c77b86770d2242bc3b1898b139235546a584ea8a2f2fbc2e685fe89d742bc1948ca91f9623e4497841506ae0384632845d08be22345f78b030b9a312c36a85ff0c06132c5ee85972162038c02690a709d6145a858cbef01e62d9406080bb0c6218345ff50af968632e63de8b1e8ec70ca465c8763005a00ac0008ca9215b263c6a781388ec732e44ce88530d2210544508ef708ba117c32483290ec600fc004803d160622345298a5b1ab2353c7e5909d0276245c1f5870512fa22fc3e4828aa15701345ee47638c9233ec4b58a5d130e267420a88a110a61a4433b8ef708ba117c4468bef215622fc4888c310ec63f564058c228ec722fc413899d0fe6117422f86490652319447c8c4b1296359c7ea87570fd609f41f581630ec603244a950ab88ba117c19484150d961b5462590a998ca0ab41f581551b7133ee4ce88530d223bdc22e845f065210544f08fcb213a088c632891707d6312c4be86d50516244445f4cb990a61a4477b8cfb19722d945658a832077115c22e845f207533ee19486d11d7642a467d8aba9d77010c01f8ebb160542a64298691082a228477b86492145429e4f08fcb214b088c62f50a38da2267422b845d08be0ca484d907f18ca3f2c156898707d635040b190a18b86030c3064cb990a61a4477b845708ba117c65c8bff153e2b9c81dc88d14a635647e58c6518961b5483f4cb9997240ec581909f8f662bca65cccb915751d8e6328917189628d44168763101942761948fcb06ae23e405e894b02c540ee22f845d08ae3bdc20a88a110a61a4484e907f18ca3f2c405896b14ba40ea83fca0b12b241fc625509d88ba117c36586d51fde312c5f78c65203f33e480f509b9416252c4a2891512ae1b5483fc57303d21c427c5c1b50e19144e014851320fe2ddc7f98f8b21360e4c1cc8bbf16b6403475c8bf4a137230c1948415037a1b941f38bf5133a262c1ab80ed204d3e2e7f98b771f16361446090998652105416d83e5133a262c5408c109f173fcc5bb864915de2a9c597909507263e2a84bc32914d2298c4c58955199e0f9c1f2820d0fa20a2c031822702c6039c1ad50958ef642361948415122a246c4a5908d10a6228434a8697121e33467e582ad19a2261a846c32914d2298c4c58ccf211e0f9a83fc329082a1a344298a63199e0f9c1f288c111860b6c83f8ffea103416c5dd507f8d1a214c53188c30daa1b5c46084150652333c1f282db07ce29b45068a691316278c3248925210e41fc5878acf122a312c4a5816301de0d6c2f4820520bd41fe4f1908711861b5436b86cb11820b6c6a1898b0c920ca483f8393073242045858acb2119424e077835aa103421c324908120b62c9c846c9151896252c846508195b64034573507f93c6421c46186d70d96230416d8d4313160ca44f08fe11f960d5c11180ed20fe416c8404fff8daa1b5c83c8fff17014246102822ca0f3192483c508f86523f841ab80e702c541e6346885314d2262c4f18329082a249483c839b16062d0c62583d5210e42360b180ef21170d6c2f490898446) (ReplayFast.packedGroup 6 0x2cac5758aa319f223fc67d501386521054809878115462bac5958be30d1a214c5318ccf07ca2304461877b05b61b5c8464d7b8d1a214c5348d4b111a35ec461501388ae42ec8098329082a1a344298a6914c629b44c589b9141a32a44f08fe11f960d5c11180e7218e1b3c2dc88bf0ca225542bc87cf096a432429389d500d22b0c00950c98a8a1c22863c0e70d1a214c5368a0d14d2278c22e845f15d62cac80250bba0922f8c5f790af8cfa3e766e488528a2715e425a8c4c8017144c324802900162ddc5f28e4d07ba0e6c1c9839918323e745df43dd965e2a9c5778329082a40bc5348a631316333c1ab83e71182230c3bd8185017a42640de83dca05f0ca420a885311421554668894f0312064c1f38fe386ae262c4ce4f9d9f3a2d6a726c457177e3f8c66d8c18929f1a6447c89fe8263155419484150d3227f450089ff128a01a47e582ad1002261c1f58163001a003c06487a7129e254a005c5130c9200a4098800b16e2393481788c2a13b0074501502f87221b445b98fbf1a122e027dfc39d1e1742ec5a54e4d91863e645678b0f0652105436b86d51c9a29a4531898b199e0d5c1f383e5118202f48154e4d8da22dcc36a86d71f322b3c5438b0f082a214c45086911c6622347e38b809c670ca45298d59133627841f288c1056640ba005cf0b00160e6c1c983990f7e230a4bdcb45157a17347f786d90dea1bcc2348e328fa3007451d47bf8da23efc2e4c7bf16c9002e7858649065210547cc907f19ae29a4531898b199e32a44f08fcb06ae0f9c1f28d431182230c11180bd05b61b5c0b18949129624b44bd80f305161f444aa85c9001643047e38b2699af230c42987050da21b2c33b8329082a335c84e80a9164e3fbc71e8ca1161603840878e4d0275427642987050da21b5c3658415114233443488f990652427447c8007007e00f4573894b1fde058c56583e7027624f44ce4f99865210547cc507f8c920ca420a907f14d2298c49e898b199e32a44f08fcb06ae0f9c1f28d431182230c11180bd05b61b5c0b18949129624b449a897b01e6045c14587d112aa172400590c1015602a409d507f8c9242bc4618853082a1b2c368870520fe335e66b8a9f1fde2a0a83fc931213a22345814f0b9fae41fc1c9839917722d548068f0a9f333bdc5348a631316333c7cc507f95c62c8c54d8649065241fc86190c5a182230a861cef71b163bba860c6d50dae0ca420a909d14d2298c4c58ccf06ae0f9c1f288c1217f038c815509d8daa1b5c20a885311421a446688c65122e312c51a88c10652105441a82db105e0f94406899d13162a02668c32919a141fe6a1907e9f373e6c079507f85ae27227ebcb23153619245f7839b111a24c6194841514a634346ac899b10a63bdc1f388c30d221b5c84e41318a2600a422b813116da24c466d8b809ac329b4506870c93b71a447eb49318c923f541c8839d16e22d2c85d85cd08ae2db45678a89161e117422f845311360f4c6908a6914da355450688bf20de19dc34886930db22dcc063c0c71ac215ec0f486110c16255c2e189310229031e22b845d08be2454002895b13b607a4388885d0b46143c308860b018e3dea690cb71169642ec20a885311421a4469088be8db318c436c4d218fe63bdc5a590bb159e2a245438b11161e209c4888b7d1a422dcc4998c6510162de2499c93320fe312c6aa857b217b184430580c7022942ee36586d11fde2dca7eacacf150e2c3c22b845d08be0ca420a8fd5111a294c52d8d0d1ab2266c6a788531dee22844f083570d220acc0718f0118ca23e44878917117e312c4a58975146a24444168163101a0fac112828a9fab2b3c5438b0f082a22345298a5b1a1a356450688531dee22844f086910566357a098c513005204c46c28fd4817702ec2e1860c9abf31946af8c4aa16b20c46154fd580520f4c289813107362fbc1cc8b650f7e115c5e48b4316062aec1c8845d08be114c19484151136289c4c58d551faa29b4506906f0cee1a4434990b49fab0e441cd839917de2d943df8fd5117d42d628b8bdd216a24ac63290b1216f089c1ad50b592b2312c0f485970e21145e1cd851701c2426e131835a8db3048c1c486d9071a0cfc1a085fd096e01227eac41511421fcc42986911dee2fbc5138d5513162d943df8b4316062d1455e8abb08ba117c2298329104e24446188d2117fe308c114880b06b6319447c8c4b125e15ec07980bb0c2134867f781230dea1bcc1c4838d110a0cfc3f582eb1f41289e5b287bf16862c0c55d845708ba117c20a8a691d4241fc42988a10d223f5463247bf8d961b447f78bfe826313ac22b813119b62c6a098c4570c9204c43df87d319b62b6a3e9c4150652262c1ab80e31dde27841118a811f9632a4445845d08be34845358a6314da28c46678a0d0a3a22fc3e9909d121e0fac4ba90b712351f4e45f845d08be0ca420a8691099e1c240488c4b0b32166c51390b51c91147622e845f0652105436a88bd120e312c4778c651c9214743ff87510fa5348620a832913163bbc5408fcb1952117422f885311421a444878917123628d436a88bf122220b440647bf9316105419483571116115c3248d2114da283485187bf0d26062c38686cb0da227247dfcfaf1f1f18bc31e8b568f7f34845368a0d14c6333c4c58fcb065232a422b845d08be)) (q (ReplayFast.packedGroup 6 0x2956229845716da0ecc83e405f8016017c461845714aa2fc45f78bb911a62fb43db8bcc94ab3dd45a18a551f213dd645f88271186115c22e845f08a6167461c8abd168a2c0c5b28bc90766234c61a8e15105a20ac618891b1856255c3ab8a4f13c635548438f7b1d3240c45ff4e998ba6048c1c4838d1d460d0412c8ad920ae13fc3be4a4f86522674505870d03d20604209818318b20fac4acc27d0fd51676461845708ba117c1cd8f711f4e2a945298a5b1ab22834660890d0e1a1c245838adb03d2234c4ac8aff0b3a319202fc05f1eea2fba02fc00b00be230452780af01562d0c3898a5594aa2a9202fc45700be3ea405780ab1d313f062e98fec949f293c6a58aa513163f045388c229f83293c6a58aa518723d7e5e488d3193230d2527c8270da21b2c194899d149e104c7d383e507ce30e45b28bff04fa05542e981230cde19d431588ab0d5a12fc2c38505209a14fa527ca0b1366267436a86d70c920ca45278409072611fc1f382fb1ebe2c0c62583d502c6423c67690869ebf2a945298d5904c22782527c6d50dae19242f18c3916062f245ee88d3186a20bc2cf891b1ebd178e1cd8aa514a63564660909f05bf0e6c2f182de80bf115c7d48a4f00bd3ea66a58aa5179242cc5b24a4f8da23e9c5b28a4f17fd3e9e1cd888d190e3f82527c0ef0826115c22986cb00aa293c1c883b31c25293e2e981230c5606045058389067e0d04085814b03b61c4c48c81550cea12fc50c8ad9148e29142cf88d31571017e5058a4f08ae3dc45818bc916ca0ecc02f4f718736407a02fca0b08ae117436a86d71236255c0f4871300be0e6c61c8bdd0b3e30d44698bc880bf019c02f903b20d9293e22b845d0da21b5436b8a4f18022a7c5738bbb11a6246c7b88bfc9f1b16647f34a4f949e00c40168abb0bde0e6c6768cc0949f115c22e86d50dae293c1c88e1307662b2c67d891b1ee316647afc9571fcd384e45e84570daa1b5c7098bc8949f115c5278b03160e2b6c46987b915fd293e22b845d08a61b5436b86cb0052246c632895703d21c4c2cc859b149e33ee5b38b5111a62d8a527c5d302460e243158a4f17be2a645db8d9917b50c2620b88a1055a0f92014c45f08ba312a005c00b00520c245c58cfb17223f043688fc7171937ee22b87be99f7002c28d4b159186117422f88a3113e1c2426784170a9e319a4e9c3e507d20cc40b1451b9ec22e6a184cb691bf63d845cd8b690612146c1cf8fa68a372e447b08b4d17363ea46a188c320ba2e32184cb9116d2146c5cd8fa9061229bc4828d4311862e34365905b169a3e9c3dfc40f03ce1202184cb690a362e6c7d483091185144e58a801b003e007450b430997222da428d8b9b0d1a228c20c8417113e3ea44608b910da22e3436a86d70fe62c4c5698a8b0a26209c184451b97221a345898ad3151622345298a5b1a1a2834451889f099e105c20c87f30a36350c46088c3171a209c36b87bf061320e441a882f172a2e5c5cc87570fd221bc68c83088f7f312c0488c65147a20143ff87a71075146e5898ad31516117c22e8513989631944048b928267146c328400b80160f4c014889b0a260e443df8b77161e2b3c5ba867d0d9e1e04429845308be117422b8a6914da2db44f18d55141a274c5b88cfb17023eb45a588950c5e1c345b981331ead33ee5b68b7716ea1b3c5678b0f07220e7483749d38d9e0e442dc8dcd20dd1efe289800b07360e643df8cfb1832274c5ad4ee79a1a214a67dc781181a2d644e9ccfb11851efe28983990736002c3df8c1916b633ec7c647bf8a260e44449851307220e4c1cd83990052002c4e987bf08ba117c22983d311363d145818b431792214c5368a0d20dd39362e58123071a0e2419f8341202a2b624e9c45d08be114c1e9889b0a8a1d8c4298a6914c629b44dc8a0d1c9a1b3c45f89d316462b8c8378bb893a71b3c4f1845f065216e44aa86510ca615e43e784b502b6179c38687090a96274a726caeb16562ef45ac906f19f740847a647638d1a3b9a2a2c45d08be0ca45f78c0d1e8a2c0c5a185b90d9e214c5348a6314da25544dc8a0d0ca2194c45f85790f9e12d40ad8005122a27544ad852703d21514387451380160ca401484150ec62ddc5878a87159e2dd433e86cf0f02214c22f845d08ae29a45318a6d16da262c6aa8d4b137228344f08357117e22345c083b50a262dc47d68895169618bc3868b73025e3d5a289c5b901ce255432882070a251d8e00580290ec639347f88cfb17ca230c7e38f4c99f7300c19484150d06214c534898b06ae230c07690271e991d8e00580290ec61e045518b2b12622234606878116562bac5518f9919f643145ac4cfb8f02350c8108bf28ec7115c67d876312d629bc429867d1ebd1d8e8098cfb08ae117422f8329082a32a44f08fcb06ae088c3b1867d0d9e214c5348a6314da35544dc8a0d1ee2430c07186cf1f221c34863812f008618447e38ae69ee3214c5368a0d0bbe428c3e9cf91099e1c3448d818b1ee11d8e2ef8aeb16561d8c7d687d316b133ee22b845d08be114c194841511360f4c47f867d10a629a45318a6d1316352c4dc8a0d195227847e58357044622345818b4319f6433686180e3218d432e2e58600a18f1b3c26787091896319447585450b8a194267dcbc916862c0c3678b65076641ba47fcc0d1b92) (ReplayFast.packedGroup 6 0x2a942ce8a5b141a3e42054c6cf0dae1b545518aeb16562dd46078be3181a0b7c7b88aa51f4e090c52d845d08ae00a45068915177a408c4ad88d303d2302c2cc871280bf002c324805f0152230c45f845f08ba115c1558b83161e2a1c5678b8116e22db434788d316fe20b462583d520461d941ce88e9190e0ada3b2ce1516fa22fc4158b7b0eae2c3c461845d08be2b3c416891512b6115c5b68a891622209c2298b4b03d20ecc74c8b730b6e21743c6871109d227aa15bc411065222344f0908f14a60aa44cd83ea8557230c22b82ab121a0e64461845708ba117c45f83290d1e1a2c0768a4f18722aec5818b431792234c61a882d1896408c208822705fe3f2c4c68987131e33c43b28857056d1d965818abb0502417c3b28c22949f03b41cc88c308ba117c45f832911d23dc45298a5b19d235645068cc106b23e441148223149e245c0448d67106637c47bc42ab9186115c155890d97e2376c5f7449388263bb21ebc1e90b321c42155c8bf1186115c22e845f06521a3c1558c3915762c0c5a18b651792234c61a882d1056312c48a8c2b2046256c1eb8411044e07a45ff85b706a20d6c0738f7b0c1a27b44f8906518450d4645f882b1186117c4c3898f1a82254c506860b0e2212cc2cf8cb68557230c22b845d08be114c45f839b1ee22a945298a5b1ab228346608f91121a29dc5628b071d762b2c5738adb11a60ecc57f8e9910562bda054c67706521b2c36b86d50da202a45878a87159e2e045b88b730ba619b433781551db60d445a5839d11d203b45298d5913360d5c208902300520aac46043518da22dcc5678a89150e2c4458786d50dae1b2c52a88c1055626746a5888d09263d4a155c3ed07ce0aac16d9023189502a636a86d706a20e640548bf116462b8c5f78fa915491c162aa8c6481530e6438280ed14b202a45a1813d1aa22a9252cc3990da21b5436b86cb0cee192419482df18722aec5818bff0ba619bc0aa8a59118204845e488d3186a20bc6259023082233f47e54a5985be2c0c55d868b0d1e0e6438186d5117a00a4709902311a610447e58c35131a261c4c782ff1482333c6a78f0110c10d4636886d50dae1b2c33b8351164a2a745918ae317de2d545f0839b154a174c059866d0cde2ee476d84928bc725dc14544938ba6048c31584bf0b0e0154249850486a31c1436886cb0cee178c65c83508bc70ca455e8b4516ca2ffc2e981230cda19bc31581551db612fc2c380550a0a0f5c2498bc908120f9c66789af07261202249c1230766052c2498e9887af2d1455e845308ae3a641d98bc886a31a2c34786d10daa1b5c36586770c920ca41cd8f71154a294c6ac899b1982408c487894506a2090c003816307ce10242f1435188a6115c0148adb14ee2b2c57383b30ba6048c33683890c560cfc1a084bf00950b7e36a86d7149e11741a8424387362a945298d5919820f5c16f405f8c920ca4005805f0486230c22f845d08ae29645c18b0f150e2b3c5c08b7116da0e7447480ed11a6294c52d8b7f1ab228347f083570e1210442cc4a599186115c22e845f073225645f88a9b16462b8c5f78bb911d23dc44698a5314b62fb46ac8a0d18d641da4acc3991186115c22e845f117e0ca40768f7512b230e455d8b031792234c61a882d00520f5452c8411044e3f2c80c89870b7a417c667828107d6018c0b14a5996062aec1cc80ed1eea04b479f8a0b13c6262c830822306b125661cc80ed1eea23a45278a5b141a133a121c64906521b5c36a895917062c3c5438acf17022dc41ce88e901da294c52c8ce91ab229042f78fe106ae0d64204841116da234c5bf82431182411c5bc42438daa1b5c22e88bd0052246c2cc8c651302154c121886092b31b5436b839912b22fc45918ae317de23a47d4c0b31bb72ee446987b917d931ae19484131bb525661cc86d50dae192419480ed1eea31ac460835118722aec58181211792234c61a882f12b2278c4c590871f963f841ac822300d50486194812092b31b2c324839901da3dd41a88abb157a2d14581899d0da22ffc2e986d70daa312c7d48827065220ac4148c2b18621d5c7f38181082631644ac83e49fcf2c0c1cc80ed1eea312c4ce8abb0c920ca47f38359131e33c481c8c229fcf25dc1ea83290452088c145905f20c20fb44ef816312a6003c3aa435181da0e6436a86d7065223a45278a53010e35641a883589eeb02bc05580a90e2604f449e8a0a98d7117407683990daa1b5c1948a4f15762c0c0148c6b13c6262c6e6908906b131ae36a86d708ba293c5818907126a03b41cc86d118d6104c0f18fe11232263c7fe8d4f026d31ae36586d70daa11745278abb16061b445ff8a0b01da0e64635893b1ee93ea619482a50822089c63790190cde417c0aa90529eeb174c0768399025a191c08790ab0271191e323862498d70ca46748d59210e3f2c1ac82232009293e0768399065223a47b88a5314b633a46ac8d4f19820d641119067007e00f409c405f8016017c5c18b0f16222a245678b8116e22d2c63588c3117e114c22f845d08ae209c5b683b311a62dfc70a882d10562df448d8b7b12ae1d5c74c8a4f16e6278c6aa85b7210e3dec3064c6b96962b3c5438b0f06521b5c36a8b6f14aa23043db8b7f11a62db47a9840918d622345298ce91ab2266c6eb8fe107ca081415482db00d5))))) (q (q (q (ReplayFast.packedGroup 6 0x2914275c53b15aa031e660866c80bf002c02f889b11c211cc0638b81183213ac1c883990a2e2fbc47f8c0d0a8a1e0247fcc190d1a214c5368a0d14c6333c534898b13c6105419488ff118623041f383e50ef61b5c16d907891ff2d945a18b0315763064194845f08ba41b43e984cf06b617a484480288a2f031c5c0805f0016226c47084eb0732306423984150b92145c7a288fe8a2f031c5c0805f0016226c47084eb18320e642e48473082a145c47fc85314d229b44c58a0d1186117422f8b0306521f4c1ad88df8452308a28bc0c70016017c44d88e1170213ac1cc8b65072219dc4bd8bff18321a4c34885c91186117422f88bf0bbe2d0c5818abb08e610541948a271266262c6aa892b18ca089c1ad90b10a2d13ae60c8b81082a0ca446f84eb17de35ec346885314c6333c1f383e5118238cc46148df96862c0c55d8c19170211cc20a83291d8230347a286cf0f02214c22f845d14d2298c536898b1372283465283571f96088c86687d2818f3fcc005805f1136237c42a88e108e6105419488ff07360e745878acf1696031c5b8868d10a629a45318a6d1316333c5068d210d9e2dd452a88c107ce0f94719c2db1ffd031e47f839d07362b3c587800b00be226c46f885511c211cc20a8fbf018e2dd433e8e32818f0e6c7df839d159e2c3c1c88855082a031c719c85314d2298c536898b199e2834690c8c308ba117c19484cf0e121c343e9802912360d6c4af895713ae07a403180650306168c1f587b12121031e461845d08be114c45f85cd0bbe2d2c5678a89161e19dc34886930db22dcc6908a6914da355450680c691ff017c47f8e33215e2dd2719cacf150e2c3c3248fd511861dec36b888d1f3210545298d0d10a622843488e3291ff017c49888ff09d61e047eb8be292631a347ce44eba176412427548ff80be3aec3678ec111fe22345518b2b12613b062ef84eb1f32177c275907e9d77177c46184eb215e23fa72ec5b70c1613c45ee4e4d8bb60d0444440b38cfe02ca709cc310e8a308a6f8c45719fb102478f4cb78b1a1bea596c59f1cc2063c388405f80be3fca309c33f07071d7c44442438276038c08b40b382b6194a02fc05f0bbe002c1e980b3118622fc2298457104e090c5c08c3915762af45a28b0316862f244698c351c2a20ac6188c2b0eae0e0c5b283b30eca303452c8bff06a316fc596835087af045430943519186117c22e88bf105a24544ad845703d216fc01489cf1256385419483d706a2019c208822706b603cc007815f0176149c4f689dd0cb12cb619481810cfe104c0ad8c590ca61fac4fd827d13460faa1ebc5bf08be117448a895b0052115c1eb8c651416282433d8d5513ba194c306815f1ef51d963ab85cd0d523a64562888906820cfc67e8ad087070f4c45f800b1186115c5e488d3186a20ac6158e1518621d5c55e8b81104e177c3b28ac5181a2cb42e5888906820cfc1c18ad0965b0e6445f8c3510562d0c55d88c308be0ca45ff85bf1c2637c41138fcb165a261c6a08cb69c270ca40f1835118d537c65ff85bf025a230c5818b43117e30d4416802910562aec22e845f18ca19ec79f8a0b1aaa255465bc60b09661eec65b4ac58eae173435488890cda0d0419f853b15a11d963ab87650dee172c6f847658eae17344448341067e2b1456842438eca090a6f8c88906820cfc5688ddb89fe2c223b2c0b31186115c005876516da234c6a8ce3916fd33f6799853b19f71bf4660c1d10ce50e0e27f862b07061e5265cc33f14052b1629d87f114be0a8453bc2590f1d16662cc8ec094b318c47264a4f83d227ae48a895a8a9b1c442a6870c92b309643ca476581661d94461485d84a60e1a42dcbfb10b62fe2155c19b019e041a059c05f00161b2c36780b3170230e46068abd168a1734354866d1b72055415588c10b921ee45e488d3186a20a461885330a7633d445c8c5909c2066c30147b98652102478f83e7133626c2155c4571ebd02ce05982439fbe2e0a059c243073a2234529899b0d9e1b2c02f8329001602cc5ba86a91b7205545b787b907ce102415547b988ae0aae5b688d30f6e2dfa059c243073a223452986d50dae1b3c02f85df00161d941558aeb165602cc42e42ab93361b2c19486a91b7205541f384090f720aaa3b2c765001521765de88d30f72302a3b2c7b908ae0aae3de8bb711a62f6a121c6d10d96017c42e800b0da21b2c785824316163fbc59342438da21b2c3b2839b154a1b4436a86d70bbe02cc36587b919f6090c46982aa89270ca4249490d9e9a3fbc5ac485d96ce3fbc600476595963fbc573459d8f662f0216fcb5105573fbc5dd424399f63fbc5fe405f80be3fca054c32906ae0f9c1f280e7037a40aa02fc3290016017c05488c3117e117c22e845704862e0c5878acf16ea2e045b88b6d0b7219e44698b7f1c2a20b401489cf05560e7472e42439186115c22e845f117e090c1cc82df17e22a6c5918ae317de2f8c5dc88e911a63dc45298a5b17da3564506882d18d600a463285990cf61c2216fc8c3202e2564606868f0d16293a121c8c308ae243446182430cf21a3c3458aa315d62cac606839b154a352c81d42439186115c22e845f117e0ca41218c39181a2c0c5a18bc911a630d470a882d00520ade4e782ab8b723db45058a0913c625544ee85e70ca212bc2a385268487) (q (ReplayFast.packedGroup 6 0x256e1948853082a117c07786d508ba24544ad8a69131626345368a0d08ae3e3252acb6314aa302a56ac98d211527264e48be2921b1a344e487628967105419483990a3a12cc571868d01da214c381cd8b06ad1476591868d01da3dd2259c3290732430c36784150966214c5348a6b14c6262c5188ccf131a32941ab8fcb0a3912ce1948399218622f436a86910d1a1c0c54d890d17d9018e5a483b51baa2cb45368a0d1c662cb45368a0d15aa22fc5348d551316115c22e845f0966018c20887d308a61a343b18b25153a2fb45aa882d105600a45f4892b1d3203cc05d8be089672cb45368a0d15aa22fc194841514d2262c4c68cd71e2612cc077909a896722fc19484151316263422b845d08be357c69084b317b5357e4ed8d5e99af1a4c66b4dd5965a29b45068ad514d2262c7e58dd51c672b8c57f868d1cc22b7a56acb230d1a2b526eac4150652262c1ab8dd50d2603bc0c58bed179a167c3874dd5917e0ca420a898b131a115c22e845f19ae1f4a690c82d17b5335e348868d1f6e20b45f64b2d882a214c77b8b2c9693117422f841506520e648618b4914d2298c536898b199e26e4506898d194a0d5c7e588bf044603b40718b2315c62fb470a882d00523edc7248687218d2d261948399218610544298b2d91421a443468a9b16462b8c5f688071a7e3eda28bc093082a017c19485df0a2e2d2436586cf0dae1b445968d211c663e6466b8a6914c6262c66783571baa0f9a719c39305bd348636783991a42335a6bdc5cb0b9a3d32690c3290732430c367841514d229bc4c58905131a1efc58d8adb21812cb622b8bbd17763fbc5a88545073219dc4298a6913162cb2660c63d194f0eec44b4b499186115c5a48bb6987717043054b4988ae1ed45e04b2d95022f0258ecbc31d362f124c6c02d005e0d6a486c0291f6e243417f8807131a2904430451d81c6088c28e4ad5815e02ac3874ac58c7a0f3444b4ac190a63a44384497b80c60ca40c5818306b60fac111828a8ecb18f444b451780be002c46c8da283d30ed4657409380be002c0498b83119e2db422b851716e207a436586cf0da22dd45b9812120b62d2a090c3950241145e02f809317060f4c28b86cb0d9e1b445ba8b730b9a1aa43178ca10cde17fc0e680d5055604040bc45178126002c02f8b8303d3233c800409380be002c04981e917e21d945e58457072604845b38e1f0d9e145c60748ff8776311215bc5b70c1507a619488cf119607a447f82b708ae10241c9830308fe26cc4d8898b13360d5c4f08fcb07ce230c460877b030a088c0de86cf105e20a45758b2b1c92312a15bcbb9056e2ef24a6ce61176d0ade33c86cf15b62c6c19488c3117e385422f845d202e20b415b8c4a83d325ec0f44599824618dc74644b398962454811895b0b3107a63248329158207a436586d70da212cc22b840907260c0c460847f105e20a44d989b11316266c7e5835713c20f9c1f280bd030a088c65344b3a1022d420f4c329118622fc70a845308be117422b882d10562ee454a8b1d16362b6c5a88bb71786246c48383bb1d32255c49a8bbb0b6e07a450589e31aaa255481890bd022a12cc0068f55129907a62cf8711165a07a2560cbc716c6115c4618d430d96295682d8bfc92f70e644bd839914aa2b044c58f69024229c45f34ac1936637c47b44a598fd222ac3364a5588ae3da24bdcbed178e115c090409381260a5460786cf12f6289e70f8bca92f7017c04982950eca002a499c9b9140d1d9646c8764921b0e646358fcb18c90d4622b84091f290a5614a835108ae230c36586cf12190d46005805f119e232c47f82950bbe2ef45498a95163a2c6c56d8b510d9e230c45f8e1508a6209c41583bb178a2f0c52c875706a22eea47fcc0b0f7338445e342958016017c1cc88cb119e0a5419488c311821dec36786d715d62cac5de8c0b081237c43dc882f136624544c5894b18d60d5c0718162852b232c4678457206d024e02f800b01260a544618d430d96300447f8fef16cd23fe6a18c010c5e230c36585f119421b5c3bd88c1168e2c1c3248329073223fc61b88d9179610246f887b9136626c44c5899b18d60d5c85f83e491ff1734414882b186630b43ab84ff1112035c19f8a44852b024c460805f07a6209c47f85cd0d522b244618d430d963e3c3368db90bfe17f42ac84b90556040407b8c3b02f201b40508099052a31c247fc6a90016017c467812d11fe230c6a186cb0a8a2eea47fc6a90f72230c0aa86cb1b71024e02f80930015145e36586d10a2d10461948411216d1d9661b87bb17bd024e22b845307a623fc04986cb0da20b7c4678b670a2f416c60040938b9a22fc04988270c7a39ac3b28b49179623641e68517186e1a9c3558e15105601f46198c2d0eae222452f8341067e14ec56c47658b9a18f473588bf104e233c4658b1d178e0eec70a882b178a1d945e148ff88ae0f4c09680930d961b4447f8bcb17761aa42a248ff919e0ed46578c008a8b38f41558db88127173445f88270a8a1a9c04986ab0d522b045e5807d11b230dc70a882b186630b43ab888914be0d0419f853b1489151645f88270b9a2b2428b8bcb11962f1c70a882b178a2f0c3ab8ac511120d0419f8a471e6614ec33981d1055638f437e4517904e173446c88cf186e38544158c33185a1d5c4448341067e) (ReplayFast.packedGroup 6 0x145c2db88bf1c2a20ac41684110eaa039c5348f7b13dd3e6620a8c3515fe2adc59f839b0f662a947b88a531a1a356442988a1118622fc24985551f6e245c4198a3510191d564298d211ea910460148415065210441ad822304523d544298a6913c625542f684af0ea93d5634b86951f6d396e53189b90ca105364d18a6e827f0ecc0a640938652002c1e98e5b01262e0c5888a8916fe23347aa86cb027e18fc31c863316962dc45b98b6f01da16dc36d8b750d463efc7be8b7916fa13543a285e38bd60c06678895c827f1b2c4668acf161e0ca41e98fcf16da3e6422b84091f4e2dd436f86e10db62dcc09f8b710b723f444c38d59199e254c4d883e51dda2304106847f189620a418085e29fa32dcc204832906ae03b48108b4a9f9f23341f0473983ee1ce27aacb7f1eaa40026e1c3951b853e9e1c888949eab23345448b111d8238545be4aeb8b6e2dc2049ce5b0652002c7aa8f1315d62c1c5a38c371796115c204839301252bae365832907a623347d38f9d0c7e18e43198fbf15d62eec5f08b5708120e4c28d8d6305013efe35188b3116e3aac165844b033a068c338873b0afe16ba09fc8cd0d663b9c6508fbf027e1ce228dc4570a353efe46686b31dce328439c80cd0342041a7d4c45719952bae19486e50dc61b6c5de8aeb1656115c20483930a3626cc4d8898b133627841ab8fcb07ce3bb44608223030a312c4148e489f4f0ca43808aff156e2cfc5e384091f3a18fc31c863316c62fb45fe82810db63f427cec8cd11213e663518739116622dc0d18f958596112a7c6c4b709c13de62e6869f0bfd3dd62db8f4181da3d0247dc8fb0dcd3da641888c09eab3d547198e1f1ed13db602685b701da0e6419489e3127a262c4aa85eb02720d646358fcb09a612bc08890a49ebf12fc2c385029eab396c789800a9e7f40d46aa85b720622554088875311dd3c4e46d8cda9cb7396c785cb7f1c722e02760cf7d0d723b02780c6f10dde3e82049c0930a3534d662580291a693bb622e8d349dcf1acc76dc5cb0bfd32e60fb8cb89d833df477e84431d5d3aee021803f0c1d3a6619484132125396e64c8fd3186938ce70f8bc6997318d472d4b2d87360e4c5e44093936626c44c5899b1f9627841f3809307c9146e2048fce828329c4602400b8016017c5b48b911972146c71988d9170e3a6436586cf0da22e3c5c681411a4629bc4828e8d1659050633b868d171618bc71e8ca10a8a050444b4e9991b24022746c39f1bf5399e34984191145217619f885c89bb13744df89129c67017c6eacb6917321eec5c44d5f94163a844ed890e9a43105c673c8071141335e748889e9973017c0058b9d0a362e244658b9916931eec5b44b2da0b62d32592c5fd15ab12e42ac84e094ab0aac301451b80be146a508cd6110a513ae4828a1087bb16e42f3426189da30ea06bc6310bfd018e2e686a90bfd017e194800b00be018c5778aa7165e2ddc06b8c1b082a13ac46c8bbf08ae0e4c1308be511861dec460909914aa0f745348a6314de262c66789051fc20f9c24081bd13d727ac0f543dd954e2cbc57788530d063f445388c1084c30e4c22b84150bbe387c1ee86491e9a256c4298a6914de262c4828ca504c211fa52ac41506520e64140898712d6333c53783e710a606f4341908c930708344c1495b865219dc3258e3d07ce03847f147d393160d5a17fc45f08ba246c4eb86950d2e3edc40382ff0f7616844304517882a25ac53788bf10a6228441686950d2e201c7db44eb80c612ce60b8b770f762f4a09ace670711035e5bb8b2f15de0ca41e988cf11962efc60b845708120e4c67389b31362262c4cd8fcb13c20f9c1f288c301271dec4608223037a0b6c62588290bc5018e02f83290016024c44d841500c62c3c56780d716e21a344298a6914c629b44f1893d1316333c50681350f020f9c1f288c31a861dec46081bd05b61b2c5b98c4b07aa2dd42e9815516e219bc33a855b0d9206048438162826b0ca422f845d08ae2db446c8b7f204a1b2c36786d116ea2dcc82d8b4b01da04d41ab40d780c6024c02f800b09661e045ba80d716fe23645b688c31a861b2c5b98f0b025a0e543df8545136219dc77340d78f022dd42e688c31a8623043658b73105220ac31785f119422df45bd84ff0eae222406b8cb88967018c02f800b08ae2db446c83b5012612cc3688caf16e512ce5bf845716da0ed4259885314da283481244b388a6226c1e986770cfa2dd42e68b7f151222fc70a882710562df45bd875711120d0419f84eb15b1018e049805f0016145c0318781082a12cc46186cb0dae1b5436887d30d1a214c4608a5512b624361948a63199e0f9416d83e714d2262c4c68091122a312c4be894b212e16f482f81630446424a3e9c4b311861b443658781139112ce20a8329118612cc34682810a3b362c42944b38732147419490c30f022a6c57190c080c71054194845f08ba115c0318bb915262c6c56d868d10a629a453689e3131628341408b51099e00a484587d30d961b3c368908117790a061cc8dc280c7236403186cb0d9e1b44259890d1392256c1408a5595d62b2c82d8ae692b72cac585905b164d0a0636586cf0da22954194841510a629a44c5898d14c6333c4f186d508ba117c014890707aa2b5407380ef02c60fac4ad828120be23bc4aa84af0bcd))) (q (q (ReplayFast.packedGroup 6 0x31941338d4b111a0e745a58fc1011e2dca133c99d07ce3bb43bd81bd1895099607688e9190e0d5a131cacf161e10541948e391702230c77688c10ef620a41038a6914c6262c66783e507ce06f448a8091125e25f41218ca506b60e4405e818501e622541ca88db16d9090e10282a90515081e20a88a110062de20f6c7ab06aa0814154822c82672dfc5678a87161e1054194845716da3c2c42f863f0c7218cc5a58b7116e62dbc07685b7026622f4371875514d229ac4f1898b1482373c2f5835b1eaa201c157851110c104ce2db80ed08ba117c20a83290a2e0d6c69f890701221d5453489e31aaa3cfc4aa85eb0c16081c26a84af09e2249a098c207045901ae2db860d1c8e2232032c0930652002c3808131111604cc208806500d618fc31c863303da2a0c1cc8fc483db0ca420a870b03da0e645658b5516ae090c37286db1f7d07b619484150e1607b4121826314d2298c4c58ccf05020f9c4608acb16ae06f436d890c84c71054194885305be1a0c4c3828115962d5c3728f7080d7271c035408f8dca1b8c69a408d882a0ca4686899b10a622846908fa707ce20140c4894e80d709940358267082a0ca4046826300d6099c16f89af130e146c04742df90a61a5c6908695122e25f420a88a10fee1a0c1948ccf19320f9477680090515023e0358ae1082a0ca41408f6d178102360468089011e1b7c84a406b84ce09940354267865232a46ac8fd51362146a132cae1166501ae20a83290e021dec035826394d2298c537898b199e24146528fcb07ca0f9c77688c10a36088c0de8829051625f47e9809080d71054429902f0db63e9c571895b15cd019620881330e02019431f863900d60e643dd8b5280d70ca420a870b11163f140f6824300d6263c4b58d4f14de1d5401f803d159603b409c406b88ba117c20a832905023f8465283571f962b2c11180e71eaa1d546c0806a84871b8c3dd8da483db1eec5e64065826610440f687af065210541328a69131626345318ccf14d6290453682df0732115c22e87011fa63f5c7bd8065100a201c3fb824304c61b7c0148fb712ee03bc4bd815b1241098e38082df04ca29a45358a4114c6333c22b8fd31fae01944038805065210544c5898d07321b2c13386e304c5099e22b8f7b1eda2ef47e08bba84871b2c33b8243207901961948415131626344f188bd08ba117c133857305fe246c4eb80650b7216842a585e680cb117c22e8005140a241c19484151316263445e82ff0052278c37385b712aa18242a580650bda40d43a980e711dd182622e845f1236275c2d0c7bb0b410196033806484cb1054450880304c90b7e570826590be40f20f6c9c703d9090e46d873883db04cc22b845d08be1044365841506521c045708fd31fae33443048a69131632941ab80e11ef2215c36f86db123624544ab893705be3bbc0f6826504850b7e7b682de848724f4121485790be2ef2304c45719a23f5c7e98fd508ba1b2c20a83290e02214c4508d210cee20143fb88570302124c0c9818f0312261c4c78ccf1a9e0fac4f786e3005225dc145820d12a6182409b8f7b1b262f027bdcb511edb236c7d74cd190be2ee24f7cbf71c7a32840668fef020d215e4a786df1f6d10460998aff156e2cfc20888570c7e18e45b18bed0732334242bcb3f156e2bfc42b89ef19a310541948cd114d2298c4c58ccf194a0d5c7e583e507ce23043bd822301ce06f416d8907012223bc4be902899a31054194885311421a5434b8cd1122e319451a8f6d101a2a044c38ccf07ca0f9c460877b037a0b6c6254f6d865239244c5903506ae039c8534e49933a3dea42bcbed10ae0e4c1cc8bc716c6364e46d8fac90af2fb459f8ab715fe1054194870110ae29a4531898b199e32941ab8fcb07ca0f9c460877b0446038405e81bd05b6241c04888ef1ef225f4605828b0c9e40ca42bcbed167e2adc20a8853205e1b6c4ad8bfc88232cfc55b8aff02661054194870108be117422b8fcf0c7e18e43198b6317da2ff45ed828101da1b8c7b6898f123629a46a7895710a6364c34b81ec826704cc31f86390c6639244618329082a1c2c42b839915962a0c2088b5490af0ca420a870b1c3e222c7e2885714d2262c7e88281159610462088b569fa33c4c5dc470b81562c2c591870b163d3f16016802b00c232a48568a829c9310541948b6317da2ff45ed828101da16dc4c3898f1a8233c4305850d0bd504ce4618fd1138e117422f8e1f082a0ca47e98fd51fae215c5348a631316333c4dc8ca506ae3f2c45f8e15044620b4625897705160fac0c280bd18ca392447586871f8a04ca7ebc85f1635215e20a885711413f5642f8a929fa7217c56d485790ae22fa7e8cfcf118527be1c989ee9f9f115c4f7c85f178d04c6049800b026227ba7dfcf99121a23027ccc8531a421a5c34a8f988e1703b4140870b1b253e9e37086df10a6348434386891f33319469a4f719dda425264cc4150652333c1f38eed0ef606f484642639f6e098c74c406587aa0ca4032854b0bda039c7248163041a0faa133c26710c104c664c841506521c0461a8aff156e2cfc1cd87b3154a3dc45298d0d1ab2266c42988a10926155448b8a35101a04c47bdc3e50f922302098ca531a1a214c20a88a10aaa35641cd849313361ecc22f845d1f6e1b7c83d813093df024c64c8f988823) (ReplayFast.packedGroup 6 0x13546434fff8d2a227a2d0c03500661682564c019002e00543468ac90b9a29227c5c5b91ffd26963698f8a885323e44d28428a00b1414315500189e22a627ffc0ed12413ff64a98a509de3117c7784265873a09927fdc5b90bd1062e7fd8481031e062c7104ffb832a06447104ff38b3e286269fc6e31a7d3fc63668e609fd710545324fe7849a11a41c64fe3853a1faa564c019002e005433b868d159229223b4cd0d0ed2227a7efc5e506b11da667489f10ed2179a7eaca3b1faa2ab27ebc7b115312a36019803715190a565568019002e005414a8a3b1fab1ec450c4fd383ae07442004fcf821e076c0a54a8d863a09ea14ac2951519356e46d8d5a9e7f1d1c3a488e680e701cc019803704ee09ec1728322852b006400b8015052a291479f88cb1f97009c5568fc18f5a286279fc8931b360ee45444eed879e2252533c035006642e214ac2951dda2a741a38019002e00545568a670722225c44986370c662a6450a8aa909aa0e54076868d148e17bc19e88d913c62a440138a6915c9299e55682951dda2a7454c84d514ce263c6788f3f1b362a241dc88970c6617bc3468aa89e7f0a547768a9d0032005c00a80ed150a18dc44b83cf1573366c5014a67955a0a547768a9d064e006400b8015157203b45428637112e0f341e78a951406107c5334ab9955a0c9c0198019002e005401b835706b2107c1148a4715120f2c13d831d06bf1eb40134295864e006400b801515420a541af8a451e7e3f2c54e85b7066a285c7e78a1501da2ab47e98ab911ae224c54c84d5190e17ac20f89e9148e25ac1e58fc106b13f4e00b801500320cd450b82951f962a747e78a1501da0d7c5228f3f064e200c7e98add95ba0d5a7e9c015002e00641af8a45066a285c14a841f148e236c68d8fd18f5e280a7b8c019002e00547b88c869f9f0eec7cc82949f97221c31c8e6a9e7f2a341c882951e7e2a147ccc63f112d3cfe00a801700320a541ca8f13148d0d7e14a88cd11260a544668f3f116e0d7c0398071067a0ed42254f3f8032005c00a8a19052a1acc54e8aa1002a006400b86a313ea3cfc55685b70cee13542f389df1a821b6c7e54f3f852a33be466889286eb054c0a781c703f90a561ba8aa11552005400b80191f3229143688f3f0cee0a5454e85b71bda009c7e78ab1153239845058d550c1613a46774fcf9552006400b8015004e2a743688a191f7b16dc7de8dca852b2a845548015002e00647cc8a450da23cfc33b86a913ea2a642df829519de284c6e589ed1aaa277450586510a32221400c8017002a398445f8ab9104e20c450d880f0fd133be36888851bc50a5600a8019002e3cfc7cc8a450d522aa401980370a0e0cd419e8a1715221d5414a8a0286eb2a845548015002e00647cc8a450da23cfc193888519de1aa44fa8a990b7e2ab47e589ed13e21d0c3a28ab114363efc281884706ea1e3a7e5cdcb0c162ac42748fbe9f8b32d43864cef953a16dc1c88677064e006400b8015077628545568335142e33bc1dc8fc18452280a546c33515193efe44283750f210dfe1bf87949f5f140c3ca4f9995522a843688aa91e7e19dc03880751136221c3648e6b0032005400b863d142a2ab47d78a6d141a3e647328a949f5f006400b8015066a3e6450b8dc715293dee3cb80269e7f2aa455088870032005c00a8ac9153a16dc79f8a451ef6291c7cc8aac9f4f200c0134f99876a0cf45488017002a006419a8a17006600dc44988d9004e02343cb875515613dee19e8a91002e005400c8a9d0d1a348c53489e30bce2ab47b8c4d514313db626b84d118bd3d564a98a629e7f2aa4550833d152233746bb8a949e63211c3734f0b8b1219ca77cc035006607bc08f814a9ddb221c3178e6a9153202c21088a89db718b476d4e47878e38e6081836c9b2701e403b882289eb13cc27a8c4c9a6b111c224807c99db10e421d8eb100fa159c4594cd199161aa445b88b3087210ec2b3807c993316e47dc4c878b6e03b462ec91f0bd52cc61ff82bd08092b8672c840305da3be2520c1cb03f128161d78cb1070e0334237812a8a8f151c26c49ef9662007400d8a42938f1d241958954935f089462e498d8eae3faa4bdc42512bf202c450495b8e920cac4f84927875e0e1a490c4150d0624361ab8ced0bd121863ac875b1435215e2e084ed0c1d1d5612883b904ed1ce6071832d06ad1c2e46c8cda8dcf22147984609803a007c02345a183ee054a28dc6df1acd145e41e878e895f3fe47fd4411806a00e430242ff8c4e01762c6805c85bf18e41f042a98dbe22fa133c6db17ed098e2d5873e840f234445941ed8b72194a099c0cd020d024e18d8874811f234445b408d8652002c049841500ca2c3c5438acf16fe04cc047808d1c722e0431f863311863bb4460877b16962dcc372882901da02447cc897d14d2298c4c58ccf06b604fe12183e4811b2b3c5438b0f0e022dc431d863916962e044748a53011a230a047cacf161e1054194808f1702230c77688c10ef620a41038a6914c6262c66783e507ce06f4048897d0486271c652408f84c62b3c58784150652230c0478a6914c6262c66783e507ce3bb4460877b037a20a462583d512be25dc0f682431ea60e741ad8e991696038407381f7027e058c36d8b72811f1b2c5678a87161e105419488531a423e9c34a869716ea)) (q (ReplayFast.packedGroup 6 0x34d2780c0151e01182600a86089dfb005477e4f89802a3e2275fc0151d7d1b6600a86d8812f005404b4d95802a365280ac01520953e8600a8fa09efb005482b41b3802a06ca7a1c0151ef93cde00a8f36903f005440f409b802a026a792c0151e493cd600a8f348133005404c4047802a011a56cc01515b1027600a809c809300540244f2f802a3cba025c01500952b4600a8ad09dff00547a14d53802a354a758c0151d613abe00a8eae9d4b005477f4db7802a3a926d4c0151b6d366600a8da899c700546714d0f802a343a67ac01519e931be00a8d9898db0054637407d802a01f262cc01518b1242e00a8c6c80a303b40f38aa9152a04f4830890b00a140060d5819f08013fce00a8049009622143c88a13141e1e6c50c4fe38ace13827ebc4e10c053f5616183229ee30054442804900961e7c7b84fd1833a05e27e7c6b3040d3f2e15d82a0998f00546634f718f22284a55ec0150092011c55e4f278db622fa77cc1a503f53b060cf817a9cd70e441c64a3b959228ec40780270f56283a6cdc7570f29331e413882b15a2284a647c36d06e20f1411b4ac9802a011c0248cb0957b0cd46634ab1802a2ac255ac3ab046d26be26b84d1135d2ac646a8ec0955b0ec42318f2095530894195835895430ec41c642df91b60b7a28ec51d19492a763ab88491fc52a6636d8e1e9513202c21088a0806735042d04019839a04aa00bc8650e7500566cd80330032005c00a8a8907723f5254ac41b04560d72548c4f1150b16fc366860a88ab16fc36d8dca8387057422a81c294cf109c074835c8e5f1cbc12d476f85ca1292397c2f3206516862df872e882311ac095435f8b021412019ca990066104455e8cbb002a005c00c835f15590a562ca82f910e501ce17c847e8067005c00a801900663f5201cc5a910dd00de0f381368067006400b801500662aa401b8cef148900de0198aa9002e005400c8aad006e235c01380731fa100de00c8017002a286401b8a9500722a740198aa9002e005400c8f27142e107c55684d5112a3dc431f887f142a03b42f589e913c625ac534835d0ede314a01ac68d006900ce4498015002e00640198a451196006400a80171f9500ce00b801500323c9c50b8039153a2a5401b868d1b8e29a453689e31aaa28340198a4b14ce285401ad02910fe3732019c03500661b446e7820b0e1a3f3c5424039952a006400b80151e4e285c2d08e6b00722a8450a88931a622aa40f386d1052a232c5228ac91d290a5600c8017002a009c54a85a1112600e450a8e6b15421c040f386d111c640944fa82951fe61c4214ac5bf052a282c6aa860d1a6e043c2298388951b116c633472f8db618322d0c019002a005c5588a3a88233f5c55640a58d9e1c32038c5bf0d9a183201bc019002e00541c88037149201c451d8f27142e02941cb8a94814b006400b8015014a104450940a58722006400b8015006e29240388a3b1e4e285c1cd8a89073a2a14052829515223b1a208c019002e005401b8a4900e228ec3cc8aac814b18ec2d040718722006400b80151e4e285c546803980e200d40198fad0c7a054c0a78411038e1cbc01c88cf03f900de0528a691aaa3be455e8037002e005400c83911df22af47938a17151b2ab450a8399072a2a245239081151a3dec50940378722006400b80152002114c01b90151552350c5258a678c6e299a548c46315222aa400b80150032285c55a805e806f005c00a801907223c9c50b8071006a00cc54a83931512323c01b5001802e005400c83911e4e285c14a8389021e048c550820b1552405454a8393151242048008a12806f00cc01b827695731a3471b40a5802e005400c83911df22af47938a1700e200d401980371572029454a8393072a2a245428277191f0e140a5814f039218fc0fe40a59572005c00a801907223be455e8f27142e2ab4038846308d211ac5488179014a40ec522841510a637a433b868d0d06286c5548c8f13e940ee1c889a89573005c00a801915723be455e8391052a2ab400c8017002a3b1c5098f7b07222a3481d8a949e4f0a54793503b852a006400b80151e4e224c50b88d711962aa481d8a44a10300cc01b87549df30e44558caad006600dc3cc8ab121021ecc5564ab59df20a540388019002e0054229846308d205e405288c31a8623043678a4b13ea048c68e838b156a09444188a12a1032a2412882768c1f16dc307507f8cda16443f441b7836a06dc461507d85ce0c8a83dc3b3024635fa83cc1230c6a264283bc09f025541be178825aa0db34344d85067865a27c2800c5b72002183a62fc4cd18bd417621b8370a0a71a0c451504d8b721a0c2f44fc988363f22824c68d10a5411e31890caa0771a346e35039853a101281bc961045940ce17587eaa05f107c23f502b8546100a053c41d014d35264468d49090113be37184ef0c1540a620f80ed0d1a40a248fc0ed123e373a814c357131601d65348dc6807301c401c803500ea180420885cd0d89405631f901499cf19dc45149099066246a027c9bb1212013c07684d895d3109467345a187921682564c019002e00545548ac915d1409e4ae888119e225ac2f5877106b1409601c8035203f1aa480cc5cd0c05405e36788c30ca6114c0aa83fe9cd718bc2e58e6aa02b0f342d04f718032005c00a86330c7e2a847b88a14a027) (ReplayFast.packedGroup 6 0x338e0368ce29a1f01b46874cf580da33d2637c06d18dd31b60368c6c80a701b40294c9580da325203ec06d00f931660368c58921701b448551c7856a10a28e2c40307fa3b060e78ec09ffb16dc7fe888ca38701b47d0801b003e00740258792a383203c3f651bf80da1aac353807ca37b040c0d181a51c72221c2ff51bb858e08ea8dcc3b71f9946de1ca8738a36b01b469a88b523670b241b847d180da007c3e84fc991d631941958fc8a363220c2b385690c0542ae03690aaa35f06ac22651ad85960b241b948638d1a1bfa00bc863002d4276036801f21394516036838b0f2245143c751ab833e456a782c1d71e0946a603686b10d6a01f28d3c341004232c41d780cd14e9469635386729d5b2f9c6118bc1180a3ab45ae51a38fde1fa417782a0a34301b400e801b003e27e28cfc2ed0541467603686ad0d5e34d477e49a780da269c459409780da233c04b519b8796236444c51998b0e12fc29e5197804a14dc1515195824e0e3a8c9c09f01464646281918f804604aa8adc1cd22b546360eb81cf0cdd462e0b88402a3130b9c439518783ee1cf28c2c2f904f1460e18d84a6a30301b4438886f063616ac7578cf5117545fe0e980dea15315fc854517d8b6e2cf208cc119013145ee0058b84a2f31e5c5cc517783ae0e228bac2b9063d45ce1258276a2e318cc311516f90622e5a8b6c9b9118622fc32882e10af237028b5c5390a76140a8b4c55b0a7d459e2db91659eaa227a8b1cbab04522daa8b0c6750cda067c0bc515f80ee1b228aecbb110062eaa8adc0d502f145663cd879717b5455e036801b0c1145565ca8c13178600d45af47638ec62f943418c0289cb139433a866d033e1594364515383ce3f146e65151849a0e1a01bc0ed072a00da8a7c1a708a145361dc8405042e096a8a5c06d003a007c00d8a44a293241478f514797ae1eb4614514583a632528a1c2f31f41450609486249f4301b47d04af18ec6227a230c41f08c1019612e8064924316e4490405f868e017a426c34115e1212e036819b00f91b0e42580a310991afe35f80790d8511862138460935f00bc4d744f5808613d2490c329124102361a3808c9f170ca47c54a05867a2812527c0ab149d3d1e2e78f46966f2abc59b5029872a40a27e4c3931f911b662e586d89e6716447994eff91063bfa89fc8450b2d3ce63ad8f38a15f1d7c8574fe787623f9a773c62d1dcd151e256854693070ab44c14f9785d63e5a87ec58721f93f2e1098fca90c31d5c430513d80da007400d801f142544ee036801d0036007c523401981aa006289cc06d0036007c00e8ad0a26f2e041288c2a9adf01b46b74fa1803a3e8289ac94313d110c621888b6a267101c070836ca2631b3c6de512f868622226efc1e11bbd44b67338fb6a2571b3c33e8708a25333a471b51278ba6379a892c6151121448e1e38896a243140c3c8511f866a048c1d6838aa23b0084083511b866a36dc86b8021216544661d7836a966b105456e406d80da2cd288bc6cb1989445608183c306dd444e1d5836aa223040c322510f882a2282886c3bd06d5440631e8e2f879e225a714c213046d37ae21b88b89bcb0a7c3f54dd984920e1a169c481090e0b4c182495f8c0618142e58644882f105c4af4b458046041a58cc6d10b6e1a3458c860a96730ac415a848696230eb41b540b58dae02c622d88c280db01b40588de5168a02d459c879d16220ee46ec9101047502d66f28b451c5237aa058c0b5016238bc5a287b30f322c4459c83ab1b65442e11e821e806b0e5401a5109877604aa883c335124d44161c39103842208da880c0b5016209ec1088278a1ff09ec13c8211047543f625f8504a1f7203c45950f98d96387a87bc18f090143d60108178a1e7230c0df860c96332c644f650f1884643be34b88a289a71a5426985e69e9f0e247a7838ca1db14643f987e8a1d7114c65f47378bb22222321c6430e6d43a6076835ca1cf0ec476350558afa4152661cd41198531f62ed8c7c9aeb11646ba50e58d06438e07690e19b8e437e6c0904ca1bb0cdc44450db8a7619b286cc2a10fe1435e1b780cd1b6d43560ef870ca1a7130c28250d182ee100a867c809113d2c364ec85a28fef1fdc58650cd8d06227a865c6cb1c29431e0bb8672a18b12f427050c3897a3f8a199c8f3066543062d18710a17f040c2ff50bd88c642f40cd8c56a17b0ea41b650bb863a21c285cc3b9112542de21b833707f942ce1c5906f071142c60118108a15f0a7c3f750a586de0dac0d390a4a15b0cdc1b590ab886610d403e50a5859601f2851c89f1146201420c890ea137172c31785fca13315a40d5807ca00f17148035097866e38e2832c9dd0ca207b44618579037602f40c282e1122a241c625894b11de41940b0832f13e1425684986b91d5e338c21c88b49ee7196432881bb03123dca849c8b7116610ec67149a798b2112445b4597849e1e3a230c415084a11844d3890e831b276c384870d0b2e06346335091863a21e2847c7450ffa0a0c3eb83e9134628ca846c8c10ef606dc16a8c4aa1172a0c5858916a11301a451b880ca10303f4082817a9e1717347858db8a0c303bc8258cb51c41415e06c8ce0a0970794347870ca077221c1c3838b2067074c0955025834e041a668c36f01a636da61dc4ab1875005600a8cd099db00546764d35802a)))) (q (q (q (ReplayFast.packedGroup 6 0x4c5e0e99156a62b196c3f4859110a14c4e5d48e07174905e62ec8178a623222437c833b013105e6011853b02f14c3e5e68be51cc22fb2986c6a500f94c2e5e78bf90f422ff2984cbf10b6e3002983c2e704e14c160d481ab06e14c0e1d58d3aa603392c33a52ff974602345c552fd875a34ea97dc1d3039e02641a080dea5f310542078b86a5ef037c04c52f59756348c5e052f3a3e60db2978c56509c105e60bc8674a5df159427352c186364b020bcc19f039e05e2976d0ab06e14bae65f87eaa59f174c9674f178bb63c5c00d52e9839e02642ed866ea5cf2b5433652d398fa4b4c33652e580361624863c5db218d4b8e2d98592a5c3213c89c52df975a20ac5d852dd97662e6c19483e6a5b704845b352d99c2a30da3bcc77915054b5e5db8bc30f422f1a96ac32908120f9a969cc71097202728b1d163170945be8b78b94a5a31fe453252cf8de6007c00d8f2ea007400c5d552cd81aa04aa965cc33106230b2964c3c306d94b1e00d8026a58b0cd46bc52c38bb2176c04e52c191a621d295fc19d22b54a9606792a4a57b17642ed809aa5774a1c3cb9288a5732c0445052b780f201ec22652b59782107c5c952b38c2e140a957cb01255e3092958c299043d4abe61987f5186d4ab646188c1250e20ac94452ab85ea0bb43f552a991ba21d2953c1d7039e19c2952c19b02f14a8e5ca8b8d172211d45cc52a180162ed294fc3291311042e0a781510342042a94ecc13175a2f0c5ca8cfd16bd4a6e5d88bc71732305c0908b62a5332fb42db8bfca52f0ea41b55295974a16dc5d15277a4ee2f9a949c3bf1c7142d685a8c30a523307c4188c1ca51f0f148f15283a50630da946c3c506d54a2e60086d1183549e693c8bf6a513304c3688bf8a50f2ff43688c16a50b1d6c44452839802306c23a8c2ca50330a42788bda9927324c60f874b183949fe6198e9b185949f65ff86d1183149ee3cb8c12a4f31b4460852778d1a304293acc53113e2ee43468bbe998f10ec03e4a13998e20ac4148861142549ce19b82aa9ef73dec50752718ad21fa2937c07d0a663cd2936c3370fd62044752918ba156462a935c1d3039a1012934c6ab1c79499e03c807b089d461e46e9186a4cb0d1420250db8bb2436a931c58d21a5098e46e8262a4c311a4252525f888e206c45a505d866e417292ec5cd1e1631c43394cf98c06038467c8356a4b720fc4209156a4b338dc2f385b917e545ce1189172a4af22141b75255a3a218c485f50478c62411c08185ff0aca3ac469a9253846a0dca823c103208d3e8e0ad8fa2a4a348fc3c64d9f89aa367a927c341067e3fca926c1d1067a101478282bd054546561a0801b04b246520a6c415221e05341f3524b849a0e3a924c60115f2041a923c24d0719491638f87190bf9490e310838ea483047c1c6523f89fe012a91ec41f09013ace2808eb308da11bc8e1523ba2861e42915c50108d611a4915523989fe1e5291bc3b123ed48d623183fea1cf09441d890e6a467049c90750e7a28a439a918cfc50bd148be09385d70c5548b62358d6f066a0ea42349157071548ae00e921ea453210c4229156a44f21dc43782c5063d48964b08912a44714ec8d15221866a0eac763521f89fe140400d804aa43b007c00d801d1495486e19a83ab23ed486612c90150c5514a629485930abe1322828cd2307ce19dc82852178352042290ac27904ee0b041915213866a0eac8a8521197aa2f7c6f48bd8a41f1d6c3ac8046a41b36dc084920b80ee08da904cfe30c05481e2c08502a40b18ec8d485fea40719cc33681d10df948062db8b20a3ff15a446791ff0946127c0d283cd00fa0afc20083fd1da207141a286a302f547fe2b482c500fa067c80083ff05c60d0c190880f054547f61e5849f09420c5c0d2807ca3f71fb43f4821d0541242641a8908a3f30ecc6bf51f784a20e2a8face851a85195e3418656a3e710fc21e807ca3df47bc33751f18b9a36e48f7c66d02e21c16299807c831f107c4d98a69205e12046298dc7056242340c78704a3db220c3f88a5f1f2d358e23f8d6306a947ae31785f09df710e477d51e98772225a520c73f14821cd28f3d03b049201228f2c8b511661aec69a4f89919e3e228f1c23106d5478645b88b3103234d268fca710e86347a14dc29b0039477e7a68e1ea3bb100c0e7817a885f11b400e442d885e10b403e51db9172476621d91d7887201f28eac51f18cd474e4418c9d0fd6242c165855d104942564689094a3a3172c2e7888323a22fe48e98f6e992f1d146f487f9192d474e2e591d117f217442e78a4b04962dcc3de8bce9edf1e3c7b78790a3a3172c3d28bcea39f118c1c34dc191821dec6e051cd82f601f40e7843905260ff28e5c83f1082006a8e4d1c916f21e9c60e51c98f321ecc5bd5099983219e4606406d80da4262852c06d214942b603690aca12b01b484a509380da424a558c06d15610056036801499db01b46764d3580da34d2780c06d1e01182603686089dfb01b477e4f8980da3e2275fc06d1d7d41660369058991701b46454d9580da365280ac06d20293df60368f7c836701b40d94f4380da3d0a79bc06d1e6d207e036881e9e6b01b479a401d80da007200dc06d0035007e036801e9d6301b47584eb380da3aca757c06d1d5d3a960368ea4968301b45a04da980da36a26ccc06d1b31) (ReplayFast.packedGroup 6 0x412c3848c650ae227664ec947e903f1d7c1a1881ea90b0d14a1e4a8d88b22a32a41c98b031d5206237846d0fa151fe62585a303c21c3a8f8d1bf23e151f619b90ab28e551ee0058baaa13b006c84e4cc7a8e63bec66354799a6a22e2a3bc9d70b4551ce1ff83fd02e251ca530c75d14c151d636a86d7189631943498423114551ce14b807ca1ef29744828a531a1a108c87b88a2a8e331b48f7546f8a6615aa877c42721dd433e34890ce9c530aec7144a8da1e22a32a36cb730da22ddaa35c41d090106660e2819903f151a69168388a8cf0e841d18b4aa8cb03f480c54639746385c5dc546181421bb4700545d8da22eea98cc6970d2a243a397c11b008d094e397945d04a64c6252ad451237e2952a2fc5d31c8951062e6810528814bae4ce92eb07c9517610b872ea8b7105419483e4a8b30e6c1d28b4ca8af114c956532f88a64cbaa2ac42d246b0cf491a5453a37e3c2aa28d1bf1b71513ea258bde9dbf3b7c6e3544d8992026aa25cbcd0d1a2f4aa24c43918d910be237842ea88f114ca22c8c325123da499150d1868a4342a21c33d08054f3e29d84c90fd2163c9e74851a15e0a7c10f85390fd60bcc4285441a37e180aa1fc5d90cde19b40b8852f00f950f60bb8c7d16620ffc33a91bf261a06ac2ad86c88fa3006c3e8543b910e1012986c6a12619461e31a9186a87343f43155437803e455c80254358a7220fc3f451118bfa444430154339072246a120cb31237d083e111832b0482083aa18c535003d457e03d915ea85f396420182ed054550b61e08a74a857176400f81750ce950a699988c0a84f2f2420f8b9aa84b1b445f053a5a74a2ecaa11c8870cc22cc2a10cbe50b3e2f32a0fcb971b8e2f12a01d2ed066e0aeca01541d857a1fbaa0dc42d080150665d08ba917463ef45d65417919e36529fcd3f918394f7638693dd178550567d88ba8a8270bbc1758794a5774e4495d9278a817502c61b510d846a4432990c62f264150462c8884ea81f1bac376801ea81b2f7c5c187b51849502e5ef87ad18494f5e9eb8c14a8132f643da8b7ca73f2ecc93e939ea80f0c741d8849ca80b2e2c1148b70a3af22e426f91d6a80742ac1fe5401849a0bda9ffc5b71b954ff62ec8de6a7f7160c2c88874a0ff1764063907f26ba007a9fccbf7184211d460853f79d363052753d0c7278919a644286691d4d4fd6442838e9dab0d0c76a53f387ea1fba9edc34327b54fc65bd883116f939ae02380491cd54fbe0ba8404a7db0d1444453eb804e4fa650988bea7cf16342c88794a5630d0c3ad92b104aa00729f2c293043d4f8e1a192e18136027404c92e0a7c34ec45f653df883e3ba29eec1e716bd4f6e14f8404a5270cdc2159292a7b32f043fc8bc4a7af1a345f553d58f662df29e9c1750dda19c2958d2b100394f46857809d279f1fa49ae8850a79b002c9c693cb97561ebc5b553c9a6fe04aa794c0a31e514f1e15087eca78b026c04e80991ef54f0e3cb8baaa78302345c953bf84b20e1a9ded36121654eee2e6934324ba31c4952c0a1254926ae9ae907f13554ee660e8b7b178629c45ca53b7866a0ebc69d8889042a29d29dad35f17d14ece9b28c00a76330dc3468c16a6bf4d7c61653af86e20dac1e381089c97221c33980c71c954eb63659390a7572ed46008bcb1aee306a9d4c8a325f22e146e38b9ea6e34be49b88b84a74f047c8ab53a59c2e2f229d1d24f11114bae13e92eaa743387c82788bea73f387c5e4539d9742115c5db50bf8c7642fa9cdc6cb272f22fc461939726614e667d0915707194e5e4189382a72b18949c9c58d0a0944368f9910ca7234cb445f538f8bb64db29c6cbb1011a2e629c5c0d5008d4e260058ba8a70f2ebc5d48bad11fa2e923bec5d30ef94e165da8ba90d1a2e8a9c1cbad08ae2f0a9bfc1d526fd4e0615e821ea6ff073433853478dda4dfc3385313a68e385c989537f838a1cea83fc53920fd4df622b937b97521b445d2504fa09e2f1a9bcd13b1c3e4682889c33522254dde161844ea6eb0f940dd8162a6db221c1c78fa126da01229b9c3eb07ce0b641455371883e2e7a9b7cca915152b661d88ad8923b067448e536d910e094c1c7536b97d22f846e58bcca6d3221c79d92bca6cf3e44597536597ea1a345f05363a2723ce45685361819a011a9afc68d18254d469a88be6a6bb1fa417787ee9ef7006c89e801d1ef54d6e05182a0a6b330045f88b9d1a522d9a9abc22f043d4d565d8885317314b36401910e8c1318241268387071e0edc9665353846a0daa9a8cbed0f2e2fa293dcc1124f6305a9a7c41507d54d3631380cd1e5d4d2e3af934985361faa9a3cbbb1c0e2efa9a2c6271112049c3af8046a68719b499c8672a6832eb4944933f9c3e2f0a99ecbfb182a4cc46a1533b87120e1c023825322ad4ce60e892a4a66f211418a92a88c13006c3048fa1071d40f681e8baaa66b2b5427085650cd94cce5da845717954cc65d7845717893a7697a88a30dfe3a72997c8c1265b4cb44158829184d4cb66148831185d4cae25e8de6a6531bac2c953218b9a47ac9908626a64f0bb417382cca05711b419e902aa64b0a5c3f7532397f61b4460a53218de6455a98fc889068a0d0c7975043a0862fda98ecf6925114bde442875f25ed496e8ab925b0a721fb2976c33725d94c6e955829726331fac3f7853910a1)) (q (ReplayFast.packedGroup 6 0x55ee33b957b112e0e441e387beaaf7457c8d79582aaef55ec6c188d90cee561444b9577075e54d45c25577ab0a225cabb95851b1d56265d5879b17415616abd86371b06236433b95852b0f558c96d879b171156166c188d922be46bcabd9583911e18dc91755818b36319aabfc32710fe3206640836ca45f0cd41b681a90212008c9178127109a141465882f1014211c2abed571151e2c5c5d28bb5252a2eac5cf86d1275222fc6a18a691072116c4f18d55138e421c27ac4f50c1555ee6c188d92a5155e61949028aa5354c4a945535aa6a55dc5da8b9f275229a44f1803520b62d3aabbc3b9001554d65d1956d079e54d2ab8d57117454b6e96d8ba3176a2e7c5a79575a75236066c08034a5b754d4aba8bcb26664b6aabac329275229a44f1904120521e6c5a95041976e41045a8557398024a2c6398bde8f7f2eb46168c1317864e0c5af949320da1efa6c1cd83112554d65f88b5517722e2c9d4906d1be1360e1d783b91b0554c6a98879b2a6955c65f08d77177154a6a948baa9b07360caad556f8ad2158443c4d838016360c5d5556d80162e8aab5c7a916f155a65fb87af16e54a6e94d8becaacf06740d18e010ce215fc39d5565824e42ca2d7c73b0a7216ba9a3ce190d46365c67a8c890ac64d1c718555998522fb461087432ab1558e5e08bab17262f9c6088b5d2ac3115c090555f97d22e546098b5f17864e0c09054e398da1abc35683b9282e33d418b94e3094e11ac0fd555d97c211d45f2555b80162eb2aaccbfd250e4a0490055578602179aa83c8cd0d4638644598d350aba158c9a39506aaab49e46895551974a11d45d4546fa8de51e2852cbbb08ea2efa695d2a71c6128eea0b88cf0782365c2208d7118da34ac16491ad2aa20daa129c097233a554c19a952d1106176c2ec82531476205462c88ad214a0db410880ff2075554e465925f18da4782aa8c0d10211553e5f48c2d276a45f2aa6c7ad17ad54266168be92a1229a46aa8c1317f24ab471f820aaa97115c956554989aa2f6aaa3d0db0ba619b444490fd0ebe18ac9178046aa8b456461095438f422f52aa0c82b186d549e4158c20aa0b54145b354fb8ad22092a68c5cd0d3e18e42fe52c7803a4b1a955d36114e9249e415952684a70cd41298cb1124e074c9558470a763006ca7d4fbda7622f546108be7182249dc93c8fbd17ed4ec6a6794d10f2e4ec45ed928718e554fea9683af1a56176c2ec911b207608449e2553d930e29c2a9dc7b516e53eae31f8faaa9072a6c5918ae316e22e2c5dc8a710726115ca4155399aca0ebca96863f0bb6176488d903b2a6f08440245535978254ce93c8e1eaa632edca568e1eaa532e945d18ba117524e14a944aeb95d62dcaa97c335245a4ceaa92c5d32a4a1892a96c3af0df20cd49db888921661d749b0552ba95a22faa94c6d118e55486a908e06aa4f40f446055258c4643f48d5552390622f62a90c83117d546ae33691ab0ce9459e3469166aa3f2ee45c38e6316a154762c5853eaa3730540f38b60aa333b0c45c5517858e54560ce807caa2731b4457949eaa23163c2c584c9013910a658b8428aa1f14e4566550d8392074c0a84fa7803600747d38a0eaa170ef41188372a5e70ef49795509985230749da8df6a4e314cc938550780f215a4718550597e230046e78b9ca90b176ca425503833a1132a80c55b0ce953fe2898415234150d67529434a9fb2f845fa8863180153ee00e801f141d53e6a798bd48483197412054f7804614faa7ad01914ea0dbc11991bea7af4f5c61954f3983a2f9c9ff8bf6a9e32eb45d28ba1252a372a0fac1f50e75524697c88a0a88301dca20544f97be513ca4854ef8e1a53b2530c5d914c14ece60093b31776348c5d254ed977e348c5d441b3886206caa75c6a90b9a22dc45984371a6a159c2ae94e9a6864062a73c5ff29460aac92e54e5852e4342a71cc6d11560c5c24f54e183aa1bf2a6fc177013902a63bd80a8a9bb316445c54db97860e5c5ca52eb88ae102419492ea8fc705c43f1918aa59322e496480ff18b153662e983351fda447c7e686f30dea35ba8ced19d134d28060348a010d35087e14f821ea9af0e5c5a654d58342068c1b654d3969e2d446918b66a9a31e5c5f654cf8f2e2ff2a66cb411165532e06080f2a9932044a47548b846e0854109948aa7cb0d0c9f254c78686100aa62c4531191530e17683fea9830ca44a94e318cda38c433854bf851e0ff2a5ec6a91b5243ec4598ce316820674a5dd25d203127be00f89ee9e933a944208f48a97310b423284a2a96f008408454b59caa4fb2a59c409072e11faa58cba506522e32a57cba906522e42a56cbcf0da22f4aa55c0af01561c4a6ecc33f1bb140268048b84a9530cf423194a7885a51caa52c24d1f410d3e1a785eaa25b105c8965487904e385aa19c813290d399e36a86d71cce44b448794331181528e2e685fca94310cc11a833706d5527e11a9112a93b25ec487534b8ebe50d49a5801ca44700943ae9222a69721049a5549b91ba097aa4cc8410039525e1e481f7094d52563ae853b14bd524e5d68d23178552465d08d23176d523e29990aea91b14cc0d4807ca87b29243468a42a2ff0d14a1e917f0035522e8c585330fdd52260b88674a3170cdc8c5807ca90f10cc18c8297046a0b32387c1b50e1d51fe1cf8df28ae3) (ReplayFast.packedGroup 6 0x3e442b844f5805a4192055c0ab09e906367c8818c8e67237439947e38fc601f2846c17722fd02b6056908ca39b233ca71417fa39a05fa9c7c3412ac94da61d4952e88532a3c214534f910a4f8a926c337285d3dee00f8f7aa3a70a7c8e951ff813e4932458c8b123fd46d603d91b4a0c31a3c8304ae1866e2b82032c34700c93e9e00f8fa6a5ef01eca0145fb8bf64eea974c1d725d14b9644192f6a58b17649c750478b96411a8c0c8dd23012cd61948b349efb09647be52c1875a53627a4c0771e9141fe3ae907e841f1d3c10752b390364b02947c329269d49569728c7c82f305e486d51a586724a3a70ec75b1c3946763039254a32f17348d250bd866a42f280ac25920293cde3af8f36a0af1aa4a514f5591064da275fc3a9258936762c692b299ff028c8cb461d8c3a415a036c2cb00d91c1e194868d1eaa214a27ac1e10e0e13d2369c6d303c21c322d7c45919fd094e05e9372829b053475f8d9d0b5e094ca37919d0ba60cd4a9695132a8d51be0a68ebf1b3a16bc12980972a4a18dcab190a52b16053475f8d9d0b5e094ca928637012e557c75f814d1b3a025c2d782532a4a18dc85295631056518c3d693c3a73a2f4c5db8b8902422d4a94dcbd3176e2e246f88b528b5f025c46686a32a0e38644598eab18b206740d185af0ce1094e75f814d1b3a025caa8919d25360f1c9e1833504a6436c96484e3115a34d4224946f0a6638c405085b0a5373afc0a68d9d012e4a6caa8d5512aaa4e0c9565555a2b25552aa8d55917314a6e0a68d9d233a0ebc19a903b04a6544c337866d245e14cc69a836ca14b4a6c5d84d9d9b3a429431b95249aef305c5d88bfd1aee2f1a852cebf2b220534467932d214a2eb470b8bc2a14b0534ac888cd1d7e233c996959b214a385caa8559b985e4a1c74d5599875e5652acbc3b92b2b190444b555da45e19ba6cecd9d2b2a55742e9866f0cda48bc1d78335276e34ec7698231098e1d82aaed5951b3a0ebc19a903b0cde19b4444922f098e1d8410a836ea2ab15744104d9d829a56446ce915527870f1c4578c6d2a260cd444b836b06da08cc951c143216545566ce9591029a22bc4679155115e1abc1d78335207622241b68e550211367633b814d2b22233475f8c932b2a416c951932d2ab25574a958d9d0b6e565c9e18bacab2f0ca445f955709aa49e2aaccbb106525562acac14d2b22233446795631d7e5654ac58bb0ab2b4cb494d8e172b271eb45db529b978e115c94d55919d7e0534ab38d2d11260ee49e655678d46541c70c88b305964d1c75595670895563e1e68640aabb55745f4558b8f5a2e8275fc14d1196562c75f558d9196562e87d86a32b193afe0a68c6f2aa6232c75f86a31c3222cc7558ce30346067439d85a91c013afe0a688cb2b16174cac68ebeab17053446588f12b15563635686af18da338c45a82c320d741ac43c558b91961904448506da982261a6fdcd2320da37ea3d1c7a30f521e845bf47a397b61e8c5b75587850e3772abfc8db12cd3946728957e9bf3170c6fc5521aa422f92ac2c63f1dd955f646b8d2caaf718fc6535579976e1ea45b65577979a1ea45b8550388ae540aab8c8e31a59556e47190b8a9e32ea49c28ba527521b445348d5529e107fe9ae8fcb0fdd06b60d681c903fd05360a69535984a46ee61689278f362f7a0a6c14d1e26249a481c8db0c7e240a493d1bb2a6a30744938c20aa6b46ec8a391bb22b1540e20783292a0546eea9a83b5237555063198890a37754d41dc91bb29072eac97ccb6b0f6a2e828ddd535075e4be48dd948315562bcc5998bc114fe2e4c194903d2a05520ea9a83b91b1946ee1da8ba317ce0ebc1dc94828e670c7413c827b042246ec11d84a705921ccaa9ac14d11ae224a9d5cc2d0f2e30da3dfcbad17d2304c5e18b952af22d7a0a6c7bf029a360e8a38c1c9313550445f47bfaa8a0536385898927561efc0a68c1b154e2bbc5978be517522efc22b840f075e2e44a57800b2a060f3c5ad47bf87224ed482d87be829b2624385814d176a2fc45e59333075e2e749508121079e2d9a0a6d3ab0ba626243858d83075e053434693a914de24141c89535170e2e146fd8ac6a75726241c8870b26824eac60d8aa715de2cbc6088be517522efc5fa874308ae16dc1d78b91295e25540c753aba7560ebcab8868d0772002cabe917aaa070e5407687d38fa6063aa49c79b1b4926264c490299822399e6098c458f362f4a4c4c70b2926540c4c48bad185a2fa45e18b95065240a482d8b5e9313540ca49870b13122ed45f88bcb26662e740908c4516cd2626a8185d329261c2c6c1814d112e1a3431b9586829b2e8c54d8b2315c62f9c5dc8b8b0652115c3378155131205344d18809101629bc7338e1eaa071c2ca819340a9271c2c6c1955b2706350ca498bf8aab71c2c6c194932a0554de3cd8bb6aa2f48bc1b6836f256e545aa94c2c700f9524e44b86370ba6524aa81c70b2a51524e19a866f111248bc92b836d276e08d4a81503b866a176c2ec903b2a6e36da917c0cf033604228aac3af245d360e8af8d8311b246bc33b864922aa55dc60d8aef165e30445f28ba9177e5054a768743081e115c70b857d14d2298c41c89e3199e06f4a5783af2afd06f61f38955037a16dc47d51558cee30b4a498a6913c64d045f4957b2ab64554ac1c6371c5d))) (q (q (ReplayFast.packedGroup 6 0x393439b8ac8a7f342ac03e817124994fde9968e068cc7198c20053bba586379a9cfcb3105454e1e19e8386a6bf1ea45e9534f97b21ea45be48ed8bb6379a055c8ed01564fe29a0c1e30e1902ae47680ab299e2fe2055c0ab2a9a1e5c0555283867a389a055c0ab11da222c4c48c17185223f461792ad08a60cf477d8cc70e6e31b440a8533291e431c013405193c624f44c58050a2f322cca2488b4815723b4055916f972a45e45c940ab91da222c4c483d301564a0a8a6c53b2855399e29d87f0815749ec9a893f901562fe4614954f17ad02ae05594ce992f457ca7d48ed9116262447689259196424c35686af23b2338c45a48ed9116262449288ed171a2e446a18e0708a645bc19e8539267e431c0bb8f1d07fd23b649288ed184a2fc49458c2d014602844458989067a55cc33b9255267e49fa476ce41124a453464b856d10aa222c4c483d311da399a99fc539107e1cdc64e809c91db16dc34680ab1786371c53489e3138e23b2055c68d0156350c4d281bf270e282a8a6c925111626245f48be52a4214e441f833d193a1cdc04e90c702ee3c746a383fe924b222c4c489250dfa3ca40e881d503ae3e4283ac3451e0a2cc48a780de9f230cf41c4914d071d02ae055900b15b62c6c6a18e0705c20f8a50bc389071e0ee412d4925911626244928b8d1722350c7038453104e45bc19e9485103e1cdc50b4925924a30945f88c1b18024a2c616888b13120cf4ab9867718fa23f46198ee30e6e2912492c9251c832fe45fb879b179d24967c88925192f2f0493c92771b8e29a46aa94f8924b16dc42a888b131224946098bc3276a371c5348a6313c6271c66188ed9572421c6a184d508b223b2492c855124a2efc20f833d192e305439b8e410cee31f4a1e829f085e101440f817529313b8e46188bf08a6209c40f4e418b6e371c53489e31c822f4a64bc33d1062325c13e879d11822ddc229840502ea1822492c7430da23b8c0558d431c0e114c4139485103e291c19e873681571b4434685b71b8e29a453689e31aaa271c5068925210e16bc38480ab0e193e46445898917c22fa45f29521067a1cdc6a18e0708a6209ca42881f14911cde3ae87369dc73e449fb868d18e616bc7714f919f222efa801c539291250d2771c5b70d1a1b448058ee306560cb44768f9191fa2f12476c6d10d1a16dc6e38a6914da278c6aa8a0d1eb22ae46978ebb1f2223b44ec4ee392a63a6c531941e9cbb3e848ab89ef243a351c1c74d85813e05d433786750ab63c748af86c9080606a4846876f0a7e0094151476f8a760a7c04c47218782236c42f8335245a0e1c390876f273131e60a686cb18f241d445f4c798e1628ee0a686cb14762eb45c2957d285d31beac48bac947728ec0a686cb2afa4e8251dd35f029926264c48c2b269e26245ff8c2b1cba2e6c51d927d183231e4637900298f32fbc2db8c2b18721a341d48e511b0928ee9cf89899cba31e44c48b9514761c2ca8449899dc628ec385814d0d96262451d8fbc9dc705343658b851dc6344c5cc4c79a68231e40a686cb27764cfc5d653bb829a1b2c72e9531170a50bc1d78ba517462ea494a9553176a4e147948ea91a4a043c105938f9ca227b29c3cd5504154d7e36590089ca333a46868e5113e14d1e7488e60a48f079c6b05201a42654b272ed38f0a162fbc6158bb3269e3972801cd13186939765ff8c2b0d9616dc6df8d8593da3972557c3b7248d142e9c7850b155e36145d68743175536167898d849dc3344c6104d858d964cfc365874320052abe9c7850b0d962abc5d6933f1b0a30b46378d829b0b236c5f48bf90b6e2eb41948953130e10544818b5f01da36141ab4aafab124e3c28586cb1e262aba399c3cb0e66466a557cf87277616dc194895d12fe4ffc70f8bb68e0f2f046e18b5c8a174e3c36587071dc22eb42858aaf267d142e7708bf917d2304c5d6887b0d964d7c6168ac110a629a45eb89e31aaa2ae4285860a9dc31d0c63c8aaf17561d0c3658ee09dc73b8c0054ee1984a49dca7c84151dc13b8e46c83cb063a3c4437e81d71dc531e63a1953117552abe04b8c92816f21dc05b88708e0f4e3c365870715ee304c5f48aaf17f22eb42db832918f236fc4aa895d141229a4678868f24024d7c58a8c2ca403025c6378c271c1630a263ccbad0d964cfa383d38f0d961c1c3858c791a262ff263cc70b0d9631e49a38097270d31e6900870b18f2025c9d64c798d9631e2900c70b0d963b3263cc32918f248042788bdea833236485c800a944f006c00f8a268e0f4e3c3658707283250be6898bb0a8334e3c38394189433006c00f801d1431506636593a0944f00745244707ab124e3c38386cb144e56349cb540388120ca46e18a7116954f8e1618874a68f2ec49c294188e0f226c1a394f10d964d1c9dd85b70e0e3ec29ddce1f17754d1e3658f8698f30ca42db870718f22c82279c5c109e62c826cad3471b294e3e0a68c23029a30ac3cd8bdca69f1d0c611468f81de1a3c2f44571808615c227ac5b909e9244641a8910a147348485151cd8d4647320bfc02102fd40ee2e9903aa5cb00849c752cf868a4d3a92fc6f5259d47fe380805ea2ff075c8ff48b191623c8a85ec75d25c9411e1e190468caf16e432b507f8a7641fa21ac43521794196468925f1d5e478258acf91162901461ca80508ae3) (ReplayFast.packedGroup 6 0x42743da93b090bb3dec234884d10ba4f1439b875d0a7626ac64b8e4b15f701e403b882495672acc57d8b3b18cd3b3e5558af31666319a733c04b008e18aa509c0271426230272ec3cb197522c6050809f02ea0264a1582a30ab6506a057c05108c602bc19e83b501563f349c385d31bce086c12d82e505d6101476884a511b2397229ac8cf116210c2057c0ab00a20ed46bf812908c621349c3833d1f9a174c05791511bb23e8456c853509f619d43368171239a1b242b085650ad2164c53086c311b2424271fc123077638147e64e0988e24e626c1c313049a09e23dfc68d29a6079ca77465b985a1e6c61240518cb601440a686cb272e02ac028814d0de61bd43df85d32a591efe66c861924d9196e32d80512736053232dc0ab00a2053437a86f31cba196c7048051254202ac02a8d830f7e558c9c4917b2ada1a3496d4e098dea1bcc1dc8e67112d196e465880f21f622d4636865b057a3d243f784711f42455c9fa4d838c6e49fa03ac68d00e93606a6184029a17101c6854a2590f221bc174831e80a302ac0288a250ba60cdc71f83af22364edc714922f1b0528965128e5d124a01446c08e091c834eac5e14e0980a250347048b9526ba2e22704d029047e2d7c5a987a916953606abb8be8847f1a3411f4c5b9706311e3da8bde944b02ac0288e3e924f1fe45cb47838252455a30dc8a311424f5c3fc927680eb507c431807517810e0e8208bc086670d0c1c1423f9b02371a057c3b922a23b3c8fe40519cba4c6c0558e4100a60ee48a8833d10aa174c30390b9224e382444b87411caa186c767862b025250dc2b6805121ae088411a823127f2011c03c85430a56169ca1f81090b2619dc1b6882710ce101c13c823f015e2fa460e8bd7185a309c26a87f90dfe311c3ba40af8c92249c4518d0d14461e0c45f88c1015e010c0e08b2f177e116447d40af917e1b5c4608927267e228c5348a6d144a28343c193ab008611640f38713015e143c62d40518156449c72e83b9112e382472a861b0ba63b3c315810f263639040288be918262f0c5af8b95185a00d489a803680a301441994ecf87724544900405181563974704931b1c8209747678051275754dc5e04051924e1a3499f805100ea29a44f1803526bb1e6c5c94075913e371ca0f87f9172501463468adf163e2a5c5c48bd500a201d299fcb530f362d72493c92718494c6e46590b89c830ee419e8d571c814b069e18ba0a4bf497c658527fa582048c1dd92e5021549b6679925f9ade349292dd3ad029945a600592f89ccf1864a52838b071a221419f834108e20bb417a8e6701351e8e3d18c2916f61eec5eb51478cea45a43374e5d9cba55148a352018de61bd430c8fa12505186e30d90d309864a0c124809c8b6719b42c986ad0b6547f637986f5003a497a8a8c33d08da45428e5c8b90ad647628e3cbc72b262f028b3c46d08de3dea11ec2c70479416e164823c9f7b0b2c2284d578246355a75dc56709cd390631b905b1f9a11b492f4e3f867a416c09183bb1f9a1bcc21790b29c130cf489383b90e6e1d7c6fa884d02ee049c2378d1d1c0b35bc1c54df5808e01241c54c458c6e174c82d8123224e1bcc86986268cc7198c99241fb894a127c0d181fa815702ac72047038e06228a199cc45182102ae055870b06652626a938e068b5f47f44584333866638121f7cc11182e1eb45e943338156025c9a8918b1116262493d847307a6118c19e83b51afe529c08785430d1a1b4410589ed1aaa33a46868a0b1d4234bc6fa88a326ce1c347038d43238e06dc1708460815739041f7920101563824aa983ef0b6e472c42a8c931116262419b83d3075e38fc1d78fbd066615c63ce8b7686673ef42db8c93068e15c42d7868d22ce227c7288a6913da278c75d8d2f1572388426880e1017e29d41018332a3970fbc8e59201aa422fa28e5c5b71c1202ac1e2955307de324c8e58e3f982630b49da8e5113da082c71f8d42a3970fbc7de8c4501560fbc70488552aa60f142b885af16321dfc70345afa5163a6c61945719f7a15c460a87f9183515c67de85b71926472c3fc880910161a343688bc51566394463989ed141216bc2b8860aa3974a2c93f4fbd98224a447034e5d9842550c60e4e0987de38169fb927a9b070da42014851a65a231a1f7c88b131202ac42883ef15930cdc3af829f159249b441f801d02ea100ca6490aa87df02ac9ae88832a5a4d7405588510eba220c4458989066e360c1f7846d24010fbe70291cb078a1d7419b801b24aa14e4704928d24ae01b49b087ed07de3492704ce05003605dc44185390cea160c8e583c50eba0cdc70490d106da1f849b0887304d632c2704ce05003605dc29c86750b0649548e5833706d201b406f925b10e60fbc13591069c0b11bc0928d249b074cfc04d80991cb935162db8d449593210414e926c90a3222c4c480ab10a2220c3ae875f0fc6462c7de8d828fc710dc3f194e515911f8e6368deb102a1f8a428c88b131202ac19b935d2636238c70488512a7e4d443f9888b13120cdc94683c5080e0dbc070927b1c0a462e9d58c249c13222c4c480ab26ba49ec14f82310466522c8c5855d1c12327298dc29f00420cdc21b90b7234a100c0b88c59275e4c6ca45535d91162624a1780aaa62b49c403e49ab8bb214ec4d593cf26ba4c54272542f866e)) (q (ReplayFast.packedGroup 6 0x31f457285b114263d549708f7b086220742718c45043210b42b585850b021e327bdc58b0b0e3872646c4bf05e516ce024804b0f2110c6467843087e702ac1f985d3191a16cca428c9709ca19847bd8f0d200141de1a192849ef702ac1f985d30b66521433084e5191a325c7bd9001a25e457c970923f0992156c364900128260a8a7bdd4850ba6217454e8947803e007473345b381560fcc64685d30d5a47647bd85010c56251c33085b29ef71ab42e991270eae3a043304c8d8ba631f46f386618eb21d6c73343f381560fcc33088850eb21d6c04e8177290a31f45988c6c8cc30fcc0558c8d0cc616cca428f7b09fa012c96792850cc20ffc2028f1d042e441a7bdc5b30156521405180a11ef61764a1884e509913dee04e8c9b1b4516ce0558663014602843568c6d09ce508c4448343068a4b3ca8884fd286216ca331cf0d0cc6325a646c3f3191a3d5605180a10bb250c43364c8d81560fcc63e809d144f095c6224a1398fa211c86d881f01390fce05583f3290a283c3354721a90a217454e801f003a012c7e0466b87e616c464b94850cd61c849fe85028e4302ac9fe92cf25c222247bd8661191a213a335d4850156217454e801f144d0bce3c8878d05e6213a2d8c5b10a0612fc2ec866c8b6316c41f99077103a52149fe80ab259e4b8427188891ef6213c50987211eaa05c433583fd0ad654a283bd4850156217486d8a26a0b7207c424801c9f8348ec9b14a278a064d8c424801d144e28644f7921d22964ec4013868d22f90fce05583f31f231d5c57286ad1d02283a572c0ab18fa283a1f9cae507e529865f6882917d509563c78255042e4fbc8e143f381560fcc63e8a610b62379c44385d90a06138c9708f7b109e284c3908f550cd6472c85b905a9ef71e549b1821727dd331e12b8e1d1d460e1c42783bb20ed198e35691d918da1abc62c82970cc50fce1f98887198e205429988b927e619c21f9c88928e20fcc40b88b89e930ee47904a61815629843ab8a0f1d021ab463e4a0f8eb61d640138fc1141d29860558ae514c138665f38bf724f20ada6c9cc5918c5298663e8a610bb219b433784bf02ea36363c891430f1929862818c9b14c10fee47183fa9b13162c2c3878c988b1e3c2c7879095cb31b4a118de694c3140c02487908e6706643994823aa462f5a399d15715c9197646b958483330ee48a8414d80f61a848f740ab80a202ac319885f00a202ac374814d0cba1ba42e9917121fa19d446b8633224e311486981990b521cf232ec65d265e02ac02886e9029a174c8b890fd0cea05dc3d1833d224e0ee46ec84c31be9197602880ab0dd205342e981f91e91142e1a28d888157014444580ab0a15123e2d486eb10ee0c6c247930d0e7514266c6850917a91696a048c1e8157169438580aa8ac71bac37689aa842b235c399958500a502ae2d2805111ae386405582148a1355ac60e42158ac6169402888d7042a0bbc17a82f314c1085610a9117042a169402888d70a121c7444845098ac6028c28485a500a2425446b887710de0b8c187865d1b26208c7de855d0ace0ff48688885110e0d0ca26465d90223a94273817124ca1972530c33d1f560e3c00c8404842b158c2d2821500a1197640f8a610135085604f909511ae0cf47d5846d290a04ac1c782eb05ca0ff4202887102e23ef2055c33700a23eaca9c83af2076446c6f382150155158e0288e190ac61bac376865c8ac7169402888d71a5a169402890951c323dec46b85631f22114c4d585a9197e489a848c7b517053e462b1833d11ae5214095838f1f22096c7d08171043216a47de8451058621e27bdc5a500a23a9e46b8faa9cab0c7c15c82c307f938662d2805118f3235c85c4a3ba61a50fa509c721287619ba390cc7d05320a3ca1f809a8c3b1874962465d943244f43d4909c8b4b014444585a50a17142c0a68a3b0dd61bb43908c78861b0c34a5c45a580a216943758a130cba4c3419e91671661284e2d286cb14264e42572c33d07724a0c6b7838894270cf402885a50dd61cdc8b38a130cd21d7c7534a1380a2169437686eb067a379c72687370cce284a395c05304f516960288f130b491b0e5af8b630f2e2d72304d30d23dd16960288ae51ef61b0c30485d90bb64f1499785db0e5619ac33085a48e570cf42028299042e3e4488493868b4b176428385db11060cf433881711caa4ca42d2807d05260ff416393e504921e8a304cf7b265e379c7bd94b50d860cf45728609278a087410d8405071e38649c3460980a2130c26386750cda1e8c1dc860907124ca400c872b1f553dee19e805103f21cdc7a488830bb64f1414f8f7b08a6459c29c9041997e1fc27bdc5db278a220c02893db1daa05c433593d11f7a0ebcabd903a9e930cf439b8333278a05dca4286750a72459a72ac88726764db470cc3bb00312cee0db848094272cec229842f14252cee9ed804726d92b9602881f90ac521763b78175290a4f6c04c476f813e02848a6456382ea027c19e846f1f221014598948507fe047c986943f279202643b7821728c2441c03c845083f323343518e1922f210c421d91d90ac6322439d873527a618fc0fc41fb81423612057cae526a902ae53a88891caa4832028c0510e1602bc92d8051012e02ac057814d0dea1bcc1da885d11b2397480689ab062a11a40fd49ab9432) (ReplayFast.packedGroup 6 0x7f40d081a50bfd0bde2e68d6c85230a4418582f69b0b18f48914d6da68617fa663cad50fda2b5486187f0991b18f47764c4fa7722eb200ac01520ad2b962e686a929d622dc00a90250c05291619d88888b2f21242cb4a3b84a20ee48a28ec6942b2334ab3492597422ec43dd8b6a91db362425f8d8c8e4b483453a4583912e1c7c449450b90921fc2247c04b0092026c2d987930eae213a0fccb71179a1ed45f3414da9aa07f2086c0ab029a07e43ac875b0eae04340ba81d70cd50436086870b091e043449280ab03f21d5c3ad8759110a053428586f31c7e160c00d846d2329160e3ad8759241e290c0248a490136291c5228a15196208fc289450b8dfa3ca4792858d0b0616440bb92550f261b248af8251063e40ac0368872891f02ac08681f90eb2053437486eb0e66158c281884504b21e4a177c7ad16a5095664490c6821b02ac0fc875b0eb22214441814d05de09543c2858d0096470c37e81770c42185c6c080df112e0d9c0d38e3f0219095605581f90eae1d6c3ac814d04aa164445842ef815607e43ab875b0eb2053437486eb0a06095612a8d6f0a6a1e4a12ac25523861e4c04d82eb0a150956a0882ef0a16026a0fcc25503f2123c0a686ed0dea199a335c09f01320d14364466791b22244ac788928b6336ac00e448f84aa02ac0fc88d9029a0a646c6848f0dfa185c1f0448f853216c400e848e8b63211418a8da11dca1c94a5c4255829a1b2c05581f9053216c41a18dab003a075c6b682548b6302ac0a681f90532249439090dd0b6220f44c683f724de05c433386ed11da16cc29d80c71e3a0cf478246678cc619ac8e145b1815607e439090dd124a05342d8809f0dda05d447685b30cce12fc063915f1e3a0a8c7e94667815605343658de28b630a6433185b10b66006c0fd850a8b630a64011801f1426211417288d707e621da14cc58d0b221e320fcc1f9029a02ac6f388870bb2174c33385b10532027c0eb840527b6085c4278fae8533007414c840505ea289e2818f3894271bf491f8d8c91db07540eb90748e47227c451880325691b269cf84048cd7212414e87f10a1614ec025448f8dda503c00d85b285cb0ba4172878e87e71c74391889083f70bac177878e83f3053405593e71bce095c961414d815607ec0fc814d11061d643ad87570cd6235c3648e5d091e0fcc04d80991355123e04e8843091e5212364c8d7112218cc44987570eb61d6444288830d920fcc281920f009220763c9882720391b2646b81f90146027442185a9290a489c1bc837b250519ae055814d0eae1d6c3ac88830cd60fcc04d8099109e470a335c1fb03f202ac0a6875b0eb2220c04e8177290a31f433a858b0b0e1e4c1bc88930e52225a2c0d56917f905362c080ab144e0532304c50122e116069dd814d83f602ac0a685810b6200946d5801d02ea451c2e985031c3516c605587211bcd160641e898d07ee182451d85d30a050fde14b88130fd505362c085d307ee00940558503029a16c4958809f109e38722d8c5810ba60fdc01280ab0a0605341a1802104221e5429a8cc68b0316041fbc14d015616c46f3421997b620a45ec414d815607ec0fc814d07ee086487585d3004a14ae281878c87ef217482d42198b0205360fd81f901561c840a682190cc652142d9853b003e2124566421981561c843b793ed013107ee05581fb124a0864441875b0eae19840bb8c7d07e619d48af80a30a560fda330c8830cc219aa1f9c17707e631f210cc0ab11da289c05581fb11da0d0c01289250432114c3318467103a174c28186c8941f01e478d48ed815607ec39088ed108636243c6867509fa537a476c1fb124a0864055866308ce05d4229881d0cea0d1404c84bf0d9332fc3c643f78d920a8c0d590d083f707ec1fb888301561d6c3ac809d02ee19d42c3858b11631e4c1288da28b030d0c94280aa87ef0fdc0558a2703f50a4e149840287ef4eec0fdc0ab03f6220c3ab858115ca05dc1f9d5011d0107ee10c81fb068600941f980ab0cc6119c40e85d307ee02ac33181750686114c14f8403197e474a40ed0dd1b0907ee10c80ab03f6119c33145b18bb2176c97041fb87e6086405586630b620bcc0fd87218bb2176c2d941fb82ea02ac86e81fb0cea12fc96745b182ea1dbc04c85db0b61198e6c68d6f192a1e3a2d8c0ab21ba19bc33a8f1d0ab614ec36485b303520d146c0908c87e702ac7c88219015610bc1f9453585ea213a1fbc50305e50fce47685b30bb222242d883f70d5e19d46c98c8c843302ac10c8925290a198c2e986611a3241dc29a83f28cc708644929485015619ac3318843188a1e3427e8257013919ae3ac875b14860124525804b0da235b43c946638e16198a29ac8d9124a521405585350b6617642d8915f1162007c18a8845016d198e05583f3004a0d0c6d5801d02ea101410b912087e72494a4280ab0a6a16cc2ec85b107e612fca158675108a05c43c786c905ca15a42b088728b6319b433781751b1a161625f804a8a6b521442e8721107a3a9489c8ad102e24af468343f3924a457c05587910f1a012442291430bb20a8c0ba90dd1e3a100210cc3f30a6a0864a428581224d086605583f30a6a52142c082190cd6198c2c28c450496368a2c2c58101564b0c97084e509fa313a2c0ca0f015514d629a84e3919e346a10cc3f30156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x381c52145b38c5e29e4a6185b29443173453c8a211f5e16cc75bc339250928862e6862f0eb22c2425b84fd28823adc37e8a21066e4c0275bca790c5e0cd449c85f729e914ae53c88970c5e3adc7728faf1b1214aa7d7c75b1f5e448404e91c29d6f225c3b2957d197a209c56a85cd0c5e0cd4a7a8eb7140a1e1c86e4049875e0cd4a53925514f2533c7d78a2100913ade31793129c072d9c5c18c1b1796380c5ef4939a7924a9c6924049875e529c92a8a79299e3ebc6c7862f0eca37b419a957d197a3d34a698939228a095c02485cf111124e619a83af220e349412b8049021e29d40708eb71272350445f8611104e13a45844eb7a9aa536433e8b6717063adc5e554d9977e2ddc75b8b5aa9ab2d645de8b751d6f0e7c75b54d397ea300433e8bf2a99f0ebca53925514f2363c3178765066a04ac92f838b1086095c02494b989fa2c2292ac3af294e1d940298d8f0c5e0cd433b957d197a488451d91f71b06114c0e9920f08e2495451554a7875e37b419a8d8f0cee55f465e9401294e18dca6494b9147647dca5280d5241d532644185d90e42530e12b8f6ea97350040868335075e363c9db814307163494a5c8259039e11c2a5cd401021a0cd41d786770716349412c8ea90cdd529eabe83af1bda500408683351b1e19dc65e951720765294a538ce10c321bd47be838aa94f55f433b83af066a37b4a00810d197a545c81d866ea55729d4066872499c30cd41d78f291d52441c69282572556008c67054a5a3ee19bc33986190b125382a4cc98d09fe5262a51c8830bb2176c2d9824b1edd291e19b8889250a1d645235499931a1d5c37c8a450095523e53489e329172f94a44cc510bcd52165f386ff17d54d965fa85b717c9367e6008bf726ca2f845e78d9f2765512636d82b6a76b140c90380a328913b2676493b517c151fe5d58bb51bd22ebaa38cc05181e1fe4604546fa09a17aca30cbdf09aa3092a26cbcf09aa4962a24c843244d3b269da8ec8a87f2d5c5fa8e6517750b961728da0a87b2d9c5c18bcb28fe2ed2a1dc0a3063d50de37886330c494dde89a813ca5e3079c05245f38be617e497d4ebda5e21802702c3bb1fde1b640919377067e163475e8e04a29f2cc48a783fe838b068c0e281fca86b18bc8f45431a3b250be7c883fe85270d0c1495423a6a601f2a10cba9174239845d842ff8c5e172c17f8ca0a493172c3009249019a008c65093930c4d507e091810aa82718e47ce4f91868a3e429a0c67f2681503e5f38c050cf23042a00c763181e306c33c8bf0a7fb2e4c6028c110b724fce33c9152a7df22d445984391d5d4fb6473841d121d1d4679f875110194f964ad832b101a1d4c4f847d3883e1f4a8f2c06d23c94f5e33c86cd185231cc5ed53d18eae28ea9e7c89704a247dc0a29214a78b050c8838dbb14e94f0e324863d17b62fb426a867924b127166c4853e89f300144e285b72062182c74f800f09f10c5e13c8277062e08ea9ddc885110e132284cc0f5157935867a6870c8f571eac61a8bef181a30e46118bff100642643668d611db14ee63cb8c0aa76b16e42db8bf28f57306460b87ab18210c46127831104f14ebe1358790a757302c60b807117f94e7e6a0820aa73747cc929807ca73308c41248276a37b04141e3863d237a054a9c4c93d026d42b619b836d215a0414164807ca6ef18c4621536d88e60d1c9d442f795aa0bda9aecbb3166a2e6a9aac6f30c2e0bca0d9c8d50d4606ca80dd01b17dd2bb64098aed10e14b1e00f92c6a4df455c7d0926e93d7058c9b941838362060c4f5533f8f4a2eda99dc7ff1002244a50dc01f0036007450d532f96da0e945a84fff900a3ffa982d305275d4ca625f8502a63305d48a352dba2be53ec91149478036251a851c163040a0faa690cd212632428a968cbe517722e2c67e8b54a59f058c1f552c58eb629d28d9c2bb054541d619a811f20e9183e021803f0c1e2b9a8d0d21d0036007c00e91a12762144c2db91b314354b0e3ad824b188940067f9919518693fce8008ff317b9406e80d8bdc98a32f946288c10a0a3103c82852bd8f622eaa800c7ab20014ac65d092a18f5a2eaa93fc40b18c92c863a28b20a2c3176425f9160a4df144c679909ca4db00fc74f45978eae165a932c68d2751496e5cf94c1170d48ee60987a517a5483680e8bd724031ec460e51d397de2fac5f392d117e147363d88ba0a3971ecc5b851b38e8a53028cacbdb0f6230828bdd42117d93cb645b8f2d116545e60e79151a2a219d28b3c313280131d65d48b4f18ea2e7a8a8c587097e451a8a6cc37173210545d85143a8f234d48d9454b8aa2152c384513998661d14612512f9d5622e2890c7590eb6026a884c31910e5435e2e6866f05564062868cdf913e113ce3a684f2a11b2b5427087ed0abe0b8e1718872a0eb0eb41c4505b863208d413d4e3b8b2a38ea80ec7990f4a2f527e8c31904f60b244394f9589424ddc2524f2d9d863e5206ec0dd1fa254647964ced99da22da800c7b717a93fce3d68c229f5f1d643ad80989f230d0c7f94ca383de328a7aacc3118461fe461c4f398f621ecc5b74f2583ca120278ec33725da10cc15d84029e37079c5ae4ee5897e2c22740c7591111364e19f92849adb094490a430397962e0c6128bb5173a0c0c11484090652358a52ac39316950c2e2e68a54834b) (q (ReplayFast.packedGroup 6 0x49ba685cdad0fd1334e84a89f898f7007c00e801b1186350c3c086cb157f48744fa85d31ccd292e1e281bc885302dc2149226948718840ea8d8c946f4084510cb89176e177c3808b53258204345e885b913cb19e43679152938333144d0c3350782441c4b2887b84ae4aaa3e5c4d109eb13d445f414d878e0cd42cc8fcd039205323dfc335243648cc51d476998161d463d68bd08cc31e6c5e8465796ea1eec5e8459ba3a217fa2c2c06d03561d742b284b9283a01f22a9c3bd294102fe6868ce90b72414c44f85e7056a06442a9890f11f201a449789c1146e166c05f80f1069a16143a889f0817f003c05f876909b5166e67485b90bce154c4ee84d5099a20342c280f1017e02f44f887cb0cad161667485e70aa6421c9f288e68a571b6c68944838c723de2214c5ad00f60c7a205c0770d890dbe1d781bc855f198438641bd809255f465e8ded0a5610a42c281bd055e3d344628cd50d9e2d645de8a21174d0abe3df8dbb197a01246f6852b0b0a55f444b8429037a3354029887b0ba621545218c2528c244e4619942917962d9c0f38bb526662f7c5838abf168e1b5436b88351212312c4c0836f19a617bc2cd89e513d231ec4a189051c06097415784830563103493f42af860a0ac4157877486df0f545e58b6703ce2ed49998b07157e2d1c32480e101ca03ac0b1840b0bce555c4f48327120a545c1b6836f080e0b1c8d794a52879102e4e7887f0b76417c14383ed13422834389859b18ca1494205908e948737b42c287bf1b7632f4024852b2afa10a40de8cd500a621ec74e8a69143e278c5218bc1176e2f1426a8ceb0e8a1fe407087750f6a367c1108b6d104e495c1b791731a15290e6f6852b197a01242c287bf1b763a7453489e32afa10a40de8cd500a621ec5218b4f17422eac0f38ceb01c2292c6cf4dbb8ba652626cfc8c1066a114c6928ec7220e36ec9554a4b904e22f4525840706da221419c8d0b86764942525c8a314de2414241848105f20e7c6d98b6a948737b42c28cbd2afa01242958429037a1b5436b87bf19aa014c43d86491a46115c2078a6914c629b44f18ccf141a52ac5108acb16ba2d4c26a85e70bde385c43f85bd07ce40b41f24a219bda14ac0248d2314de241453489e3081e115c65e85852afa10a40de8cd500a621ec0f38e8d09060be419a8db316de2de46758e1701c2209c53a92c504ae1e3a43dcbb917e22e8c5aa8d2308ae103c6fd81e714de0e7c4828b71090609448c247bf997a55f40248ded0a5610a42c281bd284a16146f6957d08524a2c65e80490a5606f41a38a21025a49e436b86d50da252b45938ae717764ecc5d28d9f09aa29a45318457081e21fc2de89e3199e385c1f383e50bde061416d8f5a837b2efc60d94ed175229a4531840f13c6333c3df864913c6115c5f28b2f15de522c43d887f1c2e1dec1f282db03791efe5f28c030b72522a2c2c4290a5637b444b80492afa0cdc0868f4d1fea1efc60d858517c91efe3df88c5113e29a450f89e30d9e2f8c5e88c05181233ac26a874501c21dd4110836e918b1b3c60747bf8d9e51c2214cded0a56225c024957d197a290c2148be517722fc45f08cd516aa079c3868a091a1a348ca428ff5174510a65218ded0a560124abe8cbd149610a45df8bf50b0a387c5d44585aafa30442958897009204347fa8c03182a16e4a4786fe885332f4abe80491bda14ac5218a4b068e342c67489e3141229a4750870d0e12227c451854f056a16149d98cd50f7e2b6c5498b150851161665e957d0092225c6f6852b1486292c4f18a6911460ad42038ce914124d9c4ef89b9066e04341b6858519aa3fd4a3886610b72194429086ff0f8e2bcc5558bc1151a23127fac98d0eae185486e4661aa362f122c2c9e314d233a45048bf7287e53f437b80ff01ea2fec33085849a1732f4024852b1486342c5fb8ff5021a51327facbbb1cdb387c5d24d0b997a55f40248ded0a56290c5258cd51cda3fd419b810d210613545e08b5d1a163012841cbb716a62f44685c1e7209a1c340708a091a160db27facff509aa2edc5a99247289d3fd65e08b5d248e4bd2736ccd50bde03844618453066a34947639107109a36ec3924a4b98362f2c6008cd516ce51840f3870d1416278c2f38e1f0b722ed40868c0e948737b429580492afa290c60d8bf117be518471b89df19d235045048e6d056d290e65e957d0092225c2958a431496350c22983351a4a3b1c9e2460f934a181c15b8ab90c1e3fd427c4c51a25227b22c2c98d107a3cdc2c28f349497181c5538aef165e2efc6088be526ca314470f8e371752277c4f1810d1372330c5348c031186194444f88a90a922a32521c607144314ac44b957d0c8114ae295876500a6225c31788931bda0124abe8cbd066a488451d825123ee114c44187570eb209e400c88670f2636748a88f4d1442350ca1f8bfb141234345214a2197ea34dc601452baafa14ac8418b768a57225c317852b12732fdc5b987b5179d14ae65e852b178216ce8428b6c8a5732f4abe8049112e1d94317852b1e9a16cc38681e716ba2d4c3da8b4a8b670cd4505893d1aaa230c22991071a4a095c0878a750b420384a6a452b912e1d94abe852b1442209c42188450b66009400f83351271290e5fb86ff180124e653c862f14ea17dc49c45b394f218bc2d9875b1496) (ReplayFast.packedGroup 6 0xf261e48cc88fbb18cc7ce46c1916e1ae477e4605868e10241aa8605280650120a0cbbd02822dd2302c70717cd0afe21b8337140618140108023057e174407e836d191e223c03d84e10c010afe4f98a03119a232c30287e30d821f742298a0501a6008491782bf0eee28ac303952d19b2251c46186cf13f3302c3a8c7511809251ea498c1090b713545a942bf866e10dc201924d00ee0afa360c85b066e18142eb88890fc6008450188cd13e610dc4a389f9140a038491780f908060afc9268c590eae37ac5af8be91826301c33b81e70b721b3c91842bf80f60afc3608dea940b1f8c30280211406233419b8437191e01ec03b86c1228527e630285d701fa50d49db485b8fc6280c4668f850fb91f8e3028023004204342e68a4718fa431ca3287e316511f763028021066e10dc68280cf25ee323a302ca03119623344f98337086e28646f58605021a0ebc1b5836d021248bc76184031cb21f0c3f087dd053e38a422989f91bce17542608a0504a2286c6038d3710b5286e7a68a1b1cbe34dc6054a1b9cbe2ff2428c3af06d9181650d8a191bd618146c78a031196233c52689f3066e10dc447836b215a014c1098e29102a0a8c17582788c0b280c50d8a191bd6232c4668337086e42dc2018453039e18141b690ad210220542ae85670b9a19b484d86cb1e521bf4a08858d160a37d458488508c0b0cdc20181cf111e212c2e785cd21023f8c302484b8bfa17fc2b3884a943728646f58a03066e10dc03d8077057e42b44f7888f0b9a415c8628888943327cc19b8437148e471450c8eb10576446250cd30504260aec50c8109191d280e21b88b71436280c523c6a90219286e21b88b5116e15a419b802114323bf403e8ae1019e46d250cc0770352323a501c437116a22dc2b48337238a0afc758807d260a06a41098c8e93e70cdc21b83c7212e0dac1b6810d01fe03d44f782bb00fa27cc45a8569116d27e604e809b013226aa4f9c337086e0f1c1b680ff06d6425c08680f513de0aec03e82131bea233466a8f4d1c520664151875d18b24b2429887e9104e27cca628e5893e73b0483a817a93df0cdc21b8a02928f233c4658bc7119a2efc4f789f3177a1b3c4a386771bd627e450c807900ee3b0c08292ed1dc608da50cc8cf119a2efc3679059117d280e8ee90b693f30cdc21b83c5234a4d4c1b690ad01fa041440a8ae102f6027c0e782a3216d27ce21b88cf119a2efc4658bc713de0cdc2e689f3078a0db407e8a0293e7233c4668bbf11962f1c4f785cd13e62eec36889f9111e29e4501ca4725ad27e63548deb0b9a233c03180fd020a291c62c8b1c93e71aa46f583371da6430c84d4947886e233c4668bbf11962f1c36789f3128e25324f9c8cf119a2efc36788cb066e16d44448bc71c2a22fc5e28757209d27be5e0810d17722ef436787a7176d26b64dc9016928f0cdc3e8ca0913ba405a3d3c6790a273984247ccb51cad02567b784c10f2101ce4018ed8803726ac3e8801b213a1ecc9d8404b8d2a1ffc44f40458a96179a013c327071d007e4b2800a803b0b14191401b808a44ec00f801d0036455c7d0804b004d00ee2df86db1ee6182c2588526804f007c00e801b007626b44f989ab0fa2011489d87a71a96009c8a5807304ba49ba039c397031d009e022913b22ae007c00e8fa10036009c025c45308ae02544fc4027803a006c00f8073004e012c7d08cbf1e32286c6cd8cca80e706cc4f780452276007c00e801b091e32fc039448f88ae334a039c1b313de234400f87a714ba24144d587d1008a44ec247913d1ed2286c40790650a260e5c0398f811a6e230c90e86cb128e220c685407391a21a8c45d8871080e01ca247c01d003e006c0258fa1197e1e4a0d9c045091e06ca4fac2b904e9123e24788bd18f5123e8ab8fa126f2230c19e8de0836722fc00f801d00361b2c36886cf157d011602289ef003e007400d8ad908a631ea022c045227a28644d587a50fa1011624792c711ba0c740d9921d003a007c00d804b008a455c7d08d0114063f0413a83bd110608ec4a382c90e3a21e2247c01f003a006c42a89f5091e44f24fac82b003e007400d8dfa8367181c00e801f0036367c6f689f50f4e294c52881b322963434524831d1b5929268ab8fa71142486c55694fe8367007c00e801b157a235455881b31e2a468452447a793561e9c3e84ded803a007c00d8ded1a6d367e89e801f003a006c0228fa11c064b1c18e8d9e9c0720ac6fdc8c11bdb114c56c4dad803e007400d80451f42367e1d88278935726ac6d64ccb999644f2065c3290b7e057c08880e30e72032c4c74d1f8652347a4d5c9ab1b3e217c4f749ab9bda007c00e801b091e26ac90e801d003e006c6cf89ef0c7237b4013913d015614ac7c04d9f803a006c00f8ded004e26ac90e86d127d126ae6fd8633003a007c00d8d9f1bda26ac6fa8887128e1bec24780aa9bf7007c00d801d0096455c31486cb27d637b63858dac99cb235c6724d9f8c5e367a6d6cdad13570ee44d54dbb8d6643ea6d6c01f003a006c6fa833d1c11367e2e58f2e954b1acc2ff4a039dfe1e423d3c88d0f4e367c89d47a78722007c00e801b008a3e84552913d0f3e1e9c9638d0114052a961c8801f003a006c02291571f422a945018d01004e3dc48fb4aa5803e006c55293690a25367e44683a1072e))) (q (q (ReplayFast.packedGroup 6 0x113c986833d16ea3f345758b728a2f07dc18a8b690a2e152400d846b023e128425282c300aa052c0d391f9089d2bae36d85bf0d06414c5348a6313c63554661908720620b8474f4549970607dc5438b0f0b521cfc39d8b6f0c6a18ec36586eb16e62bac5b88b750d06420c4fb8a690ca61944451889f1a6e0b842a481bb08c1420e4f18d550bce1434a24451783ee0c54840801b0b521cec2c891170a2e20648c044438886460a840c1f708d6145c35b881911650c5618a9260a0b32aa454a93ed06b9216e42d8b54a067441c8198cb091ab235445d504f8da22e3219cc33906760262820c0ff20730eb41b640f981f20262816c3c71f31405e36793909feb164437e4fc58c6614ac5f04fc1804a13148d14d738a06481c6b94fa784a23b1c8fb81d3228a48a4907875b0f26049c08d920700a63f4411d82769f430edc9204f9b804a1d6c7b74f859d223fc27c0c83f1082006a7bcc8cd11653dc60e481c7071d3d6e19b84029e7b220c3f5858b0fdd3cd63f587f10aba14f2798c88f0c493cbe2eb85d501313c5e20f90e89e2b220c85583670bfe15943004f0188da40e2670c3af20760afc9db8ce12ab93bfe05080a308e1310662091f69d832f1c75dce1f17613a565058a0913c63434a37913320a5397e1e288e311251f465ed8bd50f2e2f5a38ac7ad18091afe08686770d7e0afc85c88cb115e1c545c58b9917222e3c2dc86cf0fa239a238ac71517a61c5408686bf2172232c60887ad182d342e4ef85e88e2b043433b86bf057e342c85c88cb1cbe1c542f786cf177a302c5ac80ed1d2a28846758c049d2b33a45048d8d17a11c56ac187149ccf30a45eb85131839397e5f2810d17c61afc85c86cf11962fb445f8a6110560cf47334715821a1afc85c88af1196342c15f86771e9a3b2438a8ebb1cbe2ee45f28be31d2a2d5272fcf4d1c1a397c5fa833d1f763c9c9e8806e9cbf3b0472f8bba9d833c9c69b84531d823d248274ec1a2a62d8c1dc8f2110562d7a75dcec9169a2e445c78b871d2b079c38687d1867a1f42746c4531e4139a67308b888e2b1c5408686bf2172232c685833d03323a343e18f4d27211c560868ec90d7e42e47a688af1196342c33b833d03321c547468e69021a1afc85c88cb1816305c5fe93d718413a361e793ce9cd33d346898c13180e2fe45eb87d11fe11c565f68beb0e2a399e9e88be89cbf454c5ab45ef9cb617bc5104e5b96ba4ff45e045ef8bde2e643d38b8e8bdf135472d85ef177a1e9c5e34e5b96c6144c5ac45ef81da079c7e285ee929b37346748a0922a62532706cb8f177a300c8a98b588e2b2f345f18be517c23b247f887151b9538263d08bcc9bdf2f943678be29b1b167c3634d0b821a138c35f45af885a233c2d74d078d5602aa07dc0fb0131334e86d8c7d013133465f28be322f644aa665d0df2199317e9af8c1281cb16e482685e709a603ac0728c5e94fb17646834a45853e531a521c83908ba23024fac67d1cb63b620fac8dd03e908be11789f526ad229e3ac84ff0c461bbc424c6271486188a412c1050d6a17fa3edc2991b19122e4438cd083df1d5c051884721b102760f7848b234a1f6c04e87570aba4664669409d83de122c8d283bd112e259c46d87571b3602742b393d1110e0cec04c84c909fe190204ec48b013a0ef419a836b059220923edc5970eae366c0868721148a222404c8df50a76031c2b4921719951eae3678bd2893b30443678c0483df07bc800848b92ce0d8e245922084d730dc6058bed209a1a0c45341ef877a09ac07a81ef01320ce48f141ef83de09ac260849d06c631da24ec3bd1bdd07be3ab81ef108e1e320f7c7570f1a366c75d88270fb6212400d8757077a07bc1b5888727764c420f7c1ef0eae0ef49d78a7c84d71d5c13581ef093a1e3442388490035127613581ef03ee076c1de809d235a53eca858d9b093a028c27e85010b1a0cd404c8f17191e342c3d5449d8b2e006a135c3bd013a2bec9cd855d06e646b43ab849d04d6311404d449d877a1274a858e0906d9119e233801a9c13114c3ab8337233e41026fdcc0f0db63002179d23f0f1a54441794d79a47e1e546fd8d6e88232ffc7938c0c813b0ef404e8411066a09448a29220882322143ac875b213235e204ec41108820cd490d91130136049c118809d241e17544444411a436488475f80cd0821380e2ed85d9013137ee0eb8e0c9beb1d5c00d88ed1e6137b6442833906764b826d6c8cf12cd367e4148c349b370cd466a85670ad2367c1de8d9b004a08c43ad91151112172c8f34d9f81fa17443014d9b866a33542b3855d01321d642e784c909fa026e91692208133026404d4d0b9fe6465266ac3bd1e7a47cca11409b813a026c00d4cd38fb61e32665c33525e505ae0b58672999309441414c7b97de1a0c6064b1d908a210c00d49519e0218aa28bc8d519ea1282141c7570a2d08362a883e707ca06241068e69002623bc6e589130506254256cc7571e692afe3d78b76957b30943d78b829563302c5fe8b9916c6305c61b86cd03ce29e633e8e94949b05140294a49a68649cc3394a1b875a3f320c6c2e1031928165028bc0832308940068aa906aa06447cd4a19875652847588dea940b1ec45db4a038cda031c38f8a12930b46fca7442e1917e0b8446149478d06114c0dd84a10ca6101c4c28a6d20a5) (ReplayFast.packedGroup 6 0x1aa42e680cb24ba05dc0ba8ad50cda1b2c2ebcf290dfa50442c6939120ee2c2404c45498d52173406585fd0a922b549d6866c8a931aa42e685fd20ee432c9694345985e309c3d08bd884ab17340bb834518fa3c2c79486fd231a1b2200aca47021a005445b863d23b2095457241b1879e224a092c1251e5e221c1dd81b11aae01520d8c6370b96175c1dd941e824b187c09281b117a61524609882b16ee1ed4608482b879618522a4c61f036201d46a98c1683633cbc2e985cb00ea049430f81b117da15244138a6110562fa442d86772802233c7a1485b97c637bc2da8883261e28244ee86510a3232748f6878e8a9337bc45f41b18ba601d44fc85b51e5e174c2e580750a92049430f885b144206c464dcb630f762d2a0d8c6cf0cf203b464c89df13d233a44dc89431412194432994ab0e121c34730856f03622bfc5bf8399009a04e400582e11ec63c22510c6790d9e2d4c64c8ce914122f6c0058e1528423b8c5ec485b8796185436786790bdf399c77088bf0bde20ac5ed46159e5e326c30a88968bdf1b3c33c879b1ccd15265cc8b8f17162e2436787a71725049603a861f0b96174c0928b8f172217bc5c5412580ea187c2e585d31e5e16d442d8a210a9204946c68def077233146ec4d8d8bde13545de8b5901da17ac4f48943120a00dc6f8810f174e092494141259442152409287b516e1049609285ef8cf21b3c2f7485b8c3e01d41f7444f8f762dda072c76321c101d630f85cb1e5e080c2e985b50196500438580e500ea2efc5ad8be51806438c60d40758406032c072940100ea2ee45aa8def1d2e2fc203ac20301960394a00807517962d9c462915280eb080c06580e500ea1b3c5de823f16b101d6065820301ca5004706885b019650044ef89e3137229a432893a924ea14643f990af00e90396a008b1315a62a2c5c38b4d171e2e445c58b89173a1b3c2278a0b1412278c68680e50842228a42dcdcd0bce216c5ae4303860630da30fcd8d1e5e095c4418e1b0f1e187c4138dd31d453666443888314753636319954111ae47a43d14a559b1a2d4452a8b4c9b1b36341cc839516d936365c3839f16d13576a438b849aa71e848ac8bd499b73cbc8928c9a944328845e64cb5996a3632643cb5f180e304c7dc8b9495d72f2c5dc9265177d148629091d4954b1d5c17689592652142a53fcdef1c3d28de194895c942b3d045a548cb9ed619423cfc6b719e918766a984a68c0b006c08f846b1e9d16967088ba0899b2f442dc8bcc892b30142dc8be6888b2dd42dc8b7087e736a435994cd15490b968b4947a841b2f44092c7b516e90476a60953c819704744658891263612546718125116e11148f09093019618cc3cf863715d64b045e640cb9196224c1dd8a371196224c1c88125116e101c8f0931b092a203c08e8ce3088a424c2d282e51d920fcc5558af316662e4c6028be717562fdc1338a7f17aa2f0419480cb0c0a321c48f8987099a333c6a0820d29810fce76483910e8a18745c48bcd17423f0c836940285cb047446588910c824c6c09284952126203c50a80ab05ca158c1f982e71b4128de08e88cb11260e44448931b092a338c09288b7088a101c8f09093273a40f44788a370c66187630e87b5197f2dac1948b688c3b1ed45a58b7116e6404c5b442e5919623c408e931b092a338c09288b7033a424c40c880f142a1bb4055856307e61bac30e82e50ce61d6429f4a37a07a4e743208a370f3d28ae3ac88ec823b232c448889307224c6c24a8ce3024a22dc222840723c2424c0c0880f297a18bc31c863d14563d349ce903d1aa254ec9988745273a16fc08e8b8716da2e7c11494c119b5047622b845b170a2c5c56b8a8f16d62ea45a78cbf1366282c7938a571fb6242408e4d51977a115c5d34cdb930e278265fc98b0452278497c40df81be02624a3cb1d1aba006a092c8cb11260ee409285088a93127472d8be6824b1254407881b00da338c0cf88cb112632fc4788cdb0a9222447588d99128e1902023c125008d251e40d8eb1101e36644658946997f0cf41ff846f080640ac1bc8b1d043a1e3a4a3c79f128e2baeab18a378f6a2db45b48b6b169655845b84947946e2f323cfc60716ee2f4c3da8da68e7b41cc5b44549919634b228bc3c506d912865fc86db180d099e1338c04892b232c45988b50356224424a807d058621e4393906a892b232c44981ab00f655bc35b86bb0ac2125451286bf1c4a112a227cb911cca2e1a221c1f711ba129a190c321089e3d4c231839116d20e745a5833d1aa2128422193bf1b620e1c00d8b1d04ae52e473544a182360e22244cb7d0ff22de2227c00b16d5110e7ec8b7a86432da47a98391073a0c8446e8d5086432d2c0fb8b690886113c25284a105860c842278b7f011a2dac19e93bf0f3e2dea227c463011a2daa221cb4b03ee0c5428b84430c7646a418d84a7094a01b4235801b0b524fec39e4443969607dc28b8443089e2dc2221c4431d5d113e5a581f7062a152400d85a90a2e113c25084a708a60c6c9868b751a6e230c5b986cb230d113e5a581f7062a152400d85a90a2e01b42278453091232fc954444f8356101c5c18b4b03ee2da45878acf094a0b0c986844f16ea0cf42dc8fcd16e62bac36d89471a6d15265a5851703ee2da45878acf035e11ac84084a1094a2e0c20381ab0586)) (q (ReplayFast.packedGroup 6 0x101c1b58b94826b387c5d68c53118629a42298d5507720cf409a44eb8c5e3362248c3b90921139623a87ad1839124600a80cd09220f3c1b992ba892334c406643cf8c5e3f1c44b83cb11c50dce0668015220247a431c8053049e292c71283c50676238a1b1c8851cee0d8219dcdb30922488212ac25104a90c5e7038bf684ab3e6c18b424f819a08f688091e900a618bc11e423b963a1e4a119c3b90465042613c82771f360c6411d40cd819a018c1e780ab021a0954127833b1afa11c4084424f8146093c3c787930eb2560c2814345879e3e6212ac0cd00c602ac0868255108a2c7419dc3cf04a2366408f8fa118823aa48bc4255819a018c1e7801511260356abd88e2819b018cac180631cba02ac48180cd110a0d8408d9236819b02ac08682511f36033406a8c451426094406a879122c23dba031c0ab00c609542e982f387720b166c9805304671d541198db284ab018c0558053047b0ee412887551b663e6c119c2c1047504264428ec681ab0d0451d40cd9afa028404f884e80c702ac5258cd9019a0d84119806326aa1902031c0cd00c602ac12a8671242e08f42ec867480c702ac525806301aa01e4084823c84ab02ac066922f047a1764012823306c23364525801509ca0bcc320423d949637b41a2809884670f140558cd91c4a292c38f87290c66014ca519173013219b406ac52f00c503361e28cd91c4a043400a85db0676033438f872911b6545c33740cd81560354010833b0466323c066921a846700540558a4b1c4a0d8c47140d5878a02ac66c8e251496043400a823501aa0cec94682c30e55035611a807700f636dc08480632736392c39488e2802b005406a8c6d047a0b142238233046a0f1494683730676485a119c23d002a035416286a32b3213ac00a80d518da0b14223823304aa08f4055810d075e0cd49db8d930e4a213491780231dfe451a275c01501aa31b41628447046608f405586f50de6006c1d78259234e0cd46c98724858b095406a86a3047a032c00a810d2ac64294162861f17450b162eb825501aa1a8c11e80cb002a0434ab190a50cee0b1430f917b16aa2f9496884eb0d8d187e3d692c08baf032c12a91c6858b115c8e34255847a035435686a318da505c4678cf5058a09541e080d50d46233c00a8d1b05cb04341724255894e127c0e48ef8847b337411e4107979e041c5fb4233910e17642ed93050466026211ec0d50d46032c00a810d11fe4cf46bb91c7047a54cc5d5423d90521eb4a9541078f5a2ff206ac107002a035447f83bb019602ac0868883110e17642ed809904ae0e2c1c3811f047a3dec77f93e7119e365c695423d8a0614d49b1410781aa0054055810d1b2608f44448335020d08f61dd88850eb20d8408d838907164ba417889a908e1041e00a80ab1b2603541dd810d1c9a26a44498897020e19b414c8a02820f032c12a806281b73c6499e40d5802a032c055810719ba08f446680db004637b42ed8023004204341d7856325560354a528cd88ac7349465892e91905036e11e88cd020e176c0658015015604342b18673018e036c06a85d71efa389c9e645d78c8247a49e6456399ba08f44668015021a041c01180cb01560954a8e853f0b0e4f34164c2510f2509562ae912e847b032c00a810719ba04347968e250bb622cc45b82cb22aa4d0c9db410781960054055810d020e0d8412a9417119e346c76188b71ae2392c11e8ed31112176404c82c90c820f82164c8890bb23b4c6ca85630dd63cec5134255819600540558361020e043412a8f2d119a0b2476188b9033a19c433985d30bb23ca404c94111cf64f32164c015021a032c12a8f2d119a02ac1b0810705924f321b0c7590eb60262164c0cb002a02ac0868e4b1da6222416487212586092c7374255820e032c00a80ab021a15240848e4b04aa0d141b0454980f23b0ca3c4255820e0054055810d1c9609541b0c0990bb23a0212ac0150156041c0868e4b0eb63b4c9e482552a0e1bac376925e84ab0054055810d1c961d6c12a42c9813e3ca4718410781960054055810d020e22e4a0b806300f214bc7558109013237b41648345878a30f2164c0cb002a02ac031852f01321d6c0838f7911720434a0b8eab1bda09567698ce0820f032c00a80ab0aba018e0318ee51f5e2712031c58b109e547404f912111d9005635485cd002a018c80f9343068a22e42ae90570c7a032c16482ab04aa041a164c0cb00c6005435483451172173480f93430aba20841648dfe868b018c82b863d0d52173400a901f2686322c84d88cf019622b41a2946528f20d8429788890132086c81943458d5217349a182ab020e3aac12acf0b29ed03760d382c706d2112a031c0150d5249742e680cb15aa031c33680dd0d52173400a85fb00c62b543368c8b119a38f406386fd119e3bfc92e863d0032223c7da8298802b330400a88cd0a921f8c2e680cb0c3e18bc12a834510c2379a2a4c015119a1f8c35485cd0196152442d861f0c5e09549438107203e497456a81750bae19b242dc6a90b9a18f42fe806301ee27e4702885a93f315240658015119a173494389f920ee4e424fcc6a90b9a18f42fe806301ee216e99580988c3f1aa42e694e68a93005446687e30d52032c2a4862f0c7a187c80f810704ab1aa40108254820f041c81295188c3f00542a4862f119a) (ReplayFast.packedGroup 6 0x1f8c86d853b053233ea546c8550c122e8c546860917462ea4239885518de014c9e59435174a0ee46b68e0b0b2e2eba547ccd912492a3688089248c13177c3048701270a032c9588bb0932318cc6c7460998de2ea4304957d0cee264466c83c51c4a18fc38f88cd00a62ed48b98683174e1244701875721b60ce4444499197521824abe8924928317ac89a81388d2b18fc4a04609975231bc34a8ba50c661f742ea8125176a1a0c5d386e913221824637924f024e04a43ad85b11476249234ac6951e262e7a34acd770c7e1a545da88cd11260ee4a414695969e2e141ca8053174216dc5478b1715ae1a5c34a8d7114d2063c6298af51af22a3448b890f0dc6330c69f8a35117e277c4848d2909aa20326bcca89175535c65c28c6f131635c42ebc5d7144135de7ce8bb50d2a217cabd8f9d173e2ed45c28a8f162e2b5c5a78395112e22441dc88d71ae22ec4534818f1a7e2ba45464d71970a262c8b18a20821718dc0854d578e162ec2630c12705fd2ce61ca8c53247a2ce422c8c66934f19f43668c611521046e08d91e5134d354e85c85088a0b184c3178a47024e328437985049a57279c5d34ce18c7a1aa417b9056993b36140554c8b8d9e2182641cba1170a2ed4629824f0f5a2ec2127cba10f622ecc1278c83174d093e664824e990729a43d88bb314da28344f1867d1cae2e8c88092f1169d31f6029823298db2ea45d08bb517561d5c5d787f9290631b45c28c5314d229b44f18a0d239a2ecc1b98ba70d9a19f43868e5703ce2e8c8808b4e98db2e845d58a4b0f622eca631c1f7076612922bec57d05aa246a075c69701d633da61ed0f10096243c546890911812bd622d8eb895cb1b5c0db870c95b31b5c86a40bf99d202fc8264359865a039c1ac4ad18eb21d6c9b04167808e059c06f430d8d6246a438c871b06192b1631a8fec9563095c542c0fd1111293e9bb85e881533f84054410b8682042a524c0251be92106420908c948f493c9a249519e5e25424c2c5cd1309289e4438a48813b292c04e4a21872a3c5a50dc5d32991284e2e994a294070cfc6ab466b82e619aa4fccf2f269927ce19a9040914f20f456c45af8b5e10c22eac5d5114d27be2e6903a9397318c7c845d1867a3c020bdc3351435025e04b801481fb173c0bd409981fa02620b6c16d0131059e0b3809882e705cc04c4127824e026207bc0f7013103d607a809882ef05dc04c40d181a20262069c0d3013105ee2e88098819f033c04c40d981b2026205cc0b90131008e011817a804300840bd412b804204aa415c3410f7e20ac17949a996aa2d648298b66934b437c829490b8cc6213a47fc63323d123b631c91e890c322fc9d092de90b7198c5b1482196a62d6c4108f66909f2ac45e3484d95ea3a3c04c483196ee1b3c5ba482196b61b3c5ac46578cae302a3f1ce4d0c2602623c8c84d1bb202620b7c16f01310f6e2db83db11191c962db8cc28e4316dc4e5888c857706a475886a901fa0aec4f746c7910a0e2c10d90b28cc703546148bdb19822fb40558c0b194e18dc31f8bfd182e13c454286790d9a27b46aa8ce9141638dc288c5110e11042e09183bb00aa4b940a6810a8c43040c97e4361823610e44858eb11165046e45b86bd1df9035647886210d8e035456288e281ab188436391010c7a0d0494380d513be350447888cf178e387c5d883bb067a0154331810f02364eac1b085cd1bcd1b1e1a08621250e305c06a8ce91412277c4dc8d4113c623c45fe812d167e2bfc5f6929904161b1c5cc8721186e233c5e38bdb1c3e13bc5d8810d181619e40f682e10da6428474f47219a82082c5348ea10d1a350c1708cc31b8e1c82363c621182e0d045fe80d513be35045f6820b25324a1c6748a0913c623c40968aff17b613bc3638c3711c64f847508d4305c211cc390c70d037e293a363c3410c424a1c363462181aa278c47888db119a30dc660902d17da2f1c5348b9918a6107c3f99053181604345d88b010eae4baa06ac0d517320f1c7cc862118411b1e47888cf13e63b02310c8f10d8e0d0406a8c170c422fb49438bdb17fa13549e18e3718164f8408688cf1d811b1e06a9123173118866c28b9881ab03541e6876511e203544678c370682236c60b8bfd17da2ae4aa48c2081ab30841a388f106822ff43108bed0c7a44049c680d5186e233460b83bb067a0154331811b241e379c2e786c70b9a302a363cf27104e2b446a182571ce9198e1c48151029e543408081fc81ab23c444d80d48c4355241a08bfd0b6e177c5e388f10bce188461b88cd182e4a1c33c8c0b021a3aea310c5df068e23c444d868311c6302c31f810d1c5e4e3230fc6d10d1a2ae467489e3141229a446182e113b6228c4d28460848b09141aa45db831e107c78343418776048c1a0888719be3cba1a0c3bb0c6e3fb462185010bb6075c1a088851c7d176e42685da868318dc62185011fda075c71f8c95067e0d046bc45dba47e188475145d983ae198a2ebc2210ea914360818374826b12441b98831026a31e4609413586e620c424880cd1cba2f0c09a943517f104d61b9801525964a4441880cd104644041b986d10ff2387c5d68607192603342e68b5f03ce52d41dc833d0a1a04d45ca94a1206646fc12493f9013214bc9e48e2a8a1b1fe4287850d0e22282c5048a1f1a1a1dd46f48c530442)))) (q (q (q (ReplayFast.packedGroup 6 0x9446c2431f8eb21d6c442888316021fcc44d8127063e1e241c5838f0722340437881cf25f618948a880e10c5a51c444ec6950b721a0c67b431f8f2609644a842b9a7b2226c7aa831f1602210c051888d15ea2acc6be8c450f1a122412b84fd113a493c15c4ab3a7b2226c7aa831f111a29744828a511a820be405188850eb61d64559848905722272559c7590eb622144418b011086226c12887930b1a2acc087938b0b424544a384ab384a2486c1c7892708a640ba18fcb011086226c0a183a3072e4b0c6be8b61124e1d64397921a85730c7c16182b91caa100c22981771a6e51c244eca531a1a3a742aa889d14ba24149ec889b28fe387c22b86e321ee11fc17d8ab29b1b2c746b787929a032c748c4801a8c8716fc33e8edf0c15155e08685cd228d0b7644d814307222c045b08053074634049ec41c791162c0446088bf08a61b2c1339279038e40f47fc88dd03e62de41e483b104a2014c68041c7867a05d459886c905ba4c3475193d31c02047c0e385570c8536163de84889af340749004c278dea1bcc00d47f9983a1fe46134063a3fe226c6c2814d00c64f646bc9471286a0332031c89b1b0a053458087f3063a236480688791f8e165434a80630d1a51c43678ac09af3560c6bc839516c136163808c7d16021fcc45f8e1f104e4f6446c90ba9af3560c5b08f8b286a1a526bbc4890c0e35dcabe8ce51d4e249c34a8b61092a1ed43ff4d7786de002a6abc04d149d34ae7038c6c99f7002c25c491f876a35fa3ffc4891136050c0a685b7183e1ffc4008b3315562bcc20a83290502247c4c3898b0d2e319466180291c9132c66ed81268b6313fc28081290b62049a653c3b71927048c62091f709fe493a636cc6d18212ace6498c1f10162aca649c8010ff23b3a63ec6070da231f2641c25729721cba63ecc6d24f131be63784888287503424481431eaa31be3de849498db1fe460a43a58dca43ca0a6cbfb0ff22fda0a1cc6d029a0e941c892af11b240340de8e731f563eb40288c6f0bba31f40a193b698fb0cd4363888898df0cd4951942c98db5034244814d07224abc493839b19763d5234acbeb0ff22f9a24acbd90ff22f521bac46908d6006a18bc33528d105361c892af029a2e0c5e583a107263d545ce81bd0a1105361d28391255e12246368bc107420e4c7aa8927037a324c60e805517aa0dd40558be728e21254341814d1cfe1a545fb8f83271e372a0a6d2af11ae4a44608814d062d31b62448391255e1fe45e283a107263d5449381bd269e309a1bac1030c7a3eb48de88d706e90e96636848916c20e7c9ec8c6d16c212241d28f550e164aba493c927172531b65c18b67074a3d541cc8b9d255e0e7c65e8bca96c32d843fc8b5c975f10ac19b84350752118c6bf8387039a10041758217236624020e6cbaf039a00825d7d38b039a008a311c62d0a02188a2a7c7090e1a153c6ef4ba791a236ea56bd145070d2a3e31a8c42924b0a0c5768f968dc30c7485d887311ba42a2058c6e1016122960fb88dd07911db63b68fde8ccf06fc461460f81da03922ebcd9905e71efc17944b9974208549508bb0849f28ecabd833f066a31f210ac24f169e0854653424f849e2e7c10a8cab1149093e739821581962ed4637824f174612e43bb8b17042a04b431f863717522e9494a8667173e175c5348a6314da278c6aa8a0d1a86330c36884590c1d175e0658bb5097231bc1b793a8842b032c5da824f174612e46378b4f00a62494abe8633170a2e946e789e912d6520c10a85d7173d24965a788a50e162e7a452cba901962ed41278ba3097231bc239836f2aea2e12127d48311da24944528a8f176a520c5c28b9f097231bc5d4936d176a2eac641824f22b92a3ea418cc10772014ca419435174a032c5d88c6f114a224c4668ba90da238541198d990c262eba3f1c7570fc524966ab8cc1114a31bc9e583cb112e18bc0298254914b31bc1d781bd114a24942fc8a8e924b31bc1d7849b00a606f419a836d1a760b1c4928e25244236cc19d907c89370ebc19a91010c7a3eb408186211c8e01540a782c7237a23d408f807d093607f446692b6914b361463783af174206f45d884b9162e2b5c5a78d8f0c7218bc5d48ba5114a17ec07e860301c202645d3825116d6351c692810f231e06bc02686d11cc2282c49e8d3f0272350c170839f07c52e9e1d78335070e32c40e9918e8bf70ebc19a82570bf5229663783af174206f45d886391752167c3178ba5066a12e42fb836d1a76101c16391bf1d622e9c5da86cd0e122824686915d11492a3619a86099b2622243ac80988bf70e1c658812b83a604aa25cc609174612e431c91e90bf62daa3edd015071d17ee3048ba3097218e4655825d1249151637c809889732ea45468bb101962ed433e8ba718de01243048ba30cee12e43178e3d21360d042a291fd04b20a0c2fd44b98c122e8c5468bb118de1c2c5cf8ba901962ed433e8ba7009219dc5d284b9151a2ec40658c6d18dd12e62e68889249e12e403b87db097e3efc3c68893104e236498944b98b9a392c25c90190bfa18f45a247db8b9a031c4c2866d096e1f6a546ca8d173e33ec5da88cf1752025c33b8f43175e20a46954cfb951a2e7c3048ba3076a32bc3048ba3175219f45d385cd0cee31bc5d28e0b175e1d5c3f1861321b614ec7998cfa9ae3) (ReplayFast.packedGroup 6 0x3c7c00d89b11e16343467344b7821a216c1ca848301c20d741148c20807304342e68bc710b60e541a38b3f156e2bfc331889b136629a40c7845308b60cf401c8483092b0aac8a74039867a2f1c20f88a318a6155459f8ab715fe305c0f386931672345c6148c7700710c7e25c83b90119094e079800d04a50c0e19a885085ff302c42d8c99173103462e5957b0c6626447e380d10e321ac435a8ca123d604cc7c6860081a318cc8f4909b092a12dc76d957b1322138403c911d26c20bfc2e59437243e3f1c068855f1fc62b546ea88db14aa32842e594371db6038437788db119a40541c7845308da325417685d9060612e43f6831f16691256abd89911db6426c2e5863322e212543778079218a225c42483b90f4512565a2911d13f11226344891288530bd498b40d3911229d424580d3241642c21bbc6831a450ae63d88b88842b12e49c693c1011a1ebc5b441fd8eae0cf46f38a9d01fa42bc14f8f7b085e006c9358ea282130dbc1dc8251021102fe34180be80bb017424a41c78de245020a7c5652189017601c889b00ba35e47aa414d88b62cea031c3ad1c710176031814d007207f415c814f024a071c7f6805d1885071e0e381fd0572018c0a68125029e00e45808b61042a31b446b8429218a139c17f889506ee2222214c0790b561594520421583fa0ae4493889b042a51c40e393d90cfa079c6e380a594da283405241fd91360854a388063029a071c9ec862f0c6e18cc34a8b6118da1d8c2dc81e70c1e249c19a83af1d2a02920a7c063029a071c58082b9024a10a4ac18fed0776048c02a8151029e072c0d081fd11ae2252214c2b9124e226c10a947100c605340e393d900722d8492490e50d290ae601c8cd90a110856031814d007202ac10a862f112e363c1dd9248842b018c0a68039015618bc44b82ff160232b444d85d3038e47a46c7837706f6002c25c8de7097a43140938a0f043a0ff2031cb01042a018c63c8c6c80c7018c3cd88fd183d085601c8508838f00e4580889b038e3d5446c8d52838f407403140758d123bd2031c7f90073226c3f98b01092a01d403180390286122438e80390e162c020a1cd7d063a0b243ac8eb48073226c24a81c7091200e438e40618b1a161c33640399136071c0a1848927b2018c0a68075092a2c043f9836f124e107c01c80610eb229dc00d82b9042a115c005832911ae3394438869505f216dc8178d630f0e26cc11489550f8a307a15cc039160201d4031814d038e01843ac8b090982379a030c5031c3a1e4c6bb82590972006c237866a80732c041b789271116071c9ec889b00c6053403a84950fe615b415c8e1d0f1a2c2405c8741110a35dc25c842928e2018463688d70071018636d85bf0cfa190c6e3804309da29a45368d5512aa28342d083a506560b84a558061189910a60518b0100c60534086817719ca1b246a38c6c85732c041b78927038e4f64031814d113613a427e858d0b0e4ed446b8c6d18fa002c32184b928e2286c33a907702ed071e031814d00ea2c043f98d7d059222143ac8eb50a060ae41b783b91f4d018e0e384ff249e1cc42d88129071e094424487891d463cbc1c4809f0a0201d424a8b0111361df41a0836f076a50dc5b0892727b231b4214806303ce223c25c91270c4a51c43658a788efb226c38e45b18e62071c27f924f160240542d8838e8e63071c915889b0a021cc400d846f00ea1254580878b04a2095c2448f2f0f2a31b4214877d11c11e56094889b286e1c723c5c1c711361404398801b039e075c094845309fe493c03a8b0107161e3c1c888830eb6454431292fb28e203843c08c6d195a18b444e8f548e63071c91584ff249e01d458087f31136027c12c82e7222e1e3c2d888710e62220c1c58f3111c11cc6280878f0b62340443888830e6218923bec36f042a018c49341c780ea387479781c708a61df416b862a8efb387409383850eb21e52314c6ef0de2006a0e3cb0100ea0b2424484951136071c6368cad0e39071e58080750592071c70e8f2f0fe6226c3148f5506de249c6ed878d0f26018c92781271f6a520c12c86271caa223c438462980ea0b2463741c780ea387465880751c3a3cbc58087f3113618ac31381c718da18a422983750de61e04a38437f910a0dfa314c075113612543149237071212241da871d8f7a3d52314c8850f190b7612c93f512b1071e37886ef0e3a4cdc00d40759602210c58e81c7029a04a43ff8c6d0de20b7431580751e5e0dd475142dd838e053427f924f0f1501d65808b1d038e05343ff8c6d0de2226c03a8f5502521df4315862928e2172c79786350d2a3a8c12b82dd111a1a0c2378a531a1a3a723c5cb01163a071c0a68129104e1e2a3ffc89b16022c740e3814d0252209c3ff89e728e21df43c5c8c10f1637823ffc129249e13fc3be89e728e101d65808b1d038e0534094834106de01d45b08927286e31b403184b9067a11bc1c4838f076a1e2c9ec8627047e18bc34a41c7838e209c69541c79602071c1b789270c0e2c74413849511ae339485c878780aa1e1c08f863f077607c40a841c791362c043038b1d108a210c41384951eaa1ec40e347878d2a12245b087b50ffe520c0868267117d0c7e58087f3110a1d6c3ac831f10e62c743c28787008e207218fc75911362c0446b8f55092a219c18f85030f26)) (q (ReplayFast.packedGroup 6 0x27740f1426b867a376c31785cb250a049c33587db0c4d078e19e8bfd275616fc775810f0ca613a4751815505ba1b2209ac21910b600cc61b8015099a4cb466e903f0072504c037813520e238445d883950d9e079c6178833106a2cfc55b8aff0cee19fc33d82a91186275c487845308363d245bf82fd044e295c4d989b513163554506835d01c238f45fe8eeb0e22143c2d14135843200cc61b8015099a00e4a09806f19ba141481f4039843200cc61b8cdd207e00542668039057e34b425c88cd0f7201ba01cd071043200cc61b8015099a29842dc885b00721f744f2806e807341c410c8033186e00542668a610b72216c5fe86db00724fcc0374039919a224c1dc8d90806700e4530821910b6078c83880ed113630bc019938d229a4abc09a826a8067158c1da803914c2086442d81e320e203b4996810d155a35fc266810f112e003c8268bfd0066277a2b1c03914c2086442d81e320e203b459f8ab715fe40fca81841f176204344d284cc83c74cb40f187bf1b45078e01c889b255e078c6c78d2d075e0cd453082190cc64cb44138bfd0bf615d43c68793110609449db92ab01c2349466584531816350c0868c1711b61ca42b145758432198c996803917fa226c95781e3075e34b453084e91632305c46d80530a06028c6b68da283c74cb441387591afa368a01cc2190cc6078c9968039207e0f0402989670676368a18fc09914e9078e10c885b007240fc16f806f185e2cfc55b8aff20e20c7c5058a6912222b64778867d1762078c605431f843230bc01c903f05be0c7c5fe9287076a35542ba84e90c223bac0878c0b1afe04d49c64575a65a12de41388b0863f00e40f4903e807300e48388d8f007241c4239889b0c7255c201cc473113608643318347096e18bc31c884f11c600e418f8892896f11cc10c889b1122238c20f84b6843308643d690448a231d643ad80988a1b116c0ee923c89b7282c26d4505857e384425c44dd9c3e12e226dc6cf05fa0aa49a08fdc899b302c4148c088387044c0e144918cfa227c3679346889f18e46ad4445878e18f48de850c86072a349db41e3831a12445bf8015186e17346108de7060600e45cc93b7151a078a181c33d08c60ed49c3821b06061d649df81770d910c0e5bf81e38f3a30a20c6c5cd0c26063419e818718ee1cdc35491bf0d4e05dc61b82972952100c01c843322dd06362e68bb1031a19dc34f86a9237e1a9c60b82a506061f8c9278c29088a4a1c71981e3221a54b20f1cc371762216c59f8ab715fe2e645608a11117e15d40ef81e317b620e4ac044458b9a063434f91bf06061f8c28243038b9a14eca4a8827117e1b2c94391ab194106362e686130cc60634747875d21b614ec7258f33018e289c93484830df906362e6924f111206343ef9343203246c4270418d831a0bdc92785cd0c26198c84d8603268602649b08539271a435c37e83b922ed0bde2e687e30c262b54270933518c201ec7958f29278d061e19e8737030d0636a68863905ed061e2e68de70c26334c0bb85d10ce63c2c00d92e90cd1003e32b844f009218bc3198637001e326c31786370c660124227800f0b62061c5f686cf031a278c82682ff01c20c0c203905314da2834288418d941629a40c641878c5e18dc3198049089e003c2d8859f0d9e44ac5058a0913c634344ee88a3113e01cc15a8805030e1eec2224187880e00c43298651030e12b42668b2309b9133664c904d01c20c0c5a4400f97b61eac5b784cd179a2d4c00784db141628244f18d0d193241344518b890adf03842fa400f979a13345ed87f7001d136e2b789e3193241345c480e10606101c8298a63137238543d784da8adf27dc5348e8900e6136a007c5b115be2f6c3d58a97163e13345e68b530bce277c67489e3137228245348ea103da19443848ad91146227c7ff856f10b20ad448788c7128a27347db8527001e05822d8c5b117da1a563dd8b708b6316e42f38ce913c628245348821031b228c44f82b515b21b3c7308aff156e063226dc6cf0ca244ac730854b095a15bc26d8c9f0a4d113e3198c170c0e113c6d240498c5e18dc319889b00924f842d8869516ee1eeca2540498c5e18cc3b18051009218dc17286958ec6174c17980508c4b1d5ca2f45b18d1a18cc31787630ba60144a25863705e62dc42d8836f0c1f1eec5f645f5880e0c0a2d8c2e50ec513b641e87ea89cf0cec11944cb85be30d431d8bfd23a2048c0e38fef1fce1bbc00d42a98162246c48482a8896f18e442f8347282630dc25b8c0b007212449c644b7985e30843a2885b0c72217c5e3839500ba37a45348a63143e262c39c80b109ce132c25b860101c21dc41ae44b793721d142da94c1096d139e3ba822909d912de59f8ab715fe16d42e589c717fa1b6c69b8f2705c220cc6258f730a4623aa01ccbc7083e043401c898b09ce18e425b84eda3d22dfa273c10d0b9a379c60b889b11c604345e3885b0cc622142d884e709d916c642d8c1703ce04342e683470cc60aac2d886771b8e29b4506860f0bea1802307cc170c5e4a1c38645f58bea22422d8c3470cc60aac442810d0b9a38f43018bfd097a05dc942861327ed13b6442810d0b9a13b46dc8f0b0ce638f430194e10dfa42f463844ed883e19dc8df8dc7166229bc229914889cf107c1a3889b0556453c229846f08da) (ReplayFast.packedGroup 6 0xa0614c85d882830f2c44b40d5850203540a0863923d20232140c0d519ca0506140814105161c2c5df428b85020504145870b17810a2e686910f00ba1f0c20a88a30aaa3bdc1a9828101aa05043a3897b05162a8c5de891711f223644be892f0542088411487db16e90a862ef899b1ab2105419489e106b6094c1cc84ec85173434887805d082a228c33b87f3050203546ac832907a6173483f828b06b603843018e3d09c22b54420933500f201ec9019197018e164487a82a1198d0a2e686910f0fe61054451867720fe03542e6897b0f86155477b83530e8e266c194802f044a245c47c897d12964dcc30980b902c6022c22f828b28b50a0606a8d0d082a0a0496692b9182e0d4c0c68c0a85ef022c0b1428198220a04686841511460f4c1a98677221e1fcc06a8c05183a308495c907f05ee426c23a930a8503343420a88a30cee443c3f980d518220d4c60292b90b9a41fc3f140d59a1a13343b280d52092304206ac4cd01aa343496687b911b2343426692cd0f720a04055841511361cc43ab861a8f73226c9f088528e630a040558d0d099a105444d83d3221e186c3f9883d0e611d9626680d5050202ac686841511360f4c88787f317ce4b3430d8bed0eae20f446c8731924a1faa266cf1301ab0a0405581411ab23434674841511360ca41a383d315d62ee45e092cd178e235c266889907220d5c54080ed16da03545a844cd8c6618fc5db8bbb1eea2d421bbc41506520d5c65283471502403ca02428182823564686841506520ddc5f18bbd099a236c4818b59050213b685c8b74899b226ca00885286ef05046868415068e0f4c1bb8bb90e16226c45192ff099a50021bbcd0d082a414a0a0c99b1a1a0ca462984571b8e1fcca2d929f04fa0ddc398805d0eca13b40a08be901561d0c3dc8be28283115c4cd8d0d02820ca42e690f920a105066868dc718a61fcc4cd845728b609f41bb873100ba13b494f84730fba3564194834707a605043de8c4e8fbb0ddca1a8ce523bd1d962398d591a1a105419485df2092370c8298765015613b63ab84ec8ecb3564686841511360504601865d13511cc61bb88551a1a371c4cd8457253e0624629855506520c243a38d590e6232a448b8a35101a1f0c02e46999a1a371c4cd8457253e062462985550652017c4f887010c9a1a62398c37708e60d1c1c883930e621f745b8876514a91f766868dc718a60ddc3988395072221544cd8457253e06242aa945b06520c243a384150fba1d945f347dda1162b2c5aa8a8323d228d44878f8f101a0a1c72487cd1bf22552398c3951a1a412439887dd18f22d6a3eec65d18211cc61c98473068e29547538b7686ef34346e3899b08ae4a7c0c48c530aaa516c19483090e8e356420a8731005a02f448b8913121e258c4be892d128a1f743fb8c550fbe27841ca80f306ee17840b1808b130627c23efc2050fbe08b23fbcbed1b86216a3efcdc703120d1c1e9825d271a4f7c121808b105e058c3258dbc8fbb34346298dc70aaa266c22b929f03120ca41848747082a3564a2d8731005a244c496891712c6243c05e80e10cee177c71e80f3072a329410280650f8b08b4098880315fe43445fe473186ae0d6c1c98395005e081442d891718aa1cc23a3c7c516361d1c59187951686356468684150652115c6e386770fba2c3c3ef80e106ae0e548808b0a8fbf38f45938d431a6e2cbc2418b2a8fbb29c459947dba3360f2c18e863d0e551f163a38b230f2a2d0c68687c5167e443c4018b328f8b236416f90b900bd1ef63a187b98c9a27c23cac05b00ae0204041805900fe3b3c3d88b1e8e8f34344298d590d1a2cbc3a38b430f2a03b4585863f195638bc04640d58cba240c06a880329211e5620a832906ae0e443ca8f9916151e5620a83290732370c58784cd1635093e3ab824e8e8f1a0c595868d165e1054194826516161d1c2db9079164d1d1e19484150d0634348878d5913e21d1c073835b0ed62cca3a3c32913e23434887808100fe015c4cd8747129225e40b18983251d1d1e19489f1158629ec3a388ef12b62cca3a3c747166504c63b581308f170e6420a873918d6427c8534787866a447c8378fcc8efb3a3c04c4771876e00623b1c17708051d5619a83a913de31da39bc335252d1cc64b1822c84e70944139416b9c0606ac0d3816b0a76037a38ec123071e3a8c12c871d00351ca69df93a707111c7631a8f2f038d1c6607b86008de30b1c0d3807c80c30ec47f38389184e0dd4030862a8943099c25086db2771195e93d849d0cae1b3c35ac797180d19a622989a08caf302c3678c168beb3bcc5f045cf9c0622222d8c6bd1d6210e419e82971d1e141472184031e7a1d7c06786008aeb3e44444456f8b9e17fc2fe810118b2475a29ed0530ade4132287cde7067a3a3c07e829f0a7a3cf428740d3875e0cd42fd80d28043073c010456391b6002a29ec7eb0fde162c29e450f941e14161fe846f08da006a266c8db1a35044e0898111189909ae62882b6843347a46be825103c6190444281451c4d078e3aa8d7d04a20ee46d98885070e0b0483e414f910a1d6c3ac8099258904d62e5862f1c7a053c3004039843200cc61b8015099a00e4a09806f0d9e331409a8219006630dc42d8015099a4cb466e903f0072504c0378e1117621b3c0f3882704d61c345058a091aaa))) (q (q (ReplayFast.packedGroup 6 0x2412e869880c30acc3b587cd1019001e060802f1a1a443c20a88a30aaa0acc3a381b3000e018447c8997125e035409684731ab20ca4257828b074e0d5c4f885e12995018606a8131186a266c6ac841511360ca41a383d303021a4c0c4849318320f9c1c888dd03ee114c7ca400783660304110899b1ab2343420a8329068e228c03080070d26062424981af07ce0c84229831d032609cc91d40079a1a443c20a88a30aaa0304159802f0e8e266c19488f91226245c4a5896112fa019402f825d051627c400382ad0012003410283e507d6117c0b140098182343488782b3082a228c2aa8747005e245c4be891312c223e44a5899b065208b46f493730192058c04581bb0485001e003808500122bbc11683531bd227aa032c0c1005e3434887841511461554159874711f2252c48780610366266c19483470e0223740fb81af05160b644f883210792114ca2d929f040a0324326894f02c6021480840619a1a443c20a88a30aaa06cc060802f02621d1c1948aff00ca0ab46058061182e0a842ef90ef051627c483c9298854304c460b8aff07a60d1c9c68d0d221e1054451855501820acc017874713360ca45f6894f03124a3c26582051842094e159802f133634346f4876b26e627c44be85c30b8223da030c13100ca2bfc1568c0b11360f4c1a3938d1a1a443c20a88a30aaa19dc06082b30fe606cc017874706521c0477b93e11226243c2e689611842089495c87c520fe493c091806083670304017813101aa1d1c4cd8d591a1a105419481b3186a2bfc5b18065221e228c156839d04ca3bbc39c82b30aaa23e4489894f0542252c4b08de905ed06ce0d9805f0182088412942f7845a3bc485142a19a1a443c20a88a30aaa0304159802f02621d1c4cd8d5906520e7477788f9122e253c844894b12fa08949b98ef102c509ce1d882728367030406a82f711be035417b82a1170223741d881b285ef0a846ac8d0d082a228c0d782f70613124c16c42f791ba0d1c1c881b306410b661948747018200bc68684151146443c2aa828b13e216d4159891712fa1c044cd8d5906ae17844a782ad0c9a002457184cd26e50ab60608d0d221e0acc20a88a30aaa00bc3a384ed09110a862d488dd1a1a443c3f9886f107e017214cd38b0c55094e18e83b10e5506ce18e8375094a07cc00d80531b05005e2d48f0f10ee3c440368016835f0354257419391ba318a060cd59065210541ad8d0d1146064c33b910f0aaa1fcc14c80e1005a278406a87471336017412985e101820a84079839d072a0e645818c2317de2f245c0897b199230ac0d783e71f6e20dc0d986491e8a3b6c20841b39a2e253a0d7c8f912962fbc2da867702aa19344a78163181a1c040d7907f0cde3c2c9a586fd0366049c7f342a19a1a1054451910f0aaa1d1c4cd8329125224bc4a288f9055a0c241f5845f0c9a058a129cd59065210541ad8d0d1146064c8878555005a278406a874713e2094c1ce80e31606308c79f949c84a70ca44f88d0d221e01743e18d59082a0d6c45181930aaa0a6401689e1026203543a3899b068e094c6118af321120e6c1568309064233241f58c1d017a1d3c3a688f311ee252c497897d0ea6414c07942539a1a10544518193221e1554016874713360ca44bd895b11f2245c4a5892f12fa094c9b9868305ed0a666ac8329082a0d6c01689e1026203543a3899b1a1a30d457f910f11460e742aa819300ba308414c87c311f2245c487892f12fa094c2f080e7054104c606a87471336356468684150652443c4518ee915d2155439885df0eca1924344813113c20d6c01680e118ca23e448b892f12fa094c1ce8b031e8a186c5ff8d3f005234da098c7651336343420a88551dd22ba4451910f0aaa1d1c344802f122e25f416c864d12c60ca44f8806502611d9639885df1a1a1054451910f0aaa2ba43a38d59068e1d943c5802f0f7209741cd800b09261c044a747b98eca1e2c686910f100610544518ae91dd2266c3de47659a1a0354887880318451cc6686874701aa1f6c55d885517de34844ba894521de1cc420a88a3221e266c6ac832900ca1ee43b2835a8fb71cc46868855221e200c57484151dd2228c4cd878b00ca1ef63dc8189251e0b64102903712f11ee60178d0d221e200c20a88a30aaa2ba4774874713360ca447c89170516252c4b1897d13e208b416c80c9040a4dd217bcd0d21de1054451910f13360ca42f080e713e2058c0dd82f68f17343420a88a3221e15545748ee90e8e266c6ac832913c20d6c1ce802d032623e448b894b125e25f412987658bc2039c4f882f70ea7117422f8983259d0bdea2d929f05ee260a398cd0d082a035442a88a3221e15545748ee90e8e266c6ac83290c92414c3448c7b15362b8c47c8917122624bc4be806509da27841ad839d04a513b6686841511461a2488785550e8e266c19484ed0e61090e121945a85b3105419483e7251e0b641214731851627c230dc6771db631ea266cd0d221e177c40084151bd2228c33b85550e021d1c6ac8329195232941ab8493129e038499d8fe90bfe258431d84cd00122b2c3c5822c899b15543a3899b082a0ca426684ed13e113363a98801099917665818abb189913364cd8fe90f9a1332276c64d200e081494744cd9f460faa150cf3f13e10a664bd880718410a2e15992250261) (ReplayFast.packedGroup 6 0x273c230484981fa172c12b80948b5b2894835943b0b59211642080fc8f771eec60b484184963e6a1bed24f06fa037a41fce1116d520a668c8b1d14ee006a400c0391001201619e8805003501961188064903b42ac6c044ed832a13b2406c5cd184e45448f5416b901a05ac2e6876f0a761d7406391bf052e4c941658fd2901b05ac0128175100f027c19e880588de1b221b3cdc90483017444f416b82ea05aca288f9108de2cc20b5c3671f2217340eb81d5048205ac06343678b9a3e44050931903ae0904063853f00f205d4202866b042e497478281d50c0617f41b3911d02920e321b3c367071920066cf8c3082d705d41ff8b310a664f6c0b5807c8fff02cc29046598cb2195434c867f04d51fe61b4836704f51306260894a8fef107479247df807223223eec489047d17661ed823e89431284985405780ae176205fc0571efd00f601e8057017d044e01e80570225153e01e80570a9d0aa601e80570551136e02b803d09b5148602b803d0a4115f602b803d0af90f8e01e805707c5176e02b803d0bb5187e02b861e8fb700f402b8c3c8563015c158419180ae06423e9c057007a416227ac03d00ae13d201dc057007a00ea27cc03d00ae13e23e6c03d00ae3db23e5c03d00ae1f4a0c1c03d00ae060a3e2c05724d91ef601e8df88f7300f402b95028f2b015c01e912c8f1b015c500478b807a015c4ec477f80ae00f447d477180ae00f4a3a476b80ae00f46e0418f80ae00f40c74765807a015c4844753807a015c8b6474d80ae00f47e44747807a015c7b94731807a015c4cc4699807a401a056c03d01591a2601e8057135d193602b8d5e8c3700f482f45e1807a40422e0c057204502a602b803d0151166601e80571eb900a601e80570051155602b803d1f6d13b602b894e899b00f458a44cb807a23da009c03d0025130601e88f2895f00f44754493807a23ba244c03d11cd118601e80571895104601e8057120d0f6e02b803d1235001601e805700090f6601e80571229024601e805701210bde02b88f880d3015c034426b80ae244a12ac05718c908fe02b890e825751745df408980ae00f436d86831e4e1dfc6a282b704d61f2c4f640879e723fdc5bc4085871604ac1c3404397662e941ed8ba2807f302c3418bec807b00f45818adf0f622bca01ecadf007a1eb4579403d80ae08fc573803d05ee2bdc57f8ce515de032c5838089010e021401f8a7300861b443088d4313da35546868a0b13b6381c579836f1d422b4c4bd8c6508c228e46f4883a807b00f45658af304aa2bbc3da87ad159e197457f425595c62bcc26a823f15ce00fc3d68aff01962c1c55c939f13bd00f601e8391025a014c11f82f715ee2bcc1ec8ad3072a0e6456d8255159d0f6601e839105ee2bdc0de83d8807b2bcc11f8ae715c616dc17b8af7007a00fc26a894101da2b4c3da8acf14960f663d68afe847f2bcc56f841107b20bdc57b823f19b60bca208c7b5159d0f6617b834115ed08fe11f80cb15fe2bcc3d68ade847f0f645778af3082218bc31b8acb15be2c1c57182f715ee1eb457f88d906de2b6c11f8ad2882310448f48ace88232bcc3da8ade87d711cc47143d995e6235c3198aff23d21ebc56743c98dde2b12184c3b714050bde579879b15bd0ba632983d911850b665f0867917e90ace77f847105ea2a920b7ce0302de037a156c33504a248841d5921b228a2b441b641e3a09e2e420b4c29f052e05cc0b4853100f906be05085048313110445a40839816032c60640818eae1e34a879329159901fe401849080b70cf49e84059977e397460b402b80ae00ac01e8c6680af2c7c599807f01020164041805700b606243cd8b3683131e545a18189161e06bc5898a4b055906be0c48b0f0f2a2d0c1dc91e904a2224c0d7863f11b6235c0298e3503c648520d7c7951686062458791e905b22c9c1598b47165e06bc6a18a0908a603547a48b1685b30624587879516860b6447f8b2e85b30624587879516860b644158b1a85b30acc0c48b0f0f2a2d0c8f484730e022d1c3ca8b4303122c3c31b862f16162c8c004823f1625078e17481e285671e545a180cb055b2cfc041808100fe016c02b80591d9e1eb458f42638d62098a04ac88301290a860b6807c85170e1c3b8838e84e7430c44442538b1a0dd2102c22d0409090e0298db28137210c04d422da22a08c407e42058206445411a920483df0cf48e741cb866a110494b41a58b9618f47f78599039606920d9c5b91d2906be597936729561b440248b26832724740e641898106020403f805b00ae016476787b5163d04c615e8eae8193222479784c10a06161c52f81ee81833bac5fe408b86723352032c3bd1201018636592e721ad00261b78e5e800f3434003825d00ca43bc004400780c2343420a8007114635641a38f5300be06bc184406580c2343420a8007114619dc88780c11336356419483d304ba00240c4849307ce4a3c1c8839d072e114c1028b5117722b6c36c8bbb04a640f2004cd0d000e443c20a88a30aaa0304159802f0e8e266c19488f90516252c4f8806508be115c56d82ad0012003485140659a1a105445180c11336516c94f82050c9a0022030cd0d01aa001c88784151146155406082b3005e04c43a3899b06522c0c5e4845728b64a7c1028189122e23e44878a3513fe01844f8864d2022)) (q (ReplayFast.packedGroup 6 0x502c6648c2d0466093c5ef80d117e2309432e8c1b280223146399583180108ce12d8bdf00a6123ca06865b27a20cfc119448f84b60cd4a9a836f27a2368a12dcbdf184a42442ba8bb5067a0ee412d953523d236648fb9285149a08ca12dc575176a06641278bdf184a2ebc24783b906de094412d8053242915d6619824f17be30942d78dfb0aea123c1b792d884b7093c0248bdf01a230941b791e90c7e096a2bac0d117e216bc1278575170644e402485b928c22e7419494c12aae277ca00834526b116be2ba8b8317be30942d78b9d024a0ca42f18341091d178e0688bf128c22d9c17980ed0bc516be2ba8b8317be30943df848f8f3630b221fd0b1136d093e5ef80d1184a42440eac10d01560ee4066843f04a2224c66493d10eae093c2cb85af1492238c0ea82811541096e61b8bf12802123c12d45e381a22fc46128c2d01561d0c02485b90bc5175e75282970bad034661291bb184a034462d45738eca08fa068c0d11982292c16243cf8ae60f6ca3b40d18c3e1ad406883ce8d6b2af461b461f986e187c55e46619d6e026230fc8ed231633042ba8b832ab6346c273c05310820f2c2734575988e3092294c5370a524b8a285c04909f700e4793448b815634dc024425b983650044628e608423084412d429b9a36002a028c0c7076a01440638cbb0cc249e2028c4fb018e3d34028810d09720a6c1b7941885371b2c7a6810d0536014444d85af19f610fe6cc87e285371b2c0638f4d021a0f0430f843f23e614cc14d8e3101424dfc18b429b8d96031c7a6889b0a160ce430f91f30a6601443ab85cf11120f040868c971e1a07fc3f7848b1b620a6a285c10d0b5d13ee93c84fb1e9a1734285875711120cd493c84fb0a1608f467d450b8972031c9448797250e32f4a0c44fb9e9a031c365810d23e2173414b850b25121e5c94388d909f5142e3ab85750a76211c285942a8cc34a1c3cb92891e9a0dcc3d7946c8c3f031c44d86cb0c3e49e4943879725120dcc6d1461f80a20dbc08683c10eae16bc19c836b1112173c10880948b5f4b6c86d4557a2be488a063c0c71e9911360ce81cc8617039c07787dc818f031c25c85af1136238c18585572646113400580ab0b9a54b22abc12b018e12e422b931d0616031c25c85af1136238c226c36f00be078a185c5af1136238c185805119920dca185c3b90b5e226c471812b018e12e422b86cb0b9a44040298d830aae184c30f88850eba4cd418581e320b6510404c844d191d0c2e8808053068e0c2c4098319118209ec4138fcb1fa242a43f6461f8c2612e444493a30a76521c3734557a6463da41b99288818f16bc44d88e30d9604340b5861f067a198458e8cc10aae031c1dc86b48aaf04342e6816b0032463c33a858b0aad19862d7889b11c6043430f80c7021a0cf40b586cb0772440439980530cc200648fb86b5a88e0e22330c5cd0cea51442bf8fd08c3f17340b586cb23e23e041998813052e52542ebc7ed02ee14e42e8801a8b5f42e4063d46d295a1ed493c40818eae1e3c040807924e214cc71891ed018d15a63ab8de689f705ac2e691f106663e044098297292a272c3f6876321524f8a149c4fb1d9505fe35d8eb10d5247640bf829285830edc397838a84f324d4208420d84ee0b0413c4193876a35fc23181932469042619e82bf0eae07f4542881704ae0a7c8854049980a0834084804907d7560c2eb40839b2608ca024c3eb111601240418bf31e9a3854604810911ce0fac601805b1aa2350a1f5c04906770ee467741099116012404186b51809012660287690cc2301c19d83eb2802303c32e91e90092014c084433b867644045ac433ba17204b42b48b8f078a014c2d78a4b24420cec6d982e71ad916be5e888eb180915a609683470cc2301c162c3b91b320b121f5d0b90c3e2e3c2b48be307d6032c46c88d7181e2ef46018dc714da28348808b5903ce0ee46578d6087d715a45f18c0b07d6303c4669435119e300c5f98f4d177a11d47058e1f180e302402d84b887d715a45f183eb11da300a1f5c56917c616bc5368a0d18161c041f58bbd07962f446578f4d1cc10fae380889b07d51c562e5862f21362be4362461f8ad22f8c2758bd1180a23bc1e2856917c634c45f98e250c3e303c15f88cf09723d347cf461f98162f44601859f180a200c66b8e228ad31d442b48e25171d15a6602861f16b21d445e884d50e2a300c4798c0f15463bb431b85688ea32f444798c0f0ea2302c46c8bbd0cc2301c5258b8f1b8e29a44f1861f16b2301426a834124b119863308c0491e71c54601861f16b23014445808317a21354ac192591e9a34ca38ac61f068a2d6230fcbd10c3e2e3c6028715181623be52588eb8f36301a30fc0ed180a222c5e88ceb0c3e303c3d6808291cf30145e88e5d0f5a302a30fc9e314d216bc72e8dc7177916be6028df71815069631b91e900aa069408545698c3e2fca218c4311e4615a423185ae835306a4224836c808310444b4804091ab33d446a477d8df21df2042c33f0109213e19b829f1509111602a84448a4f213c29348df8376194a06bc5cb01ad102e03d840a918f08c498148b1866a018a44ec3c324a5226604c85fe90ef1d5c4234303860617ec07e4847908e1fc239ec73d1725217e42493a290b34c9ca5f422d910e08b2428cc190d961b3c7168c0c909f) (ReplayFast.packedGroup 6 0x544010815f0eae00cc05f85df1b46336406686330092034c1338c2082bf054405f85df001202ac3e880490b721a0c0af89ed1b46336431984a1261653cc305917d2501008605f80092afe0082069c68301a643344018f2717f9034e53489e324b23c9c7bb4021817e054400480210c6633646d1402182a2041c05f83af066a05442ef889b0042114c1c4810f0326034c02441938b42057c4f640d383aa368a010c5df113634dc024810d03aa177c05580bf0012008402a83af0326034c31f80e4804305440104193866a0acc2e78257220d057e05f8ce91a1a14f20a8c0092afa02fa09cc7eb22ea21d2072c1f1023e054205fc009113603940af88d7217202fc02485b90d0608540c98bd516ba2de402680ed07322484a3784b913d2278c4a18a690272371c087891f1781064e10a80bf00921a0c2dc815f0012235c85c80e5032629a44f1898b091e08a43da8b531b9e288449c8ccd0705064e024868310a6371c82984b9080e064c2d9421582be002446b90b90e7902fe0af800911ae42e407285df015604346558893097218cc7898391017e4dc402e949114d2262c39e85df06520ddc383415f9b46039402980090bbe226c0ea808300921b0c8b785b90d0603b4a3789e314d2214c6e3905309724b5c20388db03250396abd8008817f1d5c41e8283131a2bb47cb916b060d008601988c0801f3b5414f802108050026007870b001202fc0af804901ca0ebc1a386cf0d1a230c45f82e10162209c15a8a090e1a133c23b841120a624b410a42b58d9e16e43468d0d13ba394444f82410ca21d0487642158b7229a45318a6d13c626e450685e90ca6399482580bd01e1039610a8009017e057c024868d01ca2a2c5c98b95056a43c48678a8904aa1b3c4f3883704650ad653489e31cae2e22072c009017e057c02486cf1c3e039210ac009017e057c02486cf1c3e230c058845301ca1ddc004868d02be01243678e1f09720cf42dc800f10aa2e4c10a8e651412281c68686ff0ea5085636785b9169a2b1c7e68389171a043c12d820a82bf003c2ef889b02bd02fe00785df113602fc024815f815604341b784b903aa002a05fca93001e2154004868d0b721b3c05f83d3042a26e446188bf05c23bc432886530af2057c1ef846112a61f3c25a87530e9e12ba10ac0090d1a277c53188a32752101c19a8214817f002436785b90d1a12e4057833d13be298c4518407017e2e1c10ac3af190102fe004868d14c6227c45182b5140e277c36785b91526326477b8bb709a61c340db80be815f26e446180af117d039636785b90d1a177c6e38a63117e26e417080b10ca2194c2bc846107aa0f3407241b38d9e26e446182e11a2e194c0dd83e2815f0b843288653037615e41f1400f8012003c02881b30bbe02ac057804883670bfc22985df00121a34007805103660b9444d8215021a118c471890b11e21c8c5368a0d1a8650fa188cf27020d0bfe2ef800f11360fec007805105fe1d5c10b42ff8bbe003c0d9805105ca0ed417f8257112e190400584b9067a47e4394872f09fa378a17fd38719f50b9644d83b9112e094444988e305ca36bc1c68885188a00f408f81450622006a172c25108a60dd462287570fbd06ce00785df11360b941d7833500a20024acc88c3117e114c41380331a4a441c394875704ae173c39780490dee14dc27e85930b2a06cc89542e58bbe02ac024800f00a20024057d30b0d1a1f447338c731311003e00485df0d1a003c05580490d9e17ba007c0af1136177c3df834105ca0bfc0078d651382238a17fc625042d0b961a085df015e1efc00486cf0092043431284b90072177c70b91c70cd22302057c0090d1a177c2ab80af14d229b44f18a0d05fe0d0417284dc85ff02bc53489e30aae00242ef80ab00920bfc2dc86cf0aea226c2d740af8aae226c05784f50b5f40842f188e2815f0024346812504821d5c6f380af097113d6004868d1146227c15a84f50b5e2f6a2abc0090bbe1a340928557113e228c15a958305e602ac02486cf0b5e3ecc5eb45af8012177c05580490d9e16e434685af156e30a442d82ff19d2278c504864d1a2e0b8456c83da8b5f398450589e30aeb344c6434557ab0629b45068a6913c604942ef82f30156137602482ff10421b3c64c8e68879b02f40c28160842f00e445f409d81561d5c0868a13013a222419c855720fd042e1ea8460811b085c79a4009801202341e68cbb07dd039e31280aa811b0fbc004808d197a2e42046c0090e16305c00485df0aea16bc024810d0972023401ec82b2b2d002655385df177e00245c8803d16b63214073810d0cb9039e2ef80e5009100f609685df007a18dc8f4810a807b002430f8b91177e177c5fa805126ca00f408684dc807b2a9c2ef804901ca34dc01e88bf01ce116c22c89ed20aa1f142d0465d8f7212e2004d0291822226c1b78009157e305a32dc0511c3d187e5e987ad1821178e005907b097116be2ef80ab180615d65e985b90d062cf460844198832155227ac8550f45020e6cc808284032e445cc8b4d17122e2c5c98679196a395a0d0c1a10401123e50a8b6e86770344065833b1b450cfe0658da284cf307c1338e1484b727b46748e370bd2134427a424f82e60ffa119c0b105c21182061c5b91c6e277c6a089b901620b842d0865301861f12068c25b281a))))) (q (q (q (ReplayFast.packedGroup 6 0x220c3af85452a5a04d428b86f70a0e42ac0e680470e663e0429682458b4e164a0e6c33d1a4a0fc406f4193803a0cf45428889109e3cf4217844d1a4903ce6aa8a0d0b4250fa007c00f155a016e1da8cbb1b45003e00e833d001e016c14187571561016e02481fd00b6073444d82ef14da283453189b914d2262c50f801d001e33041628a550bbe0f4c16c80c7117e00bc5c88aa718222ddc5df8b5b17ea305420f82290e7216fc69b88330e8a20d4122877514ce08cc3a38687095a1d32017c9b914aa19f40178bbb0b7e02ba017c67d005e39945a6402f8cfa107c017824503262de45fb8c1f0b7e03ca0c9c67d045208945be8b4b2682064a177ced911422e4420f8bbe85b30074660833d0b9618bc0af801d195e11bc2368379047626aa007c89b03fa0734024801d11c63eb4162800f0b9615a425986cf042d003e00e81cd113607f44718fad058a0124485800f0b6507360fe889b003a0ebc1b781cd11c63eb46848e25060508060248f27127107f600e81598c7233948f48da2801f007419e8c770b96003a02dc01d0fe607f402e400f90aa226c024801d067a222cab48f27100207f463b8afb01fa3ef4007401d80b60344004801d03f104363078bcc81e7371c1c98a63117e26e441980f30ca61944122823302b2148c11184ae80ef3d3469b8bfd17ea2fdc5f082d90a262f3a02dc0cb1b46007608683b903320c4444d80cb057e10c419d86bf00b60bbc100958300a60c8ca6e88b900ee007487f432388723f5487f42018622226c19d805b021a0bbc8f48431057e032c0cc83b9067a1904100833d028a48541c28efb064643fa100c3b928ae0e22092c2bf024a379c199875d024e4e54523405b821a012402d83eb1e92114c69b820117c10c461dc833d06220d741b78fa70eb228ea1aec0d100123a0c1888c7917ca0434a008be715362ee402483b9067a0f4c5f48def06ba0fbc86788a31152108c12a849d8a3608ca1f7ca6914da355450688c30e1a114c0f3838916aa043c2d0835686bb107c45f8e93106e0794079847911850c4606880091d0606641dc831126a235b4abd8052862303440048e832ab50bbe065889b067649ec02486cf0196085a100c5df001203440658431057e0cec02491c706220fac1a082011b220bbc1ae849d0f561ed4418435d8012034406580490b72364419d85df06ba503c33c8abe86bb002406880cb067625341f742ef85de2d72188c00901a2032c01c8311009100be016802f06b9175e00a889b06763d342e7c0cb2721042602d81088b67192401c8f272ad244047a69391058a55a22d7c4b91765166e41f8b6c896b12d42cd458b8fde1fac2c585048b0f101c8ec84870a86079411f457584aa2c3209cc75719922a743f490a9027115be3af8de4883700dc2e08117083646da2b2c33d1bce31dc3ad87590cd6049c90c838e86fb048c19e8fed0c5613fc7598fcd071e3a8c0a4837d02e6405223ec3970fee04b40f380371e3e1214087841b05aa191c2cc82031e5d0a9e19a8d3513e6508a056c457015a11f41ea8255054e274a26cc54b09b1155e45c840719f114de1b088ab0a6d14f645c853792e60a5c758451f865a124a14cc75f0eba1f9c2c4858705323d6a11dc501047514761d48335070d13f6229810f1d4505fe35e817e8383111ca4f41bf837e070481842b5856a2b1227ace21152a17ac2a884d1047e124c19680a689bb03dc04c83d089a70eb4682922f20b912d62b780f6889b0cf4282844d080907ae0f58d4889430ecc19e872888cf0bd40eb859100350a8646e8f0311a907d646e8267117607d46714169853a0a5c0b4801b0a5a33fc150446588ca119a21ac80904a907362318965086a073462b448f81fa340c12f440183ee18ec13188f523e6526c02a43779da2501a024c049181a0ddc5e8430593020c1210fc343043d07ee0fd840085470aac378840283f707ec1514477870a451212fc0fd1131072618e849f04be42ec0e48b1c848b371c6c582448327387c45f88330325091620f82450a3a0d7443f832b0ca6194445f81850af2064a1fdc33518ed0f7e1ea83cc8707519c99743778f6230121abcb8b02f62f82183c25d0a1100fe01f833a85ff2b2466942e58a3e1a0432842b586123cba159ca5b141a2b92133d2b31d5d085618e949683e34a443d8882283bf330405541d583ca3a4a079c2331256371c5368a0d14d2262c20f8193001a0cac1ab8e6501e5064e6e38a631372230c22d82e1083e08cc20883d50d32194c1e6819282bf12542ff815f0c01064e381832d02c1057e2b286c5033e31fa0a8d2d7178600245dc803f068e2edc0a8863d0c5e014c0288bbb09e2057c02481930972002c06a89ed0c22230c9899397021e0ee422988271b0637641c4924f0a761b9a0c9c03f02be01245e1800917720544317805125ae3a6c0698bc482bf00fc0048bb902a218bc5dd80510c7a2d445db8bc3177e2a444d38d43201627b40ef80d505c20f8a0a8d1e92af22f0a069c33d02d617341998f81030e3a3c68385d7237d02fe153823e807f00fc31c91e9007e33943d1403f801202ac5f480bf007e03360049576807f00245f18c79007e3f148f440bf80122ee46e38a691aaa00240558be317d22f3405f8bed195618cc22a8be0817f002470440339b124ca2010c75b0eb203d496240098012) (q (ReplayFast.packedGroup 6 0x165c0658033025a014c1dc8d6c806700fc5df800f09722d6c07180cb10b6049409a8bf5021a06c422b8d371c2e387c06d8049104e12dc3658757142600cc52c4135824a00fcac18b5a825f39c470b4125807e038c06584b2821b00fc00784b901c6032c42d8c131f522efa071c03f16b603440048be5021a038c040410d807e2d6c068800922022f92071c03f088903563d180cd801e032c06880cd270600245f4862f007e003c25c81a51b1e2e5494e80071361033606580d1019a003c25c8caf007e0ebc00540af82ba0fa2040c00f19f500fe19d80091136003c25c888b02b22ee422b80e3007e2e2c1e280af06de33642c186331c2e230c4138801010217d2057c33b001202ac02480af19b100fe071833b001205645dc803f01aa0d145aa40d58676003c25c80d51362103c22b812d072a11fc17c80531c69038e00784b9067600240ac8bb916e204345c580d513620d445f680e31d4e2d52071c33b0012056400784b917722dc40868b8b01aa26c41a88bed179a115c207839308fe0bec24089ed06522a6c2868cad17c21dec2ed87cb0822088c071812f10ae124a086c159067600245b88bcd0c1e32b419d800902b22dc4092836f021904960ac833b00122ee45f0800f0972115c24541098d0e1062017c02f01a103ee10991b281a727b454840af8c6634dc5f0401d977219e45df400f867a007400785cd02d602bc74781870fc6184c34f91bf01a605dc93d8b310ba2114c00d8d1d1a864c2a057c00f003a0cf400a8109075e0ed41dd80fb092a02bc59891bf297502be0078015067a00742e6888902120ed41dd83af01f6125409a80af00320e3c10d81770eb2142207dc109075e003c00a80d107760cf400e85cd111205ac229846d003604941558483026a03ea092c01501a22034785869f01f5042600e8caf003a34c4007801501a2014419e801d0b9a2224084875b0eb205dc662833d277e1b22084c0af001e0cf400e85cd111205ac363810908a64e1c10d87611982463a084c00f002a034407dc051118502be0578453003a0ee40078caf112e18e419e816b0e66330402980fb23ee511207dc38500320834a2940af83320ee4007833d003a1734444816b1e9237641c486c902ee130c99081df0031011e0d58450801f003c068801d008e0afc11e80490196042401c80af1e4e1602057c00f01a2007419e80af150a011c3ac810901fa0cec31781271942189c8bf8cb6808f003c06880cb0676007419e81250c5e175c0238eb128ae3bea023c01d001e034419e80af024a18bc2eb8e8f150a03f402394dd117203ec8618602808f0074092862f001e034419d80af067a175c747850706c2223c31e80530dee03f48ec815f2166006402393610402174400d8603104e14b42af859282bf10c415f80cb03320c8a092c00f01a2007409294350bae007409283b9112a003c068833b015e0cf4542815f0d7622ac86285b082bf007419e8e8f033250d407e80cb0bfe4d840fe4125801e034419d80af003a03f421882bf01960cf411c8cc1039a3a3c0af81251d6217fc15593610ba207f6a2b8a16839b007419e8a85057e1d8425e92490bad057e21c8817052e0b3442c8324815f007400780d101960cec057810920ee00e46bd88be815f007400780d101960cec05794351e9a057a057c00f01a2032c19d804909661b3c00780ae82db1d7c10f415f9dc64e42057cee30b9e0342017c0512721003e017870b005e0ed46bf800f03fa012400e865724f619f4057939101e7172c19e8e8f0666049a057c3b51afe118c239801d067a0f4c98582170b7e3a3c0578a631146101c76a938b246900be00781fd1136012400e802f0cae4b5c93d88e30cfa3eb436181e701e64c2c3868a0b1412355468685a11b8e4ab40878d2722dd03ce00e81fd113600bc4718fc6805f07f40078049003a0cf41e9815f198200bc31791e901e61b3c024805d0326282433e88bf252205b415741939a1a3b620b6c0490cfa1bfc5368a0d1d364f72079cc110ae2304a017c0c700ba01242ef88bf1186418c229867d113e00bc5348a6d021e03ca017c0c700ba34941c483b905de29a45318a6d1316283445f802f20c5057e00781fd1136007419e8e8f032605b4287875f039a283c0af8ad50abe318437b8507048a0ff41ff829d2716285a122c46f08da0b0a0afc1cd003a064c44d816d0a1e1d7c441833d1d1e003c0fe82450e3217f40af92490ac2156c237846d0dee141c1614245913607f40c981cd141e00740b6850f0ebe220c19e8e8f001e18bc31e86f70a0e014c1628603055612542e8840308de006c3f387e504890b1600e863d0c5e01ec19e8e8f0ac2156c2fb82c501be0b641dc888f14490b6619e90b3071242e487f83f910ce1fb2162c019008e1744161cf810547164c00d41cd803a064c44d816d0a1e1d7c441833d03fa003c0e680c7058a2bf4161863d00a60a8c30186c5033e06ac73e42a3803a0cf474780fb26c201f4859829706320a8c13d42c3803a2bf419e8e8f0772223c83585ad0586102c14b8403019e180a162c01d067a3a3c27041cd803a0cf4747800f03fa226c630871482db007419e8e8f113607f44088ea502da3f8c38a416d803a0cf474780c71dc6230c542816d08a61f842024193803a0ebc0e68193102242ac85641cd803a0cf4747800f03fa) (ReplayFast.packedGroup 6 0x3d3201fc015005e002422783c101a232bc028403d802a00bc004844f0c0e01640688051007200540178009089e00cc6898c170f36262401cc70b0029002600a802f0782003c25c803d007e00e406588d9037a034473f80ab0012014402494011d922a6c5f2936b13da355468689dd141602cc2664039802a00bc6d680d10012017c5f0803d006600fc3318be5005e0054703803900c2027434a4061807a00fc33180d100122f9c4018be515e23a44668405f807e0d04030405999ba005201fc015005e020400a802f197a00bc00a8077007a00cc5f68be5007e0124248880317cd00fe055803317da00bc01f80e706e61a5201fc03d002a00bc1e09594807b3c4c00a402f801e00bc19d8059001200fc00a88db018d00be00a800f0972023401f8059005e003c25c80d100122e2c5f6917b17ca001c504803d00a2334497f8e151582284c5f586770eae35c201ec059005e005402f95830079017e01f805901a20024069403f802a3c4c02c80cb01a200245c5801519760054007803f09710166017823d001e056467d402f805e005446c8891002a0164055802f1cba003c25c8639001500be041805f005d020e0418058805f01640178015012e03440288fbb015600cc98584e5031900be02c80ab01060334017408382b202aa017c059002a025c017405f80b200540f480aa80b3012402c86cf0106032406a808301922e2c068805f00b103565f480cb1d99034e00792fe80bf003c25c800714121c0400a8cd11cba017a064c015019201640658f89202e0122064c01501920164380800f09720344a0c8059009219f43678033001e12e406a80d30b3e11d45608b8c81a700cc00784b917322ff400380d281ab012402c867d0066003c25c8b9517f230a40038a091fe103260f4801480b3020c02c80c917ca03363178015001e12e41f081410ac50326319808302b203246558bec8193005446d800f10aa031e68d92fe80b3020c00a8059018e0b7c5c54059982600cc00a847318be1e8402c8b76818f020c00a80c705be2fa2063c0490106031c00784b90676001c4f684550065031e00a82df17c1020e00a800901a2233c19d800f053612e2019c00f0972020c0198bcd00120cec0688015011b138c0054083802a00cc5e68081801201de6d680d080c30344004935080b70f04657403380662f3c657801508e63f0a01fc3cb00bd00ce00a803305be2f4a019c033007e00541da86072202139c449403f80b60052019c0150e162f6c23a8bd6802b00cc00a80d5002a0ee4019808d019100ce046801507d6368a00ac033007e003c25c8015015602347a693a0802b00cc01f808d002a003c04083bb018e09448f4821901060514030838d0f0a163c2818453050214d40bc807700910206019803f0c8247a4040406187723102019c00f0972031c06d808d006600fc0308c8d11c633847a593a080c3031c06d808d002a003c06680ff00921aa42e6806110c103fe007808d191600ca046c00f0972005401f800b01960344004800f09720054019808d17162ee4003845713621e046f88e1f1a861b2c4e4408d811a036e00a823c811b032c04680c7019b00fc00a800f01a247a431780512012003c25c8e1f02a1031e01f8081802a0202046c0cb01a20024019800f097202ac0838bb8802b023406683c5002a031c064ccaf0191031e00a80cd011a00fc00784b9019613ac06880ab001229fc5dc401581b602340079397006600fc0638f4b002a0342066c0ff01a200fc046810d019a014406d800f272d043604687a281ff036c06580390249038e78d8bc081b7003c25c808d01c602ac02480db006600fc07f80cb01a250040048bb916aa103c0f386cf1d2503fe04680e3019300cc05580c90091038e04680e3286a172ca9640e3801e038c065808d006600fc19a8e8f10c21b2c7a58d7b266a151480f40e3875e32bc068803f00a2023400784b91c3e390206dc033011a327402486cf001e12e466080db0196043206dc03301931b3c0078860811b038c06d80ff104e032c01c8757001e12dc6ed878f0a020ce4769808d019104be32c867b0ca9041e708804881ff038c06580ff0cc6036c083833f01c503fe06d834101c603fc092c0150092032c019800f097244c48e340ff81b603fc083c3c50c2a0bca07fc0db01fe00cc00784b90c4a012436781f91b7a2edc3d38bc081ff038c06d9435067d036e06d80e30196041a071c36f007e55c206dc033007e003c25c80db01c6012407f80d1280200241b78bb917da348c5368a0d1fe22f3207fc60701b600fc07f95988043221401040ff81960cd407f8c7701c6142a07fc0db0c0e032c07180490bba13ec6cc8883066a0f1c0078a7501fe03d462c84c51f8207fc2238dfe81c7036c01986d1024a286c0714125801e12e4086c0d100123e1a071c3fb0029036e06d8757001e126c30383350bf6213206dc36f0072381c019c0db075e00fc019808081b700fc5df800f0972038c06d810d182d036e01f80da821b032c32d80d081c700fc0198b7717a632bc5f2800901a2032c3dd40db98222afc019c03f00662efc1dc8caf07d62f9400480d10196003c09784b8806700fc01980cb01a201440078fb1097100ce019800f097200fcaa58bbe806700fc00784b9006603440288fb0806700fc00784b9177e115c0658c1701b6))) (q (q (ReplayFast.packedGroup 6 0x85e1c88f53042e086e58e81fc842f1edc5e3420184360e5c1008bc70f6e2eda100cf5304360e5c1008bc3073a2d441c881fd194e2c7410b8bba8403080410d41b5836a0f8a10fc6710091086e5c4821b170e0e8c5a68f530722048c1848f2f1712087c3d294da843f09448fb838d110a493c27f923908ce18aa10dc1e30f4a2e547a9839120123a3446142198cea012210bcf5307220e5c1ce8b51023e08045e18251199231048fb838d110e114c0e781d7041f34dc8a8804884030e5c99f41e982460c247978ac5151e18a41268aaf03d20bb417a8885249e12fc3f841ff805e536a0fec2c91afa130c4428fa683f30d7c31541e982460edc1c541d5910a1d6c12c875903a9077e0f383a30e220a5424341d5824e0e3a0e6c10524110026004847c837b002485a41b1801213720d2c00924f906660048850832700244af418d8012191a02bc00900ad010e0048042830f0024709416f801240020b5c00926b905a6004901a82bf00247f941598012474a0a8c0091ea90516004948082830024a13413580124442092c00925b9043600491368213002459641078012172207fc00907a103e60048b8081cf002460c40db80122aea06ac0091791034e00488e481a3002461840cd801230d2065c00911c103260048c38818f00245ee40bb80121912055c00917fd02460048ec4811700245f7408980122e6a02cc00916c901460048c2a808f0024611403f8eae434a00fcfe708d2007a01ec0090112306461c847300b21b2c3678049007a209c7c093a51ba6217201ec00908e6306461c8bef0112016436780490ba61b5c36a86cb0d1a2aec01e8a6914c629bc4f18ccf120a00fc5d993a508ae103c023808b02aa347433a8a7d0cde0144299833922be080c03e818101221184167883905aa006c615847f072204a466f409187aa186c0b180bd0bd1022e0048bb307ce0fa443f8331065e0b6c2f3805709a2308a028c5d30cea29f433785330672457c03e80f9024e05ba023c00918722ecc207845718321b3c02485d30d962e6c00592dd006a05545b2867514fa0c246648127287100fe2e9808b0122334c028803f22be011c53e942e81231d7c2b78f37053e0d0c1fb8171080601b48f7403f99a601448af804714fa3e4401f408b8ba60cdc17f8ac922be014433a853328fa42ac01f405182e201440bb403f9a3a360453e803f003500f60048c190d9e0124365808918722fbc3468abb1b8e348c4518b9b0b5e108419b82ff1592457c61190cf0ee20b3c01e801b10ba05d43b7803e80b300245f7868d08e61f0c42a8e1f0b5e02d445f88c305c23b8c4138453067a0164048809d08c225f451e883b0116019c2a1828d0156101ca13947302f6012475685b900fd02ae004868d1576228c7498a6914c629b40f389e3141a2d942a591b902f6179c5c08b9b041e186a045c0091c3e16bc19e88c308a60b8405a8081157608fc21088a31d2629b40f38a0d16ca1c248dc83cf0f522e0202cc0091a2e133c6158a090eae34346e3889f11462e6c3f9840700b23962044c009183230e45f7868d15762ffc93e80811c3e16bc0448049012e108404580790a8614cc11f88a71856402c04ec0b505c20f6a04bc5b70d1a228c7498a6914c6079c0f089e31aaa330c2f4860d0176023617087c4811700242399427198a51f2044c5b70d1a1f0c42a80b5118602243a98a63140e3a144514089801202246114083911a1e641cb8b928103108c0ea407f9012064c4fa8a09219101de07e80991d7a097a039c5bf22c9018631881011e8d017e0ad823e80b73e4412740598fd605a43f44005800a28fa028c75d292a4c5201fce0303ae074c33a948d01bd00f67018c271a3a400c3ae817680730a742369166806710cc1478f5a805f1e945c440158b96379c19e800f01be05dc0b9801b08da0e241c7924b04b20bac28290050012006c37d862d1db60c3478a83d0801f0cf410d842f071d002600a800900b63e2406880590092014401c803300c2003c5fe807f17ed003e02c8049002a002402d8f8901a2018433e800f007e12e42df802f13da34344ee82e906a500be0178009001e00f424d805100be209c2fd80150782016c19a93d1089e29d404c80590eae1bdc07e804900723bac2d084e9021e14a418b406180be0024017803d001e126c02885fb002a0f0402d833527a2113c53a8099095201640248039154e305c5ad8bf5182220b441780731aaa01842d08749022501ce01c8015005e00242278c1700b63e24068800f00a23044401805f105a2fd45538059009212e4534889f082e22840848d3680c3016c01e8009005e003c24d80510bf60cd400a844f17ea016402485bf16b6017c01c8c17105e20b49e88aa7078229d404c84a9097235544aa85a1065e044a02fc03f117d016602c805b807200fc10b4059805e0024007803d09361d5400a403d801200f402485cd00b500f601e805901a100f601e8c1d00a22fe401c8c29002a00bc004844f182600cc33e8f8500e5016e01e8039002a00240288bf9005e113c609800f27ee381c41386f900be46fc02d8ad5198e4d6c901405f8012005401783c100f652540458339063d016e004802f2882003c382898480a30054017805b001100f600a802f078200243bb803d195e00e4985403f802a00bc004844f078200fc04b88cf1a12) (ReplayFast.packedGroup 6 0x1fec3a280e701b61fcc1fc80b30d96069436786d70daa062404483ed08ce015c4c5812502ae118414289550e8a16f42dd818100d20bdc4ea894b1bba058c2008a32830316ec2de874508263a641f28225133e004c51889d51bb9055e4c585c104aa10cc74c82250c3504964c58745106a255481a85bd0371015e04482cf01a2036c4ce8a2f00ae0f941f184130ae5015e04482cf07a6039c06880db050a0a1c230861b0b8209540c080ef082604940aa81570646086402b8303095201f429f951d0afe4acc1ae890c87db039c36781bd08a2103a1f1c3ed0fb2055428c82188373036c230805704aa089474c418981a2062406a845707c6039c36785df066a105a059c7f301a205441a982d307f21d1421780b3011206e42ef8419118510c617f82e50035106619a845308ae48840bd80d50752259443d851c837302ac2db895d12fe40c408788c308a6115c4b280d481671ff43fd874501ce036c20c8431106620d405980ab0b6e255451b899d19e225fc347903104aa155423081b907d902ce05988c2886310643fe87fb08622324059c7fd01ce036c3f9845d08be119c2dc8679089e01640598c990a42232a059c6790b7210cc4fb80b288cf115c22ac0d508a3234c22844318e8a039c06d80ab0b6e2c844aa8a37119228bc6788c910d1e15dc2aa44198ffa1d1407380db0fe61f24218845701aa234c20c8451916a22cc1818cf4889f329c226c0f9088b1ed4063443f81ce03540908a7100b2329c07c443381de278c4c585ed0ee63a62218c7c9119110be1bc80d088470e6402c44198b7219e44aa88c913ee117422f87ff0ca10fe6068832901120fe40c481bd081f385c06a43f9865202241978331064e177c07383f901aa384420744178d96069416788891d6e102e3ac840a881f115c0738e1f1c2e02d43bd86cb034a20d402b82cf0952222475b840b8042049c0c643f9865202240c4c8d303110b4e1a9815107f20b4a200c9a307d90fe6687808a87ef439c1f9c7b501f10fbe0e8817c85a7054404583530fe60b4c1bd837f01aa16bc22b83eb81a20f8e7b4805086ff03542d78457061622e416680e7078e069c1e883cb0bfa0dfc191915b07c218c431582ab09fe19821bfc58907c62c7437e801b0c62186430b82dd04b22564164837f0716144407f43e381aa16bc22b80e705fe0f866a180aa87a30c9499c804887972ca463892a506450f1e06a830b059a180c56a82cd03320eee70f85ae86f70c2c45c82cd01ce03446f591d906f601641dd80ab077e0f1430185ff15aa137c19280491b3a05d40bb8b1d1c390f166f383c18eb61d6407b43bf81a223f402843bb86160b3431880d70bfa2b5426f819901ee0de41c0c75b263d0dee096838108a60c2c16680d107760ebc028837b1d350eee19e80e701a202ac47e80511bce1d6c3ac81770d923ca419143b980a20ed63cd80c6875f379c2b2875b03aa1d64172817710090e06096830b059a230c1bdc6cb03320c8c2ac82ab0325018e19e843700c50dce06a8e6501cd0b4e169837286f33a6c02841e183ca07842ec437393ce039a1b7c33d06dd0b4e07386cf01a21ff43fd82d311861f1c41a883301ce1b3c06a80db08b61d9411f867f0caa2774504854e86df172c6218123187e379a169c0d10f8e20d40de8833104e05440ae85af01ce1b3c06a83530ffa1fec3fa80db02aa0d7c229845b1a0a1d94208808906ba260411f867f03ca10740c2836f0ca227dc4fd898b120a393c169436f867a036c2da85bf0d32379c055820303aa1b221afc78101cd0d760448391021207f407c415d81ce384406a415b906620d43e3865502ba056c2ec40af8f9202bc3b241a987560cd445c911306da06a411882351e5e3ac421f435381a203343fa804681b3021406c838a80431d6c3ac8335075a1cbc8fb80208233046400d43518eb6095c56b423b84a208ea178d11f05e205ea0bccbb702f21e945e143458c760b3415f42b58c520ad212dc6db04b5000e195800281031a4c040434390fa1db20eec5b928dd070e0ee81c285370dec14d42398dde08e21a0c6490d890cfe32486fa80471924011433b8c9215020bec64902f90cce32486f6809319cc02443258cda0122191c66f009105de0bb804886431a9c024431f8d56012218bc6af009105c60b8804882eb05d402443118cca0122186c65f00910c2e3548048861314bc02443038d5a012217fc6f500910bee376804885f31bac02442f58dd20122179c6a500910bbe351804885db1a8402442eb8d3e0122174c53900910b96379804885bf14ec02442db8a66012216cce0300910b3e2e98048859b173402440c38db6030a162c2fb09b501fe348807e84b716fc12d41918d9a190a001c003032107261de81c88587433c3ca41c38dba070a160c3b30c090afe46883f2855f465406642a78b720b9214dc38108ed00b6016830a852b493c1604167a49e059a089c3ad0f0d00060008112806300c43e6429380f63c72147c3ad054d0a361ba84a085030efc200425f8eba0a4a127c5cb108909163ac9238847b0cf428242398b96188a111c3ab273105fe1a1817e842f536c028420f864203e20ebc10f1ead05e65db83911ea62e1c1ce8b5119262eec1288217023e3e840eb81cf23ee114c2378887249e05e45e38cc9041e31020bcc4531e3234dc5e281790091)) (q (ReplayFast.packedGroup 6 0x1f0c1d485af03ea0144757881b0d661adc17788d110f221bc18d88271086035419d81db040e02aa1d4ceaf103623449f7439b8792051438e42539fde1b641298e8686bf0c2c16684070e021b2c368832506460b2c0aa80d3088233d42ac86030556058c1a9d4b107ce2e9219cc69d05ee27fa165c8b3116e0b2c192832319125452187c2e90649056e0ad80c683bb1a0c62481dc86031f5c3ea88330a490be619c91e301310bce16d87ee85db05c41588f3702ed0b4e37087e885630b7c3ae87e885431d6c73d428985d2119202dca9d0eae15bc3f482e905be0b6c232801b085a016a143c7e905b601f2142c8bf1c761c22039c073015509f617482f90649099e31a85d484330b6c192421382e20122108c3470736083a015c02b06a5081e36d8dbc838719dc7fd82ee83734efc3c1838882a305dc19140af815e031a015c02b02a106c600d8b1d12b1047608e80d480571fcc01582070021056e3da804681e307541228959249e490a015c0110fe600ac2d4815111a23abc104884310ea011c063831907e502be36d93fe80bf0b84154402b8362022c10880ab0b6e19dc01580d50022034406d8151008e061c1778eaf0ff61ff436d8213037216bc22b832906620cbc46487c9106a20cc0ad89f713f6278c4d180f107d202bc02f40f18b6e1034158826b0062118449685ed038603c2109c95513ee194c32881550f8e232422984570b5e0cf45984211836200443f9815105de1adc19d81db041301440fac3b5008d076e75788d1008e4bbc0e5924f03ea076c00d8b1d061e21c20fac8831e5e22d412b82c72701076e06381c70e4e1ed407c831910f1072e012875909fe3cbc26441b184260042015c0110056022c1098011036223743f9815111aa086445d41b1841200443f982a102a100ae13387f30022237401588bb02a100ae13385df0412004446e80d10cee05441778eaf0d7216e418d802b03b607dc396805903ea072c24f839107620ea407c808901da06c20e5c1f3163a01443a581f700b2177c2318469091a16bc13e8089066a3afc0e58235296e0844955838a84fb16e4076827c805700440a88eaf06360bbc2dc867704ce237406884a31bfa129c231837501120ecc2d7802b00b20144076874b04fb5304685427985da0bcc03e42678022099c3cf815084cf082400888dd0fe6054467a82a1043316ac24c8878805700442d488dd0fe600aa109c6b302a1082600888dd0fe6054410488dd11763abc38d871704ce0c6c2c883750945082667a86b7116507862d482f90e7506ee1778dea8373425400841b180b2022c6ab80c683531b2c191419fa49e06c49de41978ca224cc38641899d0e4e4c7f740118022011a0c2c2190646156c4e241819c2216ba0b2c3e101cd058e2e58fe481f7150c07d8f92826f0b346f3412582ee0122085ce170b5d03ee13e91d907f902f60d283bb01a902ce055887f1416281c6aa8cc3074a01a2053ccc3013902362d1870880d321fc05581a5011a183202bc1bd13cd00ae421886e80231fcc0a8835300ae16bc05e801100ae0b4c068835302a21ff43fd80e70fe600ac034832d068e035406d8f69118202d43bd88c30166029c028883503c21b3c11f83d50b820494077841d02ca065c4d8406980d20222053c8c1106a027a034c05702a21fcc06887fb0ffa0b4c008802b00d1027e05a877b08c101a619385df06be3da4461841700a1010604f80fb035d00ae19385af01a2114c0158041011237ac21b83ad216e34140cf836b06da38a407d8213051e027c06780230605010606a887f01ce036c196845b08b201040f083db07b2118411f894b0b821a3c077841d19d2278c48c8a0902ca1b3c825402b81aa116c22c84530bbe21fc19385af01ce036c02c803301120cb401585c108c201064198d148057116c22c915300561b3c36a810b02c900ae076839503ce116c22c91531b9a293c36a89e9005610744914033886e42dc682922f06da0dc41d58e288023054402b85af05a6177c06883530ffa1fec07380db0fe600cc02880a7002216f42db80ab0082114c22880d508b2116c19e816300b201a40448437216e06a471484d3223501a60f38069072a03b449d81371a2e09e408b4163a3721e7407c404180660faa008c03300a2054402b80d106a61ff43f98f6901ce03442d78051037a3a6c36a86d70da21d144f88a2312aa28bc05380bd01aa1164230841112ee270c0208289041200446a6879b09ed010623089cf0e8a32446ee8011096235343ce8040817b234c76e40a79dae039a019c05705a6034401980e70b721d1418086790b721b3c3fe87fb0e8a036c2f4895513ee07b40c282f7129616e44aa89f70ca207b43e380bd02c206ec464403385a603441a981510ffa1fec3a280e701b61fcc01980ab034a16dc4aa8a0b08a2035457a904b0ae622fa019c15100ae16bc16985df0fe600cc053845302af0b3c1d74033859e37ac19b8eb711120c5c181875900fa05dc149803301ea2b44218818c814f0d4c169815101a21ff43fd80e70fe6022405389b308a20492034cce91ab201a2092c0d50112036c460877b0166209c41a81e1047e0d74a3540b3816a1d9446040a78ffa1fec06d87f313c6262c227805908aa01a60768395014e398c554823f0ee617842f54037831a043c01b405785a603441a981510ffa) (ReplayFast.packedGroup 6 0x7d419281c522b63ca4754814b071a09b402a403b902a1aec16682db064a012479481d11f0247ea000c023140a0134000803b007e006415d8023111a296c6a7877914ba24146a58437080e02b4229813d273a4cc422b922117522d3c63a82c50b3500fe2e58335089210dc3098e8f0a8a2224093803f01bd02b63c081ba8077008c502804d086e34d40008019004622343038543080e018c5298a5b14ba266c6a789050ef211fc24088c311821dec0db82d50efe079c0f280ad169d000615d804d1a6a1aec2a184370046006405d848f0406066c4468a511a8205f43e1803b176e2d445df8b9f177604ac066845d0b7e01c46618261000100ee5288d4114a62774066811104e6115c01d857b1dd62e920beca511a82075c5df8bbb019a05f427e807083af29446a080cd08a609cc0be8457117a3a8c0eb8ba483371aec16680a1033617fa088cb5715322d3a01dc45b08b2115c2308ba5139e1684088803a81430b3405085fe84ef3dec43b42739e4e22fc3678bf483eb01245948322839b22dc18488b88397294c52d89dd141a07042df80cd0db6114c32981551cb107065fa86cf287d05f69cb80cd26fa04aa050c2cd07a20f2c2fe403f87de05f431580a1007d06be19a81af047a0a6413841bb97a61ec4608404d809a3ac4011949f010d06660e584ff067616242f8414f97aa3084071893e827b40a43679396826b0334031d03d0f624e72026c335116e22e403185cb04e60132031c8b9116e22c415d8063026a034a066c7811a6e2fd2031c0bb04ed01362e586030bfa0414316830880470354011811b009a10dc69a88af0b5e046c22b8063174e04f405580cd029e34dc166414f87f6014429582db07a207d209ec3350b961df477340638b5e115c07383e1066a172c74785450c062b540cc8e1e809b008c19a80d500320134066814f0d6622e4a6e8817102a0414773837106da02ac1d58237004a1d7c7eb885f059a14ac028404d818e22c402c8ba7101e039c45c81e70cee0c2c75886cf293e1c3407c8a0b009a24f409e8e11118603842d7845325ed008e0118eb1088e527c020c15b01f1008e06a8063039a008c21b85af01aa200470b40239002042c02380cd0a92008c3d780f880470cd41d581c1222608c41b682f9249a010401181ba84bf123c03e41cda0ca018e0e6810300c6035c05585af01aa2a641e341cd81ce035400c8059039a097c0e680d3116d097e21b85af080e200422b8df31362266c6de86cf06bd073606880e701aa073421b8d350b5e206422b8f6900a238441bf41cd839a02ac05d825f19c6041413bc1930bfe12ec7f1425f81ce0efc06a8deb06fe088e54c85ae839b0cd42e588b91036338c08281cd06e20db40128ab483370b6c1e8414f81a6046a06ece8f0a8a0dc204cce6500b1021619a823103350066173814f06d6088c029839100320e0c04286bb00f20cd412f888901ba09dc40c91e10132231c30184df024e1e4406f92fb02f909c67c091c081330cd41b4819b04e20264263856b10da1fe213bc14f0d760e4400c82e70706021411183351112097c15d80d3116646c41b4827686d700641738383029e1aec15d8079086e286445b830999c6034a111c01905ce0e0c15d814f0d76014c05d8223091d0b9e0a786bb05760cd41c88621020622c417380850462180c26f872f01be07140a5826d05290b9e0438018857741940b7427780a61cac13b824d1fa9053e00c8335072234d4458836d06d6041403e8235070504d60828ce2810b172c07e822d0492021200cc0d5066a0e4400c80ab0b9604d444480dd01f2053c363839f0246016206ec30b0b960cd41c8904700a6097c21b8d3501ba180c4638ad509be049c192838b049a10c206ec33501ba0f440cd83090131097e2e5833511120e441b682f9116e22e408284bd19c617f431680d2826b172c06a8335072204d4082810300b2014c1cf80f903823ac412f843714322c141b594dd05f22b84020802284bf035409a810300b20e7c07c8105066a0e4412f836b29ba527c17c823101a201f4247862d01ce1b3c15d82e7070e3bfc2148245272d0b9e74d810c8577486c1bc425f81aa04d40818059073e03e42e58335072234d406e82710bfa18b407386cf0336026412f921b00a23a6c74780d084bf03e419a812905760e1c909810d00363a6c12f80d085770e149838470833709240cd8dd884e30cd42fc84df091e1e44124819b871609c40e982e708e104d62e58335072234ec1b682c7086e34d42248eb101ae17fc301805909be0e7c07c88c70f22049c2f9817d01bd006606a8391026a181c19a8f271a6e114c22b85af086e018c72c90b706da0dac00c819b1c520aec90d94dd037904d630380d507220c2c16683b3020a040c02c839f01f204d483280cd037616bc1e884571e320344a6e82db1a6906ee08282cd061610dca5081bb116e0be403e855d09be4914192413582060b3418580bb026a2b541e880492942212c6f543b3859a0c2c19a839106da17fc30184371a6a2b542b3832511661c7c1e343a9940a035218cc79b00a1098e0fb863b04c5081e12b808483eb0b342ff86030e3e156419241db8f86061c1d485af03ea014417786b3011616e4757881b0d6e19dc468802b01b6081c2d4815b02d20cec07c81db063202ac43886db104e1cc44ef85e6840f)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c08c400f802a000c00780a30172379c2b4875d031102e603180e70d9e000404480d506c2034c3038059072a379c2b480f30eba1d7c02880b91ace0cf40f386cf101e0d8400082e1118622fc058841108a6209c49a853d071e0e2408b91d9115e03fc13788730b2a157c3888603141603849c440a3801e018c1b080d3101e000c30380a30c6202ec1b088bf104e15bc46184b508a622bc29b40bb8c621b2c7f640a38002018c100800f06c2034c407801507a6000c4468a5314b635644ee8d4f141a1de407b82e1118622fc7718453104e14f420391d9115e150c0cd8f910172028c079838f071203fc137828510e619fc2ca855f0e22180c07181b701c202ec5548e0f04560bdc11f894b07b605842bc812e817741a45c340a3982215a4037c7991825003e00a800300c601bc05186311bce3fbc62181230b1a130c19f800f028a19aa051c01500c601bc00080031bce0cf407386cf01a23b5c02887590eb60464093917f067e230c45f845302662002037c00300de18c407b88c308a6379c7f78c4306de498a037c0f70002018c10080150006223452d8a0d118622fc229806f1bce02ec05181d1067e15b409a87b1029e4a4411d8086826b2edc5ec8b5300be38546b581e713ae19ec86040a3867a101410e917f0d92028c19f40bb800603dc45f88c308a615940f8406fa0c601bc05d833d1bce15943ad86c90eb207449c5801b02670e2411d80fe8233379c2b2875908da11bc093921f0c5503de031801501bf1b3c60887b10f55033e29184ae802b018c0018001061600ec17f8431002a0c2c1b0829d01a609c440782db23b502f6386854d06710056000806300060c2c01d82e5017a035c2ff86030c322b54676821301a6338c8eb8014817b018c001830b017a18c40b18101039a476426f80f70702062205ec00100c60c2c01d86cb1186114c21882e5055607d402485fd0c320cf46f383af2496003c263819e8177418c0ea8de68077008c19183250c620aac56a8192800700ec0018063026a052a056c0ad177d01a61db81fc807701a4185800302de018c000880f1172101c75580710896394c15e82c70076180c2fe80e10176051c0a4827b0016458c2d78b850402383a034c00300c602f403180030616028405d816f00d2180c56a81f5064a074436586fd1fea4e5c2c682c9010d01a6000806304020c2c05085f90202338c034939720120f0473c855680d30c2c0f1937b0652155a001c0cf00060c2c758843900c609cc066882708a614da001c0cf02fe1aec35e830b0cee018c000800301aa031c055818701ce06942df83bf067a379c3ac90c50172046430080bb025a1cbc06f81550ca627dc4ee8d5512aa282427786d300d104661e28d470231000e067830b1d6210e4152867700c600042ef8201111a294c52d8273019a35644ee8a0d117a114c099812d067a0ffc0aa86530caa21fc2e385bf0b8a15e49b78b8d17762fd45e78bf704663f6c00184ae82670804066845304e622f44468a5b141a294c4ee81c10b7e194c0aa8d8682330aac5a29430819f05bc0318001019e203c45c91d9087605cc1998173019a09cc2298827103e066c7c881330bfe180c05d8ad50abe331c453829d07ea141c06f8593023104ce40f80f70265066e3ae85310fd104ce05d81a105562d1409985fd03b22b542af8cc7114e0a7428382a282e70b6c024811185da05d47c040cf82de018c0cd80ab01ce0efc0888333067a379c3ac875b019e17fc30180bb15aa4314861872f0abe22e406f83f102e62c740d440cf9bce1d6c3ac833d15a2033c6a18453071e096436441118336018c0b7811119c60dea0cdc06303360ccc13980cd104e114c0ce85ff0c0602ec56a81a71172476426f855f241a06a619e8de70eb619ac397838f04b21e2415141a7a186379a0cec19d00c600040cd80cd08a609cc413816f212602ec15585fd067a0ffc20291d9087622b42af911d05c61b220cdc06302de0444671819b0bfe180c56a81f523ae0c940ba81771b3a3fd470e920c8337018c000819b033b0f14906419b81760aac0fa85fc822305c40fa86030bfa040405d406380c618b42e582bf02dd018e0b7909502220d140a5816f02220d1484a800102fa00fc0b7811100c60d1209ecb890f4a2e52088c16f212a0444166813d0297035411180aa827b044416680010236018a088c00102de4254359813d01aa02ac2d78457022234dc3018ad5029504f6000816f023604f456a814b00c700044468a5114a6266c0b79095174e05f40cd80631185066e36d8bbb174a410c20484572982193c1a9417d971a1b6c804414ba12a1acc0008049011e3f3c0ce881b089504f60b786b30c061acc0478b411f9d04ae63b8245249d046e0bc83a329ad04461558d370352230a038c1a7033a01363018ad5009100fe1cb817880772b5486287ee80470b345928324803307d43014001809a34d435d802300024674223801917762edc15d8bbf1a861e9422983350c420eb45e19221220900660268d350d76008c000919d088e10dc00c82bb066a0eb44468a511a8200fc08d80d300e200ea01fc0190046013469a86bb0002467415d888d14a235041d68335086e00fc038c0cd08a602b43678e6d1f4a01c2056c457175100fe00083ad0c420aec0268d350d76008c8ce8103089210dc166860315aa) (ReplayFast.packedGroup 6 0x329c112951e801302a416780910d96000c00080ef01ae08040048e17002a2eaa004cbe7111a29744828a5b1a9e2e4c55586d70daa1b2c45e800916ba00dc653947a81df02a416786cb01de385c07bc015239903be05482cf0d9605bc001800101ae209c365801501de329c00591cc81df06340948ddb10521d6c09340d7859e000c066c001018502a604886d117ee000c3d894ac8123000c608806f0122000c0008be5177e03341008b91111a294c6ac899b01ae2ea405680a91c2d035e16786cb0029033616786cb01873adc19a840b111102460018c15182201bc0018bf518221d140008be5019a024410094af1ff9024600180cd015a2ea460888c100062fd437286e300022f945df8827106a1d9420880d70122030c5298a5d19d224140c540d7977e0e8c1d08b5b16ee00846be40c393fa000c5fa874500022f94553889b1ffa0cc419784930186134469a87210a861a6a066c00317ea1b94371800126ca30443a28be5177e2a9c44d80cd01ae08045c880911ffa294c193832b19d2356451688c108a6116407d83d908220f6c4ff806309ea1344077869b0e41035e0018c11086e030a066c00317ea1b94371800126ca1d145f28bbf154e20d43b288bd0822255c0668201172202447fe8a5314ba0cac6748d59120a13d40c580ed069a07aa066c4370006030e3d982ad16ed02e61818218815f039c0458679015616dc8a9825b09f21354061403786fa00dc5ae40a783da0f7c11940a19a5e2a7a047c0a7047d000e000816f11a2000c06a808b011e203c8328047011204c4028874301ae16bc1948409014202bc2dc8d1f110203e44b581e91b860162057c2ef01720bd416788bb21fa0c8c95f862a8143419404485af00a21d0c05585b71b7e27b40578116811f000c104800301ae16bc0688001011603dc2dc811d0142011c06380d508120ca404784d501f2329c06640a18006000404585b901561b6c023832901aa115c0478b211192028407c411d800605bc832808881ef000c2d7816f01a2076c468812f000605bc023818720ca0224000808b015603dc2db811d01f1023e3a2811c805b0cf41cd4027943a33a44f8834f0ee9000e0a5808f02de000c0a59095028e41943e18855004e294c52e8d591336241408b80b1029e35d428d846112ee00b422b813d027f0ca4204813f1bad00b62dc8ce920ca23445d58b8521f6256c05e802c829f4e0c5d68b950ed6230416a94b2829705bc0988002828f00045f3814702931e645f4414780022f9c09accc9239502ee01f81fe811f2f04035c7991785000e001920c805b19dc75781c30bce0a94268802c804f22340418216800705bc0009095011e000c15d8a050256021c653811b111a294c6ac802717562e4c5ae84091b89009e2dc91cd08ae223452988c1104e35f43a08dbf0571000e0b782bb140a023c84a87010176009c7a98135207a115c0018b84804f1c041288147026a114c998903d08ae1d145d286db00d63ff40878026828f00fc0be41358b7234dc5c6904329622e942048dbf04ca25544d8899d2966120470b877b25aa0b540c140bb800202ea071c7b316d502ee5d18a9917c1023e46882ef025e03dc047859d16d9023e84a80f701c641947a982ef011e101c05d8135207902ee7b0813501762eaa09ac1350e8a4f5209ac7b316e632fc7fe40f784a20bbc46888b301ee21944358d7d0f2604ce3ac8d7281c723440008be71746387c3d994630d962dc441380e2800750243d9874508b216e45b98a871ffa1b6c446832d14a6294439280030465047e1c8811b1ea647dc08f821a8263203c41e87570fd6234487d81310d8104be16782f5059504ae5f381198f622f3208bc8d105de43ea07bc8d105de22dc4598ce30346078439d82fb128d03ce0ba82fb064502a620480a881c70bbc16582a105b1035e84a816e8177223452988c31c2e35644cd80a880f7316405d807b28f1034e0548e1680bf08fc3c686db00bd033e268832d00c600c420881bf031500ce85b9221006638a458840cd80b203b41ca8c5c817b16e47a840bb98b20a1a002c005107502e617a82ef016f0b3c19240a385b20542050c82709d20b22031c32b0a3d00ee18980b6801f3bac2d084e9021e04541648389025a03fa001c9dd12b6033c3a340018002018c001800f059a028416685cb01fa08048e8888d14a2350413980cd1dd6209c9ce84e909e238749c1400f80c6003c0018d7b0b960b3407e82731dc621240de400f80c6000c2e580fd1af60b340008201111a294477180cd08a647446a085a1021e3bac2748273104e221c1c78e1d04920c1c9f84003801e000c01d8063014305742d74071994e016201dc3a900c6003c00180df282a1694031800f0006037ca0a8e112579000e00780030002018c2ef889b061600ec36580b900e2016406d80d50112011c2d780e7072a079c2048df1136626d44c58a0d18d6278411580bc80e3018c001800f01720004100888d14ba2414038929b174101c600080630402000c007888d14ba241452d8a0d061600ec05086cb282a10c417f80a3173e230c00588bf08a6093441382910256218440788b900e2112a051c0b91c3e028c5a740b98616035c0b18ad507a1028e18587b717623e0440788b9080e077a050c4310d960c2c05086190c2e4e5c46188bf08a6209c16e40159bce)) (q (ReplayFast.packedGroup 6 0x19e436785b914a20acc0194043800605bc004801107422ddc6088cc900dd00de5b88cc918d10046013816f0012203c3e18855000600044468a510162010c2dc80370002009c001888d14a633a40b78009101e010c65985b901622974482899b182202f40088ba9015a230c70b94890cee1a1432588b9080e11fc1f4857d017d004601385b90006223419a816f0012203c21b8deb0cee33dc070836d20ba0eb41d58e29039600442c58f3d035d010e52989dd068e2f9436787811c22114c5d18deb1a0a19dc0aa8d6b12e20d5c5aa40378d9e19e43a98e11001d00ce0078752805f059c37e4027805e000c0b78009008e031c18c8027006616ba017c00902de000c013802f17822e7c019806a805f05bc0048027000600040178457207a01141008043006d0116013845700d200da017c16f0012009c3e18057008a013c0418a531ab2266c0388a43013e25dc09f802e809f011402b816f00121ddc013880f00e2387c70b8d430d96209c02782b1062e0c0c03e879917ee0b3c37c812703f244248e440718f322eaa022c04502de00240138003000201c4100888d14a635644cd8043172a2eb420480d31c3d010e013880f107a00cc158924f18ee0b3c16c937b008613a470e407180ae05bc0048027101e21540018069175a01c41d083a316f62d7c14782d705b60c0c407804f043e3e040e7907480e31f0c4468a5d120a387c70b877b1de21b2c9448827000a013c16782d506061be424281e716be0a3c0894069901e20f43ab83fb0fd20c44186804e80af000c608800302de00240138ba9006601ba027d47900f202e4441807a808b05bc0048027000600045f38ba3029200ce407883d0eae33243f4800b05b60fec1869478804f203c088802706060b6c0b990af05b1009e2e8833d23b229141ff840305b211bc14b801b00fa0ba418b821280271a2c022400f8cf21b3c3c0849d01620f540068a0914a61c3423c888c801b16e467480688013000c00480e7001e034402b80010006039c04580470cf216e436780d50eee0034044915300b2113c07386cf016a22fc1708833015d003600180e700021b3c006400f8012003c1044011886e08f2007c0090006000404580d5001e16d42db80ab0022004c2d7801505ca05141d740138112039c22b800b024201c2008c0090002022c00785b70156000c16780470186031419a8eb711120b9417f87591ade049c679844c801f003c004818701a2000c00880d500260b3c70f88c301ae16ba009c777008e0004045800301ce03540b78855015600cc044801313da0e9415b88bf1c3e230c17084e9104e20cc2d7845305920cf407780f9025a1ed427c401381560354073906101b633a46ac8a2d13e2256c0138f59065a134426a86890062018c00984cb091212bc4e88a2912da1f04180810905fa09fc3e982470bca03b402780b304d21e2c661896e80670004006c00d01a9003e0048003034a0b3c3658047030e000404580d5001e022400a85af08ae53044c3843e801f002400181a5059e1b2c066400d9c3e230c2d78453006500261d4800f001a00240018001012230445f3808d183d024604880a18f622f62048c00f0002002400681190122023644686790b7222fc46180b11c3e20cc23c82330e1a0f545058a0913c601a64ee85e9079a07b2007c00d001205bc42a80030002294c52d8ce913ba2834170800f17722efc5e28bc1003a0a9c7b2870905660f3a007c00d0006002445f8a5313ba33a400080b11c3e003c6088be7183e19e42dc8833014e17a2007ca51001a000c058800902de2154000800f17d630542dc86790f321d4a007c2e1117e294c4ee816f10aa0aa441989d7001e0a9c0488a5b141a294c67486791eca0232007ca51000602c417088bf10660f6449b8e9b0e8a387c4618453104e3504529816f10aa00045f28be9174600cc19e800f00d2079c5aa8ca7010d01a617082a913ae22fc4198a5b141a1c442a687b10b45003e5c58be10b7e419c007400da41a0ea40018069001a34f44468b5d07220804010833511120d4416c400d8006002404880a900d2307c0008e1f118622fc17080b51756114c41388330066055c5c9820107b224dc2308a511c3e2eac19e8a5b141a412c6a08a531ab22aac5fb80a11c32082c09684e90f8a0b24006835916f2089c2cc4069800601a469e87b1111a0e44100833506a20b64444802116a501a600480910152387c03482cf0012230c45f8453104e03dc218825901e103161678335018622240ea843080d30024528877702de21540348bfb117e0b8405a8725000901a60018a511c3e35040b780010e8a230c45f82e1016a114c413883307b2118449b80e3040201a40508327067a3ff45d240698e8a04b406287b300d22dca062c20b1ffa031408a40a194a633a40508a511a8203bc5c680df16ad03be10582b7021e13a41c482c901fd038e910803301c5037e52d8a0d1a9e294c6ac841b1cc9035e22983ae815300040954033867a10dc0194091800606ea004c0090006037a004c009241900de3cc8bac801302a416780910daa1b2c001800100122a4c5dc8bc517821d1406b8201111a294c5288a2d006e230400a80f724b600a42dd861b139e561a01bcbb9040222345288a531ab22e1c5e08bc50e8a2a4c36b86d50d9620d4230801501ee496c8ff83290c36) (ReplayFast.packedGroup 6 0x1bc36780c70f6a00ec07c406f80de1132017c77705061114086400581fa0cf401a8045011a2cc41ff807d0356001402482df05d200ba053c7f3014e00aa037c8c3117e114c4138d7d05920a846ed81d500dd029e41e8138814301ac00384571c3e26c467e8106813b02740b7409f92f6433c77b8254813b003c02d8208812f19f42df809680af23f4068404f87a611cc02b8a6311863b8c22980fd009e19f404e4057913e3b6433b8056813b16fc0d94037859a00da034ca0b1a2e0b8403440979372237c3a940918096002a000c001068100f6000803c811b00048a740838002499a03dc001019501ae00080c880d3230c2ba870f08c1017e405843480af0b34022804f05120122027c035008a10b4a0d83ff052e3e4403e82df063e012201bc035008a515201ac321102205ca011c67d0365003e906815f006e01ac043800f18422f040278d68801f05bc000808700d6003c01b80570046032c0348cc90006177c01a803b84a201ec58e823b0076006a01ac7b1111a294c686897b14b628345288d41143a01741208a6518a6109c5498bbb177e2f1401a90cf0e8a1dd402f823e8047000c0118069a6e23324034407b867a05d409482ff08de3dc40ec4079a3261b2203ac00300470b3417580f3163a01c417a862d004501c66be82c905421d647af812480470bac011406b80d6021a037c66b243d01ae025816e80bf08943b3834b0f7a27c201ac1950aa213b413586d1137e30ec26c400f806e021c007803500bd01a602e8a6480bf3084446804f94a63434664804e806b021c007804b1841003e4468057010e00dc5298a511a9634340038d41001e00d44bd8075156e2ec45e3841f18a6063c05892b90fe620242298459153a09542308251067a15b436f838f003622fc094857b018100d60008d0d0f622edc20f8cc92421003e02b803714a6001c043804b155a2ec2001c16f00be003c02383b90002003c06a800301ce0324044808b0d1a371c53489e3006a01640a08047089e019e00080e70192069404b80aa80bf003c06380470632003c02dc047018e0fcc025c3b10095003e0958003001e0e44100805b17262f54108804b0f4a307202dc003001e08041c882b904224834025c03300a6094410d846b1f41003e000800310aa012c612927718222e4c4468dd11262294c5e08bab1a1a0904451889f0f86101c3f9800f022248d2025c0030572016c025920c80b722345298d0d00ae06ec3d8868d1b8e2eda025c003111a294c68682b910aa015c00381bb0f621a344318ba10482227c00787f3107a016a021c8dd03ee32e418a82b500a9000e021804700060ee2022c1711d4a0442021d20d0007010c001815b01f20edc128821b03fa43ac7d04043808600dc0258045007d012e00a805d0006021c1db82510026086c5328fa108de4dc2022c0130421005600080451849000e00180150063031c0238cc907e50056001802b000601640458089006200541ca839901aa004c07c4015811203b400080c903ba05ac17a82cf0029000e01880370256010c0008003184a2d7402e839d01da29947f581dd256a2eac17a82cf08c61592001c0570006009e3d88b52800701741ce88e914ca294c52d8425084e34346a78003009609043bc8027047d015e00080458f622f7a01bc2b91725009e4468a531ab233a40768aa90bc217ac1a18026806300043808037008a036c06a80c9008e022404580590156107c3dc839501da16bc01887f30056332441e856901f215bc72782d9131e33c4826403181da0e5420f8c5315ba29a4195832d13c6262c6e78d29152a1a5c01840458086000408d804500ae2ee45f8841f02b1015e08d888d14a634340278ce900ae25ec02e8c5316a22eec5e28d290b6e1d1401340578002046c4468a531a1a013c52d8d4f0ef229744828a511a8235646748c01186644e45b39309179654149ac872513e203b44ad8a9509ae033c02f84590315013e0008bc1184a017462940458002046c4468a5b1a9e1de45288a531a1a2e745c38b93172e2e2c5c68a8915ea1c943ed4037806e0104009c8dd063a0ec4009821a80873324043403780a6021c019c31d1b69009e01980eb06560cb401840018002009a019c0ed204d00060008086804f011c226800182de00041d8831d0002234c0138cf5103255bc45940278002234c30e401da41a0822009c1f308d61292008c31d001b0ec465382428013172c3044005861e0c8c0ba801a8007028460f40018002000c0b78009004e001400880d50116011c04480e701b61f0c42a801303020cf41e986790b721b3c05882e1118600344d88a09099e1c34384809d08f60f3c03380bd13be26b423c8586801b33a4843800c802719e42dc86cf1eca277c058879b0ea5003667485b90bce13444ad84c10019004600080050006009c0b78009040222343e18855037600445dc801d001d00464468e1110aa1f0c0198be7026a0522002c027000a000c07380d50302009c0008005011616e400180e70cf21b3c19a8437135a277c50385e906e6038481c8058800b05bc004800517821e643d98bc319922db2007c6cf0b72294c5288a5b056633a44ee8753141a004c2f3865105c2146c2568526800b00441d0802700121f0c0b78855000200dc0218e110cf21b3c2dc80b10f020b8445f800f08f200142bc81968067))) (q (q (ReplayFast.packedGroup 6 0x74c8c780d88027013490640038026000c502801b000a002e1d18366800b007c0138b5c8007004c001801100c2483400f80530cfa06ec002801b00ba2814038800b08a6101c69b8a6507462d5a00dc0352419000e906801100060112009d20d0026006a000c0011db501365568010808b0b3402480071bce0274190806c806b004403080450eae007c05d829f04ae081c13b816d00ae08f200cc2cf05ea01440798a2b163a0a840514007859a001c6c980b30eb205dc00c4005849e18b42ea809b00ee0014125875b054236ac11782750c5246a443388690e69000e0088003006900b62e58061026e00046c9875902ee00b200dc01100be007c030805500ca024c048831d012e027400d80b908ca23741bb81fa808b1d5c2e58d93017500d603082cd006a011403694431c5202f201dc05f007638a40564003859a004400f80610006022401a804500da024c03e83ff00d20c7c0d6402d811a00b4166804c80df00840548de68013027c0378ca704ae08da000c009000102f606e800080430084000407780ee000205dc84d000102e60e48000816f147400040b585020002032c065000102ce28880008163227400040af840a0002056c737000102a61168000814322c4000409f8c42000204ec3630001026e4128000812f366c000409399aa0002048c553000102361498000811350cc0004085a5260002041d0bf000101e690d800080eb495c0004071a4420002037d11f000101b6855800080d30414000406782060002031c3350001018619b800080bf10ac000405b887a000202bc365000101561de800080930eac000404380020bac16690be803f010c043400380020cdca198045003e09e416c804900060b6c40e405185ea02da027c00107863c8490d80210535012e0798b1d00e1007e0008045003d010e00083c300220cdc9068f2104a200848a2401f853e29143af90ab10220bca008c01102dd006e42185a710e5004600d80110722483400f8087006f000419a82512442486c77f914503a636340109190803f00040088335241a006c1c8802907063f34178911f1dfe3aa412b8f2f0246344400f40298002488490d80291dfe10a2008d20d0022021c000833504a2439c18e809b0592002c24b8132802348340088086801b00046cd800c805300041d582512436329c1228053010a049a00dc01b0029003618e800d006d006e043920d003601740148a64807f49dc3d8944a807300042e58eb70c5a17f403b86b1033100de000809b028500a6203800a804700042e5883d0eae18b411c8825038e3a940d884ff269201da00dc01b02dd007e000817b223e095c6b780f525f5003e166800e8037021c00bccc92419004e000883d0eae366c169400f87f60002005c2ad0001001e7228000800b000411a82312352097a000c00102dd000e079827d0035000600780010eee000c002808901aa0d740848395104e2c7407c810d00b23e84237810a800b003c0018001072200fc0bc811f1ea60cf46ae81fc80070014000800f0026083c001945908460222001c00f0002001400988dd072207dc00183150c76098c02a815301ca040458e801b00fa16a418d80930e7e01b4221400580021ddc0078005040203541ae808907260e5458e80f9021a01647d08ca708a60592002c005001e0004025820f01120e6402c8391012216bc14681ef23f2210c64140058002012c0434001841204f4000800f073a084401f800516be003c1ce8211007e016c002c8dd063a229410a81f7002e0dd2000c001241a039c05581a5000a0164044800f00a2000c023879b008e177c1ca80d501b601ac00385af003e015a003c7430652001c20a84f31412230c6b38029058626f453484d9143e262c4aa85c3095e08943ba835b01d2017a002c12d000248340d280ab01ce014404480db00d6003c0018047018e13c41df8d171c0e209c41c80230016042406a80f90322387c2d7803911863b8c22980048017039c035800f08e60e9c12e800b0b5e00dc4d381b51a6d008e4c9899507b6027c5348d550cce184200fc4730e86215401b804f0cfa16fc01188091016298c77b809f114601a41a489548003082409e800f0722000405d8043003d0006000820880b71e945a94001827a000c000800f003f0e745ae879916bd000600782010722048c7f7907b04a63a1c2c683751f9a493c030801f08620b0400d8001063a020c651401f84023f9c00f8211170900be033808a804b05d44038025030900b618f832100f9003e03c800f008e113400780db00d6011c044805b01aa21540a080630b5e00bc0018cc9005a01d405586db1186114c45f882700dd016e007805a80f3003c104402d867a172c3168239005a071c0a281b90036075489f80fe80c70ca400384571362230c81788c10bb605342be82d5045208ac182403b88c63a2a017c16f0006003c023809d00f60ee4035814101aa039c04480db0bbe02d401781a50156387c46182e1117e16bc2298827014e314c5348a6b14c629bc50f898b1aaa28c4482803b01a2061c419876508c210444dd8977126a01bc07c82290f6a1dd41aa854710fe0cac19680630fae0b442558a5707ad01be19e8d7d04a20b24150875905160e3c14a8078807722fc41388c308a61ddc42a87c30eae3b8c53b8097000900be06a80e700f6022405085af005e) (ReplayFast.packedGroup 4 0x1b2c0c6810f018e05a43da8ceb0a2a1dd407c80e1027608841c8801300ea0094414400b800a000c04580e70d1a02ac0d291f5005d00260018047089e0072003c003008e0074063800700a600cc1f940078006031c0318047003a00841fb40018006011c063801d000e000405583f31a7201c2000c01d000e002400680610046172c01c800111121ac48624007803a001c00640098006001400580e7001a002402c8047003a004406a81e7003202ac0d28081000e19f42df80171d2601fc5038421011d001e166800f026e364c00380b30eb20c8418f8177011a01f200cc003000a039c0048059001a004406a81e700f60074053802d1db219f4052400d800601040068015803a0124009c029006d0036006801c8013000c0208003000a007405480090086005405780830056061c193924f0cee099c0394009803a01bc004800301aa16bc22b80e7003a350c01480aa8013000c05a80e7003a028404f800d00b6440c0048013016d005e00181a50132039a00ac067015202bc31d8083240a493c30085850161004e6a380aa8023021402f8463246a0ddc01d400b8006036a002c06b00070054043816f0006004c0088017140a04ac0028683001500460098003002e281400283a306ce19dc01f8011241a006400f806100f2012403882510096)) (q (ReplayFast.packedGroup 2 0x1c004800d00820074128801500920254029820d04f2012a006c003018e001c02383f30006007403c8071005204a411d81448017000c0638007008e0fcc00e804f002900260028003000e0354023800101160074073803d0d1a00ac0c3824114d229b450f89e3127a283400582cf001201640f38e650e26) (ReplayFast.packedGroup 1 0x57c157800500060024000808b000e1a0c44f8a6913c6001400180010116001c341816907b90026001801d006200aa003c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466541 : (runProg 6 (evenMask 217) (s2466541,get4 s2466541 0) p2466541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h63 h64 h91 h100 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466541 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z3749,Z791,Z791⟩,⟨(R Z1478 u125 125),Z4130,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 Z286 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,Z3902,Z1009,Z1009⟩,(R Z1610 u64 64),Z2334⟩,⟨⟨Z460,Z3335,Z460,Z460⟩,⟨Z1178,Z3972,Z1178,Z1178⟩,Z1789,Z2435⟩,⟨⟨Z633,Z3545,Z633,Z633⟩,⟨(R u91 Z1360 91),Z4045,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u71 Z1991 71),(R u52 Z2601 52)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2802 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3780,Z845,Z845⟩,⟨Z1496,(R Z4149 u114 114),Z1496,Z1496⟩,Z2214⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3920,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1636,Z2357⟩,⟨⟨Z507,Z3386,Z507,Z507⟩,⟨Z1212,(R Z3992 u100 100),Z1212,Z1212⟩,Z1866,Z2468⟩,⟨⟨(R u70 Z670 70),Z3595,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1393,(R Z4078 u100 100),Z1393,Z1393⟩,Z2033,(R u52 Z2653 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2836,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3829,Z902,Z902⟩,Z1520,(R Z2271 u100 100)⟩,⟨⟨(R u1 Z377 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z3936,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1681 65),Z2377⟩,⟨⟨Z556,Z3437,Z556,Z556⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4008,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R Z1902 u69 69),Z2488⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1414,(R Z4095 u114 114),Z1414,Z1414⟩,(R u57 Z2078 57),(R u52 Z2672 52)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2883 u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u52 Z964 52),Z3868,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1555 u27 27),Z2309⟩,⟨⟨Z421,(R Z3313 u127 127),Z421,Z421⟩,⟨(R u7 Z1130 7),(R Z3956 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1742 u100 100) u114 114),(R u63 Z2398 63)⟩,⟨⟨(R Z601 u5 5),Z3491,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1301,Z4027,Z1301,Z1301⟩,(R u70 Z1946 70),(R Z2537 u114 114)⟩,⟨⟨Z749,Z3708,Z749,Z749⟩,⟨Z1442,Z4113,Z1442,Z1442⟩,Z2124,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2770,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3759,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4135,Z1482,Z1482⟩,Z2183⟩,⟨⟨(R u7 Z294 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z3906,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2339⟩,⟨⟨Z469,Z3351,Z469,Z469⟩,⟨Z1187,Z3976,Z1187,Z1187⟩,(R Z1797 u100 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z642 6),Z3564,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u91 Z1371 91) u123 123),(R Z4051 u100 100),(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u71 Z1999 71),Z2636⟩⟩,⟨⟨⟨Z35,(R u63 Z2808 63),Z35,Z35⟩,⟨Z860,Z3800,Z860,Z860⟩,⟨Z1502,Z4154,Z1502,Z1502⟩,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z3924,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2361⟩,⟨⟨(R u91 Z519 91),Z3412,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 Z1223 57),Z3996,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1879,Z2473⟩,⟨⟨(R u70 Z677 70),Z3608,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1402 91),Z4082,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z2045,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2845,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z926 91),Z3837,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1526,Z2276⟩,⟨⟨(R u1 Z386 1),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3942,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1687,Z2381⟩,⟨⟨Z569,Z3445,Z569,Z569⟩,⟨Z1270,Z4012,Z1270,Z1270⟩,(R u6 Z1915 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z720 71),Z3654,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1418,Z4099,Z1418,Z1418⟩,Z2086,Z2704⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2895,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3876,Z972,Z972⟩,(R u91 Z1565 91),Z2317⟩,⟨⟨Z433,Z3318,Z433,Z433⟩,⟨(R u71 Z1146 71),Z3960,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2409⟩,⟨⟨Z609,Z3501,Z609,Z609⟩,⟨Z1312,Z4032,Z1312,Z1312⟩,(R u70 Z1951 70),Z2547⟩,⟨⟨Z760,Z3715,Z760,Z760⟩,⟨(R Z1452 u61 61),Z4117,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2140 u44 44) u58 58),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3764,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1486,(R Z4140 u114 114),Z1486,Z1486⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3912,Z1034,Z1034⟩,Z1622,Z2343⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨Z1194,Z3982,Z1194,Z1194⟩,(R u52 Z1811 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3570,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4055,Z1375,Z1375⟩,(R u71 Z2004 71),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2817 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3806,Z873,Z873⟩,⟨Z1511,Z4159,Z1511,Z1511⟩,Z2253⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3204,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3928,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨Z532,Z3422,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4000,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,Z2478⟩,⟨⟨(R u7 Z688 7),Z3615,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1406 91),Z4086,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R Z2062 u100 100),(R u52 Z2661 52)⟩⟩,⟨⟨⟨Z164,(R Z2857 u127 127),Z164,Z164⟩,⟨(R u91 Z933 91),Z3858,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1533,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z402 65),Z3304,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z3946,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,(R u63 Z2388 63)⟩,⟨⟨Z578,Z3456,Z578,Z578⟩,⟨Z1286,Z4019,Z1286,Z1286⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z727 71),Z3665,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1427,(R Z4104 u100 100),Z1427,Z1427⟩,(R u121 Z2100 121),Z2713⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2907 u116 116),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z3881,Z998,Z998⟩,(R Z1584 u127 127),(R Z2326 u125 125)⟩,⟨⟨Z442,Z3322,Z442,Z442⟩,⟨(R u71 Z1153 71),Z3964,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2415⟩,⟨⟨Z616,Z3509,Z616,Z616⟩,⟨(R Z1320 u122 122),Z4037,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1965 7),(R u52 Z2557 52)⟩,⟨⟨Z772,Z3722,Z772,Z772⟩,⟨Z1457,Z4121,Z1457,Z1457⟩,Z2144,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3773,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1491,Z4144,Z1491,Z1491⟩,Z2203⟩,⟨⟨(R u71 Z308 71),(R (R Z3104 u116 116) u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,(R Z3916 u100 100),Z1041,Z1041⟩,Z1627,Z2351⟩,⟨⟨Z501,Z3380,Z501,Z501⟩,⟨Z1202,Z3988,Z1202,Z1202⟩,Z1852,Z2464⟩,⟨⟨(R u70 Z661 70),Z3589,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1389,Z4059,Z1389,Z1389⟩,Z2019,(R u52 Z2649 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z2824 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z895 u114 114),Z3820,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1516,Z4165,Z1516,Z1516⟩,Z2261⟩,⟨⟨Z368,(R (R Z3209 u122 122) u125 125),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3932,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2371⟩,⟨⟨(R Z551 u44 44),Z3432,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1251 121),Z4004,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1892,Z2484⟩,⟨⟨(R u7 Z697 7),Z3620,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1410 91),Z4091,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2070 57),(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2862,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z942 91),Z3862,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u63 Z1543 63),(R Z2302 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3308,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),Z3952,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1715,Z2393⟩,⟨⟨Z587,Z3470,Z587,Z587⟩,⟨(R Z1293 u58 58),Z4023,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),(R u121 Z2528 121)⟩,⟨⟨Z735,Z3690,Z735,Z735⟩,⟨Z1431,(R Z4108 u100 100),Z1431,Z1431⟩,(R u121 Z2107 121),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2911 u116 116),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1002 u116 116),Z3898,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1593,Z2330⟩,⟨⟨Z453,Z3327,Z453,Z453⟩,⟨Z1163,Z3968,Z1163,Z1163⟩,Z1769,(R Z2431 u127 127)⟩,⟨⟨(R Z627 u69 69),Z3521,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1353 91),(R Z4041 u114 114),(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1974 7),(R u52 Z2595 52)⟩,⟨⟨Z786,Z3739,Z786,Z786⟩,⟨Z1468,Z4126,Z1468,Z1468⟩,Z2158,Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3756,Z792,Z792⟩,⟨(R Z1479 u125 125),Z4132,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z3903,Z1013,Z1013⟩,(R Z1611 u64 64),Z2335⟩,⟨⟨Z463,Z3337,Z463,Z463⟩,⟨Z1181,Z3973,Z1181,Z1181⟩,(R Z1794 u100 100),Z2437⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1362 91),Z4046,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u71 Z1993 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2804 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3786,Z847,Z847⟩,⟨Z1497,(R Z4150 u114 114),Z1497,Z1497⟩,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z3921,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1637,Z2358⟩,⟨⟨(R u91 Z510 91),Z3388,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1213,Z3993,Z1213,Z1213⟩,Z1869,Z2469⟩,⟨⟨(R u70 Z673 70),Z3596,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1394,Z4079,Z1394,Z1394⟩,Z2034,(R u52 Z2654 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2838,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z919 u27 27),Z3830,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1522,(R Z2273 u100 100)⟩,⟨⟨(R u1 Z379 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z3939,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),Z2378⟩,⟨⟨Z557,Z3439,Z557,Z557⟩,⟨(R u121 Z1260 121),Z4009,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨Z709,Z3645,Z709,Z709⟩,⟨Z1415,Z4096,Z1415,Z1415⟩,(R u57 Z2080 57),Z2700⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2887,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u52 Z966 52),Z3873,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u91 Z1561 91),Z2311⟩,⟨⟨Z424,(R Z3314 u127 127),Z424,Z424⟩,⟨(R u71 Z1139 71),Z3957,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1743 u100 100) u114 114),(R u63 Z2399 63)⟩,⟨⟨(R Z602 u5 5),Z3495,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z4028,Z1303,Z1303⟩,(R u70 Z1947 70),(R u52 Z2542 52)⟩,⟨⟨Z752,Z3710,Z752,Z752⟩,⟨Z1445,Z4114,Z1445,Z1445⟩,Z2126,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2771,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z808 1),Z3760,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1483,Z4136,Z1483,Z1483⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u7 Z295 7),Z3052,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3907,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1617,Z2340⟩,⟨⟨Z472,Z3352,Z472,Z472⟩,⟨Z1190,Z3979,Z1190,Z1190⟩,Z1800,(R Z2457 u44 44)⟩,⟨⟨(R u6 Z644 6),Z3566,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4052,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u71 Z2000 71),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2811 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3801,Z863,Z863⟩,⟨Z1508,Z4155,Z1508,Z1508⟩,(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3198,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),(R Z3925 u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z522,Z3413,Z522,Z522⟩,⟨(R u57 Z1225 57),Z3997,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,Z2475⟩,⟨⟨(R u70 Z679 70),Z3610,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1403 91),(R Z4083 u114 114),(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2051,(R u52 Z2658 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2853 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3840,Z928,Z928⟩,Z1528,Z2280⟩,⟨⟨Z391,Z3301,Z391,Z391⟩,⟨(R u70 Z1103 70),Z3943,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1693,Z2382⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨Z1274,Z4015,Z1274,Z1274⟩,(R u6 Z1918 6),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z721 71),Z3656,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1419,Z4100,Z1419,Z1419⟩,(R u121 Z2093 121),Z2706⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2901,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3877,Z978,Z978⟩,(R u91 Z1566 91),Z2320⟩,⟨⟨Z434,Z3319,Z434,Z434⟩,⟨(R u71 Z1148 71),Z3961,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1747,Z2410⟩,⟨⟨Z610,Z3503,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4034,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1952,Z2548⟩,⟨⟨Z761,Z3716,Z761,Z761⟩,⟨(R Z1453 u61 61),Z4118,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2141 u44 44) u58 58),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3767,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1487,Z4141,Z1487,Z1487⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3913,Z1035,Z1035⟩,Z1623,Z2345⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,⟨Z1196,Z3983,Z1196,Z1196⟩,Z1812,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3581,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,(R Z4056 u114 114),Z1386,Z1386⟩,Z2005,(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2820 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3809,Z876,Z876⟩,⟨Z1512,Z4160,Z1512,Z1512⟩,Z2255⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3929,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),Z2367⟩,⟨⟨Z533,Z3424,Z533,Z533⟩,⟨(R Z1237 u27 27),(R Z4001 u114 114),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1886,Z2479⟩,⟨⟨(R u7 Z691 7),Z3616,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1407 91),Z4087,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R Z2063 u100 100),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z2858 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z935 91),Z3859,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1534,(R Z2299 u61 61)⟩,⟨⟨(R u65 Z403 65),Z3305,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z3947,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2389⟩,⟨⟨Z579,Z3458,Z579,Z579⟩,⟨Z1290,(R Z4020 u100 100),Z1290,Z1290⟩,(R u6 Z1924 6),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z729 71),Z3666,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1428,(R Z4105 u100 100),Z1428,Z1428⟩,(R u121 Z2102 121),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2908 u116 116),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z999 u116 116),Z3895,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1587,(R Z2327 u125 125)⟩,⟨⟨Z443,Z3323,Z443,Z443⟩,⟨(R u71 Z1155 71),(R Z3965 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2419⟩,⟨⟨Z618,Z3512,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4038,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1967 7),Z2560⟩,⟨⟨Z775,Z3733,Z775,Z775⟩,⟨Z1460,Z4123,Z1460,Z1460⟩,Z2145,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3774,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1492,Z4145,Z1492,Z1492⟩,Z2205⟩,⟨⟨(R u71 Z309 71),Z3158,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3917,Z1043,Z1043⟩,Z1629,Z2353⟩,⟨⟨(R u91 Z503 91),Z3382,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1204,Z3989,Z1204,Z1204⟩,Z1857,Z2465⟩,⟨⟨(R u70 Z664 70),Z3591,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1390,Z4060,Z1390,Z1390⟩,Z2022,(R u52 Z2650 52)⟩⟩,⟨⟨⟨Z88,Z2829,Z88,Z88⟩,⟨(R Z896 u114 114),Z3823,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1517,Z2262⟩,⟨⟨(R u1 Z370 1),(R Z3210 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3933,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),Z2372⟩,⟨⟨(R Z552 u44 44),Z3433,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1252 121),Z4005,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1895,Z2485⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1411 91),Z4092,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u57 Z2072 57),(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2863,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3863,Z947,Z947⟩,(R u63 Z1544 63),Z2304⟩,⟨⟨(R u65 Z411 65),Z3309,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1126 7),Z3953,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,(R u63 Z2394 63)⟩,⟨⟨Z590,Z3472,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4024,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1940 70),(R u121 Z2529 121)⟩,⟨⟨Z739,Z3696,Z739,Z739⟩,⟨Z1434,(R Z4109 u100 100),Z1434,Z1434⟩,(R u121 Z2109 121),Z2729⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2926 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1003 u116 116),Z3899,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1595,Z2331⟩,⟨⟨Z454,Z3328,Z454,Z454⟩,⟨Z1168,Z3969,Z1168,Z1168⟩,Z1783,(R Z2432 u127 127)⟩,⟨⟨(R Z628 u69 69),Z3522,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1354 91),Z4042,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1977 7),(R u52 Z2597 52)⟩,⟨⟨Z787,Z3741,Z787,Z787⟩,⟨Z1471,Z4127,Z1471,Z1471⟩,Z2161,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2767,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3757,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1480 u125 125),(R Z4133 u114 114),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 Z292 7),(R u121 Z2943 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1019,Z3904,Z1019,Z1019⟩,(R Z1612 u64 64),Z2336⟩,⟨⟨Z466,Z3339,Z466,Z466⟩,⟨Z1184,Z3974,Z1184,Z1184⟩,(R Z1795 u100 100),Z2439⟩,⟨⟨(R u6 Z638 6),Z3559,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1365 91),Z4049,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z1994 71),Z2632⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2805 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3787,Z854,Z854⟩,⟨Z1499,(R Z4151 u114 114),Z1499,Z1499⟩,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z3922,Z1057,Z1057⟩,Z1638,Z2359⟩,⟨⟨(R u91 Z512 91),Z3390,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1214,Z3994,Z1214,Z1214⟩,(R Z1874 u5 5),Z2470⟩,⟨⟨(R u70 Z674 70),Z3602,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,Z4080,Z1395,Z1395⟩,Z2039,(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z922 u27 27),Z3833,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1523,(R Z2274 u100 100)⟩,⟨⟨(R u1 Z382 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z3940,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1684 65),Z2379⟩,⟨⟨Z562,Z3441,Z562,Z562⟩,⟨(R u121 Z1261 121),Z4010,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1909 6),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1416,Z4097,Z1416,Z1416⟩,(R u57 Z2081 57),Z2701⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2888,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u52 Z967 52),Z3874,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1562,Z2313⟩,⟨⟨Z425,(R Z3315 u127 127),Z425,Z425⟩,⟨(R u71 Z1142 71),Z3958,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1744 u114 114),(R u63 Z2401 63)⟩,⟨⟨(R Z606 u5 5),Z3498,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1306,Z4029,Z1306,Z1306⟩,(R u70 Z1949 70),(R u52 Z2544 52)⟩,⟨⟨Z755,Z3712,Z755,Z755⟩,⟨(R Z1450 u61 61),Z4115,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2135,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3762,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1484,Z4137,Z1484,Z1484⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z3908,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1619,Z2341⟩,⟨⟨Z473,Z3353,Z473,Z473⟩,⟨Z1191,Z3980,Z1191,Z1191⟩,(R u52 Z1802 52),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3568,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4053,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z2002 71),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z2814 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3803,Z868,Z868⟩,⟨Z1509,Z4156,Z1509,Z1509⟩,Z2250⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3199,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),(R Z3926 u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,⟨(R u57 Z1226 57),Z3998,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1881,Z2476⟩,⟨⟨Z682,Z3613,Z682,Z682⟩,⟨(R u91 Z1404 91),Z4084,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R Z2059 u100 100),(R u52 Z2659 52)⟩⟩,⟨⟨⟨Z161,(R Z2854 u127 127),Z161,Z161⟩,⟨(R u91 Z929 91),Z3841,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1531,Z2283⟩,⟨⟨(R u65 Z396 65),Z3302,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3944,Z1105,Z1105⟩,Z1695,Z2383⟩,⟨⟨Z576,Z3452,Z576,Z576⟩,⟨Z1275,Z4016,Z1275,Z1275⟩,(R u6 Z1920 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1420,(R Z4102 u100 100),Z1420,Z1420⟩,(R u121 Z2096 121),Z2707⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2905,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z980,Z3878,Z980,Z980⟩,(R u91 Z1571 91),(R Z2323 u125 125)⟩,⟨⟨Z437,Z3320,Z437,Z437⟩,⟨(R u71 Z1150 71),Z3962,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2412⟩,⟨⟨Z612,Z3505,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4035,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1958,Z2551⟩,⟨⟨Z763,Z3718,Z763,Z763⟩,⟨(R Z1454 u61 61),Z4119,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2142 u58 58),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3769,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1488,Z4142,Z1488,Z1488⟩,Z2198⟩,⟨⟨(R u71 Z302 71),(R (R Z3101 u122 122) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3914,Z1037,Z1037⟩,Z1624,Z2346⟩,⟨⟨(R Z495 u27 27),Z3376,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1198,Z3984,Z1198,Z1198⟩,(R u52 Z1818 52),Z2462⟩,⟨⟨(R u6 Z653 6),Z3582,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,Z4057,Z1387,Z1387⟩,Z2011,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2821 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3816,Z882,Z882⟩,⟨Z1513,Z4162,Z1513,Z1513⟩,Z2256⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3930,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1659 1),Z2368⟩,⟨⟨(R Z549 u44 44),Z3425,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4002 u114 114),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1889,Z2482⟩,⟨⟨(R u7 Z694 7),Z3618,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1408 91),Z4088,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2064,(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2859,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z937,Z3860,Z937,Z937⟩,Z1537,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3306,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z3948,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1707,(R u63 Z2390 63)⟩,⟨⟨Z580,Z3467,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4021,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2511⟩,⟨⟨(R u71 Z730 71),Z3670,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1429,(R (R Z4106 u100 100) u114 114),Z1429,Z1429⟩,(R u121 Z2104 121),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2909,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1000 u116 116),Z3896,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1589,(R Z2328 u125 125)⟩,⟨⟨Z450,Z3324,Z450,Z450⟩,⟨(R u71 Z1156 71),(R Z3966 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2421⟩,⟨⟨Z622,Z3517,Z622,Z622⟩,⟨(R u91 Z1350 91),Z4039,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u7 Z1968 7),(R Z2566 u58 58)⟩,⟨⟨Z781,Z3735,Z781,Z781⟩,⟨Z1462,Z4124,Z1462,Z1462⟩,Z2154,Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2800 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3776,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1493,(R Z4147 u114 114),Z1493,Z1493⟩,Z2209⟩,⟨⟨(R u71 Z310 71),Z3178,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3918,Z1045,Z1045⟩,Z1634,Z2354⟩,⟨⟨Z504,Z3384,Z504,Z504⟩,⟨Z1207,Z3990,Z1207,Z1207⟩,Z1858,Z2466⟩,⟨⟨(R u70 Z667 70),Z3593,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1391,Z4061,Z1391,Z1391⟩,Z2025,(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z897 u114 114),Z3824,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1518,Z2265⟩,⟨⟨(R u1 Z373 1),(R u63 Z3231 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3934,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),Z2374⟩,⟨⟨(R Z553 u44 44),Z3434,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4006,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1900 u69 69),Z2486⟩,⟨⟨(R u7 Z701 7),Z3633,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1412,Z4093,Z1412,Z1412⟩,(R u57 Z2074 57),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u52 Z2865 52),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3864,Z951,Z951⟩,(R u63 Z1549 63),Z2306⟩,⟨⟨(R u65 Z412 65),Z3310,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z3954,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1718,Z2395⟩,⟨⟨Z596,Z3477,Z596,Z596⟩,⟨(R Z1295 u58 58),(R Z4025 u114 114),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),(R u121 Z2531 121)⟩,⟨⟨Z745,Z3701,Z745,Z745⟩,⟨Z1436,(R Z4110 u100 100),Z1436,Z1436⟩,Z2112,Z2730⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2927 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z3900,Z1004,Z1004⟩,Z1601,Z2332⟩,⟨⟨Z457,Z3331,Z457,Z457⟩,⟨Z1174,Z3970,Z1174,Z1174⟩,Z1784,(R Z2433 u127 127)⟩,⟨⟨(R Z630 u69 69),Z3524,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1356 91),Z4043,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1978 7),(R u52 Z2598 52)⟩,⟨⟨Z789,Z3742,Z789,Z789⟩,⟨(R Z1476 u125 125),Z4128,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2164 u122 122),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2768,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3758,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4134,Z1481,Z1481⟩,Z2170⟩,⟨⟨(R u7 Z293 7),(R u121 Z2944 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1022,Z3905,Z1022,Z1022⟩,(R Z1613 u64 64),Z2337⟩,⟨⟨Z468,Z3341,Z468,Z468⟩,⟨Z1186,Z3975,Z1186,Z1186⟩,(R Z1796 u100 100),Z2444⟩,⟨⟨(R u6 Z641 6),Z3563,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4050,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u71 Z1997 71),Z2633⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3799,Z856,Z856⟩,⟨Z1500,Z4153,Z1500,Z1500⟩,(R Z2220 u123 123)⟩,⟨⟨Z315,(R (R Z3183 u58 58) u61 61),Z315,Z315⟩,⟨(R u6 Z1060 6),Z3923,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2360⟩,⟨⟨(R u91 Z516 91),Z3408,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1216,Z3995,Z1216,Z1216⟩,(R Z1875 u5 5),Z2472⟩,⟨⟨(R u70 Z676 70),Z3606,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1400 u27 27),Z4081,(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z2040,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2844,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z924 u27 27),Z3835,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1525,(R Z2275 u100 100)⟩,⟨⟨(R u1 Z383 1),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z3941,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1685 65),Z2380⟩,⟨⟨Z568,Z3443,Z568,Z568⟩,⟨Z1269,Z4011,Z1269,Z1269⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z717 71),Z3653,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1417,Z4098,Z1417,Z1417⟩,(R u57 Z2083 57),Z2703⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2894,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z969 52),Z3875,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1563,Z2315⟩,⟨⟨Z431,Z3317,Z431,Z431⟩,⟨(R u71 Z1144 71),Z3959,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1745 u100 100) u114 114),Z2404⟩,⟨⟨Z607,Z3500,Z607,Z607⟩,⟨Z1307,Z4030,Z1307,Z1307⟩,(R u70 Z1950 70),(R u52 Z2545 52)⟩,⟨⟨Z758,Z3713,Z758,Z758⟩,⟨(R Z1451 u61 61),(R Z4116 u114 114),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2138 u44 44) u58 58),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2781,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3763,Z814,Z814⟩,⟨Z1485,Z4138,Z1485,Z1485⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 Z297 7),Z3097,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3911,Z1032,Z1032⟩,Z1621,Z2342⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨Z1193,Z3981,Z1193,Z1193⟩,(R u52 Z1805 52),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3569,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4054,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u71 Z2003 71),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2815 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3805,Z872,Z872⟩,⟨Z1510,Z4158,Z1510,Z1510⟩,Z2252⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3200,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3927,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z528,Z3417,Z528,Z528⟩,⟨(R u57 Z1234 57),Z3999,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,Z2477⟩,⟨⟨Z686,Z3614,Z686,Z686⟩,⟨(R u91 Z1405 91),Z4085,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R Z2060 u100 100),(R u52 Z2660 52)⟩⟩,⟨⟨⟨Z163,(R Z2856 u127 127),Z163,Z163⟩,⟨Z931,Z3854,Z931,Z931⟩,Z1532,Z2289⟩,⟨⟨(R u65 Z399 65),Z3303,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3945,Z1110,Z1110⟩,Z1698,(R u63 Z2385 63)⟩,⟨⟨Z577,Z3454,Z577,Z577⟩,⟨Z1277,Z4018,Z1277,Z1277⟩,(R u6 Z1921 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1421,(R Z4103 u100 100),Z1421,Z1421⟩,(R u121 Z2098 121),Z2712⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2906 u116 116),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3879,Z982,Z982⟩,(R u91 Z1572 91),(R Z2325 u125 125)⟩,⟨⟨Z440,Z3321,Z440,Z440⟩,⟨(R u71 Z1152 71),Z3963,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2413⟩,⟨⟨Z613,Z3508,Z613,Z613⟩,⟨(R Z1319 u122 122),(R Z4036 u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1962 7),(R u52 Z2554 52)⟩,⟨⟨Z771,Z3719,Z771,Z771⟩,⟨Z1456,Z4120,Z1456,Z1456⟩,(R (R Z2143 u44 44) u58 58),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2788,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3771,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1490,Z4143,Z1490,Z1490⟩,Z2201⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,(R Z3915 u100 100),Z1039,Z1039⟩,Z1626,Z2348⟩,⟨⟨(R Z500 u27 27),Z3378,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1200,Z3987,Z1200,Z1200⟩,(R Z1821 u44 44),Z2463⟩,⟨⟨Z656,Z3585,Z656,Z656⟩,⟨Z1388,Z4058,Z1388,Z1388⟩,Z2016,(R u52 Z2648 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2823 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z894 u114 114),Z3817,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1514,Z4163,Z1514,Z1514⟩,Z2259⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1079,Z3931,Z1079,Z1079⟩,(R u65 Z1670 65),Z2369⟩,⟨⟨(R Z550 u44 44),Z3427,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1249 121),Z4003,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1890,Z2483⟩,⟨⟨(R u7 Z695 7),Z3619,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1409 91),(R Z4090 u100 100),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u57 Z2067 57),(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u52 Z2860 52),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z939 91),Z3861,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u63 Z1538 63),(R Z2301 u61 61)⟩,⟨⟨(R u65 Z408 65),Z3307,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z3951,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,(R u63 Z2392 63)⟩,⟨⟨Z586,Z3469,Z586,Z586⟩,⟨(R Z1292 u58 58),Z4022,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z732 71),Z3689,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1430,(R Z4107 u100 100),Z1430,Z1430⟩,(R u121 Z2106 121),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2910 u116 116),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1001 u116 116),Z3897,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1590,Z2329⟩,⟨⟨Z451,Z3325,Z451,Z451⟩,⟨Z1158,Z3967,Z1158,Z1158⟩,Z1768,(R Z2429 u127 127)⟩,⟨⟨Z625,Z3519,Z625,Z625⟩,⟨(R u91 Z1351 91),Z4040,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u7 Z1971 7),Z2594⟩,⟨⟨Z784,Z3737,Z784,Z784⟩,⟨Z1466,(R Z4125 u114 114),Z1466,Z1466⟩,Z2156,Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2801 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3778,Z840,Z840⟩,⟨Z1494,(R Z4148 u114 114),Z1494,Z1494⟩,Z2211⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3919,Z1048,Z1048⟩,Z1635,Z2356⟩,⟨⟨(R u91 Z506 91),Z3385,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1210,(R Z3991 u100 100),Z1210,Z1210⟩,Z1860,Z2467⟩,⟨⟨(R u70 Z668 70),Z3594,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1392,Z4077,Z1392,Z1392⟩,Z2028,(R u52 Z2652 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3825,Z898,Z898⟩,Z1519,Z2268⟩,⟨⟨(R u1 Z376 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z3935,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2376⟩,⟨⟨Z554,Z3436,Z554,Z554⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4007,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1901 u69 69),Z2487⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,Z4094,Z1413,Z1413⟩,(R u57 Z2076 57),(R u52 Z2668 52)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u52 Z2866 52),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u52 Z958 52),Z3866,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u63 Z1550 63),Z2307⟩,⟨⟨Z417,(R Z3311 u127 127),Z417,Z417⟩,⟨(R u7 Z1129 7),(R Z3955 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,(R u63 Z2396 63)⟩,⟨⟨Z599,Z3489,Z599,Z599⟩,⟨Z1296,Z4026,Z1296,Z1296⟩,(R u70 Z1944 70),(R u121 Z2532 121)⟩,⟨⟨Z746,Z3707,Z746,Z746⟩,⟨Z1440,(R Z4111 u100 100),Z1440,Z1440⟩,Z2117,Z2732⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2928 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1008,Z3901,Z1008,Z1008⟩,(R Z1609 u64 64),Z2333⟩,⟨⟨Z459,Z3333,Z459,Z459⟩,⟨Z1176,Z3971,Z1176,Z1176⟩,Z1786,(R Z2434 u127 127)⟩,⟨⟨(R Z631 u69 69),Z3531,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u91 Z1359 91),Z4044,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u71 Z1988 71),(R u52 Z2600 52)⟩,⟨⟨Z790,Z3746,Z790,Z790⟩,⟨(R Z1477 u125 125),Z4129,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2166 u122 122),Z2761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466541 ok2466541)
