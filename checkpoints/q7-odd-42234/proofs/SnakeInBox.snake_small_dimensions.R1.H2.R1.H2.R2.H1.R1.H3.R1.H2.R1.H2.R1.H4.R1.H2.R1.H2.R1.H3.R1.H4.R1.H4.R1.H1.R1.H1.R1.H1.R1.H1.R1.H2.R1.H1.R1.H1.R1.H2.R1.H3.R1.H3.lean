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
private def s2470043 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17181909208) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 14967087323)) (node (node (lf 647175) (lf 3383707) (lf 647175) (lf 647175)) (node (lf 828759099802157192) (lf 16107044871) (lf 828759099802157192) (lf 828759099802157192)) (lf 97322144410151951708749891) (lf 1008928926440472734)) (node (node (lf 47830433718291) (lf 3424565) (lf 47830433718291) (lf 47830433718291)) (node (lf 91880723694654925561987088) (lf 131952670539816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6241755211) (lf 13208364209366475784230)) (node (node (lf 4093911069) (lf 3490139) (lf 4093911069) (lf 4093911069)) (node (lf 12953526441) (lf 136353804124246) (lf 12953526441) (lf 12953526441)) (lf 6107586579) (lf 139104127639781))) (node (node (node (lf 1597587) (lf 208915598639164) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 589829) (lf 55528894308389) (lf 55528894308389)) (lf 12953575611) (lf 68725987057693)) (node (node (lf 139273) (lf 3178773) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 589841) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840311491) (lf 141302345490649)) (node (node (lf 18143619768341) (lf 3211583) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 105565599039546) (lf 3557187603) (lf 3557187603)) (lf 15906611405) (lf 6912811049)) (node (node (lf 8117414157133615939732) (lf 3260771) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9150449853405299277976) (lf 128658162139236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 120960776315028) (lf 7584210991))) (node (node (node (lf 1122439) (lf 7382745150) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 16107044869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238779568160) (lf 139103053717709)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 16107044881) (lf 12685025453) (lf 12685025453)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3162439) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973625493) (lf 123158187999296) (lf 101716973625493) (lf 101716973625493)) (lf 16040730831) (lf 59930565173323)) (node (node (lf 14966595743) (lf 3342701) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 122060287959238) (lf 1080995317913796782))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 12885426183) (lf 1384489) (lf 1384489)) (lf 141300197695649) (lf 52232909938719)) (node (node (lf 83418980840616371454885892) (lf 3211559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 126454038577176) (lf 11879702699) (lf 11879702699)) (lf 58829040083011) (lf 7315693605)) (node (node (lf 102815008792731) (lf 3342675) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 16912449608) (lf 1515577) (lf 1515577)) (lf 101553901283135817486237712) (lf 62129722712109)) (node (node (lf 87045020344130017658339344) (lf 3375481) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95507501207548606221221916) (lf 1008925627905638552) (lf 132507191877809)))) (node (node (node (node (lf 286727) (lf 140754200232120) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 1187845) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 53332555817037)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 16912449543) (lf 58827831894059) (lf 58827831894059)) (lf 111063963566275) (lf 53332690051105)) (node (node (lf 87421443301523) (lf 3178809) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 105565196386356) (lf 106114751783081) (lf 106114751783081)) (lf 7315529805) (lf 15503769766)) (node (node (lf 6241624093) (lf 3277149) (lf 6241624093) (lf 6241624093)) (node (lf 16711622825) (lf 126458467762266) (lf 16711622825) (lf 16711622825)) (lf 46734814781461) (lf 132507057823949))) (node (node (node (lf 73733) (lf 17249050861) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 14362001413) (lf 99517145063587) (lf 99517145063587)) (lf 12953575583) (lf 123709890978005)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 1026932878448541828) (lf 141302345474265)) (node (node (lf 84626873552489231146975240) (lf 3375425) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538930286643) (lf 119859250413626) (lf 33538930286643) (lf 33538930286643)) (lf 5436465223) (lf 8121000009)) (node (node (lf 4228128799) (lf 3457381) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399003) (lf 128658296356966) (lf 34638710399003) (lf 34638710399003)) (lf 1761367) (lf 7449960495))) (node (node (node (lf 40134926082057) (lf 141304224686305) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144904496058220550) (lf 16912449541) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 106115691421873) (lf 9298154428528259072156)) (node (node (lf 10403111059) (lf 3440925) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 16912449553) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3408201) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167217803412) (lf 131954281152576) (lf 101167217803412) (lf 101167217803412)) (lf 14966972615) (lf 61030076801067)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 122060220711062) (lf 7584211053))) (node (node (node (lf 1679505) (lf 3227907) (lf 1679505) (lf 1679505)) (node (lf 2751766537) (lf 14227767303) (lf 2751766537) (lf 2751766537)) (lf 9445602264933595480224) (lf 6376054815)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 15839568068)) (node (node (lf 102815008776339) (lf 3473749) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638497305) (lf 125358553464916) (lf 31339638497305) (lf 31339638497305)) (lf 132506252353741) (lf 68726792478797)) (node (node (lf 123705863954589) (lf 3473785) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 1794139) (lf 1153054011731837104)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 68725718605909)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 11274616849) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 1585320401457348640)) (node (node (lf 118208171548823) (lf 3359035) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 8121016421)) (node (node (lf 12684861595) (lf 3342687) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 138553095848026) (lf 136902151184565) (lf 136902151184565)) (lf 1531270608053633044) (lf 139104127590605))) (node (node (node (lf 1122437) (lf 141304224653501) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 15033171973) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 121510733455565)) (node (node (lf 1204243) (lf 3293463) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 141302345441489)) (node (node (lf 10330428900450345598984) (lf 3522881) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661720085) (lf 128655343566906) (lf 33538661720085) (lf 33538661720085)) (lf 7449731147) (lf 8121098281)) (node (node (lf 6375596059) (lf 3309929) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051498) (lf 131957099724906) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1540282755446358038) (lf 132507192090855))) (node (node (node (lf 237585) (lf 141303956250817) (lf 237585) (lf 237585)) (node (lf 11745435815) (lf 1187975) (lf 11745435815) (lf 11745435815)) (lf 141300197744825) (lf 6510338139)) (node (node (lf 46730922074131) (lf 3277089) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 102264782405656) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 7181459491)) (node (node (lf 50029725442067) (lf 3162443) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819308695) (lf 14362001480) (lf 12819308695) (lf 12819308695)) (lf 1712209) (lf 13355929156955920744490)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 136904298930391) (lf 7584210993))) (node (node (node (lf 1679517) (lf 3293443) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 14630469639) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 11274879016) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3408215) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023593) (lf 136353669906516) (lf 66524816023593) (lf 66524816023593)) (lf 5839167571) (lf 68727060930605)) (node (node (lf 106113677893785) (lf 3219847) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 51133398278171) (lf 1153054011597390000)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 4362592287) (lf 53332555767885)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 12482723857) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 123710025212121)) (node (node (lf 14429642899) (lf 3522875) (lf 14429642899) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 128654940913716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832771277) (lf 7584145481)) (node (node (lf 14832378013) (lf 3490145) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 131956428636256) (lf 106115288604825) (lf 106115288604825)) (lf 121510599237781) (lf 62129856929895))) (node (node (node (lf 73735) (lf 901182) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 35738356228129) (lf 139103322218709)) (node (node (lf 5570207763) (lf 3473689) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 9445746397716005191840)) (node (node (lf 119307280507029) (lf 3178821) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464594523139899412) (lf 12885491776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 86441664369572614550798358) (lf 3457387) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834533905444192282) (lf 138554572243056) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122610110881991) (lf 132507192058031))) (node (node (node (lf 368645) (lf 1157563659344281792) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 11275395112) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 6510338127)) (node (node (lf 46732801155093) (lf 3195173) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 117657945423896) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3440975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12752191638) (lf 15435874376) (lf 12752191638) (lf 12752191638)) (lf 53331750395977) (lf 1941613)) (node (node (lf 35736342732825) (lf 3473779) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 123709622493337) (lf 132507192107217))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 828759099802173604) (lf 15435874311) (lf 828759099802173604) (lf 828759099802173604)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 7822122132367603810436) (lf 3211569) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 123156577386536) (lf 35737416605737) (lf 35737416605737)) (lf 1053962173398221003) (lf 6913024039)) (node (node (lf 1946378261) (lf 3539287) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 125358687682646) (lf 12953526453) (lf 12953526453)) (lf 6107619411) (lf 110016824881924623227781164)) (node (node (lf 8264866511433774596240) (lf 3441021) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 12765570287955625000986) (lf 203416228479026))))) (node (node (node (node (node (lf 286725) (lf 17181909176) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 57349) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 999920078253801626)) (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 16107233392) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 1004422578034032798)) (node (node (lf 47830836387863) (lf 3473717) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 136350717116456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 6241394717) (lf 3539291) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 138552827412566) (lf 12953526425) (lf 12953526425)) (lf 102157552558725185994768402) (lf 130307900350669))) (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1089608) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 68725718556749)) (node (node (lf 270353) (lf 3195157) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 1187912) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 141302345490641)) (node (node (lf 18143619768329) (lf 3277119) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840803) (lf 12482838586) (lf 3959840803) (lf 3959840803)) (lf 8707854109071898132676) (lf 8121098341)) (node (node (lf 1302559) (lf 3309923) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 118761551593620) (lf 7449960551))) (node (node (node (lf 1237127) (lf 141304224751857) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 16107217008) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208975238779502624) (lf 139103053717661)) (node (node (lf 82814444134824463330082835) (lf 3244315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 16107315312) (lf 15906250925) (lf 15906250925)) (lf 98531217821735768159698950) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3227975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 125357211287616) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 59930565173291)) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 122060287959190) (lf 1080995317913600174))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288670247) (lf 12886007872) (lf 3288670247) (lf 3288670247)) (lf 7121298999747529801888) (lf 6376087631)) (node (node (lf 86321931657363) (lf 3227943) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 128653061865496) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 6778560549)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542185) (lf 117661971955796) (lf 35737953542185) (lf 35737953542185)) (lf 101553901350691461298487312) (lf 68726792478821)) (node (node (lf 87046200935750735069642768) (lf 3408249) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 95509714816837451367415836) (lf 1117012018962530456) (lf 141303419347121)))) (node (node (node (node (lf 548871) (lf 2072811) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 1187973) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 68725987057755)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 16912539772) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 53332689952801)) (node (node (lf 10268893331) (lf 3211577) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 12080185396) (lf 132503030849705) (lf 132503030849705)) (lf 6241755205) (lf 130857387475110)) (node (node (lf 85837127663781805736280084) (lf 3342685) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622809) (lf 128657491050586) (lf 16711622809) (lf 16711622809)) (lf 51132995510293) (lf 132507057823917))) (node (node (node (lf 172037) (lf 17249050845) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 14362386518) (lf 125905424130211) (lf 125905424130211)) (lf 12819325103) (lf 123709890977997)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 1026937276964839556) (lf 123709890961569)) (node (node (lf 10330320810210796666888) (lf 3408193) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339638579221) (lf 123157785346106) (lf 31339638579221) (lf 31339638579221)) (lf 6376005711) (lf 8120999977)) (node (node (lf 6375612447) (lf 3408231) (lf 6375612447) (lf 6375612447)) (node (lf 33539064487963) (lf 131956831289446) (lf 33539064487963) (lf 33539064487963)) (lf 52232641470535) (lf 7449927759))) (node (node (node (lf 79791760533807327459983364) (lf 141304224686273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 16912523388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691421857) (lf 9298167940976408625308)) (node (node (lf 84672462880915) (lf 3522847) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 16912621692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3424585) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366241058964) (lf 136352327729216) (lf 103366241058964) (lf 103366241058964)) (lf 16040714439) (lf 58830516477995)) (node (node (lf 14966579351) (lf 3408241) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 123709622509781) (lf 62129856946257))) (node (node (node (lf 1286277) (lf 3252619) (lf 1286277) (lf 1286277)) (node (lf 3825606697) (lf 14228185172) (lf 3825606697) (lf 3825606697)) (lf 9445602264933327044768) (lf 105784551419033653416149022)) (node (node (lf 117108525670547) (lf 3506473) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 12175328513094859710530) (lf 15839568036)) (node (node (lf 120407194820755) (lf 3490133) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119913) (lf 126458065109076) (lf 66524279119913) (lf 66524279119913)) (lf 1008921229322190992) (lf 68726792478765)) (node (node (lf 106113677910169) (lf 3506553) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 52233044189259) (lf 1085498367919390896)))) (node (node (node (node (lf 1204357) (lf 1925307) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 51133398294557)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 12986944728738600452128)) (node (node (lf 14429659287) (lf 3391803) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607917) (lf 123157382692916) (lf 132504104607917) (lf 132504104607917)) (lf 13758980293) (lf 6913040457)) (node (node (lf 14832345243) (lf 3375457) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 125359358771296) (lf 101716973658265) (lf 101716973658265)) (lf 12544200348022960848916) (lf 139104127590573))) (node (node (node (lf 1220741) (lf 1153060608667254972) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 15033475168) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260921) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3375385) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 123709622460577)) (node (node (lf 10330428900450345582600) (lf 3547567) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608782372) (lf 131953878499386) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 7583899689)) (node (node (lf 4228112407) (lf 3359083) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051482) (lf 136355146301546) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1540278906820018198) (lf 132507192090831))) (node (node (node (lf 368657) (lf 141303956119745) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 10200743943) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 53332690001999)) (node (node (lf 46732801122323) (lf 3359011) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 105563317338136) (lf 7449485359) (lf 7449485359)) (lf 4899528773) (lf 106993846205060452603936802)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416508055) (lf 14630469704) (lf 12416508055) (lf 12416508055)) (lf 53331750412361) (lf 13355938164155175485482)) (node (node (lf 35736342749209) (lf 3359091) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 123709622509721) (lf 62129856716849))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 14630838362) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 123710025162959)) (node (node (lf 117110136316053) (lf 3260715) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 116559507521576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 1892455)) (node (node (lf 981886983952629915) (lf 3424599) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023577) (lf 138552693194836) (lf 66524816023577) (lf 66524816023577)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 123708011454621) (lf 3375485) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 52232909905995) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 68725987057749)) (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 123710025212113)) (node (node (lf 14429708439) (lf 3178813) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320592) (lf 131953475846196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906513101) (lf 7584145449)) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 136354475212896) (lf 136902151184553) (lf 136902151184553)) (lf 119311307415701) (lf 7584211051))) (node (node (node (lf 188423) (lf 770110) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 15436128358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356162593) (lf 123709890928797)) (node (node (lf 1812127763) (lf 3490073) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 119307817394327) (lf 3195205) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608667668) (lf 116561118134336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 61030211084387)) (node (node (lf 10805829787) (lf 3539307) (lf 10805829787) (lf 10805829787)) (node (lf 12819341499) (lf 138555109113976) (lf 12819341499) (lf 12819341499)) (lf 122610110881943) (lf 131407411994831))) (node (node (node (lf 630789) (lf 1157563659344150720) (lf 630789) (lf 630789)) (node (lf 15503515811) (lf 12080021511) (lf 15503515811) (lf 15503515811)) (lf 106115557105825) (lf 6510338079)) (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 119856968712216) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3178833) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12349390998) (lf 15704342600) (lf 12349390998) (lf 12349390998)) (lf 62128917192781) (lf 62129722712165)) (node (node (lf 53328528777241) (lf 3506547) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 136903762026649) (lf 132507192107185))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 15436144742) (lf 792726454291169416) (lf 792726454291169416)) (lf 5570617411) (lf 1008928926708973774)) (node (node (lf 7822230220957683957892) (lf 3309873) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 125355600674856) (lf 62125695672361) (lf 62125695672361)) (lf 1679437) (lf 7449927751)) (node (node (lf 4093878299) (lf 3359067) (lf 4093878299) (lf 4093878299)) (node (lf 12416622761) (lf 126458199326806) (lf 12416622761) (lf 12416622761)) (lf 5839151171) (lf 132507057873125)) (node (node (lf 8265006124671624773776) (lf 3473789) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 12765570287955624935450) (lf 2039929))))) (node (node (node (node (node (lf 548869) (lf 140754200232120) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 1105925) (lf 6644080675) (lf 6644080675)) (lf 7084401006900703232156) (lf 1810525)) (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 32438613270563) (lf 16643981319) (lf 32438613270563) (lf 32438613270563)) (lf 13624713411) (lf 1843297)) (node (node (lf 10256524826167014998022) (lf 3506485) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 91882494649641645491191824) (lf 138549740404776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5436448837) (lf 15973802182)) (node (node (lf 4093878293) (lf 3178845) (lf 4093878293) (lf 4093878293)) (node (lf 16711688377) (lf 123159932829786) (lf 16711688377) (lf 16711688377)) (lf 1744981) (lf 130307900350637))) (node (node (node (lf 873787397950718084) (lf 1711436585126035516) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 14227767301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405471) (lf 68725718556701)) (node (node (lf 401425) (lf 3227925) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 14227767313) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 31338296188951) (lf 3309887) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 7584129097)) (node (node (lf 2214846491) (lf 3342691) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399027) (lf 136354743648356) (lf 34638710399027) (lf 34638710399027)) (lf 120960574849172) (lf 61030076833871))) (node (node (node (lf 1368199) (lf 141304224751841) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 16643981317) (lf 1368103) (lf 1368103)) (lf 11806208975238511067168) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 16643981329) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 3342663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442524836) (lf 126456722931776) (lf 103366442524836) (lf 103366442524836)) (lf 14966972619) (lf 59930564976683)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 118761685827734) (lf 1076488969238724782))) (node (node (node (lf 1286289) (lf 3195139) (lf 1286289) (lf 1286289)) (node (lf 3288670245) (lf 589831) (lf 3288670245) (lf 3288670245)) (lf 9445602264933595545776) (lf 6376087583)) (node (node (lf 99516071190675) (lf 3260711) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 131951596797976) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953542169) (lf 119860995244116) (lf 35737953542169) (lf 35737953542169)) (lf 123709085573325) (lf 59930565189709)) (node (node (lf 87046201075363972919820304) (lf 3424633) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187765) (lf 1117015867454570648) (lf 132507057660081)))) (node (node (node (node (lf 286739) (lf 2072795) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 10200743941) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 53332555816989)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 10200743953) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734143692867) (lf 1585320401457348688)) (node (node (lf 118207768879251) (lf 3227961) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607919) (lf 116560312827956) (lf 132504104607919) (lf 132504104607919)) (lf 7315497029) (lf 130857387475110)) (node (node (lf 10805813403) (lf 3277151) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703145) (lf 131956025983066) (lf 106115288703145) (lf 106115288703145)) (lf 1531274456545771588) (lf 139104396091597))) (node (node (node (lf 303109) (lf 16980353213) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 14630469637) (lf 99517413499043) (lf 99517413499043)) (lf 12819325087) (lf 139103322218715)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 141302345474257)) (node (node (lf 10330428900450345598996) (lf 3440961) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834773) (lf 125356808634426) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 6778593321)) (node (node (lf 2080595991) (lf 3424615) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (lf 52232641470487) (lf 7449927727))) (node (node (node (lf 684626317392527492) (lf 141304224555201) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11342766243) (lf 139271) (lf 11342766243) (lf 11342766243)) (lf 141300197744829) (lf 1826911)) (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 963883583311200390) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3457353) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163456660) (lf 138551351017536) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 13355938164705535475786)) (node (node (lf 14966841503) (lf 3441009) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 136903762043093) (lf 62129856946225))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 14362001415) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602263833815416992) (lf 123710025195735)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 102265856147496) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 15369535652)) (node (node (lf 120409073901723) (lf 3539285) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119897) (lf 128657088397396) (lf 66524279119897) (lf 66524279119897)) (lf 1080978823360118928) (lf 68727060930661)) (node (node (lf 123705863954585) (lf 3539321) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 52233044189211) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335429) (lf 1794235) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 4362592315) (lf 68725718605901)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 1585320401457250336)) (node (node (lf 10671546515) (lf 3440955) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607913) (lf 125356405981236) (lf 132504104607913) (lf 132504104607913)) (lf 15906480331) (lf 6913040425)) (node (node (lf 10805813397) (lf 3408225) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456545656852) (lf 9298240007368015970476))) (node (node (node (lf 1351813) (lf 7449862207) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 15301640197) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260913) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3408153) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 9445746397716005191888)) (node (node (lf 88520954929301) (lf 3424579) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782356) (lf 136351925076026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 8120770601)) (node (node (lf 6375596055) (lf 3391851) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455803985946) (lf 138554169589866) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1540282755446259734) (lf 132507192090799))) (node (node (node (lf 630801) (lf 141303419248833) (lf 630801) (lf 630801)) (node (lf 15503532199) (lf 10201653272) (lf 15503532199) (lf 15503532199)) (lf 141300197744817) (lf 6510338135)) (node (node (lf 29139004497941) (lf 3457315) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 10201137176) (lf 3154468903) (lf 3154468903)) (lf 5436416071) (lf 1876069)) (node (node (lf 50031738740763) (lf 3260747) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819161239) (lf 15033172040) (lf 12819161239) (lf 12819161239)) (lf 62127843434569) (lf 16040960235)) (node (node (lf 53328528793625) (lf 3391859) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 136903762043033) (lf 13577312605488510795824))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 15033171975) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 123710025162911)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 117659019165736) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 7449927779)) (node (node (lf 1286173) (lf 3473751) (lf 1286173) (lf 1286173)) (node (lf 66524279021593) (lf 119861129461846) (lf 66524279021593) (lf 66524279021593)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 123708011454617) (lf 3391869) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 52232909905947) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 208915598770268) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 12885426181) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 53332555767837)) (node (node (lf 927837191354318982) (lf 3326223) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 12885426193) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681115943859833552900) (lf 141302345490653)) (node (node (lf 7895918115861830975622) (lf 3277117) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 14832738501) (lf 8121016393)) (node (node (lf 14832345237) (lf 3195235) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184537) (lf 138553498501216) (lf 136902151184537) (lf 136902151184537)) (lf 121510330671253) (lf 7584211047))) (node (node (node (lf 319495) (lf 7382745150) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 15704342533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 139103322218701)) (node (node (lf 3422740499) (lf 3522841) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 15704342545) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 101715631349909) (lf 3227973) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 61030211084363)) (node (node (lf 10805829783) (lf 3195245) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 119311441649815) (lf 131407411994799))) (node (node (node (lf 368669) (lf 1157563658807279808) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 12080701492) (lf 15503581351) (lf 15503581351)) (lf 141300197728433) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 123155503644696) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 55531981545509)) (node (node (lf 10404369013426501148690) (lf 3342673) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 104465954029718) (lf 16107044936) (lf 104465954029718) (lf 104465954029718)) (lf 62128917192777) (lf 68727060930667)) (node (node (lf 53330676293661) (lf 3539315) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810925) (lf 136904298930329) (lf 141303419363537))) (node (node (node (lf 253959) (lf 3514795) (lf 253959) (lf 253959)) (node (lf 828755251310133384) (lf 15704342535) (lf 828755251310133384) (lf 828755251310133384)) (lf 6644359235) (lf 1008928926708973726)) (node (node (lf 7822230220957885309060) (lf 3375413) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 126455112319016) (lf 62126769446957) (lf 62126769446957)) (lf 5436448843) (lf 7449927719)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (node (lf 12416622745) (lf 128657222615126) (lf 12416622745) (lf 12416622745)) (lf 5839151123) (lf 132507057873101)) (node (node (lf 8265006124671624741008) (lf 3506557) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472877) (lf 12765561280206010400794) (lf 25233924152))))) (node (node (node (node (node (lf 155655) (lf 16711876792) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 139269) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 53332555817045)) (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 53332690051153)) (node (node (lf 10256777031044682629126) (lf 3522869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849709) (lf 102266661453876) (lf 132503030849709) (lf 132503030849709)) (lf 6241787981) (lf 15973802150)) (node (node (lf 6241361941) (lf 3195229) (lf 6241361941) (lf 6241361941)) (node (lf 12416524441) (lf 125358956118106) (lf 12416524441) (lf 12416524441)) (lf 51132995624981) (lf 139104396091621))) (node (node (node (lf 1089541) (lf 1711436585126035516) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 14228168788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575599) (lf 105180088500219139439820828)) (node (node (lf 663569) (lf 3277077) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 954875284410613892) (lf 123709890961617)) (node (node (lf 18143619751945) (lf 3350935) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 7584129065)) (node (node (lf 2214846487) (lf 3424613) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399019) (lf 138553766936676) (lf 34638710399019) (lf 34638710399019)) (lf 990910679573102740) (lf 7449960527))) (node (node (node (lf 1630343) (lf 141304224751809) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 16644087928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 11806208974138999439392) (lf 9298167940976811278492)) (node (node (lf 10403094675) (lf 3391773) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 7969822190145161576596) (lf 3375433) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442524820) (lf 128655746220096) (lf 103366442524820) (lf 103366442524820)) (lf 16040714443) (lf 61030076801099)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 999917878962077846) (lf 1974385))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (node (lf 3825541157) (lf 1105992) (lf 3825541157) (lf 3825541157)) (lf 9445602264933595545760) (lf 6376054863)) (node (node (lf 117108257235091) (lf 3408169) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 136349643374616) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023605) (lf 123159530176596) (lf 66524816023605) (lf 66524816023605)) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 88521357631641) (lf 3449251) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187757) (lf 1117015867454554264) (lf 1153054011731837136)))) (node (node (node (node (lf 548883) (lf 2072763) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 10201636888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808193998979228) (lf 51133398294605)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 10201735192) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412128323) (lf 12986944728738600452128)) (node (node (lf 10671562903) (lf 3277113) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766697) (lf 117659824472116) (lf 106114751766697) (lf 106114751766697)) (lf 7315628109) (lf 7584145509)) (node (node (lf 10537361557) (lf 3318163) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 136354072559706) (lf 106115288703129) (lf 106115288703129)) (lf 1531274456545771540) (lf 139104396091565))) (node (node (node (lf 565253) (lf 141304224653533) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 14630821978) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299262110) (lf 123709890977949)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 43435608825923) (lf 123709890896033)) (node (node (lf 10330428896601853558792) (lf 3473729) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538930286613) (lf 126456320278586) (lf 33538930286613) (lf 33538930286613)) (lf 5302214727) (lf 8121098313)) (node (node (lf 4228112411) (lf 3457383) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 138553901154406) (lf 34638576050203) (lf 34638576050203)) (lf 1540282755446358086) (lf 110620845065368920025317422))) (node (node (node (lf 756683911430455428) (lf 141303956250849) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127004935774371) (lf 1187847) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389089) (lf 53332690034775)) (node (node (lf 29138736029715) (lf 3211553) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 98966247473176) (lf 3288719403) (lf 3288719403)) (lf 1035941177349128326) (lf 7181459523)) (node (node (lf 1269787) (lf 3539273) (lf 1269787) (lf 1269787)) (node (lf 12819308711) (lf 14227767368) (lf 12819308711) (lf 12819308711)) (lf 8781650092566125297862) (lf 13355938164705535475754)) (node (node (lf 8191210140627843104918) (lf 3457393) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 119311441764505) (lf 7584211025))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 14362402902) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 123710025195727)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 105564391079976) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3359063) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953443865) (lf 131955623329876) (lf 35737953443865) (lf 35737953443865)) (lf 1080987069898653840) (lf 68727060930637)) (node (node (lf 123708011454623) (lf 3187075) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 51133398278219) (lf 1153054011731607728)))) (node (node (node (node (lf 1597573) (lf 138554170359994) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 12080685108) (lf 93469629776035) (lf 93469629776035)) (lf 4362592303) (lf 68725718605853)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 1585320401323032608)) (node (node (lf 118208171532435) (lf 3506491) (lf 118208171532435) (lf 118208171532435)) (node (lf 7084346957107568115856) (lf 126455917625396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432133) (lf 8121098343)) (node (node (lf 12684894365) (lf 3440993) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 128657893703776) (lf 136901614280857) (lf 136901614280857)) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 1613957) (lf 901214) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 15301910628) (lf 125906229469349) (lf 125906229469349)) (lf 35738356260897) (lf 123709890928845)) (node (node (lf 3422724115) (lf 3424537) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 8302034753247350751392)) (node (node (lf 101715094462613) (lf 3457347) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363446580124630417428) (lf 138550948364346) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 13282196226605658701896)) (node (node (lf 6375858207) (lf 3441003) (lf 6375858207) (lf 6375858207)) (node (lf 11584825526706189451290) (lf 136355548954736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12617996332616565440534) (lf 132507192058063))) (node (node (node (lf 237573) (lf 1157563659344281824) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 11274616839) (lf 11745419427) (lf 11745419427)) (lf 106115557171377) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 3178789) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 116558433779736) (lf 4228243499) (lf 4228243499)) (lf 5436416069) (lf 6778806341)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (node (lf 12752191654) (lf 15301640264) (lf 12752191654) (lf 12752191654)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 53330676293663) (lf 3424627) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 136904298930389) (lf 141303419363565))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 15301640199) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 6641530511650192507012) (lf 3178801) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 119858042454056) (lf 35737416622121) (lf 35737416622121)) (lf 1053955576194228418) (lf 6913024071)) (node (node (lf 2214830107) (lf 3490135) (lf 2214830107) (lf 2214830107)) (node (lf 11511308769138242289688) (lf 123159664394326) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 5704933395) (lf 110016382146554406048989228)) (node (node (lf 7084274890716363292816) (lf 3416479) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 12765570287955625001034) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 208915598770236) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 12885991488) (lf 29140078370853) (lf 29140078370853)) (lf 11732417495893935505438) (lf 68725987057741)) (node (node (lf 1187857) (lf 3490067) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 12886089792) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 1253401) (lf 3162431) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 15906480325) (lf 8121016361)) (node (node (lf 14832607389) (lf 3228003) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 126459138850916) (lf 136901614182553) (lf 136901614182553)) (lf 120960776315076) (lf 7584211023))) (node (node (node (lf 581639) (lf 7382745150) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 15704563818) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238779568176) (lf 139103322218653)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 98530627489893313900199942) (lf 9445746396616225063072)) (node (node (lf 119307280490633) (lf 3342661) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447573) (lf 119859653066816) (lf 103916265447573) (lf 103916265447573)) (lf 14966989007) (lf 61030211084331)) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 122609976533143) (lf 1080995317913796814))) (node (node (node (lf 630813) (lf 1157561459784024256) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 12482723847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728417) (lf 6376087639)) (node (node (lf 83418980732527781374738436) (lf 3162407) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 125354526933016) (lf 7449600047) (lf 7449600047)) (lf 50032947060803) (lf 7315693637)) (node (node (lf 87421711769747) (lf 3227987) (lf 87421711769747) (lf 87421711769747)) (node (lf 12752044182) (lf 16643981384) (lf 12752044182) (lf 12752044182)) (lf 101553310987325458780586000) (lf 62129722712141)) (node (node (lf 53330676293657) (lf 3252619) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810909) (lf 1117015867454570708) (lf 141303419363505))) (node (node (node (lf 385031) (lf 3547567) (lf 385031) (lf 385031)) (node (lf 828759099802173576) (lf 15704580202) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644392003) (lf 1008928926708908190)) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 128654135607336) (lf 62126769446953) (lf 62126769446953)) (lf 5167996997) (lf 61029808365639)) (node (node (lf 2214830101) (lf 3440987) (lf 2214830101) (lf 2214830101)) (node (lf 16711622837) (lf 131955757547606) (lf 16711622837) (lf 16711622837)) (lf 6107586627) (lf 132507057873069)) (node (node (lf 8265006124671490523280) (lf 3539325) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472861) (lf 12765570287405265141786) (lf 141303956054201))))))
set_option maxRecDepth 524288 in
private def p2470043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc016802b1406320c5228c85142a323452483d7067623fc480890510ee21e443e892b13f225ac41c883b087e20842d686670cbe0b4c2c880890c4e224c4f78984991b03fc6428a15005a00ac643833b0782322e4078a18991315c42c84c87920a21f44b58845005e00ac41d88010b5a175c2c88a24990b0dfc1ac4c83804e077c09281ad00b6015c017802b00021ff44f1887712ca27d441d85ad0cbe1644516815b117e218c40a880d130a2864524862719030f1c4104c7f90f623a263ec7f911fa28044e94c61893e167a3c9c79300e9009e013841101fe31846378c7b943a31e61c2835898ef0e6c4014c758c361652639c7ab0cb220da638c213053931be0d680570002280c20a8159020e23044f888aa98c3009c2088125035a03fc02b802d005600045018a4518c228740838c171156285443388c102b20eb46294c6d8c9a20da630c003024a03fc6304c6b89921722634c9e318cf27dc4fa4c6590ee27d44104c61882200b40158029087610dc3fe8c5b93c627a443b887b11fe23a419d826d142a28441bd835897fb174432ec8531001009e514865d148a000c09281ad01fe015c0008a03020e22a445588ad10c6219c43588cd11ee230444b8159004e056a483c5cd100d1f461c48c5e804f016402b8a07005a00ac01489071422009c51c8bfd143a07943288c5b142a0c7419b88ff10ee239c420826d0fa20b4c1824c5b94122814503802d0052280c5ff8c1704ba10a404e8525099602242e285cd144a300c4b2887711ce2104169826c97fb0e8c016802b005210c40ef8a3118b6285418e833711fe21dc4738bfd04d9316e2e88bff06fe0d6412e8c5a804f284408f8059140e00b401580290de6318451881df0ca228740138a15063a0cdc47f887711ce2104136879d0f5a0c12013c385140a009c5ff8c1705da097c00f8211068a0d241fc844d01f2318e2e6880498c317446168800920f0e244838a3918bf09541ad490780ae281c5018c5f03ca194442087ab120d300e017802b1805317e1c481df14621744616880498bb17441c48bff06b2094462dc42f18ab19d42e14c2f84c62fba612c3911005197609281ad01fe015c0008a03020e22ac456886710d6230444b815911c2197451c4c198ca220ea37ec1df0dfa28c232ec65d1815305e1bc83588cbb09546248a15063a00b401582550cb9302e6058a10980b19e42e448e1940e280c41d88390a6e241a46fc237068921be017802b13c621dc4b28591144a1bf62e586f98b86098e326883a84930c542364003824a06b407f82630006092232ecc4918a9000e508824500ae000c0008a0308220b6c12388e110ce23040ac83ad07520d741c48a45005a312450a8c510665092607f81ad04c62844124824500ae281c0008a031892285418e8a1902b23094460852510ce30ba124c12504c621bc5088245035a03fc02b8a07005a00ac00180011406312450a833711fa2204488896f13a61be41248a3911be23844318867119a23040ac815b0af2301432e864f0496079416a83c107611be637c86fd182d241e3d6808891cb21fc483486f84c606b400180011406041c457886f11ca091c12482db1831316618a827e98af313c4b24c55942a314e19b8c5191fe313e43b8c4d93c61ff2625c3fd00e931261bd835a988f21f44b54c458b22310e19b8c4192d630fe4cd8904987b27dc4b24c31872a201a616c84f1482308e3ce8838851b182c4104263848a04940d680ff051a098c6058a45184614941228057140e00045018c2d02b22304618835e985b2ffc50a8c2d063a23f44408911187a28741e08415076130f65ff8a15063a0e141ae841110060ec442383cd1491308e5ff8a151846309450e8a19078230b447f8877125630ee20a843e9873175c400424b940e000c50180890496225c61bc9df11c530d64238c33870a200a618c867082230be44a808905ba20e2616cbff1857306c50a4c298762309e4408910984b30841af4c23941228141c2835d0852109c04e4c2194122814216842b0139307e440896f183b16bc29a883698370c7460ac02d00560cda1d7c38510090a360d682d5051a0ebc60a8c198dfa20e260bc8410b5a1fe260ac1ad05aa0a341d7824500ae281c0018001140628e412588e111c62394433886b10de230444b88af02b60224083865d0e0e304e3cb884098231e5c41c4c0f87223036428880298171cd45104c098112130c44b894393be250a603c6c90ff130061bc8c00980b16bc2568708980715cc2c84bdd97ba23fa600c3fb08d92ffe1bf835a97fb077c17f8a3114822fee2e88bf9909e2002146c05900ae000c0008159051a2fde46288f3938a23ca5fac31d079a0cca5f9c76f0ee2018a5f8c3f700e92fbe2e685c2859f0b3c1464bed92a227bc49c4beb8dda1bac28f878b00e92fa637686eb0a3e129a5f0c54b17c1093e127870897cf1b0c3b1874c97cb27cc5f1ca0113652f86178809c97bf1e645ca4bdd93ee278a5edcadd01b22c4a4d7c9d1135d2f1e5e3801097b303342c749a990f626a25eacbd512dd2f5e43b89650b1d2f56440896297a722545e8c06310ce2222430c86100212f3e008806310c227bc4434bcd8eda2f2e1eb881e979312545aa44f189e212225e3c08910ca27c444a4bc5912a02225e1c81d178321e44fc4bbf822617125dec2550e11) (q (ReplayFast.packedGroup 6 0x33d647f8965066e33ce3fb85909293174451885cd144a2884017802b005233e467a859512ca21dc4a4883b0c9a1a2c67984da99f300bc015802919f11be637c880099f304cc45a887712ca33de2ca8cf58c36181c524880d1459219e24184ce8df303fc37c88670ffe339e208835890cf219c50e8c2f870a201a433c6f90366104451480ff140e00045018415082e28640838c85115a0d7c50a886b112e0224292886718aa28e45028a3103be31bc1eb8ce68df328a407f802f005600a437c8a1d10a6211c4288a311492290461785cd144a288430d855d0b2a259443b8949132a136c67a868c985f00bc0158029144215746178a250c3616544b288771292265426d868d095a19342e346f9945203fc017802b00521be42e885cd1462289451081df026622d445b88b910ee21e443d8965132e25342ca861b1492210c520855d0d2a136c67ac64d19e712b42e446f9945203fc37c4cf186fe201a675c78900e932d63bd87ea98ab1eac41b4a059412281412e8c550139219e32685c287570cec002cced1041000e00180ff000a0eac5228ceb0822219c65a4ccf999e28e2675ccb506ea0db45088ceb142933be3c6878f032a01d2675cc4904aa28e441c883b0f46197c51e8811145932b63c487f098f71e3465643ab800603fc1d58411190a28546758c7a99db2f044804ceb86ca31bc1d483d719d32864673c80f1491339630d8cc51929337e5e08966875703fc0d68003000a0eac66f8ce386c2200a66fccdf19ad338634a855d1441337e1d5836506de28545088bff04aa28e441d8c2d0caa28c266cc5d70d1f325451243ab805200ac09988b710f224b466c8c91142a31bc45a887711fe00b43478a1d070a337450c83ab066d3376210835899b70954383468f805200ac09988b710f224b43474cd98d1e335e50e885319ab3274518468f888a015c5038001140620ec41c86670cbe0b4c1d24005800606b407f80011406041c456886b112e00143478a09140a281c5018cb506ea0db41b98a11142a2874624825504a2305c51c8429013a14940448cd38f5a20e2668c4db14411a3e208868f10cf0d841ac468f8002015c0d68a03020e22ac43388c102b20ea4208800301fe31bc50a8c170d1d333e38e8a20996b00ac0148cb4800b015c0d680011406041c45588671182056c0ac800301fe291400284110752321450a8c6f06c20da41b28a11143a1f4451c880310a621445188a41199b1944661c79d106d31be016802b005204cc19d8c5d996622d2347cc6f143900165228057035a000450181071156219c460815b02b222b4435889712a628a400180ff005e00ac661836118ba20142e885cd1462289430385730b2a258c4b2888110ee25ec4ca805b140e001450186510bee1a3c293808909d61ea44204ccb85da0272664c9670d2e331e43c899698bb330c5038a0318ba214c4288a311482194441e879f0f42022262ec3a3143a0d941b78a1518ba2842662c96b104221f44fe4c5d98ba30645184cc3805e00ac0148133116a22dc43b887911fe25944968997183628545ff8c8505da330c66085d10b9a28c451286070b29330e6618853108e28c452486510c161a42661c3a3143a11041e38a49108a10bc51881cd0ca22fbc3488607144933061bf8804997f32cc4954cbd8cb232ee34a8cb98a5a20da65bc391100932d609988bb10fa27ac3fe4cb393ee23fa658cc03145a32be33685c2995b1e3c03a4cab93d632a64cd88ba8e031e8c3804ca790f2279245fc9ef117d32964f289e712591bde41d853710710e96044815b112a009e4f888c0800706b407f8125004e000c0e886f714620e94651c4111939328612a823714721c3c51a4c9d8caa20ea645c4ed09110e9650e83a518f22912490c84710050e9650e8a31074a015c0008c8b02b2230443389210caa20ec41b82df083d322e52487fd13c621dc47f802d17ea305c50a43a5874a316c50a8c8b18a700b40158c52874b015c503802d00560004501884b0ffa29044f1865510ee23fc41d883705be1e7c0448895182e219c50a88c1066e0cec1d281588def074402b8a0700021a140f288cd10c6224c45f815902b61bdc32f8c1f882220ea37bca1d005a00ac37b8a45070a214c6428467142a0efc64e833a8def15e45038a030dee197c20d80890ffa307c4f04c9f8f3e20da37bc5790dee287262dc3fb06f2119a37bc65f0ded308618a846a8def00b40158c17142a0c7419b88fd110225bc4e985af0ff2210425686f70f2e1c1451c40038006049407f8c21087610dc62d4c8d8712321e1368a1098b71044016802b0052316c3fe8a45190a285419d88ff10ee239c1368a1107120d6262dc411005a00ac0148c5a99070d0c3774c21991a077c5188027024a06b4016802b190629146438a491842324450a8c9d07ae0cea64ec90510fa25ac64a8c3914493086518884f14821f346108a149937197c41d47cd805a00ac1eb833b11fe1f344804c21909e290402b8a070002280c1bf8c93078e28640ac8c21118214944338895011232663d088389927213c5208c93192a289464bc5d7100d3256017802b1911324e4b289670f9b21dc43c892b13f220e421f87cd103d321e016802b190e324c50a833719170c746454c93908a32461bf8802991f129403a4c8d804e03fc09281df146206b402d8057140e) (ReplayFast.packedGroup 6 0x334467a8af10e4e2d5a67ac7330e4a2bea674c7b90fdd339605580af15562acc2e886bc99c32de43878b7a99a333445d14cd9806a00dc511872d0dda28da66bc36919ab01240994cd196ba1cb45804ccf99722d643968afc99731c4c38a8af093672034440c651171d17ce41289f3110226cc4e9874d0be61fe2658c3fb068d32862e785c4992719cc35a4c878f2e20da624c3670ff9302e126835a929b27444a649118f6e1c1245dc7590dd121be51e8763146921ae61e89e288770e5c40243ab948a0eac21d8ce28f9b22044b785ae88770eac52287cd06c20004506843b143a214c423885114622924520886b117628a2435c36110dd10ee1b08001141a21bc51488070bb6177421d8a25144228c44b28877132a2444524884314821574435865508721a52488c3d719c921be000805b14191f3650a83ab06c229140008a0d100e17544378a28875729141d58001141a1a3e1c588028877176c34743ab948a10ec50a80ff189224441d58a3110a621144278a1d1492290467387cc875724440008a0d0756287442388511492290445dc6551176201a491c9f910390eae21d8a1500022834016802b1816176c5128a21192a248c1d5896b10ee292443e899510862414520833b0aba21ac32a84370d29313e20a8c9c989329140008a0d14521754605c911100d248e017802d005633d21d5c3d70c3600b401583aa922300041c58a0c91ff279c4b948e997aa16ba470ca0112dd22ee2ed8a251442325430d889d8aba259c663868c90f70e5c401443b887621be0008a0d072e03fc67d880710d7177466a443b94520004506824b872e016e2ea8806800303fc1258a4500020dd41b68a11142a21ac62440578112107c44c89c51245000e11b86ea800300041258a45020603fc0018a1d005600a43fe89e313d621dc43e88ff117604cc02b886f1429015e3fe89e910f623a450e8057140e00b40148a03182e0de4208835b107620e464e82450cce07944668863112623840448a3905a60954643400384962914016802b0ffa278c43b88ff0876092c52280010ffa278c43b89f513c22204488800301fe285402d8411107620e432f8a2d101a20544088a49143228f41e3881f0e7e0ed202dc35906f6302a000c0ff04962914514800100b628741b68c4f11fe21be60d8a1919ba0e04605405b86da00b401580290ffa278c4f5887710fa23fc45d833b066e04cc21b87f703be21bc51840018496291402d8a1d01fe28541bc835b00020dd4508886b84aa333a37ec77b0dd500061258a4500b6287407f8a151452305c2088057140e00ac014800114061ff44f489eb10f621f44a688bb107604cc0da889d020e07942b1c8a913de233202dc05b049629141b98a15145203fc017802b0052000450187fd13c627a44f5887710f621f44b2894d117604cc0e881a703be041c51888ad10d6225c4708a390dfa28942ca8c030c0a28b4510866d1941016e1258a4506e6285451480ff00b6281c017802b0052000450187fd13c627a44f5887710f621f44b2894d117604cc0d381df020e28c445488ad10c621ac4ad889711c228e437e8a2519621a8451085c9095a136c5028c930ac528162958cb88dfb077c51886fd0b9610442e1835f0ce62812470c8e108220d641bd871f142109261c682489943172435d84ad0aa2136a649c72f144131d6017802b18e930ae1f28344913b00bc014864d0d1617242568cd090eb264437cc08910ea2272125c0ff0df2092c1b081251856200a646cca3190930b61e683b298570d84016802b185628541b28a1d10a6211c4288cdd146229245208a190caa0c741e6833911fe21dc51089950aba1a52615cc8517fe104466b841106de284412a8a39194630b451848b98caa330a3e8c5711889092e37c80ff0006040c12588010fa230cc50e47d1805a00ac3e881df1462175c5128c91142a32544b5887d120a10ee19d83d708751f466488a1518de1f4421dc3c119d1092e0168029049628c44298845109e28745248a41117210ec50a8c8517fe0dfc6788411048a175c5128c93192a0efc21e8965068a21dc473826d1942284221dc02d005600a41eb833b0f9a23fc208843b10ee239c1ac835f0712091464348b9908a29244298a1d005600a409988b510ee25943e88a1519b233c23e8c3d718dd092e12587ff086b328c1ac424b8496077c50e8847070a292466e865514321f4421a8a148fa300b418e83cd17ea23f4440891119ce0eca21acc1f182d092e014802b026622dc43c8997049628744288a410caa3382125c029005604cc45c887b11d222dc43c8997005a33c450a8c6f07ae29244218a410caa20ec34a88370822105c21a85570f3a0d641258c8c8df328a407f86f9024a338c4a485d10b9a28c45128a21185628741b287d1142a33ee2088c84985700bc015884710a233ea3e8c9490ba228c42e68a2506c20d941b78a1514222ffc3e88c2b147133ee5248a410c36157467cccc90b2933de4b289f7132930ae017802b184629044218a490c3616544b2896710ee21e44ca89f910721a5c410881d0f2e15441df87590fd609bc1a2494986c2201a37cca2901fe1be42e885cd146228944a48411185633e450e4c2b99ee25ac43e8905070a33746428c2b143133de017802b19ed33e6208802f005a00ac01481df026622d46428877142a))) (q (q (ReplayFast.packedGroup 6 0x385e0328069105e191c30080af0c8a02ac35e8df110aa2a7c5578aab0af2197c551883b106e10543cb8a9b1c3a279c4b98e169c3b20bc5658aaf155615e432f860512fe27e42fb881d0e7a37b270bc5af0e3a12b43828aba92df27d440e482f92de20bc70b8aa29c37341c5494e179c2e38663978ac69c0b02bc0568e04939f27444e74e1790162afc69e8ac30c8a2abc4008845156638563288d749c27197c6ba4e11890a1ba24b7c96f1016023404787c29be3373c561486b90d616326e0cdad0b5d25be3cb8645155e180405780ab12de212435e4d3d8f0e34f261fc71d154525be55988c18ca220da322c60100ca01a432286850d5223045558ce50b962b1c3248aa30e5225bc55b4bf3846e1bb24b5c96b187e0cd24b7ce09015e02b43c387f0905f20bc56148c191822b1c32285d7154617745478aa7155e15e435486050cbe25bc6488a9692df03646c08963140225bc2d784ad097234dc55d48c1955e197c4604965912e0222460c645155e15e43548a4f013e28243028dc10ffa278c4f089f7140225944fa897d13aa25bc2fb85f9106e20ec2d785b105be14d40d984790176022444a89f1118222244a98df1154e18e45658d95103a2084561817b17e537c66c0858d02f213fc0ac84eb075a1d1c3fc4dc18c8a1aa46f88361015a02ac41d841108d6370454f4c0186e60db454f8c01152d37c61b086450d52019403486490bb237c45478373153d382e07f81428c8b2abc03280690c8a382c3234e0f811222644e288af0209383626a868c9c172acc7058ac70b9a2aac3278dd50c9e2b0c6ba880b157d382e5598aa30ca220dc3cb882f1c131cbc5614e078f4620da702c7870fd9380e4cb86969c031c7455d4999933626626ffc75d103937f649584409bf7128c3744df99b5a1a426fbc7590dd537d61c2846a9be70f344104dad91c2264a300c6011b5937be403885107362b0c6dbca930e662a8a43bc0f3029918066db864d011e022c6f78ac710ee0d846ef8a9f0c0237c605680ab183e11aa43bc8771bde37863fe8ac690ef37c45618de11596193430280af015a023c04589e310ee27d441b881d0f2e1d643f686018d3a18026f8cdef1b9e2b1a6f7cdb70b9a201c6db85cd0c9a023c0458385153e20ec20a8a9b1bde2b0c400884f0c03180433f4def9aea37b64098abe9bd70f5c6f4c6911042379e63389949bcb02ac05481131bc70e2c0a54de19b6e023c04586330c7219fa6efc0ab01520d841b98a8f0226173c0a54ca1822632826eec4370d21376e64387ec9bb3175421d4dd7846e0a026eac8370f2e20be05780ad0fde20bc3f54dd39a722ada6dbc06900ca36dc30086449ba31c9455b4dcf8e5e2a8a6e6c1df0d21372e06c83369b9315743464db78d321a746db8801158d37166618ac29b7f279c4d64db79b5a19b45578aa70ae61a646df8a971b6e2a7c3028dbb1b8a2a3c6e3c0d918af315c2c74dc5815602a46e1c1130706052a6ddc0ab01520d841b68dba9b6f36dc326883b1b8310544078a9a9b7f1a746db864d101e2a6c6008a9f1b7b105441d4dbb951e044c0a54db986e61ff2600c0ad015630026dbcdad00d20194325866d0c9136d61c585e09b6712b43e64db192e227dc4ea4daf81b2356a5eac571097212542d78bd50b1936b6047808b0c021a0a6d5c0ab01520d841b9814b151d36a61b981df0ffa1a44663ccc713c9369e1df88209b4b1a74400487d866e241443e896b1b0123a64748d809b471cd45494da19526367e39a8aa29b3b23844f04d9b819a03641a38a969b3312542c64d978f2e1faa6cac0af1b2702b46c64d918ae216326c7c3891a0d363664387ee9b172a8c389872d15762a4c6c4c389015a02a46834d8787f62a7a69dcd3b158536161ca88029b0719543464d818ae2163a6bfc3611a0d35f612d87089af71e6c6bcc415107135de5618d758f3620da6b9c64d12a135c654f8d6f9a122a4a6b6c80f101a2a6c5578931882a306243fc87f126135ae4218d699586359e3cd8d609acb1fac6b1c7971ac3195441b4d5f99be20926aec1df00920dbc0994d5b86fe2a5a5e0cbc1134d35661bf83449a5302b40548d289aaf0de42364d5586c21ff26a9c57b10c1354640686829a9f34e45634d4d9566352e30d881c9a9321244194d4783be10542204d458aea15dc5e74d419a822a4a6a1c843100535063968aa29a7f1d8c40f4d3d815e02b442187f09a771c945514d398e522a8a69bc8371a6b1e5c3824d3388220d7a432c9f110c934c60ef844697a72f4c04447538ea61d3c28184e89a5f0e541404d2d81aa0cd2695c7131545322606c8c889a530e241404d2786ce0c741e08332910f221c0314d19815e02b43918d189a4b104441c4d2387ae0d9c690cd171041347e2b88d1d81b2163a431c36d0ff9218643188609a3712e42d74bc39786259a68cc7f11585345e4fc887990f227943fe4d1587ae2082689c31d1a23036419a4d0f81121ebc44d898f138d3436143828b0bf217dc0a9815709ce138c5e74951882a20f2204c9ef12a1101e204806f080d342e1088353069132b62b48cac9a130e04683c25504fd312e1ff8c4a9a0b146c28b86e884b31ee412c87069a070e041ab4d0183e618fc35c4cff8e662d7a488c4cb122133f628e84a699f7132438285c90f721edc08d809c99eb2d542e88b5099a3) (ReplayFast.packedGroup 6 0x222674b87a7011222544f888891d261dac3b4806293eb27d44f14ea18af22d8a74fc5690d753a76067812c8eff1df43bf80749d37061c41048939126022274cc2bd05393a5e3108e9587be2082749c81f103a0f7c1ee861f00c53a4632d883a9d1f03541ef83349d1b061c19a488f80c6263c4474e8b8cbe3a262bc85ae9d0f1d7440f4e858c162d92741c6b30fe1146e3f4851b0fdd3a0617a82809cff319c4b84e7d895a170273dc61f103939e60f9846890cb2194008493d93be24f273bc0cd066924ee4f8893a92e7279c4b985b09ceb031c0c780fa9ce712b43824e718c162072737c813053927d64fb89f5103d39b628a87949cd719447034e69846e30aa733c1bb031a07e2732ccab0261398e1df881e9caf0e041ab8e5716e20954730cb6b169e1c6472fcc0d16dd39766618b6e9cb713cc2444e598af22d9272bc38106ae09545b58e558e3a2d3a675c78b19d525064f789409ca709541ab4e5184b60d7a727c1c9039a2fba726c7fd1b3a16d26d1c9f9132e18846d188209c9719a441d4c3b95f22e6459582ff18753926097812d03be2be40248b549c8f133429e854b0fd539162168be09c87190c32080749c8318f431f80749c7f181c71ec6511b5138ee0388073080938e60e6842e9c6f0d241a2819b01f138d6214810f06b138ce59883c7168d2fa65f48e31806e1bb2717c51b0ad538b64ea87f89c5712545a94e2984561baa665c0451995389e01980370b45388e5928b23165238862b98d989c3b317419a4e178b9a16826feca87013937d636086c31751224e4f788929b8b121427b4db18ff236c42d74dbb806600dc2d24d699a56374c5634d65863a0cca695cce51ad22aec69586450c5a2acc6b286551b8936d60908d809acb19146958633154e34f455b8ce50c5a2acc6b48abb0c0a19545ea8aa29a5736ec561864519ca35a46da8629156634ac55d80af015a35943bd8abf1bab1e8c6b04dd18ec62072695cab71a562aea6ddcd69157636e638c8aa29b6b35a455d806500d2192c6dc8aa31b6a2aec3898ab7015e02b4046808f0fe21fbc3bd87c49b73213c5518d69157636d638c8ac29b5f20046da8802996b02bc05687b1196935a66b488110c8935c63b68d709b2b337c2c6496793ce259a6b8c4951ad72f0c2c64d699ae2339432288011ad2213c6dc8ab29ad32afc67286451ad62a9c3148d69156535ae55f8d711ad62b0c034864500ca16143258853153e1e6c6ca88389ad73394322862d156635ac4004d7199ca19146b886a9156636bc6dcc851153e195441d8d95882a385a6b8cd711b2a36ba4d3c9e7134d36be03480671ae21e54561808d011e1f0c3828ce50b5229440478aa3099a120c3748dd09b2b200c5658ce50c8a18146dd8d95156618a42ee8aa7151e15c440e89f913ce259c6d7858e9b2b339432a8d949ae335c4322862d1566339432a8dd49ae33394322862d156635a455f4ce58c8a203467248b793ce22da6a7c851100133965558d4f158e191430086051ae21a1431485d119ca2a9c6f28853151e2a7c5658db91bdf33c454b4db987ae03641b28d1513f2279c4b38901066a36863fb858e9ae32aac6a78ac70c8a180403280690c0a192c2e68bef0b8204646b88acb0b9a37945478ab3153e077c6d0880700ca282c528808f06fe03dc43385a29b432a7c046808b14162944264802504b6205454d842f19020f1c20a835713ea0d844fb8dfc9ae317341c28def1009252e4f3894a9a9f2aac05680a900ca01a46a78df51c3a35c43258ddf187e2a7c55d8d091b4135c630080af015a02ac0548e210d7a174c5518a8f0e3a1cd46dc8d71157538866e78ac30c021aa442a85c3153e044c6dc8a8e9c3b37d41b08acb1b9e2b0c05780ad01560194034860513c627dc4fa881d10421d641df8e210c96387423687ed153e1e5c21988389c43278c4fb89f510420efc40e875906c202bc05680ab1bbe388c54f4df58ffa2b2c6fa87fb1c3a388442d4e2590222afa710c60513c627dc4fa8821077e20743ac8dcf158602bc05680ab1c422a6c6f98a9706f2388e23184111b2e20e2710c8150c89387630289e313ee27d46e78ac30c8a215454f8c811c2f205454d4df59596373c56186050ffa278c4fb89f51b7620726f6cd17103936ee05780ad0eb21fc26d1c1810d21353e40686449a77108423449e58eda20724b7c4950b29238e4fb896e905f077c34b4645905e2adc3228d4e9057044c5474645905619144004897815a02ac2088df4905720ac30080af0c8a02ac03280690c8e1af441788e3112e2b1a471cab7109e34ea44bcdd3105f1914417806500d2191c3248aaf1596385c3008605112e238a4d6cc3f1575238e5638acb1546238c4d68a9691c702bc05586bd11c627e44f389e51b761ff2471cd151be62a7c54d885511c62b0a4d6cac71b4602b4054823706f60a0244bc0af01561af4427885317de2a7c2e084ad1586387454d889711c737fc6f648979586293c04f8e2115761e7441c8837036e105c3318089112e277c4718ded0f3a27ec4e889b913f2279c4d6875d0d921c043a782070e36091a710c08d011e201c40983531c3f1f0c3834e1d882a20e43cb879d15761c1c1a988069c2f2abc5558601015e1914055806500d220bc32386bd0cbe385c563884f10a62b0c54f883b1aea105455f88131535)) (q (ReplayFast.packedGroup 6 0x1a343488a0503a22f142338953077e312c6b284fb11fa24cc49a85f70d8a1b0c2754ec79d8e3b4e576872b16593b3e0138bc49d8f3afc7638ecf15f22c1457d8af315d62bd457b831d0af21b5e3038a13152620dc3cb872316023b4c4cb8967126e1b5c2c64ed38d1a1a442a881d10fce119c1ff8c7a9da3181c4f189eb187a25dc4bd89990b1e17e42fb86c50d8e1a3405a8527178d3b3e1b5872b16293b1e3fe89e313c227ac61e8cb312ee23844cc883b106e107420d8ecb063a306c7638af915f62bcc5488a5715ea2bdc2bc85af0c0e17dc2d8897b0a6a16342c7847301663b363638bc69d972c345898a5b152a2c4458786070ae616bc2c786910bf216c429a817f016a0484764cbc511460372763c7fd13c220ec20d841d106e27ac4cc88e113c625dc18e872b16d229dc55a8b9316f22e1c2bc85af0c0e25ec2fb85350d1a11fc3a384fd178a254c2754ec58af216c2761c691197a18645e94ebf9d7e3b06760837106ce2baa760caef06d62c2275fc7fd13c632cc4bb883b082a2cec5778b0916822d0c59e8b3f0ae20c7411083330c0e3af61d485f893b70f044ed4ebb9d722e1432f8b769d73194432a8b74936726cc5cd4eb79736182c5c74e31948a2e6c5428ac5176e2b9c348868d03b607542abc55b0aae2f4a716c0f507f20d1a5efc08f011619fa545c1c103f12a1e6758075094a1bba541c2eb05de085a2a2c5490a8a122253fc0470086171253dcae515c21c6456a4a5594aa2ec43b18ba294e700d47184a6f812e1a0233ec03500660d2233dc67d013219ea535c1cb0239299e5ef8b96808302a40204a638082053252ac75d0eda2e824e9c9d314aa207252ec5a3033a167a52cc11906b1295640f83cd1626182c58849df803e277a528cdf3103a1db458a4a43879a1db44f78a0b99da207a500c043008a0d724fbc047008a1c324ebc21313ad27c61c58ace93df08845fa49e787162b7a4efc0ed13bb0d241a382c50479274e4e9881c93b70c741b18221066527660ef836f088d275e15c823a93a72cac3058b28804b290c01249d19456274a4e2ca2713a126f650f89c4934b292c4de49a3948e26924d0ca3f1345267e51189a0933b285c4cf499b941e26724c7ca3b1335261e509898e924f28bc4c3409d9416249a020c03100810136018804c8097028401c804a803b007404e401b8036027200cc01901390096541802493a729bc01249d194d600924e2ca63004926f65458024934b2a1c01249a394fe00924d0ca670049267e52e8024933b2954012499b94f600924c7ca590049261e5398024924f2944012409381260092048c0910049011e0238024808b01140124095812a0092021c0430049018e49380628023249c0084089931e0222438c98f10e122c64c788b091972714465488d938a2232439c9c510e521b64e2886c92ab27144aa48c993be232244fc9df113d21a64ef8868921b277c48648db93be236a456c9df115922964ef88a4910b277c44246d393e21b4a4c0c9f1137925f64f8898692a727c44a948ef93e223ba46cc9f111b1228e4f888a2923f27bc48f48ed93de23b2454c9ef115124de4f389369137279c44d497b93ee38b20c5c9f7031525de4fb897c922727dc4894935940224d244cca01113124ce500897a837324cc0dc49199266246245ec9331179030e4cd80c292c3266c4c0495f933625da240c9d10901083e4e8820e8ff327743fc495993b61fe249bc9d70ff124d64e987f891ab27643fc46d3933a1b4a469c9a50da5232e4d086d29193267c36948c793461b4a2c1c9610b05227e4af85828a73256429c4481926e120244dc9350901083e46a820e9133234c10741b9919606e20c5c8c703152246464818a8187227c061408991360222446c8990111018e44880629117222c0314873911a018a008c873002121c6438801090db21b4008486990d2004275ac7170e3a2d7267dc01d19f539a63fe8b9a9c8f011c72347018d921c02722c0471c8938d61c18e3499ff1cc467f4d01909a3402182c0a506090c0e052830283c3028c0f041e5814607920f1c0a303c5037e01580de81c300ac0704301814a0c02112c02d0449089e0168226820f00ec083410580760412123c03d048d12fe01f84be898700fc26144c1807e130224dc02f093512660178498893b00bc24e455f814e157a025c02900951586053856081bb00ac06e4e2f871a39a26f2c0af1c5d33f62ea8de490cf011c43344cf806e33f2266c0470999013e02384ce80830104027456f815e15ba2b5c0af0ad515b6057856c81ef00cc07b40f9806603e207dc03301f50c660568318862f02b418b41f7815607da0fec0ab03f907fe05581fe809b010402642cf854a0b3a0fcc0ab03f12f860238be0823b010c08e44a7806e129a07ec03301f90c6e056831a848700d412141fb815607ea12fc04504bd12a601b84a8895700dc2554241806a090211ec035047908fe01a823e847700d411d4e678156399a73ac0331ce937162898dc49d67077c1b284409d6301cc2074eaf8f3620e2756cdc9169d301e35d86b503ea178a4eac9f713aa301a755c54d0a7e1fba2a0c7e90a821fc272bc4211cad3aa664e8b629d4f120c38449b993a226e24fac9f50ff93a9611a82809d470ccc480c9e712013a4e32f8b64936b08d4375489593ee26d20c6c18d08cd) (ReplayFast.packedGroup 6 0x17fc4b2815710d11bfe1b58c1b1076105420d841d106e1fcc3fe89e113d623844cc85af0b623bb401f847d0dfe14d4778896504363bbc464420f863a083c57b85791b6212b441b86fb0f2e1c1457e420f863a3c3c4bd85790af615f45168a71155a2e3c1b587fd13d220ec41b841d08361e5c4058b8b0f461e9c5c4896510d21c1c10d828b048a083a787c9e31e363bf641b87971e2a35d43d18bb7175a3b363c386e90fce1c142528c798a7a15aa2b1cebb0746158c63c8ba7162a2e1c77e8ecd17493bf65bc8579063a2e4c55a8a7715f628d42c28f1b13c627844f58cb312ee25ec47089990b5e16c441d88370a6a11f40d9841b082a2594778880b04362e84777c8690e8e3bba63cc3a30ac6161475d8c791dfa2e445ce8b1f177629245c18b050af23c6c1108dbd1e2d3bf677e8b810e562bd277ecefd15d61cac58e4efd9d763c3c77e8f1115ee1cac5c74f1f883a3c7620d8bd29e230c742bc88370f2e3c4458187111b6239cc57e4f11863a15e449a89e10b0a088478d8a45063a15e441d841512b225844af893511fa264c7888db09e370dac3fe4efd9e1e3aec3618efd1e33202c5c54f139b7a2cfa77ec6c31e263bf278bc9e313c227ac659897711c226642d785b11de220ea78ac80b17653c4e6de82210d861fcc2c2880b10762ecc51e836b0ffa278c4f089eb196625dc47089990b5e3c4677885b09e1f0c7457c8b85173615e41b587fd1016278c5cb86c312f531e675d8c791b7a3b2e6198b3c98f331e47654f0d900a0e141c58ad298f33ba46518c789e17176c784c38b100931e663c8f07993a3c1620a8f0398662c22780c0ff06b13bfe6278b089dd7055c5e74c798af20c747758b051dfe25644af85b1107603fc20a8c7915dd3bfe3618efd90162bfa77dcc4f15dd3bae7758c9c9df3176c43e4eeb84420c742bc87fb0b0a3bac49a89591b62264c47e895f12c2276c2d883ab1de306cc776803f083620dc29a888d1126229c4688ef90bf21a440a98ef09df30c743068609110e0f2419c8d6501660da406f4eeb9dd63bde6de8ef598662d32775ceeb1966276c3618c331de7202c5a34ef1875207841b48d649ddf02ec2ff4eeb8af225c477585ae9ddb029c05186949dd712b441b87970e0a202c6fa4ee99b7a3af66198b408ac7158c2088ebc9dcf2e4c5bc864f170d2abe557801d0032006c4934ee58936004449f4ee1863a25ea75ecebb107521f61ce88048ac7158c43e4e2392662f8c686874e8ac73aec2b18b2b164a2cb45948b270c0e3af461e8e229d9f3b3c0ac4ebd964a2cac59485730c0e2a6452f8971132a16bc2d8868d0d2220ec41b8529034e0b7c44688c51d7a17e44bf89671c453af60d380bb02ee05622b1cebb0ac62c345898b15142a296c54a8b110c0e15cc75e8c3d12ee16342fc85f7092205540ab883b106e106c1d68531178a25ec36388649d7b2c345898b0f0ae6181c54a8a5b12e226542d886911076069c20d84151daa3af45844563863a3aec2b18b6916c62dcc6de8b3b16ca15e4770897b0d86202c5b64ee196ca15e477045639d76158c7664ee38836105476a4edb8836383a766c83b082a30cc5a145639d763b342b9856315f2181c76d8c3d0b1a12545784edb95f22bd43038a57152215cc4b889950b621a4441d81a70836105476a8aef1d7b0e1408f85e11009158e2b98ebb0ff63af42b18b9d1b7a2d0476d8ee192e216c407f8c789db70c744bd8ed78d86300e4058b968ac715cc18e8607180625c44ca85af0b621a3434885290756069c76d836306d2158c2fc897f12ce3b5c49b4563834e054c0ab81e10ac6041276dc0a70a5200fc11085731dc21b143638ed712c625b449988e50bf217dc6b2815302ae13f476d4ed78d8e1b14360803f0b1a360424a80d31dad3b8605382210ae60c7449b89590ff225fc62388e50bf217dc6c089db1aca054c27e80d907923b7e0f0887311a1300e3038573063a30f4659897712f6300c2c68d8113b617e42fb86c10d8a1b1c3618495092e036c06c80d302aa3b7c2d788e113261a34348852712ab0784275895511a13b7e01f852f1daf130400889449d7b08842b98a2b17062aac5548a6d16ee36f43038b3d1dae265441d841d08360e1476a83691d793b5e61e858d092a2d42766cebb1d9736f4763cc33167d3afe18e8c3d196625ec19b8d650d8a1b1c06d80d3079221844438619092e163243ecebb1d7e2dc45cd8b03174a2e3c5dd8b81163a2cd46de8b4b063a181c1108ac5150a2b1c5238a451dae0d841c18ae701b221f275fced31d763afc2188ec706c20e0c3fe89e313c227ac61e8cb312ee23844cc883b106e107420d8ecb063a306c7668af915f62bcc5488a5715ea2bdc2bc8ed09d9b20dc6598c3d1dbe2da45528a6916ca2d8c56b82210af216bc19b897b0a6a033c3628ecc9dbf3b7406c833704422e4c5bc8b870c0e360276eca53151a2b7476a8ada9db70f245e74ec79d8e2dc45228a47158e2e6c5818a85158a2e945c78b3517762e0458e8dbd1dae2d2a76cc8cd03c13b5e6de831d0ae6181c110883b106e107420d8ebd06d23b544cb899512ce23fc49b89770b1e16bc36286c70bf202d429a8bc69dab15cc303868d0d22281444688d103c205dc0bf85f90b1e259c4bf4ebd90763b544cb8995120225dc75e8d649dab20ec20d841d063a)))) (q (q (q (ReplayFast.packedGroup 6 0x13fc06d89549c571b5c4a1c735169d130e2618b7317222eec328883b082a3e445a68f8515d1130e18e85a91dba194432d865916ca28b45388aad171e38ac75f8bc512ca224c49d88ad12863e5456d836901b23e3c7c98c431a3a087c4b1896912da24d44a688e5066a0f2c4438b530092124c2ac84db0e4211f42614f9381b20da418e86890c3a186444383c9043e0cec47e8905126a311c654859119ae11dc24d4f8f8cb619442ba857714e228b4432821b063a16a41b480d9066e24146548b530092041c0974ebf883620e43d48f189a8b086c10f8d449c57194418e82211c563afc6218f969d7f38ac32886891f2e08845568a71145a0da406c8ebf116a3e3a715c651063a3e4c7cb822106d2036419b8905188e38ac2ca4f938d12161c7c98f9795b63e562ea88009f2708841b48337120a32a47c7ccd716a53b7641d84151dba3b1c5c74edd906e20ec20a841b083a0c7476e8b71150a2b142b986071f223b544cb8995126e25dc2fb87471e293b7641b883b082a106c20e831d1f1e15cc3038f911e1a175476e880b132e2654571893712ee1d1c2fb4f918c0e15cc18e836901b234744b1896d126623942fc83a90669310e1b480d9188634727c7c83b082a3e366198b3a9f1715d42bb88609f0b175443e4ed19b922b926ccc5730c0e3662756cead16dd1b5e18e8b0515e62bdc3288f85160620dc3cb86d715f6202c57f8e071aea2bf45808d5592223d447a946d78ca220ec20a8aef08361074208857314ae28445488ed11aaa1b5a7c4c113028d3e1657b86511f093e1e06c8acc9f0b20ec7c1c41518662bba7c0cdbd161116062c088689efb36f457745638ac6083c7be8afb1dc62c0c7bfc72915e13df62b1820f1eee3b8c7bdcba50e5a2d7a7bccab914f22f4a7bbc72b1eeb1cd45ab4f3d89a21a322b1cf3d0ac63dce57c8f719ebe2e6a7b7c5cf1edb044c2e145638ac63cf43288f6b95ee3da65c78f678e6a2d4a7b2c6cf0afe25ea7b1c1e10d2d3d867038b949ebf1cd45aa45639e7a083c2b18f59960a3d3e5dd8eef8e6a2d822b1c5631ddd3d2e44386091df93c4638f8e058e3a2bc22b1c6f3107620dc2b184150f2e1e8c3c38e050fce1fa4779831314e63d2a77ec5590d193bbe6de88371dfa1e5c7a7870509963d447a98f591dde1cbc7884f5d8dda1ba47adc2c704753d6641b8efd0f363d5e5808f558e6a2d727a9c7870fcd3d46682856a9e9f20dc3cb8a3b15762d142b187870fce1fa41898f4b9c8634147a54f4d85fe10fa7a5cc4b10653d2608983589e8f0f247a0c21f06653cf61078ee38b9a2002734cb91173a2ee46668bae9c2b16042bf8155178d36ce1c28b388ac720dc70a8d750f462eaa107cebb0ac6083c6d98b7317222e7458f8a8915922e0c58285710c0e20ec20e841b082a2d346198bbb06d61ff44f189eb187a26642c780d91da936ce6d78ebb1b662d8c5c08af5155229b45ba8b0f16ee15cc303836b0ffa278c4f58c3d12ee26642c785f9107603640aa8ee29b673aec4058db3163220ec41b8d75082a1e5c3d18b1b16123cf458b4db39d7636bc4058f470af236cc57c8b9b172e0dac7038e691e822e527a3cb6515ee2e3c5c5857106d6381c3fe8b891e8327844708f3f8b5e3ce641b8f2d895a34d26d9cdb31c0e2bfc38f8bb29b6715e441d8837082a1e5c79c8d751e5a3cfc3038f411b661e1c3f386e90aa2122c7a2c68d1e8733dc2c64db3906e1e5c6d98b008f9b1f344f04f4196963cf45db4f3f96762dbc79ec7870fd21c1c375831304b608ea796cbad1e5a2bf45d5836b0c0e1e1c3f387fd0aa227ac79dc9990d193ce641b879715fe2ecc5d48db386d61ff43828db313c13cde5b68f359aea2dba799c91512fe34341d84f3196fe330c5bd4f2f9e0a20ea796cb6b1c0e2db2795c591066e3ca624582190dd936b66d68dc89e4f2e646618b949e4b0364303858e942f330c5ae420f8ac6083c50b8b9d170630cc6278b4c9e0f2ee46618bae942f285c5898f07161d285e75d8a171dd13bfe6de8b409d9b0bfc1b1843e942f3aec7668a171866313c59f4efb82b6037c45288c29a7b1c845a94a17942e30cc77d4a17989e34f450b880110063bfc3c386ff0dd2128c2cb8833058a08ec791c2111afa1c1c790c54b09993bfe6ba83851691285e50b86c914762aec5a28d7517561e1c37484a51002312c2cb88329a7b3bfc77787871a7a1ba453984a51002165c419880b18962d1a788c80b16b53bfe40183851de31ccc59c4a178af20c743fd85851b6225ec49a8959095a25c44ca88fd12c216c441d883707563bc43cb82190e0a285c37f8e159c2a1e74777c80b176138564058ba8942f35d43d18bab0dff1e1c375420f8b0a158c36a8ebb041e2e445ce8b1f17762e0c5828579063a0dac3fe89e3196625dc37f897a841f083c5898b11161e3bfc4058b19142e385458d4a17942e2a5c3c386eb0dd2129462588331182390c3cb82bf0fd1083e75d820f1d9b20dc3cb880b16fa35d43d18b7f1d9a2dea107cebb041e3bbc7884f178e5e2bc2788c8370f2e202c57f86c91aea2bf47668b009ddf3aec777820e9e1f128c2444eef9e1e25dc65987f30daa20dc3cb8efd06d63bbc40587fd1716278436488e1171239cc2d74eef86d6306c41d841b083a20dc3f985850dfe29d4558880b172e1b3c36887470f4e) (ReplayFast.packedGroup 6 0x20dc34681d10a5a119c235889305822334206817503c1405620886551e922e02809c7211759400e30d8df313fa26644fc8ca71202259c20d841d063a0f346b28fa91e8e305419a821b01a61ff45428ac51f9f083c247c6591f9d083e449848f1789012e107804b200540462ab868ca01f1b0c58c500d8e5a2c2a805cb1b0f3a2c5a804cb190f362c6a803c0d7026540162a0856aa007203458f500191262f147c990011fb6315a800c0d701a2123e443848f10c93ffe15483b69ffb1b1c36288649ff719547d7404b841e012c4068b9c9fdb2e543d18b969def0d8c1e08415063a23f44828cb3184e311c49583b3076220e441d8441087e06c416c853702ee0be44498bc50df2233444380271322078c0ad866b01b215f46c0850b0b210e9e5cc879b172d012e18e820f1dee3fb4582804b15d20da41d38b4d082a3eca7fccf931a3a3f6e2ba857710c90e9e7ed83a69fef02ec0834ff589161bb27eec70509922fa27edc0d906d229245648a89063a17a443189e319663ea47a3833704360cc47ee841d08363f6c3d38ff390222ed276dc2150535220e20e8eda80972c14025836b17760d8c77a404b960a17a40258bbb11062d3420a8f95193a2e0a7f8c64d1fdf17547b648838bd22c1402583a798662eea025cac915121ff44f18cb300962d3420a820b8662349a025c7fd13c632cc08f8a4915922a2421888991aca292456487fd13c632cc7a384311512047c44c82dd083610744f589991f52221432c8bc51f26224c44388831fb60e0c20889e918fe30f418e83bf074e25ec232820b05ea09b42c68493009522663fe89e319663d1c7d489eb1332086c1988fdd083a106c41a8884874f15c45c187f308621ff44f18cb31e8e3ea44f5899913c2047c5248ac915120c7416e8411083a106c1d388850cb20e0c0898fdb06ba091444c4fed901a083a7d9c3c11f653fae19b86c318f93fa64b58d809eff3dfc57d4fe79fca096c2e486771f4d3f9612d84cb1f4d3f4637c8965128a22b408280d309823b0e24a8590910b3f440f08ec285bb0c743fe89e319660cdc06c80d31e8e3ea460a89eb133227a463f8913107220ec32d865905ba3f6c4498bc51106233447b8887004e3e4c0f0815b0d2e0ee42ac855b040e012c182826c85bb0b4c16c82dd04da0ee40ad8735118622140254fe385b22f4a7f0c97b0b2211dc4634fdb8ffa278c61e8fda86631ff441d86590cb620e44f18cb31f52244c61e821b005a0c747f08913187a087c10d8221005a0c7430c8f931a8a223c5e2897b0f521eb416c88c708ee0ec419885909fc33f5c7f085750b1a11dc4bd4fe190da21a4462896502b63f7e16c83b89fab08743fe89e319663ea4489831d1fae3f7c1988fd49fbf1ff44f18c3d18ae16547c58497110d3f763fe89e319663ea461e88371072196c32c841b1fb7224c4b28bc5110e3e4c2478fd710d13f663fe89e319663d1c7d489eb133230f450e8a61153a0c7441c841b112625945e288cd110e3e4c2478fd710d2086c19b80d903c21a5c2ac8b389faf15dc0698c56891f15d4247858c9fab0ecc7cd83b08b1308844b3894b194e1ff45428ac5174a2e0408985c9095a2d7c2c4858d1fa7122c3774589805a35142c4855904d2136a7e8c8cd119e224c7c98fcf940a1a327e6cfb7051d3f2e5478cfd15553f265be8f8515c53f1e3478ad29f8b1e745a24bf782b62fdc1474fc3968e35d45a44fc197461e6c5d04fbf968e1e6c5a44fbd8d862df27ddc0d912dd3ee613287d49f6f15d47dac6cf126d3ece06c8eb31f6332fc19a4faf8ae216c27d6cdc915e13eae2b889369f530c741e58f5981b60cd277bc20f1dee20347ac4fa7803a00640224fa5866a05e41d94f5b8dda1ba41088f5a9f47009c477828f076e02d40ad4f9993c627b4659891310fe3e627d0c1e10d253e7e4a18af29f330c7420a83c11f3135de3c087871aee2afa77bc20f101a2dcc77b86551dc62e0a7cec1791f370b641d24f99866a0ecc21f8eb3088202d40bb82f701be22944b24f979b7a2cea77dc0b51df5083e1078aeb0987130c58e8f1d8e6a2c2a261cb1316221944797420f89862be41078f709d7f19943318f650da221947cb8bc49aab15cc3fe89e3187a25dc2c685f90bee20ec41b815509fe14c478e45638f621c12107c56309862d9c5c2857315f22e7410785a91aaa3afc5c98f9515ba03647cc8905188e32a42c8848b10162e5c40086ed0dd233d43c382c700922e6411d812f0f36084407f8d3310713e6618e833507823af27cbc41b1daf1ea441c4ebf95f20c7475f88fd1dae24d276ecf9515b93afe1108d55063a0cdc4ed80d916823e1456e4d5586c20da440285d515b91b5e5ca879d1731130e18e8563041e1b5c261836b1aaa194432d865916ca28b45388aad17221ff44f189eb187a32cc4cc8ebf178a259444988cd1dba25ec7c78f931a3a16342c7847701b6034c5e888690a0a081434b8d2703c13e4e30e861917a13e3e1b58f47863a3d1a76ecb65155a29c4516836b063a15d42bb88690436349c19b8d6501b603642c383c903c22f4434b8e2b8ab22d4a6aac6d706d638ac3fe89e313d6266441b8edd0e562e1c5c8879710162e2c6ba87a3171a35545c44edd9076105420d841d1dda20dc4bb8c3d063a15cc3038f911daa25ec2fb858d0b1e1a4400580810e8e)) (q (ReplayFast.packedGroup 6 0x31bc46288af17a20aa41db815b1fee3a727e4c4151f9240fe5308a691df2294a7e4c5e918a623f44fc8df30c3e0f3440f8e97122a105420d841d207e3f2480e883720a61bd45068ef914391bd66f9861f079a207c74b841b083a0c745e8888905521dd41db815b0182003400789350dea1b4a829c4150bd2289459d8ad720a63e145b14fc9882a106c20e86590caa2f148398bd10ed620447e48b46a0e7283450e8f85145141c656b8fef16c5314e4fc8df30c3e18141e6881f1d2e245420d841d063a30546b28f47066a410c823821b110e033453483b711da385c1478a6d0e7e3582257cc5313f2329c25787fd158912be62989f9120227f44cc89f3184e27ec4dc8ca711fe252c257506f82260522836c7a7051d12be1e6831d066a10543fe8b4b095e1884747817f15ce1a44834c383202912be3fe8b71079a359410d89ef063a0cd47a38c150bd241a4302861f095d41a6542841b083a0c741e6848f011225945e289b117a23e8c3b490690d1a20dc6ba855920d71e8c39b5069950a193432a883517023dbc57380cf10d21b3c270874c98a737cc74b86050c3e418c6298901129623fc65384aea0cf16845b844afa0c60c7460a8f4710e6229c1e68335019a2f4420d841d0ffa2dc45428bc50cb216842d2848b16be154c83280cf0092415c25784daa0cb2dc406f8ae7017202cc2e785b11701418e56290598e6a2a82629c31d18a64164015802900023054830c905195204ba82ccc53122a37cc30f83cd103e3a5c20d841d0bd20c7482c803b001200e454287fd13c627ac6598ca91e8e411c098888f076e1a2447a88370e7e0a3a82fc04916bd41662f4904311ca27b41e6881f1be6187c74b841b083a1ff482c905d906e416e4449044a0b3106c20e8659178a2f443b59044a08724546f9861f1d2e106c20e831d079a35947a3904704362f4444783b7178a23d432c828f111220da629cdf30c3e3a5c629904315ce294c506904d882a106c20e904c98a70c7432a8e4d20b2314c5224e4d807e00ec7268a84a0b337cc30f83cd103e3a5c2f49052a0af35947a3905584362f3a829c655122a105420d841d063a40fc80e8bd11e8e0aa447e83b711c2056c828c57d017616c2821cdf30c3e3a5c20a841b083a410c5c08a2914da41363fe89e319663d1c5e88bc50cb24072821c41508224134821904fa0962982826ca1d20970e0c7a450498946167a823c31d1e8e0cd443980b5118a056a821c41d0836105474b8df30c3e410c41b901d11122f447a388e513da1ff4822c811176540764cb88cf203a2f12821c41b083a193432c8f6f178a2dc45e8904198a23e3a81fc997118a22fc44688cd0cb2407650281e10d293e0e0d486909d7b012c7c1901d15f23dcc75e903f06c60da45a08add1f0a392c5bb503f90760c741e681b10cd20ecc5bb891512020cd406c8edc9d7b3dcc57c8ebd19c620e481ec31d079a0b641d88915123224044ff8d6513de207c10c8df717253af67b98af90bd229d45188ab120720d8c75e503b863a27e44f98901126e309c1d983b1041a1d24147805d043e056c0698338a0731bdc81bc31d079a223444988c5206e37cc40f86230c4a221c614cf47055230a447e5037863a27e44f98901184e40c41d9502f9ebe2be280ec31d079a186c6f989f3184e0ecc1d8883910760b6480e8f7ea03f3fbc59e501d8c3637cc4f9883b0cb2196c41c83cd063a309c1d882d9076627f44cc89f91202259c2f48c75205240745488a57111a2f14462815b01b60ce42c782031fb540764b390291076196432d864d10720b6464e89010bd20c7480e836306d2407c5468a53205d40d606d8338a03f40a42f4901f1fde2aa4817c88d178a2314817501f94c23e14536501d92ce40a441d865b0c9a20e416c8c9d12020c746b28fa91e8e0cd410d80d9203a3fbc80f4f7f8cb2196c30d8df313f224044b385e9063a0f3480b8a9114ae2c0c4498bc511ae009c814815b1efe017406d86d5067240ce1018226a02f17a480b5031863a3ea419a80d302b5405e30d8df313f224044b3831d079a31d480b836b150a2b145e28027205240be0ad80db205b0ce42c7902b84363f6a814c57701a6163a80bc61b1be627e44b38c7513fa26646538901063a0f343fe8d651f523d1c19a8a85158a086c0698fce9f07012c20a90171f063af2813cb93204b1cb45aa4c1d8cce3072810c5350b5d3f1e3338c549f073f1c7c144d994ae284454887fb063a123c4498bc512ca242401388ad06ee036468e83390b2a36042bb8fdb020e080c1db815b03b62bc434b84d902553f1e20a902106d230cc7e350238e5a2ce2810c61b1be627f44cc89f911fe24044b384150836107418e83cd182a35947d48f47066a086c06980d92046408454e8a611f9d408e32a85710b623bb401d8fcea04340747c2901f94da2aa47e7501d951a294c7e75017882a106c20e841110320e8c80b8af91522295c5818aef0c3637cc4fc89fd194e26643fe886306c22b34296901b8caa3d2457a5017883610742f4901714ea28c45588b9b06d61ff480cc36b063a0f344f189e118ce32cc4898df3103e3e3c6b28fa9066a143c10d80d30b0e221c4458869126a22fc47686cf02b60a3c1db5017882a106c20e841110320e8c30d8df313fa2664801836106d60da45428ac516962b9c80a852d8d22) (ReplayFast.packedGroup 6 0x2e6c7af8b40874b2ac45188a75063a0f3485089f913e624046138335076620e441d86f702f202d481e81b10749428e013815aa1430c741e68df3103e143c614898b02fa061c1d9909d866a425648089149ebf3be456e4ea9882a2d047af8c331735262e31388731311232e287831d079a189c4c2898b131222fc0318f4705521dac47e83b702b6003400780c10e3e232c49a41239d7a17a402581231d522bcc84a909d1075427e00d8986a13b0d8432a8af52136318c581509b86da3a7674e8acca12b20ec7d28a5715220c741e6865b0cb242544fc89f31202309c19a83b3076220e405a8f9aa12b195457a86590cb63e9452b8a1115220f346f9881f0c3e3f8c3fe8ee316053f8e18e89e31966244c6b283b110720acc7f14ea99d5242541b5836306d241cc41d5099816a037a6fecac71ede3d2433c8677084e37f284bc01b134541ce32a90730e6f1cdc57350959d5217a418e83cd1f4a424c84489f913e624046138c151aca3d1c19a83b30762327441c883b043602d416c865b02b6230c46288a511e6037c1478749126e227c005908d1dc62aa2844c83b1c3b37cc34486550c9a181418e83cd212a42240508aa91ede385c5f78a8d019a03fc70e8130a11337cc34486550cb619341e6881f1852187c7d2831d211221cc003803b007229b44628f6f02b6294c1d98131116e24527d2c31d079a3e92849c5e9063a0f3484989f913e622dc4808c27182a35947a3833507660ec464e88391076086c05a82d90cb6056c46188c5114a22b447980df020e0a3c3a48937113e002c84680a3014204c2849c5e920c620ec6f983cd0c9a19543449093212b31bc5148f6f1419424e84090890ffa2a12754d08521260d8c1b48b3b15ae3e147544fa59d2e27e44f98901184e3e92849ca69154a28942f4831d210e423c848d08d1075423e74b8ced1d1d423632c865b063a0f3484489f913e62404613833507660ec441c908b819e3e6a844c6590cb60f346f9881f0c3e30a45e8888f178a26fc41c831d079a1ea416c87a107621ddc48a890113dd30a618e8c28a10f32741319070a10b2a9451285e916e20dac3fe9081863a0f344f18c671966244c6f98e97076620ec30f865b208d048e75e804b082a048c577908118662c0a841c9fd13321a4277ec61f1df942062f48ce306c20db45798acd1d3a10545778a571522106c20e841110320e8c83e89f913fa23fc4cc88370a5a187c3108f4915ea41fe83f8cbd0a6a07842da85af119a15f44548104a0ff105420d841d111a1be4468895d03c21a543e7856109aa16d42d780bf110541f65798acd1d3a20dc52b8a111522222483dc81115fd4076455901d178a23fc29a905b8b6a16bc05f81049d3b193432a8f6f15e9338e52b8a111522105420d841d063a0f3467187fd13c627ac6338cb3122632a46f98e97103e359419a861f0566033c74e8bd110e6221c4478837178a231447689bf11121e7c0ad8777076e08741474ce394ae284454883cd0ffa278c4f58c67196626646f98e97103e359430f82b31d95048e75e804b0246338c82d5079816615f42d84ecb97a23b2c5e250758f462eb282dc04b07463af4091836b16e20da45738737082a2d2c5628a85148a0d8420d841d08220c741e688191976240447f905b13fa266429686050c3e188483a505b86d60da45b88ae70e6e416c41b5075a0d62d7c83a88a317a2419483bc21f067141d64678bc503c241b62a98694a0d70dac83380cd20bb099c19c505b958a2a14522841b083a416a65dcae70e6e2b145428a45083610744fc905c8e6f193432a8f6f1701048e2578415024630cc54e4123882a17a40918737136230cc53049b1879a0c744808335019e3a3c6b2821b13de3d1c60a87fb0836107465d89fb13e627f44dc8c271332138441b89b1208e221c1db88ed20da224a4d8c8370836107418e83cd0c3e123c3468089178a155c2ac89b120d63e8a270c41b083a0c741e68659106a25945e2886917a23e8c27087690d9e1d3265dc3cd063a240474789ef1e8e305420d841d1be6207c30f8887111e224c4df8659106e22243cf87768e6f24041e6831d066a1fec20a85e9197627f44cc903f0e6e18840bf86910c9a195483890739e1a3f262e685db15b11cde65d89fd133227cc61389011e8e0c7460a84150836107439b8ecb8cb2123c502861f1dbe1a5239bc3cd1202359410d89ef063a0cd47a38c15111a02245e288a711a226c45e88fa301be078430f80b90d2e24dc2ab85590d921cda65dc3cd1202359410d831d066a3d1c60a8415083610746f98e97103e187c823888717a221cc47688cf114e078406f80070172224c49b8659060a0edc48b899919750c163a1828e824717a448a899713f237cc3028c53120623f44828c7f11c232a47e48123007e00ec01c8a69025e04c406686891c2e16d45364123840e37cc30f83cd103e3a5c2f48e9d0245081e0158029000204ba091c83711c20f3440f8df30c3e3a5c20d841d0bd2222437a8a050a6a1e7c34a9073082a106c20e8411079a081c10f82af1dc63b2c2da80ff024609b4122835e840f0c74443888f111622fc47d89bf060a1ddc1108ee31d9616d42d78101024615ec0ad826d10d2081c1db507390222db237ac41b083a22345e288c50de9414e288856a9d3b106c20e831d0cb21954344888d178a))) (q (q (ReplayFast.packedGroup 6 0x2eec5a5884b176e35d4822455b9076105420d841d06d63dc478e8f1b13c627ac659899918362214348868d151229840f0884b119e2a042ad8bd080b301642c4c94316e1016602580591072162405380a3158a1a5c663ccc71e35016620a80591fb2029c0518e028b130c7479789010b120f2c06d905d1f5116267978ca71e362b9c5dd89010caa193418e903f08620f041b189db10be359419a8ba504321e1c2c4503f9e5e329c78d8bbb1696212c67f8bb69e5f3cbc78e8ff1901a2eea797c997125a245432c865b0bd20c7479783c106c610fc1d982f71fe22a145e2802702b640c462090289fe33c6c4f18cb304ca3592797c6590cb617a47828bbb150a2d2c5af884b176e1e842ae88931e5d3c161b58f1b13c632cc60d82dd11331cd453242dd86d6226416e4059882a3f6478280589fb3329c78d8b4b20d22b9a782c6551e3a2b9c7828b809e3b0dac3fe8bdd1f513c162088f4906c20e0c78e4059932e3c1420a8f71150a2d2c573838300b13dc61b5904080b3265c20a841b0cb2196c44988cd03c21a5c02c836b17762d7c2ae8bb710962d2a02cc06100b2413480a4f05882a106c32a86590cb63c145c18a2914da2cf442588931ee22dfa7b1c5571ec53c16782802f005629142ca836b1882306a782c4150836196432d8f0506c23c741c18a531dba224c7b8c5571e5f23347b14f1d906a105432c865b1fb22d2a782c4151e0a2a145448a6110961cc45404f05882a106c20886590cb6224c46681e10d2e155c7a48edd95d22b4c4258ae489870f3c40f82a90761048e20e841b1789012e091804b09862c3476e8b131e5e19547718b0e9e0710544aa4edd8246137a754c83b08361074410881d0d1a123c1e7850917a5271e1d883b5064a056a26fc6df1639130e57584c30dbe2c7457584df138e0dbc78149c796261b7c5678b1d1e0a327441d8ff1161d1b7e78e8aea89bf2c4c57586df163a3c1426f89ff10fe327441d8b0f0c9a3fbc5678f0312ab0f1c0ef844089bf2bac36f8b1d1e0a137c41d452d952e006400e801b1339137e5898aeb0dbe2c7430d882107a20f3c40e8f0510722c4c32c865b152a296c50a84df0a591b7e589861b152a296c50a87fd13c627ac63389991042207424783cf07a21b7c41c883b0cb6255426fc7a909bd25565e2808917a2271c3b787690e3e1eba36fca9514b6285420e841b0a5b2f145e8876909bf204458c412589be17da091c1230746012c40c86df06c2255457c8a9114ae2bdc3058651183237cc208841d083610544fc89fd15de259c47f89991d522bcc2968b031e162b3440285cd0d222bd40928ec48a5b2bbc57c8af70ca2295c548836106da14b2754c65106c215cc68e852c92ab1b7c091836b06d2255476e8b9b1d522b72774cc671be53b7660c8b8f15b63aa6754883a92ab1b7c1b4836b024625545cd8add1d523ba24aac6df06c2200c36f836106c60dac1b4804b02462554839841b083a10441d188191d6e2a145628b4b1be627f44cc852c92ab106c20e8411074620644d88e851be627e44f989fd1266266476e8651106e25545528a690a5a2cea4aac65112ce107418e8573126e17dc2fc85310e8e11fc0a9858d0d221a3428289549dbb29c45568b3f15b614b4754cf951d753a1630d8e849363106c20e831d16e22e3c75b8a85158a15cc3288df313f227cc4fe8937126626642fb85f9106e14c43a3847f02a61be4446895711a213ac0f084fd0d251b7e091831d00960f344d88af91522284452b8af70c16194460c8df3083a106c20a89f913e627f4577890111fe329c49989991aca0cd441b87fd16060e1436f8af31e16201456685cd0d222bd40908ec48dbf15cc06989370bee081436f49b18246012c4d88ea91ee23b745b3883b1dc63aea76ecb85063a0f343088df313f2240419a883b01b23b7475d4ec793c6244c1d985ed107526c6091804b136230645168aad21021ff45c78c19155a29c45168fa51d8e424456d4ec7983232747ca8b749363105485589b111ca27fc6f9860b1d8d11d6445893d08e926c685490ab082a106c20e831d079a30546b28f47066a086c4d8860b0ca237cc4fc89f313fa23fc4998999207e423c06786511dda1a448578121007e16d47718a6ca07f37cc4fe89990b0a40fc76cceed091e1a44449817f1db126c62c28a71155a314c78589b115b542ae20a841b083a104418e83cd10320e8c43c860b1be627e44f989fd1202329c4998999182a35947a3833504361ff45428ac5215642c684780cf215f1944247868d178a2f4443284fd0afe17da855cb4b158a2a143288ae7070614b243ccb8f1a2e2ab45388a2d18a221e482150a9863a0f348548c19145a29c45568b650c3637cc4f98c27076220e441d86f705b2196c81b48818c3637cc4fc8ca70ffa220441d50a9882a429c7c6831d079a186c6f989f913e627f44808933133230546b28fa91e8e0cd410d80d3215219442b988370bee24dc298874708fe42ac856c4eb12ae018c5268010a15713f434650a981a6186c6f989fd133227e44b3841b083a29c45568fcea14f400c5b28b71214b182c7afcd171be51b7e298847f178d02ee0d680bb02b511d67af8bc5096a411c2d786df08ea1272823c553096a136a7afc1b70ca62f1275ec1af208d048e75e85e90096048c57c8b671d520e941b5836306d2) (ReplayFast.packedGroup 6 0x13243824fdf838e032a448c05910761054025889115de212c7eacf1716013e8612e87069f37155c7d04f99a096294a797c1e11e0b223446845078d2a141c3484edd84ba1c3276ac10110ca15ec4bd847d0b5d224602c889110753a360c780c701ed0b7616e87fc80b301644d98bba9c9b0c741e08eb30766244c495405980b2380e7778b0480b3194402c820b901a2bda02cc20b06da1ff432c865b0ca201642c2804b101a29c45568f991c052246448804a9c072cfc42587311719300e454810691231cc420a87351672212c5ae420b8caa193402c8c03009619543268e9d04162a34198cf6f1551082e32a864d11220dac78d86550cb2196c2c28f990c9a1cc476e820b10960cc2655c31d1955370675d8d459ede2b6a601cae91ede2e0a448ca531ede29b2442c72b1685156e56983319ede2cf2105cedd1ede2dfa02cc04b00b22e7457c8b9b04160cc441d420b96ce2be45588a3114ea0c74025820b170a198c3328f1d1ee23c6c2ad89e30c1e17b44898bd102462f147ef88388ab715cc57c836b156228c453a831d1e363f5c4f1897b1d7e300a105caf906d62d9c5588a750bd23c7478d89e31966244c2ad88390dee18241e0820a8c130c7419a83b30762034c0d88f9a8ab72be4198c41504172d0442587311731016618e804b00b2082c41d8837083a106c20a8331160a2a4452b8af716062bcc57785730c0e212c5808d750f3e048c4a9855b06da371a198c83b082a106c20e883706620da44428b73144a2a945348b7116ca2cec431884b1ee2278c4f58b6f196626643cf8d2d02462f442ab86090d19221641d8f9111222e3c30e86191a890cc641d84151c9a20ec19886070c3a18645168a71155a2e3c1b58f1b194e4132198c83b082a106c20e8837063a0cc45dd8b8f150a2b145a5884b176e35d43cf81230f9f254c2adc5731daa265c4ca8967126e25dc2c685f708ee13fc27543319e36156c16ec9eb13323bb2105c6510cb619645168a71155a2bdc5c88b65171e0b747b88f1b1e3a082c4f5841b082a048c4cc888d167e3e4c468884b03c22e342ab869680b3012c2f48059066220ec41b841d083610544428b051522284452b8b0315e62bbc30e884b16021e7c5e280271f261f3c1b6886317ba380a3e7c8370f3a2bf4548883b0836107452b879f111a234420a8aef0f2e104456681e107063d2457a85710f9e1c1434a84ad1b81380e1e4831d0ffa359481889e3054e244c1db4885907610544428e4d1076105430e86191c06351606c83691076106c20e8837063a218c7b889e313d630f4659899918360cdc776822104363cbc447808118aa1e9c6a28fe0910b20ec20a88851c9b2dcc7fb8b7099570f2c74648859076105430e8e031076105420d841d08220dac7b88f1b13c627ac659899918363bb44428e4d14a6413c53643318662203458243318cb2196c198836919562dcc5528a6916e2400478d4e318a1e2f42655c3690d12036471880a1158a04cc6558f1a9c6317a416e8ff086630cc44068b72988723bc14743319fe2416430c861d0cb2196c2f4831d06d63dc478d89e31966244c60d8f93110e22fc198820b000e056c1d983c11e090cc60918301901a2a2216ec6590cb63cbc20d833084170dac78d89e31966306c10582dc80b317a418e804b00b20c0441d841d083610546218b051522284452b8b0315e62bbc1b6886301b2212c4f189eb160232cc4cc8fa9066a1a341e48556988720ec20a841b083a0da44488b73144a2a945348b711676218c7b8884b13c627ac5b78cb3133234b4808489186d220ec20a841b083a20dc18e80d91f9e22445dd8a45150a2d2c4258bb70f3e048c0138e310792087c7a38c4311fa15dc7ed8c27050a0edc02e815a9c632a14522836901b23f3c08f8e31132e259c4808ff904360cda448c36901b23f3c4318f2f13d6266424743018bd20c7432d865911222c145488a1114ae2c0c579836d10c603644f189e9187a32cc4e785951f520cd419b848b07820f2410c8aef10962c0418088390f363f5457f8afb0f021bba180c6590cb6106c41a81231126155c5e888f70a1a0c043ea48918cb2196c1b4889116e62a945348b7110c640067cc8ff79676212c3988b6e9a5b0c741e58d2c91230da42f480d91f9e224441c833117763ecc5a5884b1fee2eda7d9c31d1f653fde2f4836901b23f3c198879b20890cc606c83690cb2196c18e88631e5e278c03f8cb306620cda7e7c0a70146028434b8133116e265a448c41b01b20da432c865b063a3cbc5228a85024622444b389011a3a40ac19b48918cb2196c20d8f2f150a259445680d906d219547e783cb03b63ea444889051fee32a40964fcf8c9a196c32c841b1e5e291454286551702265c06c83691f9e22d406c8369023e179c07f905f025d179e2f385c29f9f0c7461e8cb320523d1c19b821b1f9d3cbe06c8369063a218c7b889e313d630f46598ca918360cdc10d9001007600e40974059809601645828b0315e63cbc41d841515de212c7eccb011aea41ea797cacd14ae2844548831d0cb619645788cc710721cbc580884b15de3b041e08fd70ffa278c61e8cb31226349c7d483b104060a9c16c820e998f104420a8aef0706406a02cc04b00b220ec20a8cc716e62dc459d884b16de1cbc5a74cc79e5e2b146638eec9e5f20ec20a855b1c07)) (q (ReplayFast.packedGroup 6 0x1a52808cae52007176c4034ef38bd20164025885108fa3bcc8018fb314d9400e02c847d009621442f48ef3106e3f443cf8d7506d220ec2c283851efa22dc48082071e763fce4838aa89fa32dfc7d9c385120d3bce7798a811f371ccc5324ef386d220ec41b85851de635d43cf8f7d116e24041038f3b1f231ccc5504f3b86d22fd410d8f47079a0c7419a841b083a423c09185571d9a3e8c30f8f3b122d3df620d841d063a0da484783cd132e27e47768df3103e224c629861f0ee224144438ca9040d3bce1b4831d107620dc3cb83cd14822b045ae80491de624044a588ff0e422fd44f783351756086410d8ba3019e1c1437684ad091616bc823857b198d3bce5608a41079a24544fc9043103e240c47e8cd10eb2253437a86e90916411a440c4af1fde2b32257c3651f6511f623e8b05095e194410544af88fa012c02c8b05108e3df223ec059009612bc23e8b7311022d3420a83631f662ba47798dbc9bc70e2c02d4cbb8ae216ba3e7c11506b111f618e8847108611f47f987cf082a0f041b182ff087e24b4495890112260cd46b28f47076620ec41c86f702f2086c0d886510f421e6c5388aad1f462f123e7cb3b167e181c3288a61153a0c7441d88371aea107420d8f910f3e1f3c5e2447d997611f25fbc1130baa378a464cbc5111a3e4c4688f9a88fb17a418e900308fa193432d8655119210541e0836305fe20e421f87a10f3624b4495890112263d1c19a8d6507660ec405a817904362fda464d01f15a511f618e883b106e35d4208841d083610543cf879d16762a745308ad31672224c4b2838b1e9223344568b3d0ae207844cb896711fe24dc7d7905b020a11f40068fd1119107862ae869520220782801cb4915ca105441d8c9d0c9a3f767f78b7e99770da465d83692006327441c87970f3a40544808ef107823ecc4ed8d6516c62dac5b482191fb9405649690311de1400e20a8ef099772dbc5a484151f6512be2578cbb172219448018dbd1699400e02c84af1976012c440c85111013b361b48d2d1e8e2f42726c4151b830f047664cbb9c9a32ec20a883b0c9a19446e04cbb8096016442388431fe62cfc3288cba9fe72e347f1c93116913936025805906d2210c4238fe3063a20ec41c86f70ca2196c5388aad167e2e341e090311c9a1e84496888d120223146968335019e056a7f1c843108e10547bfcef1169112be02c804b095e203441d8c9d0c9a2e0c7bf8f6f15d13dfe41d865b0dee20e45648a890bd20c741b48f7f177221445a683c120623934496892b1202244c696833521160ec27bfc79b1fe512be02c84af00953bce32686551de53dce18e83c920ed22065dc873316c112be20a8881095e193432a855b108e2ba4779cfef170532ee6ba8ef29103105408f84af0c9a19544408b4d167a18cc4d8c5cd17de170443cc11910f122064238385120e2e0a43cc5cd1c2e167c74680f70906180c03888110a8613da257c4af101a2d32257c851108e2ee46ba8ff280b3012c02c881910b610c443c8b03173612bc1b0836911022dc465d8b8f1362306265dcb9b0c3637cc4fe899913e6309c4fc890112ce0f3418e8cbb107620e41d983b10dee196c16c901699772b9c5628a85148a2e6c18e841d0836405476c848f0672163c8158122910321e458180590096206442d84af06d22e6c2188857079a1cdc4408eb7197537f63bd86e899c7229406f488190f22c0c02c804b1032216c2578b9b06d21cdc42b8431079a220465dcdf313f227f448089991076106c20e8ac5150a2b1c523831d1db2123c34883391126086411088cd174a07840ba8bea910321e402580591032216c58184af06d22b9c1b086051bfa2e045cd86210c3e1cdc41d841b083a20dc2c28ac5150a291421883cd063a32ec80e890111fe228c5e8821f0672419483544af97362c0c1e6831d19c612bc5b888810c3637cc4f98c2707660ec441c8f7f1075338e5628a85148a2e6c5818431079a0c748228b8f1d6e194460c8df3083a106c4fc89f313fa2404499899917ea0cd47a3821b21623b62663c865024521e67b9804b00b2206442b87c710b610c41e6831d10f20dac1b68a9114ae2b346718af30c3637cc4fc89f313fa240461389991fc6194457b8cc710720ecc1d88f7f85b23dfa671c87906da0dac52b8a910096016440c88570f8e216c21883cd2136338c57b860b2005338e1b5909b06da295c54883610f8e0f3467190039be627e44f989fd1202309c4cc8fe39076106c20e831d091e1a343488ed90246224c19c88d9119a256c0f0805d00be05dc2b083b70e5240ca671c83b0836107420888370b0a2b3452b8a910c3e18847a48af520fa27e44fe88ff133241fa43cc05910f2338c8528af699c7295c5088a910bd2338c41d86f70cb61ff47d283cd13c6319c6f9881f0c3e3f8a43cc0591ebe21e42578c19210a2d927afc61b1ebd12be8539003095d21e602c90410ca2411443c87fd145a2ab484050458b0a12bc7d28585095e424a820c585107612bc85288789ce71834739503f97661b0c5d25031882a406e1e08eb2a02315746e481830d2940066538f1a80b301647b94ff98e3e2e527fbc131019e041a739c1530bf1380e2fc85010bfd2246739905a80b3012c02c883b082a22447018bba9fe304142db4e039696212c5db8d751e2922464488e029fc3) (ReplayFast.packedGroup 6 0x20e43268af50d262c04428888115dd1a4e3498af689b30c7420e841b082a2bbc4288b011f5a1934328865515ea3fbc56680d909b20cd2142c1e108fa0164025828518322bdc7568b0110a22bbc41d8c9d0c9a2bd474e85cd0b82047c1b2895510f224ac3028ee89d5b306457b88390d271e6c83d428583c20164025841515de21441c2847d050a19544838af4850b2c041428df313fa26647d642858c163f6457b41e188fa016402581e1050a30641e686931076193432d86590caa3ab430d8df310723b2c75e8ecd863a27cc61383b105b20ecc4fc8901112202244468bc511ea231481d85771fb6056c10d90349d5b421c349c3cd063a20ec349861b0d0e23266768df28d270da4464831d211e30645128a6921190a161e6831d083a106c20a82851676287454e8a610c3637cc4fc89fd12ce24044cc868715a6123c091902d1db2193432a901e8d0f0da4688428590a21a4c32686550d0e3ab48388ebd050a3b2e5298fef14d93af65468fef15510a1632686510caa3b2c18e83cd1be627e4480889113e6309c4b38659083610740918965004e3af406980db02b60edc76682851fb621a449b84770b193b3618e8df3079a107406d86590836223446889f9120222444fe8999082a3d8a765cfdd15c93af6448902c9d5b186c8384687879a0c741b488c90d0e29a430d80d91be6274e676833491932a9430d80d91f9d1a1e18e8369211e19441e686871be627e44fd89f3120226e4613889117ea0cd47a389d28d0f0c741b4908f106a196430f861b0d0e28947cc8b6e8d273b341c286931d7a27f44cc8f9b1d7a27f44cc8f3b106e27e447f8901082a106c20e88c900ba3dcc76c84110c362dbc56b879f0246228c7a480df20f22d8a464cebd13fa266479d8837063a0f344fc890111223bcc75688c901b64172464c837063a0f344808891082a106c20e8ecb1df623245ae4ecb9dfa3b2a779c6211de51a4e75e89fd13323cec4fc89011e8e1a4c7cdca691502186c6e48a649e772a9430d90408d270f3418e8901066a3cec31080db02fe2dbc5a7855d0d253cee41b831d079a24044488415083610747798ed89df71e7c5ae4ef38c3e186c78f879f16dd3af61e68df31d2e3af2766c41b083a0f3418e8369211e3b344fc89f313fa24046138933133222445fa83351e8e20dc10d80d9019e2a945348b6f1aea1e7c0918f1f1f4618548574ecd863a0da484783cd1be63af640f861f0c3628945528a6916de1dc464f8f1e88eb2fd475e901483c311f41e6881900b20c74025858503c2217423a864d0ca2196c32a8ecd1de63cec7d2908913f227cc4808c27066a3bec1d94f3b86c6156a779c65106d2422418e8369211e19441e689f913fe240443f889112aa2a74530908c9d9b105450f8a9f167e2cf42e68f6f0b822b4c43c83690c0a18d46f989f9120227bc5fa8b4304322faa23ac475107610545698c538bb630be1c5880688eb20ec18e8369211e0f3420e841b082a287454e8a6108ea2cfc3058ef31be511d61b485e9185e20dc20a8a61153a287418e8369211e16141e688070b9a2cf459c847513f227f448088ff13320cd47a38efd019e3c7c82b85350deb15ec2d74475809210545308a9d143a0f3440f875908ea240c47e894d184e1bd4823872d09161ba45a144759be6187c1e6881f0092106c20e831d06d2423c6298f471d9a252c47f8474985f105454f8a1f079a0c743ff8c2f066a2fd44f780cd04322d0c2d0863517d530be41b841514c22a7450e841b083a23944ff888909c320445a341e180b211f402581e109c23ecc75d44e189c219547e48c2e9c3b219c2d14c6f90222df2448c02b005a0ce2270c65b0ca221441e6831d06d2423c44884e11c3a27e44f98901184e0cd45fa8f4707660ec4067821b02b6231447988390f421e6c14744e186d20c7484783cd070a31bc6f989f913f627cc48089b9184e305419a8bf51e8e033c10d8f9b0caa19447f984e098df20d418e8369211e047c32a86590c9a0f34302861f0d121a1c6378f3b1f3226c45364f9982463c7c76682fb0ee2240c4e787d49e7726c455449d3819e086c270487990f22fba448c6551fa10786025805908fa224479d883b0822078401f803b14e23e643058a6d1be615e44fc88ff0b6d078681988370f3e20ec20d841d1aea016423e889100963cec21883cd13a627e44f989fd1202309c4cc81e12082048c4778691202e3cba820c0a701461a4a0f0c9d313fa266420d841d0c162ab44468b5311a207824e9c3a31be63a5c4e9861f0c161dc45168aad1e3d40ce025805908fa224479d885115ca40ae2ed9011873a201a79dc8512022161441d88371aea1e7c79d8a7114ca182c7becdc91bce37ca79dc41b083a0c741b4908f1efa22dc48082071e8e155c79d860b203b37cc6f3868c9e772ab479d4f7d93f23df43058df2a0230c741b4908f079a2a045208ac1171a182c60c8df3083a106c779c9f913e627f4480893313320cd45fa8f47019e086c857489180b2012c23e8ef31121155e053855691230e14448900314a522461c288912021405e02e831d02fe05dc19c9015876e086c14750119f92201a448c431070a2144808883b106e1e7c3ce901511fe1e5c20d841d100e176c5468ae1111a22bc4485015906e1e7c41d841b083a0f344cb89f91d2e207c3e58eed1e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x28343698ad68f930c741e683ab1b7a1fec01487c913f2240462e868714a61b4e3698ad898bb419459d43ab81462a345528c5d154100a60158029075630548308a0c92f304c445e89789c2b0f3418e8ae516de2dfc5ae868701b215c447e890511c2311c2d784d30b21049641d90931292106c20e8dbd079a0c7484d909d214a1f244fc89f31202309c4998bf5066a3d1c41b8d7504361e7c5e288ef051e0edc0bc80b517a23e8c43286151c2a0492852c65d15391f261e687c9103d427632e8a1ca137197453047c98f9220da849d0911075232e1b188caa1231054465c65d1691220e09a804b1196220a847d08b1d9a20e2845cdf31fb21894311908a98bb03643438c5d19ad423633286631be63f6430a861721172f448275089a09640e281bc3cd063a309c1d9904b0dee06c481b42679e3e099c81a4cff804e0c7402f85050b26034c7d1815b041a0eda135c26b0fa9232e67f83cd063a1a145db8a8114822b041b5872b1e363dc44f18c671966244c6f9881f1956143c44789bf0eee232c4b9c3b10e7e20e2465c9e318ce37cc1e6881f0a1e32cc1b58cab12261cac20e841b1e3e198c80c88ca910704d467f90888da730ec2b888371aea1e743cf86d31ee6034c4fc888312e542261e68bb715022904560836b0e563c6c7b889e318ce32cc6f9881f107620dc655850f1e3e223c3d389bf0eed3dce6f98fd920fd1b4e09183cd063a3dcc19c821b044241fc6f989f912ce24dc2c984770da541fe31286231e3d3eb630a86171e3d3e264f98f55926617da77bc91913fd310e0fa828587063e22105c4b51f5904d60258f55050a2c145808ef7026a174457a865f04150bf66238958826b19344228a5715220c748448aef101a10541e0907f15ee198c332865f15ea04d45798573211623f46598c27126a24ac1d8904b1072083421f8bc50f360bf4621508b95ea0f0418e833501b23e545665089908a0eba843c1f50d713bde77b8b00a10b0d94688507f86c2201277bc80b1aea2bfa778c57115e50a167aa831d00963bc48328ef715122b245dc8b4d082a0f041b182849def0c7477b907d0bba175c2e8880d20fe2cf45b18ad907820d8c43c8cbf0d0d04d6422863920822fbc84281350d7121e620a8878a10b211431c904117de1ae4062819501ed420620a8c22a0ff0c7433486670cbe2cfc5388aad082a0f041b18879125a24ac48089131aca0cd47a383b3209620e410d8179178a1e6c7d14ef7863a1a145408a4115822d241e0907d0bba175c2e88ae516de2dfc343865f1ded41f64228800a0f718a42d04ec381b23b0a43ac8750cd541c64058ba09f371e8c41c4ef1a0e23e6c6de8ef0a0ef01242b880d906d20c744b388b7120224dc2c8812f066e34b47a3849308ee040482a50738d721afc29f856ca0e33d54832804a988b1254622506b9f6e23fc2b88faf126e040436888688fa30da406c84950fa141a66208590a0cb214c6194f559eaa417e5808f171605417633a86731f4d0a161428878a09f2f140918c98a09b036466b504b883632623c9c7910f25411e56b904583ea0e0c2335043832a1afa300c6012085169e0198037144e18e42d34601815602bc30086be9b8707d46e15043815602bc35e50418c72168281ec03f007616ca81dc5ff0bee055c0a9860f179d40d618e83cb2069405e4468bc5131a19ac2b98bd10926183c2c64f5599fe3d545db4f9b9b7a2d226e1c5d31b853d8e1b5836316950a16496892b1202244c7a38d6507660a141d8487987823d3226fc9db170d012e025805915d62c4c7cd84df202e2144584903b0c9a194432a8b11161e21e464089ff10fe40cc7b148798c0a186c58685cd1c2e2fbc2e08879026e201a81dc8511f0140ce1b78f02a05b3f6480f88870c3e1dbc40e501f8c4224f61e88820893b127449e888aa02f016480acaeb16363fce3998b0a9fbb265c6d18efd110d3f661e78fd18ee2207a6dac8ff12ce36d47d74fcf9bce20727d6c41b083a1be478f89c9079e1ebc7d2c76b103d3e6e02c804b163e137c585884316363e663998aea9ec73fbc5674f3b864a0eca782c36f03be111277dcb1b0e5e2c2a26fc05909bd3bce6f386969d97420c6f94ebd866e1654454c2191fa522062b9858c8deb12c437a447d83ba061c348426591522184258905a83c3173c2d04059863a012c02c81e114ea28c45588af908fa2e741e6888110a22d0420a836304ca2d9c41d86f7107240f475e8ecb13f227cc4ff8901184e21fc7d483b3088206c476ccf0503c53b2e5188ab106c60f3453a8df3103e18443ac8ef713b62fd45c983a584321baa132c363082a0f342c28dbd074a17a475d8ead1be627e44ff890110fe2fd4132843e9d7b0f3418e83690d0e23f44728c2713fe0ecc6f981b10c2240da182c20d06093ab618e86050bda385c1d980cd21393a76480833485f7107420d889312b6188c3128f1f0ee20bec399855f0fa911d644788f5079a0c7423a4c3b879a23944ff88371be6207c3cf86230c4a1dc478f488183c21a4e5cc8af909b31ccc5aa447d95f22ac453a831d0746211c4218b41173210541e08363187624b4495890112263d1c6b283b3076220ec142c6f71072086c0d882d9178a1e6c62141e180b2012c23e83cd03c20a14579861b1be627e44f989fd12ce22dc4808c271332136460c883b193a) (q (ReplayFast.packedGroup 6 0x376a2adc55b009521e65a68ae910aa41122adcf1b06d60c744f18cb3066a03348208eee8a030c4c3f644778af216c42d78ed50a6a048a142c3bf0e6a1cac1428b4e85f7138c78f428596c2212431c88330f0e2d5a135c19504cf11a43f286be840b15e42d785ff0bf214d42808f1e826b22ac467810703ca04b2044c31d009604d41e680291522284452b8b01040a099c1358f17160617742e8883b209620e437b8acd15ea19a43cd80d90112422c47a89f913e62404613833907560ec2135ca5714222a443428af30bb2175c5668b0310c6278c17d883a84cf295c54883cd063a099c581883b209620e437b879b15fe09ac4fc89f31202309c1d883b30362022447a83ab12922fd2133c47714ae2a441e6831d1076156c4fc89f31202309c1d883b3209620e437b81b10f362f1401388d911de099c1d58ec106da0ce481a8acd019a034c0fa828502b6197c57a455b8c9a295c5088a91079a0c746f98fd90c4618945e88879194e1ff41b68acd1eda156c57a4879922a0ecc82586f703622f12369c0d910c62f7419a447794ae2a441e6831d1e2e2c0c41d904b10721bdc3cd8aff04d627e44f98901184e0ec41d981b1111a022445388f507562fd419c8361016a05e406f880506ca214c57743ab84060a9c147426b94ae2844548908d04d3204457b42678e460ccc10182a7044d08165808a5714222a441e6831d082a2bbc82f865d0bba175c2e88acd15e62bd457880d90ae2081441a86671ee627e44fd89671202273c68f8591067241fc3b882ab09ae1f52102c57101b2106c20e83cd063a30ec19c8c9f12ca02247b989f912ce23fc83589370b2216bc102849508ee12e44634125840a089a043c5710b6236743fe4029826a0c74025868511061fec09286d304ce021c2ee85d70ba209a45068369005109a618e83cd075609a41b48a5315ae2b6413586690cbe423a134c31d079a0eac134826b10f227e44f98901184e1a1c1d9883914a62b640d8865f1d9921e61e6831d1be6290c30888fd0d0e294c56c86692111021e4a480868ab719a4333904e85f70f3418e8c67122637cc40f8fd9211a0ecc3b7817d1315021e45782fb11960f3418e80870ab60bec4658a43125223f443c8990948737cc3128fd90c46223c47a83cd103e1d74308831d184e40dc1d8904b00120a3a4c8c2fb14860f3440f8759063a1a1c5fa821918de1bac5a14087810a0204043866320710bee46588af05f5232e18e8c15196642744958878915f290c1e68ab51002214c54e8879125a24ac4808c670b5b2fd440f855f843237da17dc3cd063a1a1437b82fb0ab727e44f989ff1202309c43f8bf51e8e0ec41d9904b107221e410d81b10f360a3c47a909b01110bee1e68df32142197c8468a691d5a29b2133c6d3024a1a1413385dd0bae0bec1b4873315a90bee18e83cd07561fec014826904d60bec48288e5195227fc7b9803b0072294c23ac0d9025d0bee20d841d079a0c743438fa917ea0cd47a38a530436034c83f8f7319be083a135c6670e6633d2134c733169d099e09286d304d21a1423a855b13f227ec4e789f3184e105484d90a504d61dc43b7831d079a240444883690c9a0bec333826685f7105470a8c6f1eda2cf2135c31d079a24044488967106a106c20e826b140a0bec449895b0b5a15cc2af85050b1916b620e841b0df226444b2831d079a2404448883505f6048c4b3866b0ae224dc45785050b5a164c7db86d101a621a2457c41b083a224c4ad855f8e66157a2d6c06119fd11d641a841508360f3418e909d213642942ad89f913f627cc48089cf184e3ea45fa83351e8e086c06985ad115e3ee43b7875d1e3e198c23a48af92ce106c20e8a05041d16b618e83cd12020cd40698f471f52184431184751f6e415a2adc3cd1be6207c308875d0cba10545a38811167d09a64a48125082a106c20e86d30c9a0f3418e86851486426c8528c290b5a27e44808bf5066a033483d88cb0cc6197c449888d119a22bc2ad8e8f03ca09a462e455b98de156a62ec8b71fed232e32e8b3e8b5b105461490a52136427420d864d079a0c743428df3103e3f64302876f0eba1f240ba86171956061c0c1817d11fa24146138ca9076e232c333812311de0a3c100820d126a16b42d0859f025a38540738c5d1686128c4de4e1595a631be4298f0c9853197459d48cb9196385c5f780c51ede03da465cc6f16e91f264c586631e3d1b4e0928a8114822b0436987c90bba175c5728b6f06d230a23e4cac114822a043e488cb18530f3418e8c2913f227cc4808c2717ea0cd47a383b1076620e437b821b01a606c416c8965011221a447a8fcc98530f3418e8df3103e188c3128c29111e2f444df8e150eee27bc47e8c2707620ecc41c86f703620b645e24e15863a25cc4808fb7066a034c82b4973922a25ca3e4cb6f0f920d8c1b48b4915ca31764298f0a8f932dbc5608a4115020f3418e86850f9227e44f98901184e2fd419a8f4707620ecc41c86f70436033405a81b105b22594044886920f623d45c6828f0bea3ed23e4cb6f158229041e68df32142197c7568b7e8da72b045208a81024a0f3418e8685083a106c20a90910bba175c2e88ae516de2dfc5ae868701b2199c83b8905112627e465488cd1be6335c31281e4824b04942ee85d70ba2385441d831d079a0eac3e4836914a6) (ReplayFast.packedGroup 6 0x2fd410d82190c0a37dc40f89f30dd61d266138ac5150a2b1c5238a4510aa10443bd8ceb176607cc23481a10fca053c35d83b70c9a20dc3d38749024624d42bd88648b5b0da41e68f1b13c6319c65985ac9927157c5fa4205882a08144578b4a840b081463ecf771ef50816044804b10aa10441028a4b0e6a31be8228ae69497411456a420599b20da410288e513da292c3fe8b709497012c0448135040a23944f6836918de292a3e4c50f111e1f244df88370e761dda637c3cd11ca27fc40f8df30eb2181442a84110dd6311462ec0cd0b41311647289ed1e36404c61dc049120a32a41b48cd7025e074407f84691ca20c4c11d4c038ace324a05fc04906d2335c097818303ca02fc60188cc94971ff45af4a2f8b8a1f462a48866840b012c0448369026a10445fa82190b12081437542678cbe16bc01f84b9096212d455c8cc6840b21543008ceb0c76099a09ac4150112012c09a884f040a3bd2132c5d7075d081620a831d04ca0efc1028bf90bba17442d38ad3167a2ce406c86870ae224146238591091612545a187870dd1169e4278c3284d7115c6564205909e10541024265882a0c741328bf90bba17441358a1f153e2b4c59e8b3906d203642b885a71686088462245a7909e1e1c41986a71c8211de3f882bf0dd509ae2e885dd109e104444b85a704d628dc5078a2b144608843e8426b909e11dc135883288ef213c63d81f3070a119a132c84f040b2fe42eb8f8c826b02240258135040a3d3c1df8415063a09945238ac71696312c31e85690f1a11dc7bd8b71109220345c78573145e2b9c2e98e35180e1a0c521c54d0fcd28be34380d9120a311c2c888c789161ba223bc78d063a172c2ec8f15101a2e045738b8f0af20da41ff8ba504421b0c63e8d6487ff1294374426590920efc20a841d063a0dac78d8f710e56278c4f08cb311c230541998335043611dc78e80d901a60ffc5a18a77146e2ad455b8adf07fa312c2e981f51c8213ec2b48b5716f21aec443864d04c911de1df836b063a3c6c4f18cb30666086c60a89e111c21cac1ff8b6914ee2ad42e585d9101a2de456f8b87118e11dc41b46ab8cc620da142c6390c7a18b43228a2718962cea102cf4f082a104418e820516960a145258b70850b212431c8b5f10661e1c3968ba4840b081420a8f710e563c741b5831d1e36278c6598c1508220a1430286ab0c5a3f5c5178b3f153a29842b98d55101625ec75f8b46945f18b4322884908d20c4c72085a7146d0a1620a8f710e563c741b5831d1e36278c6598c15187a21242088833101a202c3c38b87174229dc55a8ab7148615cc06c86d312f6163c14286d10cc628ba135c6ab08d20c4c720420584d6212420a8411101a08143958a42840b0dac18e8f1b13c632cc60a89e111c20814395833316d229dc55a8b87118e086c2e5883708ee2de2102c3a9040a1cac463cb69170e172c43cc65f16f108161b58f1b13c632cc696831d182a278447089771ee220dc3958b6914ee2ad45c385cb040a2de2135c8490f0e20cc31c88c6826b10542088089063a012c1358135148e2b1c5dd8b4b1092292c625863d0ad21e3443c4a4b9092411457380d906d220344058b8f176615cc5258ba504423faa525cac70b4d04d620a8411063a0e8c1b58135077e1b4c5258acb169a2ba442a8a6383ea0e0c23582c1081a066c5314a4b863a0dac1df86d30e5610541ff88490c022d0c51b8adf07fa292c0fa8e41185315a435f4bdd858a1baa525cc4b006200cc507892983ea0e0c0a643ff8f0e0c741b583bf07fd21e635a86bf0c9a116c6ed413586d61054208831d026a1cac3698879109224a4521cb43208a2b7a494c31d06d61e1c1ffc3ff19660bee1d28332826b0dac20a841d08220c7434283cb0e560bec5448a49174e21e406c8f1b13c627ac61e8cb319520cdc10d81350c0a24a2517cf1f0246142c7ed85909323120c253413581b23f5c68f8c571fb604d2494c411082a21e406c831d066e08645a68acb14961bac133c85504ce33aa17dc72b05f5099e0f9826685f7212430083a907920f2c20a82850c9a0bec5a18a3514ee28dc55a9071101a340463d8b87106615cc33186051e3e138c2fe900112fd0bee1b582fb07ff278c78d42fb90921e1c419860510160ea41e483cb082a104418e8cb312ee30541ff89290ae6198c2fe8991153a298417d8b46932310442d3c8490f0e20cc53985a6925318b44248b3f145e2b6c72081f511970c4c23443ff996630f406c8ebc850b0dac78d884907520f241e5841508220c744f18cb312ee305441b82850c0a18b44418b870f0e0ffa441c5730bf10ffe59f8a2f11050a16419880d10161e1c5c38ba114ee2ad42b987a71c063c7a135c415082202240258285148e2b1c5dd8b711696212431c85a104d6312c1ff85690d7e11640fa83590ab7031407b426b909220cc1358c7a850b1054044804b050a19342ad8b73154e289c59d88491a0231ec463882d189615a435a48c79092105459d8a27154e104441985a79c820c4c23486af0fe1156e32684150ab63bbc42486390b4e180435a8569189622be39a8b388ab7193477788490c72169c82086010d7233bc4194285882a1044044804b050a1cac2ad8b73154e289c59d8b6910921e1c44183fd189639042b486bf08b632b2441c8491066390418984690d5e))) (q (q (ReplayFast.packedGroup 6 0x15c42d95089835206ac41d507f85ca0c6a83bc0d91e8141c61c1906f82263372835c1130ba632ba830c2ed04bd417e40f905598ce24aa705ce0b0b653e8e2b88fa30b65413e1bd83488a571a5c2958560979f12345e750478c2220827a0c5730c22163a1e9c3d31e8141161e9833320730aac21f50378c3637ca81ac61b1a29406646d8226a0270f5c21f5001843e41527acc3d51eb132963fe8ca508813ffe33384b50b5d3fde41d86f710e93fae1eb80d90c363faa329c65320d925ae06c896b1a3d3fae19a890113f234527dcc5dd1f713f5e3d388929fa702d40ac4fd187ba3f42525c399149536ee6dd8a328ff325643fc8c4711ca16443718336806f00dc01986330b493f362e68e269f730e745254d9d802e005400985d10bba28ac6ce899a9f6b12546474f8d8c462072525c0330062292a7c1c5731f19247632b8f8287c321cc48e83e09f4712e45114f8d81b222427bdc93513c13a4620e8e909eef0db43694f739ee211040c1817f1b013dc60c481851b013d3e2ae899e993f199c64f4f478c9e372279fc3cd13e93c76128842706b936ee00b80150026181430d8dbb13891b6663386d91039162e2c583368db330f44bd86d90b193c6e3948a22996f00c401a8cb69e2f03fc0e88142996f0c5414048d790a632da112cf8b11ae0892362c6c50d8e2182036c06d006200d478ac27d05020b8c18d4f0d873e201277ac033006241ba4c3ccd9130d3bbe39280249417282c19a4ed58e4e261a6cec017002a004c6ce8c8e9d9b17744034ebf908a200a75ec14d029206f40fd4dad8ae236b468d4ead83be347c744ccf70d213856266870c9c071c3c0124ddb85be2f4a6cec495133d125e24b8491179d355649a89f29a031dd41ec88268f0b172c2d047838f0a1e0c03a4cff872e33be0798346897b12ec25e8bc6998f10042018074992715cc7924c8f8ae2036463ec96b0b2131be0e081f689ff13fc24c4bf1846e1e143c183450692066c03a4a638d8e0c7c49b494387ba24a63ba881e919f1b1c18f897a91370dfc1ab4891879a18443e4c3351882163a3a4c38f185516b62bd84b10b6513f612a838904f9082e0678321066908164288c32826b16842d1819f191d02fe7168bf0817704d4044804b017e081463e83a31032101c42a84110b5a291c56380bb15ce174c2ec81f5070601045b8846b05820c34206819f0336050c07f810f0216082c4f98df30c222e3c13385670cde301a133c01b003a010a105cb71170215c45af885511c216c42d9864d095a12e46038bad0fc21c1205dcac5148a0f3420a841d063a1a141b4820b01b21a1c47e890511ca309c65489ff1be6207c30886230c4a2d7c0248cd7025e079446688cf117e2f4405d8ffe84170da45628a85148a0f3420d841d063a1a145b885cb16be2e04024820b13f227cc480894b11fe309c5fa8f47066a34b410d80cd019e099c5c786290b4a122c3a484db140a048c78f8fa310ca13f42bd86cf11351d2625884b5198d082e0248369158a2a1452283cd082a106c20e87c7063a37cc40f850f0e9223f44828c2711c232a43e48cd70262035406788910af2099c32f89350b5e1b3410588369123143c313898b130a0aa445f80bb076d1f260c181e5119a233c449897d0cce12d474486268e930f3440f8369192516b61e6841b083a0c7478d89e318ce32cc6f988910b5a1d2430887351542299480c47498e9217644a1420598fa022402583a3026a206405f840710aa180420882050f92298c57347c986d6081402583a3026a206405f8407079a0c7402087c913f2240419a8735019a24a456a4a4b83ea05323e4c3cd103e1d641d18819080e1cd456a838303ea1bac0a682c503361032102c08900960e8c09a8819017e101c42a83cd082a106c20e831d0d0a0da410286d301b21a1c5428ac511fa241447288e1195227fc6f986050c2218945af8b8f19ae07440f286b9119a19343368893170212d465d42058112012c1d18135103202fc20388550c020da41e6831d0f922dc410289f912022fd419a8219019a292a622c66318a9292e52385a10c762faa133c5790cbe3cfc1334205840a2dc23e4c5ad026908161e68819074637cc40f86050eb216840cd8bdd081902fe09a8089009608143e48a4b017e31f2525c415082231bc20a8411149502fe2c283cd082a1074208831d0d0a047c1b486d301b21a1c5a5890511ca21546238ca913fe37cc40f87590bc62d7c2d48c45017e31fe7e985908f9331f420a84110112012c3e48c7f18df2d2c42a8c6e98ff105420880890096292e39a8b3910aa292a3e4c2050b0a04d41e684150822022418e804b06d21b4c06c8687158e2d2c48288e510aa32a44ff8df3103e18143088759171e2d7c66b8c4503a211a435f86b9061a159c2b48671003a162625386f0840b04d4044804b040a31f420a858916962cec2ec85ad15a5162620888550b12411c63785d90e931cd456a45898b120da442a83cd0d0a172c2d68b5f170201243a4890311ca31fc4ff881f0f92087c3b582af17661c841368bad048a30ee3d887068f9323944ff8df3079a207c287875911fa2b145428a450daa10443e3831d0e422eb43758c3b01aa262c3e4857912691d261b483cd063a2fd419a8219043603340678cef1be627cc3758ac7148e33ac31d874899df0c741e68335019a) (ReplayFast.packedGroup 6 0x377c54f50c18ee6207285fc61510393a6e6598c6707be3a6c19d50bd8bee1cf441b4d6b8eba35aa85cc611103942de82a8440a16b1c6455d50af8ba2180270dc0ad015209541c3827e9ad320dc3cb87eb1c1130fe5518c3f157602b40548e1b215e42d45538571011a022c04789e3106e30f4633865f0caa35a2857caa3187e42e455d4d69a15e2abc55986051ad218b42c68acb1177122c45d881ca16b2a8c05780ad216a181432286290c661cbc5598acb1586195485b89e3106e319c3cb881d21771d643f550b5954630fc55d90af216942e63cb873519b62a4a85bcaa3187e2aec05680a91c371ff439a83611c3542d639a8a93216720dc858c79719b542be05780ab0c9a195435b8ab2a15703cc2d04c7188420de403790a9031e06541de846310260b846388344a1530de41a350a7862a1fa2852c389100542861ad906106b142760ce84cf2137008407c508f86920d140cd908ea1270d141f6c3ed07de01d2848c349068a1bac376819b0a3e423e1648074a11b2eac3978b5899330b4464c505d903a20843b783d1110d3ff62e6859e8b0314840cf80748aff15fc2c04fe78f6e19cc2a74ecf92ee17dc441883b0a6206bc05a817905be22344b28bc5118a21a47fe8159064625ea2ffc5ff0bee06bc0be8ece923f20cc2d286e70695094e12987068aa70f341ee841f123e221a0c0cefd0d1a1a442a9818117a53f9642583150fe126ee3618767050e1d441da891913753f3631487849f73345c4108fa78d1232927d1c8390dee42241698bc49e9f2834546888e9e37018c4e087769e2f077430e8690817f1e6458c4013802602fa663c013198d3bd6009905c84cf004c133479380261e4a3c1c0130f052fc60098bf0826b004c09a4eef80263f9276ac0131f4d390e0098fe6950f004c54340938026024a048c0130121010e00980429403004c500409580260252022c013008929fe0098a7e808f004c02349f7802627da720c0131c8533ae0098cea9c6f004c720477f80261dfa713c0131c6d31ee0098c7a9897004c6254beb80262faa03ac01300e9380e25485a49b77194441e4d9d8a2613d266cc2c1063529ce0c8816e948f0ae414d4a3f8cbe20da51dc51d0dd128de1b0835c94670d1c1a583950479209e1eb882694570e042108e52944f087418f833694470e041ae4a1f82360d62132c85304c923264648bf49437197c6de4a1387b2207a036c8e1124d00c60e1811c802f1f6435d4015862e391a009ccd90062005c00a801314260e240364a0f897227462bc864f0b5d271608d86790b8526962bc865f1a35268e07f835e8827040c4d141b982aa104c0dc49a38cc23eba4cec11b06bd266e1ef80d50675261e75d8836924f15e451f4031944600c44e28a47181a004c00a801714e63bbc51b46e188223e6a33ec0ff1ff500c600a8013002e00c4036c9c5134500de2b387e6806b077c0964031802e00540098031146600d475f89a4806b00c451980150026005c5398a37006a213c012806d1da900d600b80150026267c01a8a1f006e289c0188a33002a004c00b867d133a0f5c5398a37092a20146ce85dd0fee266c06c859112da259c47289f906761b845e540338c3600ca018c8030026005400b8031134a210c00b8013002a00945398a370e4a288a018c0150026005c33e899d006e289c50f80350c3634544fc89fd12ce23fc4cc803113a2286c4cd80339fd61fdc68e4031806600c432a8d1f1ff61a4478b8a0e806f287c00b8015002619f44ce8a3b1f9a261c515899b1006325c51981df0caa00dc42189a51b7637aa01bc017002a004c0128a1f1476200c4c3899b1f9a28ac34281df0caa217401b89271c063d3c34a4e038af2265c47f85b1193632de07f8ce6949710645e94a3f8cbe16c251dc0170026005451d89a2938b29cc78d8a36937b1944348406b8af2193c2d84035802e00540098361006a27144de89a30cfa26740358367143d01ae00b8015002601ac525898e80d70d8400b8015002600d44e289bd134619f44ce836b14260db45078a3f00d6394a525c017002a004c01a89c5137a268c5398711146d28fe2ec8a4a937b0d8400b8015002619f44ce89bd130f176c7134035930e27e447f908d148e00d400a8013002e0d848468a470cfa26744deca73146e266c1b48365142626f48478cb71c06263a01ac361002e00540098fa3082200d47dc8a33193a274450dc5d51de901ae2108a1b146600540098017133a28fc02c4035802a004c00b83610cfa267403580330062287c1b18a13212200d27d1c0150026005c1b0867d133a0d6407f811314563fec5198fb9143e0d8c509908f1f46263a01ac031006a09f24d0c61b1b21261e00a8013002e0d848468a470cfa26740358033006200d44c389a1143e0d8c1b28a13141e09f4848c355028605240df85dd03f526864c380150026005c1b0908d148e19f44ce8a73146e108450d9091134a0f346f98d3f0c2226844088926a1230d844904987802a004c00b8987211a291c1b08a73146e005c00a80131ca6263c7018361196e287c00b8015002619f4401899d109e210c51990351349423e018803509f942361b08a3b94e628dc01880350e2228ec8468a730e5628da51fc017002a004c208883b193a20e432889d1124e044c408835b147e09543d1898ea11b284c12a827ca117)) (q (ReplayFast.packedGroup 6 0x238c2d74e01855e0ad42234ddf8a1e142434b4d8b8cb241b26a0c65b1a73106441d41b58daa019c6c58d39158e350455d871515260e2469481b50481350669c8ac71b1235026c5c0ad0152362c563872b0e222a4c55d837b1a0d35de4b38f4080670d940194a0991822aba369cd61155519161ab8601842208f20dac0ad01520a04108827e813f2a8c7128ac71aee377c3698acb0c022a6c1e381b5154e1a1404f8a09082a19147008aaa8c8b06d45538601153635dc32280af0156172c35b864d1b79398e0c184409c4b180454d8d77082a02ac32280af036a2a9c2eb90d09c0330fc2ec8ca513ea1ff454781d913c627b4633887f1902326c21f850f055e262a6efc1b5154e02ac054836106e60d9c5478a970bb221da300c6010c8a06d455380af0156377c55585cb18da1ada6efc601011a022c04788370cbe354266accd5060518066bb8601036a2a9c3698acb013e02340458a09011e1e5c40a8813155e2afc3cd87a71586213c5638e011bbe2aac61f865f0bb22a3c1b98e249bbf1b4c5658d770c8a06d455380af0156027c50485cb1bbe1adc3268e258ffa27d44f183db07b2319c40e883b0c2a2f448574e01815e02b485d4df18c2e18545e84d778c022a7c4298d77158d36e600f816e9b271d6473146018c022b0c05780ab0c8a1aec3268d928c0302bc05586450d7618043268d751c4918060da8aa70c02172c05780ab0c8a1aec045808f0d0519160da8aa70c5219126dbc82b153d363641d8a4f836616c2415cd6f154506d652781b50bba2b1c551882b153e35be05680a90e3a1cd46b78aba91c7238c4b84a4f90562a7c0da80a90c02214c5638c3f1b862aaa415c6d3159606d441585d315562a8c2b88db913c6319c67e8c3d1b56293a67ec3db196b18944104a4f9b7227b443f81b51056174c55585710da62b2c67e8ac713c230746c6811f0d0a293c04f8a091cde32d44398bd1112623448578df103c620e455d82d31b6e11126dccaa319fa2b1c6dc8e00996b0f64527809f13c627846338c1d103e224c3ba876b0ee2105c55b8abf158620e465a87ad157539be0da8aa319fa2b1c6c686d31596047c342809f1412233444381e31cde0dc4549871d1c362aea737c3d90ffa27d44f682af10fe111a6d5c62309261632415ccfd158e1b4c5658431036a161405780ab01520234045806700ca023c61f8aab19ca36ac35b8aaf0c9a18442b9882b1076104420a811306fa2a6c0a2840f1cea03ec1de801f1cdd20ae61f8aab105602ac054814d019a315a67ec1b5015e02ac045808f1a56177435b90d3082a2a6c67e88150d05363620c90d3158e363441d50d3815606d42ee8d2b015e434613186b69b7306d43fe8db786e2386c5494d8d836a0234045808f0cd219945558ce5155e174c6d541b59b6e02bc05680ab1b722b0c0da86bb0c9a36320dac5851b6e18040da85a91a56178a6e9c411182136e60da8db70c0216a42c285e31b6e02bc0558d2b0d762a8c3268cc3157636246f74db79ba62b1c4278ac31b722aec6c48db69b73374c563884f1b722b0a867c0d90675374e3fd81b50b5216146e950cd8702394a810c537204130764708c1ca15f293c04f841708322f1280bc231069537c6527809f1f8e2f14669c41719a537be3998a929ba7178c61f41b5951e1b4c56580af01560234045808f155633940da8ac70ba242bc35b88530cda2a7c5578def1b9f184406c8d699a2a237e66f8f40836b374c5478d6911be373c55181b51aef215470441b5951e35a446f808b011a023c6bb8df1155e2a7c3698acb0ffa27ac65489e318ce30f43428a4f013e282440a881115362afc64083c7082a35e43d487a70c4a27d441d876b036a405a6f8c6d3159615cc30887fd1bb7278c61e88c7918e16326e7cce515561b4c5658a4f015e02ac04f808d0116282404786bb0c9a19b45518aaf0c2215cc3fe8c5713c6035c61e8c6712ee1634823881d110617dc41b883b09260ad40d785311bb535a66bb8ce5015e02b40558dcf0d7619346b48aa29b9f0efc55586d315961614046808b00ce01940478df11b9e1ff44f18c67208e2abc8668ac310aa205420550cd8eba3892862c4a70dd1373e1df90c49aef2a3c3ac8d77077e373a862c6d313ea2b2a6f8ca8f06c20db41ba8373152e2a4c54f8237089a29647134dcf8da62b2c05680a913ea0d841b68375152e361e6eb8a929aef1d646728aab0da62b2c05780ab011a022c04788df1aee1aec3368aaf0c2237b26bbc8df0eb21b4c565808d0116023c6e78ac310aa2a7c4fa87fd078e278c54d8c67103a18446a8c815155d34661e3881e91bf2a3c1b0836d06ea2a5c46f8a92836b06d40d5812d0262033406c8049152e2a4c11b834a8da71b4c4228ac7109237c2369cd19158e374c36980af0156431435d864d1aed346630085d1015e02ac86286bb0116023c6a84c0186d2323a369c0af0156431435d86010116023c3698ac70ba23542369d0c510660efc05780ab0d761934300808b011e3464406880f0d062a6c2e985cb151e2a9c60087fd13c630f465986d310762a5c20a8d869a33346455b50cb919a078a6d5c0af015636ac35b46d381b21b4c454833aa18b18b43224dab8cda4312415cdab06e620aa679c349018a389a369c36d0da6036467950c983aa1a42863c2af087d431661f8aaaa187) (ReplayFast.packedGroup 6 0x3542034cea7094d019e0328a9f013e2acc0338d6d1595019e7048ac700ce2aec561879d013e2acc0328a9f011a022c04780a9157e20444098aaf153619444a84067836a2adc50580690946019c032809f011a022c0478d2b0dd602ac42e880b101a1f0c33f87050e0e133410890d5013902ae034880110060e246464069813e2acc561855d14162a9c245809f15660234045808f00d236245654069813e2acc046808b011e203455786510ae6181c7a2406780ce3174563406780ce01a40558795105202ac0348ac31416023404787c30da6129c2418d5a8da702ac3698abe80cb282c0338069151e35bc2538065077602ac3ca8abf108e1b4e77188271555019654780af015a019442887f080cb2a3c04f8ab3011a022c0478ac300ca2afc3cd80a91596211c44b880d1b762aba054c75d01510196047808d00ca2aec561879d013e2acc04588111411019650580691ade129c0da8ab7151e0234033808f0dd6019400f88130da60a6c408879709ea1d5a032c1b5156e34ac032809d046220ac2e68e17100e0e7407b46d3813e2acc50580691ade129c5478d2b0116023c408867f21aa1b4a6b7cd871416120c046808f077602ac6b78ac29b0f027c55981b5156e282c2518aa7151e122c046808b011e361c428884715862b2c2ae8d898152186c3ae8abf10222abc2b98f431a51361e01181b5156e2a3c03388030dd60e4463b823a9adf1f0c6adc7052169353680f8f1e9a531944305868c98bb0eec7044c3f987a3642549c33306760c8406f4a8f9ade2b1a505c1b5156e1ba41dd8ac31c3206d455b86e907762b0c85a8a0b1b1206d455b86e9077602ac376808d011e3d741088e1e941706d455b86e907762b0c5f98dee92470e5c403482b811e008c10884cd0e11209e561809f1ace2aca055c1b5156e1d643c080aa8cfb044c1be835a8a5b007c07b43bb836a2adc3ac87870155093e7138cf3003e4282055cacb015302a429680ab158e30fc5498aa3181e1ccc56140ab905602a60548a0b13f2329c6f08a0b13f223fc45b89670152027c559852d049e2a9c30d881900ce01941bf80ab155615c42c780cd068e102c04f8ab3077619f464240ab86fe30fc5498a9f013e2acc03380650b523f2c55181df009204cc0988d9b01fe102c1dd8c848153027c559852d049e2a9c30d881d06c22a7c0da8ab7015a02a40558ac706e2361a055c9f911fe259c1b08a9f013e2acc05580a9187e2a4c1b78a8f1f9636040668d5a8a5b093c553809f1566186c05580a9011a022c047852d12460d8462e8d29153e0d8c4138365152627e45478fcb1b12259c47f85711b022aec55180cd0972382a694c24f154e027c559861b103a31741278aa713f223fc1b0808f011a022c296809f156634a4549804b06d22a6c7e5867d19b934a61028ac313f224044b3809f1566186c05680ab1b1234a455d82190f3a20e46b084111f96118c06c8d1d077e1fdc19c4c5d811e0234045852d158e0d9c6db4a0b849e2a9c04f8d4c9247248c1278aa7013e2acc30d8bc29247093c553809f1566186c4918a0b158e023c046808b0a5a093c553809f1566186c47f8c5d1556347c6c08a8f019a2aac553809f156602ac054838b1ab719f40a14c5d98ba2a6c047808d011614b41278aa71ab603647a08d509ab716a45058fcb158d31765058ac7011e0234045852d049e2a9c04f8ab30c3602ac05483cd063a20944fc896712020cd406680d9151e31742b88aab0baa05341cf805898bb2fd410c809f1566186c0da8ab71fea1632505c24f154e027c55989ad8c3637b221ac3cd1415093e04f8ab3135a2b1c5518c5d011e02340458c3f0a5a34ac1278abb1c36385c55584b90caa0e2421a80ff0b6a356c4b84e1b935a2b1c62e90d318ba26b45638c3f00ca03dc0628389086b027c55989ad158e201c2e684351555356e633881d17be356c54d4c3f836a2adc05680a9187d367e3268c1e9aff03cc697c393069133961bd8344952f03cc2f249ad935a093e62e824f15362a5c6724c3f846e34ba5efc3cd103d2a5e62e80ad015235fc62e81b5156e27d479f83bf078e2a5c54f8237071a0d12127c09f18ba2f7c6cf8aab049e2b1c61f8e1b0bc9093e0da8ab7011e34ac86185a509460274266824ea18706d455b80652186176c2cd8bf301ed430e032880718620e7c07b4d9f9546317404f8ab3011a022c0478815155e182c8618ce59b122b1a5efc09f15662a8c046808b011e367c2d48ce5102a2abc5ef860b21aa2b1c861c81d13f2329c3fe8d6f2185435670b80c517dd367e046808b011e2aac6ad8815155e15e46cf50d38bb643461cf88069b3f027c5598aab0caa2a8c40e89f913fa23fc4cc8e0d0b5d356e04f8ab3011a022c047860b1aa131765498c5d1b3e2b1a62eca931ab62aec551873315863234403838b18b9323604f8ab3011e176c2e68aab0caa434412d8c8d099a34da646c1b5156e2aac04f8ab30116008464650d18b9a176c0da8ab70116023c38484cd0042008c251811d17fe3d726adc72115453236251811d191a3d7262ecc5d1a9e2a7a62ecd5b151e027c55981df06c22a8c54980491a562f2c4fc88b718ba04ca85dc213047942be07985a4a0db09341ab4e75803e03ea168c441088e0b441814e6f803e08447134929879e24a2712c02101ed238e32a85710c36)))) (q (q (q (ReplayFast.packedGroup 6 0x31c8b65185a2a21c3c8a9518394aa207a8c0c07100e6102a8bfcb4307ae2c528bec5b9099945ee0e681c50c0620446e2517794aa45dc5d35179852e085a8bbcbb50eb62ee28bac83b107245443ce9152a2e72c0c59a8029163945c642a87eca2df07340e28602a2db063c0b7516b80962cda616c31d185945a658b91678e322c2a07dc1490296065407d5165972a2cbc5a28b1720362b828b1cb6f0ae22dfa8b0d0eb22bf0de41a2515d964e15c45925147a28e2da28adc38f19dd41d683a8bb2a2b32e843d18b9ea29f453c5dc5157872a0d128aacb830caa2e728a4d14916f1454e5ca865516f545465bf86551731453e5c18b9d11722eba8a6ce07176137d66fa8ba10d922e7a8a5cb810caa2e6a8a4c6551725451e30d8b92a28b2f2c40e8b3b0c362d028a1c517094d450603880730819378642a8de0a27f08dc1c6834c985321546144309861244f6213846aa27736442c6857316e943be03a90eb21dd44e628e90eaa26f0c9449a5135822e1722899c22b17d144c62458bf2a25f173c8554eeb82a63baa7a6c3711e99365624a8d94a25b0f3474340f78b46297407b512b821e0d72894c0d916421f045a651278992011a892c3d70881448e1c38041028902ae2658e45085610b40555117899610a42139116a2431324386511f84aa44761c08a8f2199401e0ec9006a23704642e451198852027c1bc842704ce0d6a88bc01b221544563de87bb04cd444e3f787e705860c5a888c8db1115443e67587eaa21b0dec729510b8992132c00c8046a213065c0fb510786f6317a276c25d1dde1722083c0b3020d1226276854f0a2e122218dc27f04fa0afc18d510586f62a7a881c075094a167a880c071032a15b435b50ff96ae2d8469f8b5a9c4f389c07c806f047943f645e89fea1f70afc18c50f98a7a133287bc5d91db61682847c239211e1bba87ac5711b6143ce17183189faf1ea47eb50f187063372877c0ef068d10ce32a861b21de208421987fd13d626646eecddd193910ce2198c9ca1df186c32a89f913fa329c4cc87fd193a10e434850ed8c2217f2875c3f907ee01d228fce171ffa066c28f80749c630f5c49689f9202611045e58d15055e3e8c0c18e30997f10fc65f8332a1d317342e050e78712201a637c6bf18de1ad214fc2bb053d3c161438f1e85ff0bfc7824fad84520d12763c9e318ce0f3418e8ec71be537c64f18c67209637c47d6879f0d553eb620e8fd91f5a224c82e4df1a096278c6338fd910761bdc3328893178a37c482e42998532006a872c4111831438e1bc8e2ca1c33aec6de50df8856006a86ec7a316f5436e1f483e700e90fd61fa83f300e943662718bd2a1af1cf42ff50d58e0e3c8438450c78e3a2d42861c42106ad40e657a83711679343e41c86f71a1d160615a90c685630ac481c406580ca1602847c065211d424e0329092a12301948484cc780ca331a77ac0651de91e4e03287928f0701943c14bf180ca2fc209ac06502693bbe0328eee9c8701947214a8780ca2a1a00dc065003500660328018803b019400e4e4180ca3902675c06519d539160328e449c6f019471b477f80ca1dfa67dc06519f531ee0328c7a989701946254beb80ca2faa026c06500992f860328be080eb019403a50b5856a0f827bdc5711ef61ff284fcc9b1721425e03286350c6201d2829c19719dd004e1be80f3002540ee16282409feb019402682769fd70e1c7a44fe780ca007484b4fcb90ca2f4418f83d29f07019411b80030dda147c84745198d721af428c856c87db01941f6401380ca33bc1a480131ef30b147a2c19f08153d0e077838f068d3cbe30d8dd0802f1f5c00b4f1d80ca007484f4a8f80ca0d6c3848a8f0e0d3b6e03286370c7601d276ac2b517a120261cd885110113a9e2a1848709e93a1608c835e9c3f08ac5414e1b8042047255bc1c3156d386626585671fcd382e0ca81f69c13065435b4def8e222c5a6f0c1f50d7936ee17a827e9b6f0c4c2364d9b80ca1fa43f383130ad238dc62588329b13045c0484d87a0aa32026b7c53b20a535b60258b069ab71c3c58d4d5185e20d5a695c1cb039a0d62681c2b7062d332e1288d02991b17442e04c5d8f462c62565c669107606cc2db4ac7926620ec41b85f705be14c46874ac39aaa207255fcb2d04422bb2325c06f0c952aee599876d16592ade064816e95671c4c3878b5c84cf019400c8266955f2c5c5ca8b4500662b8205fcb1b017e2c5a555ce8516ce18445c24aa78222170a551c1df1d12347254fc25106ad00d606c836500692a6e5ac872517552a3e0e48be0948f0bbc04e48918236170a04ec0650139154e1eb855281770c9c05d402984c200a23e0c5731121016619380588f7f1efc04d87c0941715cc81d455387be154a05dc261017512f601f84bc91230c744484089864e0222504c31d1f0527de0518f2e931f28e47bc489786ca3faa1e9c36307a520ae3c483fe904f1ee412946d387023c7227fc5cb20810eee23984fe860b0aa418241b585d23b6a057c213148d02b6032801b003200744c74031819200c2055c0650032007400d89f681532c0c12a8bac813f0194665409d80363b52047c23b0ddd023645e896c81170efc066834680cb01945514067803e08c4713406580ce0eec05680af0fd61e5c04f8ab300ca2a7c046808b011e35e441b8a9b0ca2) (ReplayFast.packedGroup 6 0x3eae7d58b80a60b2cec5848dcb15a54c0e5cb81df15c54c0611b904ea5ff0b140c88074a5fb2cbc97dc71d16452fc61c68bf087c32a641f052f9966634645a452f78516083a97ac36b13dd4bce5b18b771e5e2e0a116c5a513ba0d241169096a49349245da52f185ea4b1a977d1d7242e451c92487631a322cec7978b40a5db012418152eb83e61aea974d1b1103d4ac65d7925716e54a165b0928525614b9e34892e0a5cb2e0c91e8b3d19022c9a971c10d00854b865a08c8116554b7e583836d15a1182637b8608a5bb03c483d52db968a0d9c58b52d986ce2b3a96bc195032e0d1a96acad115a6320457452d38172037a968c57701b944de7c5913710c14b3e18e8934a59b436c2118468a597007c07c52c9871a08cc13b4a01870241b452c8a00a58f0f041b3843ea58b2c9c18e8b0ea5872cac18e8b12a5832d4432a8b54a57f029c05186969f033e045834d4d9252353295ec315071a21548758464a57708cc67252b99286221a95bcb2b1be62c4a95ac39903ea11b2959cb2f19022d12958cb2319022ce2957c36f1a8d4ab620b8a4aa557240471852a9885a10ac7f352a780962cb278ec0191e394a964ad8560927b189449e412d81fe04b2951c6590cb62f145e8862107b62082731c9ed10fe278c63383db1cc62082950c50d103932d61ef8cb4a183187c86050bb857242ea525ccfd149516ae3128f71104112fe57a865515f111ee29985ab08f612fa94fc3eb10654a761ea8440a53744641ac508f80e6423a94cc37106e62b3294bcb2f0f462cc294acb251af22cea949d22d160d4a4632a8b3ca51f1894311888697e308dc5f886eea51b042c021434d81de0d32945c3cd063a0ec2944c36b06ea2b3a943c66910814a169408b60a50739fc68a5281969e186c5aa527f96c212e45c150df885a437a93ec83b22a63e6c8e7527ba0d62b4a877c38f21dd3f9e00c8fe6a38b18ac8e24de18ba6378292fc42324bd49e61ee8fa4952f167c54b85a48c9701cc3255277957a29f451e8e311769103e162840e88a3159c2285275a3ba20e2939cb4b07ae2c72938c65516c5232e4658074a4df2ebc5da91dd1f3548be9178b34a4db2d9c2ae8b4ea4d72c6468a8b46a4d32c8c5958b251b5a2cba926c691249a2d128c2ceff165528ce90d9185229105be0b7916d14e601bc51952678a9a1f0a932cb61160a1cb45d35249a4922e5a931cb5b0e5a2bfa930c29300e9497e1868468a4bb0dec1a34e33976a2d1c5cb8ae3163238cc8ec8eb2a4b70c541c08462a4b32c341108af2a4af15c468d52558a7e15343f65253862e1fb251bc043008a28da928c855180d48ee91d8b6ea49f0f5c743524d83be2b828adc3e522b5492e5a18763168d492630d8b6ca48f19c43015179a2f2006a909d213023929be04d8a6ea48b022458a524384ba0d5a300c60123020d128c5c56d013214fc8c55241973e2bf45a289db162d48fe8fc8b6aa47b47f45c1523b9772186c5cc51f9a3f22eba91ccb3717062d346278b9ca1032cdc5d78bb921022d3291bc38108c948d641091b1160e34545905203a362480c5835233821e099a918c821103a38cc3ae8b3319022d22917cd7916953f166de8fc5106d48b66bc8b08a4572e5459591db168148a65988bb5172e2d1c57f903315c5093e7a4824e826f0d5c09b835ea44f2c8c20a8b38a157176485552258c9a488e41b883b244347643d19214a43f1524027521d9c161ae290dd1d5106d48665998089163503260648042a42f2cdc595861b1649485659784151689484e0e581c30c0547ae6ba8b32a39347ac6bc91c8a42303c487b520f882a4836595920b8caa2c9a7e2cfc516914826160840ca40f0ec40d7815a851f0edc1d982d7051d481659391fd1be5480e1eb8b2094030e04500418d83220632900cb6b16c6346c5a751ff9dda2ac28fecb770c362d8a8fdc0c5008547e630d8b94a3df47bc5b451f7966637cc58d51f582d602428f9c76d17bd47c61198344a3df2dbc3878b6aa3db0f341db4a7f8b8a031453f51eb967a35845a051e9965e454c8f3cdbd168947965be8b9723b23272179cc8705e5478e12e835ea3c3180c35b81bb2315477e59684151685477659b84151699476e3d18d78a3b32cc420a8b46a3af46bc4108dd11c6547568ea879d0f362ea28eacbab0f462ec28e9c391068d47465a3875d1691473e5be8655172d3ef67de8b78a39b3e6c8a951cb8392099a2cbc597099d47265958d61164d471e59a8df3163947163178074a3872d445bd871916fd47068dd9199103946fe5b985711705437686e8b7ca37b0b9413b51bb9be62c6c6ff8b18a373027c3864451889e114435e51b7964a022458651b586fa0d228d9c1c9038a032c04851b1879a0f1c58451af965a32045a151878626461a8d6c3ed069544b659a8bb317762edc8968b1ca357208430d8b6d1d0e2dba8d4c56f0a9d469e2898485094d4696597879d1665468e55b8602a343219c2e4519f895e2ba28cec0e90195466e1038a0ca3332cc43ae8b32a32f2ce45a287191691465618e83c10765464e5918b2f0e322cca8b4d1691635306e60d8a18a3232d1c7cd8b44957f2afc583518d8b9646328c5d18b0c05317662e8b16a31f19dc00e801914fd46362e185c104ce04642628046a31745b42d0517b813245ea8c4c4830999461e42587eca2db)) (q (ReplayFast.packedGroup 6 0x369e6d3911a9aa715f46a95081846242427beca4b181e2a6e52582051866214c8a78a4b18660e144038853040a10c43fd8a9b16c648f45938b7f155229b45bb8b0f240a27e44fe802912022664748904b091e224c48485e1023e0ddc5a88fa90aba27dc34b4a9b949630cc42982052102292c6198853040a2a6c595921724d22cca54dca9b247e2e545d591531efa2d6254dc81123aa2a6c38c9314a1032c4c8058d60953735845cc4a4ba3d2292c59b8baf169a42048cb8a9aa103292c8408a4b169a2cdc58f83c1063a2dcc5c18571175e47a442790a5263a2c145748687102223f45da86c9126939b62ee8f0c949747a41128a4b232e0dfc648931d100e4bfc3548603234e20448478e6d0dd1467e25d8700a32f213c6484a4ba3d208948cf931d2632465c5688a1915322cbc5928a5f16422c1c599836507ae4c6c4fc8e311a2a3f447e384170c46292a98dc0d912ce24046448f290675465e8cf9197233e204498d531d8bba30ba05fc0bf1af14c6e8ea8d78a33f47a4427868f214a200c1b088112632467c5978a3914f22ae45b58b45162e3a74570531996c62c9c5148aa914da2cf45878e9d15b1467e8cf931796721c84577519fa33e2c8c93bc72115d9467e98585712362467c93b8c5d1af149de18e908511fa240449a86c923b249da8cfcacf063a10548cf530b969e1c845794e9d882a3a728cfcacf141a294c5468ae3233e38c28f4d30b23d14c4642e8c90a61f2174852530b90224c6291cc23117d1467e364893695674b0c8d88a3114ea2ac45a0919f16252a6e9968d78844b08945d389e7975e1c4c5b04225844a41944f3487d90a6177443e49e793ce2a6c5cf931117452a6e4f38a9b13ce2aca74ec3c7063a3a724f3d239070a48e41c489e725572cb481dcaed0e5a2c8a4f3d23906fe46c481d92ab146a29dc55a8b4313ce2c5418e91df1d394aae91c8389199d40ee1c28b2516d20dfc1c492aa9d070c5413f8281042240ec120846d058e3a0a91cc225109e200a8cfc4151d3912f65978b6b172a2d1458b931b15c1089625e822515362e7a627d155265a20da25ed32f044b081411284bd233e313c5ce8a3114ea2ac45b38b2b168210541e3837f16264b0c0258e9d073e2b728cfc361247e3fbc9a14c4f844a08146278b3716e62d348ee837f163e45ac65cc4af073e2ba2627c4bd044a08141bf8cb90c3648d44ff887f06c24c745848b071e0627c225ec22506c208148f484bd173a28c453a8ab117262d9c5958b4116ee1b0420a857106fe2c4c96189371c6112f691c837f189e186c1c4804b097a35b274ec36501b2298e74e8e30844b089444bcb93172a1c4c5aa4225840a0894531919f165e2ebc5b58b45162e0c7444b8fef15c1467e5318225040a467c59b8b73169a477458f84af00b62ba28cfca63044a081465c88070c3617548cf4cb990224c3a531c205197247a2112c20514c60c9c9858b2f147229e45d78b6b173e48fc5a29215256627e44fd89a712ce26e464e8b7b100e20442ea92ff1bea2ea45ac934315c2180c3b1849506de13743a886e50b1a0a1c1458224a61708144089317266e4d2c9858d78a66f1c4c59c52ff81f20d1c1a4918125fd4c4e16280749973081498940f9818e063c07c4a638c9632e44288f450c0a17a4531933b173a29d45588b9316ce2cac5a0918525c21b041e384151af214dc4fc89f30f5a259c6138aaf25860dfc88d4aaf876624dc0d8857110e9298e3028baf256627e44b391e916d6298c99b8aaf268317548684a638c0a298c4038361072e4d0a531c64b1e8a298a99dd34919722144302933b100e4d041bf931d160d4d0699d880726824cec678534b8e262c8a99dd3490baa32e442886052696467e99d919f0e262c2a9a5ccb910a2192c7a2934914c71ffc2ea8a62a6171c4c985511b8fee2f665ec834694c70d1c0ce80f90042446c08c8a59009e2ffc1768099085d12f66278a1915322c9c59b915d165a2c8432a9235106e32744fc87ad0832259c47f8a63205212f42d7534999722144989531b863a225a989d31b26254c7698e9341166e2c8491a89f912ce00cc7f78ad0a6830e24025531d964a4d041cf931c989f313c592519fa33e2c9459b8b2115a24d1e91a934599be00ca8cfd31d268a2d348ee919ea68b0c7491a89f912ce3eec44b871315a93eee59c8fbb15a54d0e5978baf172a2d1490a8ae1256641544aa4cb99972200a98ecb7315ae2cec586923520aa40c265cc37f071232e298dd31b0e264c72627cb63189e2cea989d313165932e699b804b19722cb29a0c04b16494cfe3908afaa67b0464850533b96862cb458a8b6917262b7c99cc415095d4cde0258b2e85fb0bf42c65335964e22e459551e19d5e2e5a8c5d18b23c149a632a9268a66710548ba5331892a2d72997cab317461c645ab532d8f3a2ee2995c79d17454ca65ce8ae9169a2c7c993d1dd095d4c9631485d70b3d4c8e8fd89dca6231e74988532191fa276a784c5dd1e114aae5128aa514d22bcc5868b3b13b60d8c20a92aa92bf257c4ac531f8422011298ecb43229236f298dcb39258236f2989cb27164a2c8c595921726253bc67788af4a63347943d191c8a62f2e848ef8f9aa62b4b0441b53138caa2f52988d1df10714c3e59d8b25261b4c246bc530b8f462d6a984c7a316d94c1e15f82c508d1) (ReplayFast.packedGroup 6 0x2bc29e5c4870e094f2612a831a8f9f1f3c04853c786c62b329acc1fb032a06642d0409d813a291c9ac53c58bb6248a920d241165d4f0e2518f5c84a71ef412953c1899a4e429dfcbe91eba08ec03984a6a77b09541c48a8f1ca54eee5918b330e662bb29dcc543090e4e42713ce2713b94ede3ac86e922ed4ed640386a110054ece96b81fa953721444008a9b10054ec612c801aa75f15242a68704a75b2dfc8b185aea2ff2074410876d22fd4eae00c9398a7530b9c17187069b4b0ba417587068d331a646d24c8d899632329d3c6a710014e965ae879b16b54e8e26687049d6301c475853a1a722027c5f08706a73f0bc43e144f1898e13c29cec84718ed4e6e68e8b0ea73301140238708a72f1c2438282ef0f854e565b7879b16d94e4e1c48e52a7231c2452387049b5f21746d745438a8e150c382538f8e0e152c384538da1b6119a736c84f1cd94e2e1c48a9ea67f1b243a74ccf999e4cfc5ab5389a4c62e829c3ce7919d53a0e4278e831cda013299fd33f173d4e1616087f0a707213c7845381909e42929bfc0231eb94df61888540a6f7267c05687211e394de60268280a6ef47dc374851500e94dd65708ae50e1e2b7a9afd089088147de37682c70dd1294652891f6817f02fc102935ea6e7036419c5309a6122daa9b8ca3d14fa2af45e9536f946a29dc55a8bd2a6db14843ca535787363032973c11307164d5c7a452d58616094413f52258c364b540ef92e6817f204440a9225017d31961df8c64a6d71fc43f382e7062d4d1630d9344a6d32c143968b60a6cf1d8c58c42678236099a9b2c821103e49243b191469f773eec5a15345a68a34525e0cbc10dc94d8e67586e8a6c30f048424fef9fde2c8a9afc815017e1934408921aa6bb2ffc04f8c84813b027418d503b809640ea9adccc316d52ace5598bab15fa1ccc5ac518f8cee19e400d918e953f10ac54f4e61969239845a1535985ce09fa605c11318154d5e04f835aa6ab010c022835a93a7274c410447b88f61c029a9cdd516b54cae9958d60a6a31c945aa534f9ea21fc28abc23722ad1c5638a8af8a69b381c5da51e1a3c22e629a5c42d022a3212474c57111d10426072810901954d26038806f0f294d0e037933d84722faa849c3951f053bb61f69093068e08e407780748caf195430d85711a2a3ab44fc89fd12ce23fc4cc9029207a3fec32b8eed1c1d4cee3908b54a66f2d6c3908afe83b7076c3484d5b962e356c58a532fa01620da996c61b187a319c45d89a0a11f423c6b0532992e2369e61e8c671b4e25ea98ccde71b91420e0ef9082a62b32745ce530d90aa0c343bd87b50fd14b766618ba299c333845bf4e8387363a0c40452c99686421456f52b390222e5a93bc811166149a63f78de59bca1fa291fc851214a012a4cfc019003a006c4cf522b87820c7484289db159912ee2bd84bb1b6122a606c8c8911520ce2914c9b911a9187606d861d0b1d481606d858e9d9f15cc76748898f52222282ecfd920b947b600f933ca31f19e48c751e98d0a01627a1c3f91e8543b62b990ec8a3f019428f4c7187de31c2754ceed1d513b3e0158ece83033bb40c04e8390aa3a0a7d1c0a51f45361e1bc8d8687c328641f05101833a4402014c327005144ce0119132a247448c0a34d9b90aa366a21ac31d0869390e12e8e42a30f176496e517d861e4b228b5c78f230d45a618e91ec8a3f0b2428f430987020c22621c5d318853bbe12e8eee9997109c6654cb186f232c284ec54922f936762ce909c890b12146ce40658592019282ac31d0c3635546f944478146029422346578cae075c3485005816a0a3a7f7d22716aa2ce458584af15a93ca61bf8f038bc2201a740cd6716d939863928b389c672d045a38b3d197319547038b4495370e742f040bf901a02fa525d0050fe112f696788fc844b4b3c47e9084817f292c11285d1100e0dfc52582250ba2201c400884f17fa0e244089219017e2cbc38d8aec817f022405f8b08844b08941c284bc94f7320482a8f02897b08941bf8225102212f459b8b73173a2d3458f916b23ba32e225ec225149617a47f783891ada016425e8b24844b292c11288031536214453d88070baa01347198bab16b21ccc6c38afc9c67292c11288031536214453d88070baa01345598d87846e339422e828095672acc390871916012ace5ae871b15e12a6e408926f10222a6c9158b969537089453d8a9b165e2c8c7c192769537089452588070baa013453d88111566186c6c38b45242a2b849a192b3078e077c1b789ff15fa21fc54d4d87844a292c40385d514f62044559861b1f0638cc5a38d87245138ce3d18d79262d2ace5928b6b261a2cea54dc443046e3a0253dc8031536214453d8baf17721c645b04a7b949608944018a9b10a2204440385d50b522acc53d8b9519ea1c645cc4a7ba326186c8b491c1079a0c744fc8967120229ec06c83391e521652559ce611537292c40385d50bd22a6c40884bd26522cda25ec4bd1c662cac5598adc9c67186c91a89f913f627cc4fe89ff12ce26e44cc887f18ea123c9118e330cb61b243d1929323d22c840198ad0a3d320e46bc92cf08362a745308575178a254c7ed8f7d85161d4a54dcb2516d62cec408930c9497292c54d8f7d2387214c6124f7d9efa470c7be908f1ac22e548a7cb990e322d52847c81123a9))) (q (q (ReplayFast.packedGroup 6 0x2ba45828b9d169a35745b0477fa42645bc64242bb86fe045c08493bd13be29bc67885cd2006350c8cb8c0f1d762f947218a8f085a096c02289dd01ea205c2b187b10efe121c3ab90bb036a0aec1a24e4386fe226c642825b01fe27740668e431166238441b8f2d0b69390e724909f0c162ba45828e431699427e5a08af91c862b72724cadb167e2bdc721c36f1c912f965bb8b830c162dd2537c37f022e04249de89df19e21734801811d26ba0d6c3db825b008a1806263870489bb427c5c1410986fe350c8cb8117181e18049de81088273096c86a4109a87a20541bf8cf109ba04e41ad8c85021209740e2842e89bb33c42ea837f069250fc4ee410999e2175491e943d102a0dfc302835b190a097412d84111c7210bc30181091022137402284870e0a1e5c98a9249228e2f949774601a32e0dfc6a1943d102a33c408b8c0f2842180453785bb0cf2390c1ad4601a32e18141bf8d43287a205460792ff2842045c30188110a8651841ad825b1c4e00844a280730c0151861bf8117018a4ec412d81c9113503164ee80c51c4d29be1bf8a6f1c72226c642825b26460084535545f93f2259ca2ecb6717921632a2dcb691ba22db2a2ccb770ae22d9a6cacb8316f247f45b18b511b2a4b92a13c65f19753f7e26690f901363f7a72cce59284e2d8aa2bcb2d166e34fc5985455970e2e443b18b8aa8a73d042c8940d96c212545d3534b8ad24daa957cb51092a44ea7efc7b72225045e08b837f2101045e08b8c91109e4abc678837f277a3f7c38287070992120c263825d0bc20104374940d03ce33aa7efcc91109e045c3eb8fde9cb3509c72c52af9922045c9a1882b094601d43748a5d01ea1ffc8cec5a500ca0d1a89acad916ee373459e4ce98cbe21022dccb4d0c222cea08bc117192107fe9d48ce882d72ba45828b4d255e2cda08bd39903fe045c08a85b8822f07fc04c8843022e4e649a18ceb00ea1ba428984cd0ac64d2c0b5881683ff045c8499343181e3d140ff8ceb0dd24624723910f81360c5a7a2c7050f6e4e420ffd399022e0dfc07480711086424c9a18c0f100e0d1c1f681911e8a133484e809b0a86180c18b88170ef6391a08bd399122207fc08b8eef272134961f783bc822f24448499343181e025c08b8317226a0d042dc8f51221d07fe9cc87070e121e5c3dc910b022e0d042dc8ceb1a4a07fa2dcc15f23390d0633a85d10b8507fe37489110496424c9a18c0f1ea24dac42181ff0682201a0ffc1170b9a1ffc2dc84a700e207fc0e7816925fd51467a0944f811a04ca89ac1170e06514489a4fdf8dd21ee43db80032686128400e804100ea33c41bf92d7289e3f7c67d811b28a30734642544f821e513a0f3c10f03ce513e0778142a89b166c8d94fdf9bf617820b5c11502d63214065916f01d2147403a43418dd62444118834127323f7c00c87b927524f8a7efc1171fbe170a0ddc197037607eaa25c5cd21cd51263288dc8a3e347c403a4a2f8b9a28bc5f754478b4603dc062802117de487c2e241fd837a07f2a22c5d720f9510e11c8074a883210c1738a4b1066200c15f827508ae0c5aa1fc0231e45183610c833a896f335c17c80d517a112ce25984b7178d076e30681daa87b2aac5c88b9d0c0e2dcaa1dcb15170e2e4c2b994398c0e2a8aa1bc6c50d9e1ddaa1ac8cf063e1ddc368897a94c70f5c53154338272226c68589dca86317a42ed8b5d16de1254303913aa85f129c266859b0f0950b624389458a8613da260c6f9128a15c47d785af1c1e003c260430f84fe09f41878240a857336c5de842917c150a675d8690a2fb45f403a54278ae615c45ba542591c23feaa11c229049a09f2a10ce5304aa2a3a19bc36d0642033c19b541f872238b2829c0f5072e176c829814c85cf4d3c04d82e71ea21f9a9a7c541269d507621883272469506e1b283d70c2225aa21acb35086a2c72a0cc6770b724e5aa0bc3a7106d500ea018b709db308e437541a582b60a3a0bbc1a502ee3b62a0ac71d1671504e3b4876b11155046577837515a53e363b78f8ca81f1d644fa540d803a4f02a05c78b0fd54a3e5d78df3162d41760ad8203076d3f667ec928f20b950264308869110e230c14383c9280f056c1db42b985720a72a02c23707260d129f0c10f27c1422e01f803b211629b29e9c72f0e622bc2936d3d124da2eda9e8d3d327a22d7aa01cb5f092a2e925e4cb6717922e4aa00c72916594f4e39193d2a7ff2c8c3928b2ca7fb2fac11a8074a7f70f0c5e853f98d8636c2294c03b1c1d069e30d857113c627844f58ca7187a23844cc8da31b0232ec7d7903d0d1a1a4429481a68593119423590db21d60b240cb840c834f069c09089f6a7ef186c91a53f596424b3c58453f3972a1c745aa53f1a7b62d649f7c729173d4fb63948b22a75b2d7479e93aca4db2d743948ba2a11b49b45b74eb59d6a423209ec469027a1192698cec10ff92f9e5958ad11a622c825f2cbe517cd4f5e9eb8b2ea7d7142c282868ca7d32ed43618ba6a7cf0b8405753e59aa625ea25dc6cb09754f8e7a887eaa7c30df41ac50878bb2421a752c30f1d49365e2a88d96a7bf01040a153dd845e1baa9edc7110e3a2d5a9ecc3931f054f5e58b83cd175d4826233920908d54f562a18dc50dd24d249bb53d38e5e2d5a9e8c72517494f3e5d98ba50ec62eea9e6c7290e56) (ReplayFast.packedGroup 6 0x11c7a2937a9c93007400d801926a9390e2bd86cf12f5389e1ca81089c3f17648244443a4d2110c8894e0d822204349d880429bcb07fc9d487b91bc936ee2df81cb272136565858b390d0a2b547f7881516a635762b98d438c0e19445514d0b983e33e61c8889b182e096c0624c659d9e20da61fc39717ee3d240df93b297cb1c945a94bc98e262d4a557cd3d15ed29be5c489bb8e322d4a4d4caf7127f1ccc5a9483d977a132412a938f19b63a149cc8e511c3e099a3d2c6b50d7a06640fb46d989ca1e943a640b798ce30f42b99047103a163415a81850a1a221c4398063114e24fc4e089a9016e0374196883d286e25ea05bc00f016e1b6424d49a9987a15cc2c6850d12ee12542468777107a037405b80b512f61d04876483d987a16342869029286a2182274c65f1985121e2eb907a888715ac039831687c301bc32342ab86fe0422116cc3f0d2105ae0ef8b20821301148cb8117181e350c08483e1090e20f40b58ebb0efe092c3288adb167e2f24594416b845a204460780451a86042408b8487232e0f8441e824b009a2abc3e38a6f174e50349f48bb524ea2d3457481df166e47745b08a8914922b2432c865b0f523f5c5e288f702d633e42ca855912d225b44d488bd10fe2f9413082ab08860abe1e293fa85570c0c15782ab0dc905ae0138b4d15d2077c59b91dd1512292456485e9019a034406b815b09d216344b6887f068e0efca10816a89d3254c3fb85751fb60a2c1dc891713321a5c2ac8bd109d20f0c4dd4a6f9a86121c1168811181e01140848117232e0f8441e824b009a2abc8eb89f9134e259c6328b4316722d1c24a896f0d861d8c5374c65822e350c0848c0f008a121c116881123ae27e44b3919707c220f4125804d155e31945688b23165a077c4b780cd1aba20e42088c851ca6226c68580c49abb20d46ae83bf068d357641089ff10fe110c22082f506de341c5764c659a86121c6078117232e011408483e1107a196432d822d0496013455785e9190210541e389f913e627f44b38c2713324afc5e48a5315be2b5424a858d0b2a35e43fb857707663e741d84bc9822e350c0848045190227fc43f89f912ce0f1c20a8c0f090e465c1f0883d0496013455781df2066110c17a8d0715e22bec4b78d79019a1e5c4ee825b0e0d2abe59d8b73164a2b5c6408415078e29ec0ef89ff06de21fc579844304aa36ea116cc0f022e465c0228d4302120f84243883d24e2121c6a1919707c245546078117008a042441e8327045a047c8a4865b0cb219549608aa914da2cf49728b271b2a12544fc89f3082a0f1c3fb857712ce309c6bc83b3076216540bc82d91d9120f65a08b9d25c22cac4fc89f3078e259c613883d0bd2259c20a8b67156229d4a2e87f30fee35e437b83b105b22aba41ecb67170a15cca2e448787c204246a18045232e045c40a8813090e2e7441e8b66890f121c3bf881d13f2269c4b3865116ca2d4c5c38b8b12de12543618a6f819a1b9410c83488eff19445c844878ca251521f0c1171a8604240229197181e121c1f08b6716762dcc5b1824b15ae077c348899518ce3204a2d881316490f8624381171a8601148cb8c0f0efe0f845a0883d1b7a2caa41ed197022e2e4c0848045102a204c5c28b970ae6517c6e843e1981e045c8cb80451a860424243877f064e29bc61e8967132a27e46d186910d1a20744108509056a20f4972824b244a298450e8ea907c120f66078117232e01146a18109090e1dfc4b389f910420ad461e899523fe258c49988151792092c4099455187e15cc2fb84e51ba21cf453b8a3516864ab441e4c3fa6062d1a5e4c96713f22de4979881316f929be6078117008a121c5378b79179220549574bc9967a29ce6de8b2694df303c08b9197008a350c08484870efe092c5378a73102a30fc24a8b4315be2f245c34c3f96722b545a98bc983be3d0434880cd132a31941a34a7394e6125459c8ad521064a12539cb4315be420c8d74a6f84961654066883b08223214729889b14b2342c713477f973a2d345c1824b15d250340ef8691132e259c2c68dbd0ae62cdc40a8b90890f045c6a18109008a465c2438b9d16e62d84a068d9112c630f447089951c1a32ea243cc0f022e465c02288070212121c3bf8c9d082232147299432898324742d48cbb1342422c79e84c093bf30fc4b8477f8b5228c453a8ab116822e4c5b39459179236f46c88b2b12c6259c40a8933183a27e45c2883b0bee207468085032559121e2d4822d8212201c8cb85e082134ef48cb81170212409c57c4109822e201c2e6810902732de457a872d16a10426607811702122d0c8118aee8213303c08b9197008a201c80185cd02123aec09c869103be05be56f8ad50e5a2b3209cc997116e23fc41d84111136321412d80ff13ba249c0668e488213201c8019197022e04240b787b70f7204e4011801d13be17344ee85990efd04e62e689df02724e620b7c9df0b9a05bc3838705263e4274266834501320d2440a8a730b32180a0b7c5cd00461c1424184c7090e1a044ef822d0b3220540b78602890f277c2e6877f0b3208b2084c8070b9a042415dd3cb0a864e8a084c807232e303c3cb8815090d01168cb8117181e1814678837f0212400c2e693bd13be29bc15d88150efe01143cb84878b9a4722022c7070e0a096c243804497cb)) (q (ReplayFast.packedGroup 6 0x210c2eb8e3710665204401827508ae08ec9b580232285367e3c388430fe21fa46cf809705e20bbc3748801269e2fec2eb85dd2286008408e835e9b3f1e1c42185410fd21fc4405948110021f149a785d70d4e3cf251bc2ef05c61fa2173d34f05ce1baa106c1f510aa11b2085c20d0216367a18ccc6712ee20842fc83bf029e0ef2085cec108420d84575836d159a3f540858319248638d41ab801b244a096c3008a368217042c1ac445d8fd611743f34e0595fe1d8c57d4db789461bba6cfc04b15d90c667028afc841b2bac760836106da083442a8b0101122bb46cf8acd1e922bd440a881315ee384c57f42b788c60c6403782b7077a205471a90f1021605c218cd0f306ad083656681f515d608346cf846b08ce0b0418c8d9f1602490c38b8afc9b3f1084224c08915d9083656681f5227a083422485d91db60c4c236846b00ca10a400d856724aa1af2224cacd03ea08341fe844915e50ff61fe8e3688932b340fa913d1b3e006c2b3820d0892119c23684110626471457b8c9b10762bd43268de088932b340fa913d1b3e006c2b3820d00ca36dc2088449182245c26dbc3bf160a2b340fa8aeb1522295c23582c1238a2bdc2b98f4915ea36dc32f8fe71935367e71a8acc841b07d489e8aeb041a367c00d8429021e119c23582c10082050c0cd90f1081936de32f85790c22411c4fc89f312ce23fc60e90291f5e408c7074d9f960a07d45088a910ace1afc35d8af10ba61764326866f15ea3bc45798af70c22367c4bf89f90bf217dc410881d1936408c28181af0aa5367e4b388ff0b1a134ca13420d83ea44f471a801b0ace1aec2a68d9f041a1e346cd43fd87fa36daa47c8330892495289ec30d22793d0e0fa884b071e0fec2368f43062631ec71b9488a3c32cac20a91e0a91b2c045768d7b15fd522e5ae8b5b244e3aba6a4c6391a91245e1dc89170bf952261fd9487909a20caa42c655161d3c566c2804d0bc2214c1614dad8c9e36b2161c395046e000c14082c31e29510640388030ba2217278ac2371e2920c62508074869b08dc001879310620d3279ed4851086200c3c386e90dd6203c4198e3b2882129c79e848304e21c22a42c84318650b9e1739483857e0c5aa40d09f0f0e303c421934328fa51fe9a782e7062d51ee077947aa8fb212471b936b106615a4663547b86fa0d1a074c0e901213cf63c386eb10862fec8cb937f04b608ec16282bf10663cf43f85479872e3b32a3bc651243551d62e884e916c551ce5b580bf16ca39ac5b35471a8860d1248bc961122d4f9e2a481cb003544ae1c3912a9bcf008c86a40e19bce3d1a059c131026602cc07044858fce1fa42b3848527ce1d5a9bfd38f0e1243548c4937e8f6b1ecc3da801aa8df2114784546d837e06f41af50cf87ae433aa35c38119b951a626593af21d1519e04c809b085d51965a494639b7a2cca045c997132a259c63394530116411aa30c39510ba200aa2fcb5d16ae1c3c5ac4e8983be3a22a2dc725170d50ee4b1858e9b2b30f44ca8dc91b2938865d58b591c422e7aa1bc4111ca550d66e48b0aa8671e5c51f540d8ae62a8a9fdcadf28762d0a9f4c719169d4f2e5b3865116c94ece58d8acf16262c2458593ab8aba20ba075c0eb01214e9e5b38b65211a34a29d1c8df21714e6657c933ba6762e529bdc37f2142025c0e4825f113507e696b81f8979f15cc7a0858d1b56035c0688bcea6bb1eb420d88389f13182c7c48e70a5d72154975431b90223a9c3ab409d8636025c04e535589924c7e2e08673262b17146dd85c0a2073b6c88152f38dd61ba411c84a500e9499e07a863b0b412a0e54192670f86152c2e052efa75e4e42972c65116a94b865c98651170d357e7a086111abd1eee3dd87bd00354abe212801aa50f2e4432f8b82a50b2e0451f8b8ea4eb1c1c9c787c2a4e3211c61251f18f362eda049d1192219024604880928efb23340f24095871a38b487591f081270254049801a8a231ec4039877d0fd6144440981b50ead492686d842508d106d60da8c3aa47b095461d523996e218445c752258f721edc00d4ef58bc61ae2772cef50b91234e09192871789142e2e585c0841b213462584668023142c1d983b102fa0834772801110d2346c445828711a5484e5c991d78e4e2be28e4cb8d16fe2c6c5728b991772193c0ef8deb8c1637aa8d7c2b7063143b61be8f48a17b03d403a410d922217042e1810d02224ec489350bb93c625dc85e4181a046060207bc04f10ce008407b5043a08631ba84fc7870005427607990838bb24102561c5731585409e8138b4297c3336c41e8255177a2f840e4835a915f22bc57750278e522ce2811c83705be20ea7f3c611082206bc23385f9077e25844fe904698430e646104fdb8ba241f27cec32707820ccc7ce922b24b1137e59f84df15ed3e769648b689e7b21149d34be597ca2e1a78ec02324713b3e1bf83469d9312843744e219b9233dc7104e858eda39c2724c623133f1da440e4985a7d6163223ccc170095030e4c2850f110e189c15990ce815b15e432f85ff0b5e11e4275404786ce38c200ec48f13ee1a4200dc01b015a267c00c871d1fcd006e00d801d2755009618e857902ae0404067820b0186241200cc01b003a00649aa801b003a00640238025133e0e243998f1c9873213c61c40478036007400c8e490712) (ReplayFast.packedGroup 6 0x2ca28d2c8371f8a4692a4bc77b156551ce1cf8ae49da32b5456e94731da13c9e4fe89990d223c9a839c1f320e5525680588c11625524e59f8573167536b65d78b91173a2e0c6d68b60a9232e745a681df15d147268e48b48a90308c410b547395ba194456d54638ef6518aa32cbb917062ebc2748b90a8c7424c559544993522e32a18d42b107902769c7809c94b32964836809082cf059c04853ada10203a41a353319d82480c4fa47cd8ae21f343fe52e18ae23072435c57110d61ff20d3d023034d47b65ae839f176e1cd4580439f873e2eac5ae8c5316de02fc5c68c2f0baa17745bf8b9909722744303864f12e223fc61e89971b22135e26b868c81f7044c1c5804123da30fc07d51b58c163452491c0f323690e7e347839f12464b84815885c92470e7c5cc912716fe248c4b188e116de3fec8b19151187a26544b3868f023e2a045ae8fff25c22ee442e923b1b46327481184310d2206cc4fb52e1a24e0e7c8a89430873f248c4b3868f10a621145dc8c5328f22dbc5a489f916360f5c823839f1719248e9708b1b072e3b34970868f224e2dfc5cc915126622dbc4918ba328622ee442e93ad134150c63478847101e5192491c68f1246449c9708b9926622dbc8a88b5d16fe1254a188d91171a48ec40a884728c9248e970892316354cc69e28b1aa5c34b841ce90030d1e4b844238bb9224e214c5cc8b7f16de26849d6933117454eb6347884710a648ec5b7912722a22e645dc8b7f265a25c44ca93aca5c30c9c347912725c2314c1cf931d16fe2e345b78ba3173221743038d91091620a4374439f8d1e205490c839f100e1774406885ca5c30c9ca248b6f21a64864970880f17714b86347881925c15126998912716fe15c45a4868f0b1a51245dc8845173245443038b8d102a518aa24c3270d1e2064308885d171a177440a90d124314b9e32a861b134230f44b3899513f220ec8118efd104224742a94005800a0cca751ce3107ae3a8a893c38b0baa3db45df92e714b2449a973c5d5177e132c7b681cd25cd4fee9d0938f275e4fea977d11708521c2497793fb86aa13b29e3c3f908c5449e89385bf1ca14ece0e693a089fb086427e53ab81e63af29c4c5cd186128ce1c4880d25ba4e249a7824114654e2664b92dca69f1734771880707362172120d2dd101a434c87385d7009a09047138d85072a217422acd0708aa4432187c255061d379e6b08b78861f379c1874241a5ba434c873804d0b9a090299cd2250e154c861cf8ecca5c34c7442e52dda77a02fa120c38904aa13f46838de7057e0902961cb3b164a4e546bc52a796a22de43928b7ea4573abc8f2516784aa1c2a8a7c19b058a0d0c2025129999a2ca281dcae50e662b32812ce2125ba20dc812879d16b9409632886070e2638826cac73315f135765558d688a3306fc28c4cf7925639325ebd0070c262f5c45a4a6794ce2b4c9e38ace94cf299c1b4836515dd299e584836f15d526ee027853d01321e92421cb3b15a62c248948b3e854f202ca2590251fb60a9ca398b6c854f4d04a258fdb273a004481280bf2126210c1538a6719ee26ec81d8ada99ef459c58d49bb992626ea533c01128963f6c9a0939d204a02fc849914f10850a9e008944b1fb64d049ce9025017e424c4218d5d0d92098436a896312da2f8c4728cf717322b745a08a3115622e145338b1306ca365410c86eb0eb21e4c99f874d054e080c11388db02ea138c4454d959626372c40792c299ef4d04a258fdb273a004481280bf2126210c67b89bb93762e3267bcc3d132a4d04008860719ee2b94a248ad499ef4e740089341212630f44ca8fdb0c0e36549d94843968a2b845c48bab16d62e544218b591e4a181c67b50d9819a4c0267bccf7275540eea258011017e15cc6498f25199a2b926cac0110ae6181c3288aa31b2a2d226aecb47172e2b8c5c58d5d16313c965708b89172a3c9458b5025a73a2ef412a84cb0e0e4d04026801107120272807cb4d16764fdc5a04fef89ca43627dad3cb1b793b0e7618acc94d70d641ab8a6b003e097a7cec63d18953cf64988b229c1f2cec592893116cd210e5c4857316d512de5a98573169d09d65c3857316d1045657b857315e5004642190a51086200c1bf8843100200442eb8275022905be25b8bc4822b203c81d92a68023210c401838b1086200c1bf8843100200442e88803101e203413a90a5070a05bc08a44bd96a61cb457b416f82de409457c416f9e7a1cb47f740119086429413a816f1086200c1c28275101e203472c8e0f2556202c9c4801116ae2c2c5a78b390d8612f2008c275101e210c4018361101a396470792ab1f6a28d453b8ab5162a2da45bc91df16862e1c2cb831d01b20f047ce8fe9191e009447e848d184e238400889349f6b09d4407884310060d8470792ab0e5a2bbc575900f07823ed28e2d2cf264143ce04c80970f893fbe7f78b4e9fab3f543618059166112f625e922aa01f2bb418e8aea9f6b2b345798af51f6a2baa806cb3f082a2ca27f3c8fd1ac9032e06580909fab403c58a4115a5c24fec5b44043822a010a79ecaef15d62bb4566933915e53bc68068aea9c1f210c6484d9f872a0d1a43cd3df0bc1165e43c8b8684eb210c4008e0f1b3e1e1c37582bf0dd2210ca40880304ea08ec173802308ae165c4194e0f9b3e1e1c37582bf0dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc0268109068e0d2416293bb1b0a4434683845520fd21de1bf90d30bb63c2c079892319fe01040a482c520a621dc087807508be07ec42291808c9f4f140b5837f1646042459981fd1532297c5688cf10bae17345958b270c9e1f3c2d280cd012228cc12a8aed1946321407f8e1b0346012432a8dc9132e22dc64f812f193a408c1b7805694670dfc1ab8bff0392386a3e7c37f04b61f3a327c16b06fe2c8c0848b330bae2cac2ae85cd164e07f42cc834706920efc0cf82c5212e39045948b370c9e1a344ca8c6710461d7455d878316611f3e1ab8bff039204720feca33164a07f42eb90e70f9e2bb24d8ceef06bd1f3e5198b2503fa175c5fc8261277507f65958caf1666004459b860b165205ac0228a33164a18140fe85cd224e26c433c918f244a3e820feca33164a32bc599816b040a2c845958011166e187c3108045160e181450c8a9914be2c9c9de8aed03fa16942cf80cd0bb62b4459181df19ae22d445b8c67125a265c7258d8b17a507f60b58caf166628cc59282050c0a01145958011166e182c59493bd1022101c2458abf26fe096c5e084a30bb6166c3e78167034207f406547cf894612949de820519d62fac03a82e7057e1ffc7238f4522f61f3a5e0c16b14662c946578b33040a2c843028b2b00222cdc02293bd26fe096c5918b0715da0d8c90185a1100e03341c58ad103be412466b80eb116a2fac659860c957f2cc459b9203165a3f54a2b8abf0ec62f02657ccaf166e2cac406880b16621e6c90e4caf995e2c845198b25070a241c595860b16522c9c6b39276a66b084411d4caf8f8e28cc5928caf14662c9459584310f8e05ac026919328962c9c1c493c91ace094c59851938f8e4eea83ecc31277532be86993ba9467161451986850c0e485c4068b2894672cac6578a331e2b17446784a33965632bc8cb858520fa30c46c285dd108a3c5459b861116522044519507d965632bc8cb93ba811b1644046812e8877177421d4caf965605ac83e8b270ba23f6c9aa8b370c222ca43368caf191a05ac08c811b276244a69de93baa0fb41f48328b20a0fb41f42ee9129166e0044599880b101a2cc47098b28a2532b445838365009a2c8c2b88a191532297c30886250c462ca489489f91c622f2c7259193255a223c4438667183a327c4df883712c63f5c64484950eed464e93c9276a2532c1c0b58901225213f627e8170a0fb41f459b86230cba4c7483e8b21166e2c1c50c8a9914be2b441b2880710020e244279129166627e47188c9f1fa24ab2894cb0712ce24046448171091608643768abe82d705ac8c940fb8baa03ea86cd0d90b1d05ae8948b2102d602fc5948b2500222cdc30893351656213c5fd931d19222c9c5688b0719bf347c66f8d14a66b05ac05f8b29164a004459b861122522c84a5e8651296630f44b3899513f220ec99a8690a97b2c8c0b58b250d0a02fc5948011166e18448948b21165e2c1c91a8d5d13f2036447f8ad1141e0e2c02d8b26a66b10dc8235129a25208145995129965e44a4593816b017e4cd2894d12917fa2caa894cb2f02d644a299ac4e9165105ae0b58aed165e1c84591416ba1ce434c56885d7165617345938655165e2c8c7038b3110162cdc408933516522ccca5d820502d52f4e1b28bcb224a380420b8bd2a977182c6fcc64f1bf2283aa5cd0a5199d35de06c8d76a25302fc894521d91822ca22b6d3c5017d14fe2b680990a7e4872a5bc651234952d60fa838308d514de29b82d3112552ce2b986070b1a122c1558b2f164612545968dfd1c0e2cc2a58ccad0f0e312c3758833046a38daa57c62501ae315a950c7fd13c6319c31192a110d552b667e8e49110e4ab47eb88389c97106472554ab882e20e2a54c65b21121a42864c65b219102de61e80b71e811e0e3c192f2a9471bac979823901ea16843219097102d3bde77b928aa93f07bc35d5041a08218e407890490f26525e88193dd01cd5256021946382be032aa27c5d90b424124073539b8ada14f433985c0a6b7174c7b650cf89a216327d4d44f0b1d18267d4860881f7449c07d4bd781ae2f5a36cc7fb017505c61b290ce81db1b2436c409181da02420b2c1650121057e0af809082d305a4048411982320242071c0e30121039e073809081cb039404840c7818e0242058c0b1012100860108170803f007c0b8411d803e0472997cad715b6411c5744ff595ee18445794f278b722cfa46fc8df208d3c1e1158ff49cd3183c2c74dad90221e043bd875928c6525ca518e691b5a519498e90a521ce214c7838b6f16d651d45b24f079e0e3c9ca398ae109d22b6a793cf071e4e2c4459f83d717960d9498d89f89e4f197c9d180d9265d3c1e5ba8ad9274603645874db5873e47226d6d43d1b6a51cca4f8dad16e536d675d943d1cb23c1c40e8db526b62dba6dacebb13f23c9c4b38db5273539a640887810ef652a473487811022528ca54949728c61dec3ac943d268220744fc89fd12ce26649d38ed129563d0406c9494a95729bc5c654a9a92e529e2e890e6a947525ca259497294652962eb90e6a94720443c0877b0eb25194a4fd49f17562e345ae8b7f1732269473f8e70a93f3aeca4f949b0c1639c44fe89990d1a15746618b58a943193c2ae8f470d2a182ca48549f970a2e54a4ec4e916ed526e5c68b8911722dd2a4ccb110112) (q (ReplayFast.packedGroup 6 0x27f44cc89bc811720646f39455180a0dd451a924b0b9a17542e88d1b195e3634555857303be193c67f837f011626f20cacc0506ea28d452a8dcf26823db41c581130082052c0a481c1032a07ec42788049b9f333c67f88191bce51546028375146a492c04e8caf288e373c68d4d698c2235a2667c09d1862333a6f5c5cd19e20e2ca234de7980a0dd404e80bf0b9a29545fd90e719e234ce025881502d5301652a8c051a664e046c64d338ec61c4c6ea8ba0980b02746674a35813a295440c8a35279e2144a5c4a35a7b61d8a3ffc6171d291d8e04e87628b5f3b6c843459783de21543f085692491027640c8cd7146a336c7028c05013a081452a409d9032335c6998e05013a301213ac7730ed22e8204ec8191a6609d4702924b0ffe0dd451a8cd714aa1d641558cff07ae379c7d0801b0b5e027420a804b063a213c61c87e91a360bd42b89013197e165c4968221126e1cec5d045af94aa28d43ff83750e0a12b41558cff2496206440a94550cbe16bc6c68c39263a346c65780d90c2223a26f3ca350e0a29541558cff1a66492c3ff8375103212b42638fdf109e36346f3804b0b5e05ac40a94549a6728d466d47ff9a664334773811b06be09547028359012e132c51a8cd714aa20648c7912705560e141a08caf19fe492c6c684432232077c3ff816b102a170ca2a864d1bd5463e40c8c049dcf43346998a551dde3b9c1af50cd9a66445c40c84cb231e006c2168a3519ae29548c982551c0a482c6c68443219a216a905c11b10320d046025193946a1c1a8c7ca351f414336155809d223233fa386c3550e1941fe3398675003534ce51a8704980b1cd49e74a3594aa489451a8375023630146c686750b9229549128a3506ea046c3cb8d32980b206452a9225146a0dd408d8797118251546028d3390721c0c6994a35946a1e5c83f4a3594aa28d41558cff0b5248943cb8cd7109e30e485285978082165c08785dd071607b40a54a35903216a43cb8cd7279e1ca486645979a363814657872d146a4aac40a8597106d45ee0b483bc8b5f15e430592830b5d31660268c58a19b20e441b84110b2e20548ef90cd0e6a38128aed3db27dd44a63f485410f891d8e5cf8763175144668f4881922520dd48ae924b22325154a2592dca2bb2064894837514aa1d6418a88510fe23b8c2a88d1b25ba186ca2a8651203944669a0911906ca32ba894c6851bce29543ac88371b7a1e5c9258851214d44669a08caf1412512c68d4fa980923ea284bc73d0bed41fe6b08d8ca0fb012c0b54f0b86263b6a01bc855244a00dc7854fd5870a337251ace05103209d41ba857117421da43b58ab5146a29dc1e6831d0d0e25ac47e89010c4a2f4460e812312e53c2e912801b061a1fa2773c4c90996046c9d881189d7b0e1c75e4e0d8992132c7064ebd8226317a6c6cd8d17253a0e6fa8ba10eea4dc26fac76b0ec64dba6f3c5a90caa379a300c25b0c024a326f3cd8d229109d69328e0504ea4f3c39a8cd69b1b1d8c5cb4d398cd236321bacb7d0ec62de213acd3904ea0dd41b0917710a2042478580bf1ac72ffc40b4d39a4ca381413a836122ee33fc1b58c0d279d346e5b6876316d1335e5ad876316ad30fe213842900351b8688c90ec88771b84876427586c245dc13a8b05169a0dc41b193cf163e0424667427586ea0d848bb8e051a722d0c1b88363279e33fc0848df5173e01045ab8cd7017e2da4a2a82750c2230fc6ec843b16f23b9c9948d1a987f45dc4279159172630fc6f34d399c0a0d848bb8763168e0dc41b193cf19fe042499b8ba899af03cc2ed8f0b20a6213c75e437599ae3814657836f2496335c6578e0506ea4f3c102917699ff4d9c58a4cd7960a2ba41ba93cf06d22c7c8bb836f181e2d32657cae30ec62b7a651c85521d6119c23281f3062601d2617c9f9194e1ff441d8b8f0ca22e6a5ffc3e518e20de42108cdd06ae2ffc1de82e9042a0ae46154bff97fe070c00f4bff8192070c0104bd38b96132c2e04bc1951e0d5a55fc5d3177d2aee3328d38905f07d442a8c208dbb0f5c823458b8dba162a0d9c1b31075193e06c8d5c8b4f0e245f0455f882220f20b5c09d225205aa27ed3ff16651306996899482df364461e816e83fb4cb40b7c9951b0502760b78ad1013a30ba0b7c1fd164202745fc816e83fb353c04ec011166e05ac04e8b2503fa1bcc54c84fd023e17742ea8b2b164e457454d8b210abe27e44f989fd12ce23fc4cc8c9d183a195420b84c08abf004459b81fd02d60aac91a44fd80222cdc04e8b2503fa05ac568804d0c9e465c2e88b07164e347c4b688e50abe4aac74184fd1641157e3279197160e07f4568809d164a17445938d1f12ce27e44b688e500222cdc2d38b21240605c42af88248b4f169c327cad102de0814590416f9656004459b809d164a07f40b5843105564d1c583409d95762c8404e8aed18a62b443278b0706ca2afc61c8b2b00222cdc90181fd283a27fc43f8be705ee3acc4fe899913f222dc0ef8a191532297c20c8b23105e362c2ac816e957f2ccc8c9809d82d62aec6298abf0022095466d8389009a027255fcabb1642314c568864f160e07f459b94a51656077ca0e89fd1332439c2e6920b0d212aee0b5826516562aec1cd8907164e358c66d4abb840a4eea327c16b06fe04243278abb0b3641f255dc16b06fe) (ReplayFast.packedGroup 6 0x178222ad1fb182e10449778c9d16fd06ae64c839f035617821a0c81919320e7c8ea879706823efc132865d16fe454469a83911ac623fc3e7941f08aa1c1484892f3047212b4373936d0b6a169407f8091098e4a6a22acc99073e34d48ea83411f7e0e440268c2508aa33426b1cc99103247541a08fbf04ca19748a8883b08220e9c69a8391274a265c77e89f9073e01346128bb10f4e1ea45608a411502305c22a87cf0062490c6b18fc12646353470d81a300ad358ea0f91d507221e5c38293d521224bcc9f3823926da180c6b14d35993251cc1a08fbf04ca0e9c5d88ac114822a048048d35132e27e444490c91d22182c5998815171934d664c91d506823efc132865d16fe45441c2879711fe34d425685b501fe33746caccdb243134d669a91d48cbb0d047d98fbe86830d04804865d19e11a6664d87ca8cbb0d0480484311032175c98843418862206464c839f064e0d042e685d72392217440a869910050d064038389086232648ea88070d3220543e583a31032200442e947306ca0f5c1938bb10f4e1ea41cf8ac114822a043cb865d0e0a1c1c256825b1eba0d042418b7f016215e432f8e8b12e223fc63389771c62435c5e54d6b8bae33c2679c41903a6449264cd1d50f2e336c3cd8aff0e664e92604c8ff0e0a12b474542f9932e0be24bcc979124d235e407893102d51fce6de816a85f3194417c86ab03b63d2a3e5cb8d0f362e2a0dcc1030371135e305881d0ca24c6225bc5d711ad127659f860b1699126e1cb85db20a64eaa0d5c7971fc24752093caab0baa02fc406881502d6169c6ca849d0936122c4fc89fb13fa27fc4b3894b139e26e44cc887f024e12dc0d5449d801e17342e880bf103217546689419017e205437493d523ee4d249b6849d0c063d7455b8e5122de36e224ec37f19e65102093c81502d602fc37988190b52122c09381ab960251cc5b79219206616545a480cd19e644e47674127a57e12740938a6514422d3c56a90c90f3616342ca87f30aee035c3a7848f20960a1c97b4127a57e1574346869703561ccc52b8acd15e61e6c32c858d0b2a1f542ba81271932302426d44b78eba127657f873316b5126e2e6881502d6174440c85d5104220741df8759102248c48dd917719e63b3c6ce86e8830304545c6400f801e512208ac73315ed003e6ca8aab0b9a17442ea800f207617342ea85d1155636540078de7022a2dbc328818112ce3d0452a80cd1d9e0efc82389fd1332135a0c0c99713f2060208ac5cd0baa17445558d95001e379c2ae86511a52265c4ca896718ce25dc410881d1d0a0ad43b7849b0e66045224dc3bf005e17e42fb817b08e6126c552849c8937324c7a080cd1d9e3e62007cb5d25ca2bc425b8b4f15aa003c24d8997132a259c6338c931e8220845858527819a3632007cb4f096e2d746b5800e8937149c4b38c931e822c2c0668ecf077e411c4f989331aea1c9c24d452792fe27e46ff8e850935003e6f38a6516ba4b945108aa1096e2d3c56a858d12c630f44b38933132a27e46d188830bee1a348648821103a3e3429387cb056a221c41f88bf08123c7c275800f02b1379e6f38b6f1c0b1ccc5794de78ae6163461e8967132a27e476881819042207415a90c90ca237245408a4103012fb649f8b8c893719442fb8d291b924fac239852709362fb42754d958ba22e642d48d9519e933ce1c28cf30132046c94d4cf3870a02fc0fc8cf31a0730fc921801a99e70e1440a809b0cee132c2e48cf321f6340c38685470c0603e455b83f91d9d340e1c2881519f24f1c9ea91a2955717342e88819155648ec6818dcf15f21ccc9404aab8b9a174455580bf008a34cc6e7d2dd1555340e30d85d10b9a2aac05f9281277a2bcc68182ab1b871ccc5b74d8d877e3b3a681cd33155533fe07480ca99af47b41cf8ccf96ba2edc38e90b3175528be089809d1ede1b4c339801a8dc7105c76b46ab9576224c7eb86aa8cbb51145dc8bb117461b0ca3985d70cba2d241b2808b1a7e27e44d38901145e122c2d180cd0dc60cea517c6e50442439c580469982d60e2404443418b9a206466785cd0b8617142a48699145e20049d9885d0682478c00d46998b9a170c2cf8a5d0d32191c29086e8999f333c2d18a5d1c4a47ea667c4a3023104d61a48239026a0d1a657c0df001a4012602cda51a061faa321cf5d0dda1ba410887d70e0d167672084011c8208e41a58e410472190c3c9859d0ddd2f3e0398791011d110e6f2844294ab2e34a398c93163528d6712852d14fd26f630b888a8a33026428c489185e2472a437c1ef003520168c486ec8fa3184464047638c222f3a255c72916150dd60208dc285e705ac90c924501121c9c575429381122c2213acef71be502de30880b68117022c66b414981ca4a340a4409d8cea2242045c09d1032022c8ae93ce83f710649af419586fa33ba094d0b71041022e6028375013a022c0ca81291eda1f445df4129946a492c0458ccf19fe30141ba81951bce1d8c04e886f04ea295440c8caf06ca07ec6c6884f1a3612ac51789bd100a429407f811b06a2193433983531c0a006c024881718aa0b3414981750c763a0c70b807700fa10640e980cd1c6222dc094429380ea0c1c14982f29a3701c42b4851d18dd26f68748483137507ee0458ccf19fe20646f39455146a492c30581df1a2a))) (q (q (ReplayFast.packedGroup 6 0x41943e8c51109be319c40c83270746403c59d8cb318ce0f3418e87d11692138674384e08fa3213c401938306c2344456945ed879a0c7419a8bf5064e27bc7c392588a23137c6598c67079a0c742888b65167e17b4429887d15b61a1c34cd0a515ed17b640c943d1be5144626f8c67079a0c9c1d185111676081440c8821236e1a64a1e451198ce0f3482344df9226319c18e8bcb082a34543ac928b185a0a0c2f687d10daa022c4ed851109be2dac05f86c11d9a2d9226fcc6717961f4436a808b1022137a503c8070b420d8473b44df98ce34545e587591226105494582830bda1f4436a808b0a2230b42188a070daa32cc18e83270746137c7739240940f17b4a258c3921c1144621887b11876158c18d80730a220b8c91e831693b710c46598c67079a0c742c29037210a411c4088cb318ce0f3440c84df170a39b499747d18bda1f1c6338d1512261054616817d1796143c3ac831d098623cc65987d1182a2fd44478219137e1ddc39c86eb011525ce6338d1512261054616817d1796143c18e805912f61a142f886268fa317b46338bcb0eb23454218832706c20d8c3e8897315e6400c533497398ce34545e587590bda1f441b283610f8e244c20a8c2d02fa143c945831d098623cc1e6881912e639b402d900316d250f44ed80be92e73d3c5298ad7141a439c4df88871f921ddc14589730e86354c49b47d186ca0d8463388190b0a40dc3e88a0727022b72503ce6d287a2e4c05f8be113b72ef466d86e909063c823e8c36308620c9c533938315f117b66338d1512261054616817d1796143c945831d098623cc65983cd13b600ac05a888f1116221c46e88f5114a22fc5038a2f179a17b46b2836501be1f442c3815b01060c144bd45ed840617b41134a2f96de4214a3945ed9a2a05f419383a304c2486492783ab01061e840ad85ed12a1281e6338bcb1a2a143c4898415185a05f418e84c311e60f34659928b13b600ac44588a5111e237444380b5019a18142c28e1701be0d945fa82030052089c092876d15024f945bf49db866a0ce41b18365005a080ca39888f179a379a479cee9153a23cc5528a2f158a32cc63383cd063a2f2c20a8d150eb218144ed8a91140e033419a836521a62a32503ce171552327464d8ab1090e2ab24edc9db06c6281c55a480990120e6c18a85db26f13ba64798aa5145e2b146338ee915820f341328ab1051a3a1c556881115793ba64288265214a0162773c6c11d9b17c44bd4a2f80aa014403c807b00a601dc5178e1fa6de31fe3948aa0945f32cc6338bdf0eb228bc02c8a0700f601e403b805500a2014c1b38a9d1542447c63f4a4d819a0e9419c4a2f98ce0f3451788210c0a2f7c3ac88f3154a2ab4526836d151a176470f9187292e41ea526cc6717be1d645264c7f8e3a263a517cc6717be23cc55287591dd2182c5588c7f149a0d9c54e8ac100f601e403b805500a2014c1b5836d15222a342ec911f131e1e7451f8a2f155131fe526836b06ce0db45488a9d151a0c5442a94b50a8230fa526ccb3140f0e945fa48f398ce37cc659861b156223cc5628a0701b22a342ee8bf921a20222503c3cd063a0cd41b08a071d9a2a32503c3cd063a0da48428a910d322a72479c611155a186c55883cd063a3ddc54688f30ae241ac55448f391e60c741e6861118ce2f7c3ac8cb3187a25ec50380d30672086436d8c7f1569281e18e897b18ce2f7c03c807700a2244c50388c311e2056c1829168940f0c744bd8a91149a281c0298cb311b604946938a9d1dee21a43668ee69def1b2c773d11f1571049636d812491e7319c3088bdf0ff601e403b8051122632cc1e6831d06d602ec19a928b185a034c2c3815b12f6231447983049a5b0da41e6820b1a5a226482b4e958cfa41847a4432d865a36823cac6e923ee1e5248fc59d215d14ce419891f01ea1e4a297c52f0a6617da749c6c71d070c8c49a4de791ba089a6cac25504f13636089835f04ba358c00d4d89a48648cc1ac4d638ba602726a1c2c5033601d267cc41119f134d67498b6299333624a314c6f845e01d24efc16b079a274a293d0470a4e3d0246fc1df06de04c246bc5690c6e31ba350c85300951a664298c768cbb040c0808bc68b67277c65d44558eba39c2205c39d00b50e9e42e8800868332640d58bb9101a1f2c1a09445074e30d446b8fbe868332640d58bb9186a3efc40687cb0682203c648816b108a3f8c1d34341a01232640d58bb9101a1f2c9ca857328e60d047ed8d43074d0d068048c9903562ee440687cb272a15cca398b7f0cbe0d04a1c83a6868321144018389101e48620d5cc99035647543cb8d9508160e141a09395193251cc0d5900901b2475440a8a2b19ba1f2c07f8807001e3d045bf806d12c5102e1a09395193251cc0d5900901b22b045208a811f7e3a741eb8b33102a237c3e541ab835647543cb8cdb19a106ae1bf8341103232641cf91d50f2e1c148488239095a06aca208b7f08aa120c9db86e92692426c76783bf0816207c40a89f90f9623fc745445599320d0440c837f035651048b18b7f19e2324442e86a90d4247543cb8705095a42049ea9395099a16cc64291fb1b1a11522d9c41128ce205434c445581fe03242d9860312e21f2c6339046835747541bf908119e232441a08c99073e470c1d381ab08aa474c2268c170232) (ReplayFast.packedGroup 6 0xaa426183b7035e17c40ad88c3114a037c1b686c517650a0605c85870daa061c302850f0eb20334015836110e63c6c453873901be047c1b6836506d22dc45a58b03062a16942d084a3094a013488f92d5050244a411a822b10aa01d475b85e502ce0464065430599660c741e6833918ce20840c3860517be143c34c80cd0056359413488f31226022c18285870172127406f836d06d22a145d28b711606250c91e8bad10da0ecc78f87ab11ba17a475b878525092376639898a90db17c4362c811171d127663383cd10422f7c28788f312260c7445088a7117e21cc15484c3076e10742f8815a860b32cc18e83cd0672319c410818717be143c0158d6504d223cc4bd830506da033c5428ba50d8a4ae2182c31d12f6319c5ef808b0e7232cc1e683391042061c287869900563594092826911e6244c193849d174a29dc78d836b0552130c085923d076e2e7c05a86cd0d9621b443888c5114e23d418287d1a08e037a24ecc67079a20840c38bdf0a1e00ac4798913063a250c4678873111e231445388f5195e0a3c308849c8d3332cc18e83cd067200ac6b2812504d223cc4898c67176e2a045ef882106da143c0c388dd01162e8c34c873910e6223c44388a711ea32bc2c380d30fa1237609283cd196635941348bb706da2b946938b49063a0ce463388191042061c30280cd0056237491d8c4316fe0f346338269024a34b41d1832724322f7c3ac86e9234e333c63383cd104218145ef850f024a2a044798913063a19343338603029e20441d991691e0a2ec246ec5a10b9e17648a88cd6824b09a447989131966319c1e6831d17be20847438fd10a1e23b42c288f10bd2185c0928d65067200ac0668bd110e6223c45388f5195e0db45428eb718762e0464f812319350496478891318ce0f343e38e871fa220845ef850f11e6185c016888f11ea34442f888dd063a25ec014812491e323b42c28c67079a20845ef850f1fa223cc65983271972379c01688f104c20dac0258cab1aa71a144c548f19972379c6338bdf0eda0f344108fd11d0e244c4784cb987460c9c40c8c6704d21f1c5c78811225923b663388f304d23b3452287c716e23f6447688bf196a32e41e6882117be244c659831d005239dc6a983389d9b32e463387c717be1db47e883cd1d0e20844898de7005223c673b817d22d23444101901911e139de0168c6717be1db41e688210a1e3f4474388f312260c74439888f0a22231446e88f512f6089c68880c10406481a24ecc67196a0f344108bdf12260c742c380d312f6056c0d7849c9bcf319c1e6882117be143c7e88e8711e6244c659831d1aca0ce41b6802b030e21cc44788c5114e23d46578d538b0e034c4bd849d060b106c20e8305280d12769458c2d093a0c1265ccc67079a09a43e3882117be143c7e88e8711e6244c659831d0bd2411c30b9239144a29a4439888f1116229c47a802913de359419c836d195d27be63383cd1042185c5ef850f11e6244c18e89ef19710eae1d5928a9a5b2e348238b6e9a230f3418e83b322d20b5c1d54cb98a2225ea61dc6050f0a48e2404c8f318ce0f345ef88210c2e2024a094c1598ce2f7c2c2876b079a34fc41086050a1e1a144798cb3063a30545fa83351956262c06694131eca168446d85d9101200245298d2d044d202628788f312260f3418e880913de25ea404c6d10ed62022517cbad145e2ecc4bd877b0d822e92517cb8f145e2e025e3ca85148a2f1a5e6c9d5175928be5d6857913a9283618a8381050120264898f650e8620224f7c5f10afe080c8b448099dd60eda3e8c6c512f51a664a18771174514461599111024913869d793b289bf0e6c403426989be144413485d721ce022226fc511187209a613484df09c208145a044e198ce2f7c3ac84e1074a09a42708c67079a20843028bdf0eb2144426f8cb3063a359419c80cd0d320d8448383270b4a168425285db0fa2299c59e93bd19711f464288a4b062a016234cc269079a319c14684df0d3220441028b468d33081459f44e184d2137c2708205168513866338bdf01161ce41e688210a1e3a5c14682690a22137c479894309c228b459f888f10e6214447a88a70d320864110880915ed1a662c2891319660f3418e8d65067232bc1b4869889c3319c5ef8811011509a663383cd04d21b548f9918317320a344088b8c893b020c0ad426998ce20641e6882109be09a45a08b4909c21272134cc67079a20644108bdf0a1e1d64288858511e632cc18e82690fa22e545188b9317323f4402c934f0dd62ddc10c8339030e13a44c547d184d2144440c83cd0746319c14683270fa22e345d59219269e4544408914c8fa30f34633828d0a223a1c3e88b8910222ea23e8c81900b24d3ca4d881111722df2134cc67079a14443e8828d04d22e1c4edc811230509a61d1832704d24ef490c42698a220f346598c6717be1d6437582191aca0d84483831d067200ac4108621051a143c2c288f312263a1c7e8902d10e623b44538caf06d209a49de8afe84d31ba425190d504aa09a23e8cc6717be1d6465983cd17261bac815821915ba35941b493bd15f1144663383cd0a221f444ed89ef206e08145cc8e87256527be4ed87d10a22319c1e6881916ce27bc36a881126c927be63383cd17be1d646598b690dd608646b283611006214440891aa93b7)) (q (ReplayFast.packedGroup 6 0x20c130897281830acc36d87430eed02ee134812500522a1410f80b9005a23cc4898c67079a2f7c41082b30a1e030405d928b0406069413082211e361d0c05c802d18ce2f7c1e688210a1e0acc4798887063a0c9c404897b00963e2c6a941a598ce2f7c1e688210a1e02e4159802d11e6222c1348a85063a14444f7808312f502ee05c802d18ce2f7c1e688210a1e0acc479821f00520304439890f114e09a408f843119660c7405d851106ee0cd44bd858725a503061348125176e244c65983cd10320c7419383a302ea18840be8cab17360ecc1b0885503ea10449044029843e02e410c89131966319c1e6831d064e208401480c10c4205f4655849d0766042c20883150d96130c9f940c198ce2f7c1e688210a1e02e4159802d11e6244c18e88731116223c46288db11ea1a6402c82610a2225ec0d287d10106003410183b1076e10740ad40838172319c5ef82b3079a208428788f3005a223c47a888b11b621cc4628913063a089c69f828f0182056c04181af07550696003807d001229d4113828d1a7e069234cc0b9005a319c5ef83cd1042143c15988f310e623144438029043e244c18e83270d0a21540fa849d0a221a644bd810b184210449458c2d040603042f8898b02b601f47c546d9949a41ea2bdc2b3005a244c6338d3f0db60a3c4bd88f50afa15ec4384029824a00a454087d1171a319c5ef83cd01721b6436a89da8db31d6410c86eb1745087e05c802d024a09a447989131966319c1e6831d043e2edc5408ae500522f7c41087d106da3ddc747820b0566143c439888b13161b6446288db1a7e1eca10fc21f00b202e410c886c8f67089c748905c8db3319c5ef83cd1042143c05c82b3005a0494479891319660c741b68e8f10e6223c4c58f1b118a23d410e828f1d22056a261c3811b29087e05c812504d223cc1e6831d0f661b642618ae718ce08641108ba519661a1c5b88369066a03345af820b1d1e087c27d8df7104a181430a8785171e419c2d284a3285e1bf427b86eb19d61c845d68d7d02ce491c9e0421f96e208845d2821f150a1a14016821918ce40044618b8f13163f344128b811c863c6a461cf650dfa2eca261c2690db21ecc58188550702130a36cc7b30d0a32cc63383cd1042127436c88bf99561a6236cc855064e0d84261810a8d330c7447980b9005a319c1e6882117be143c288897b0566223c47a8685122632cc19a858713161f442f8800914d23054147449d8172319c5ef82b3079a2084287802d024a23cc4898cb3063a4bd436c836b185a0cd46558f1b093a161c34c47d18172319c5ef82b3079a2084287802d11e627bc4de47b38ace026442a8685017208641348c67079a0e8c45f8bdf10421d6430285410fce0c5418987b30a9a151c2a5808b25d61f4437880750942301c46186031b7203242e448c38172319c5ef82b3079a2084287802d11e632cc40c831d265e3fd41b68f7710c61b647478ec7131522fe05c821904d232cc1e6831d15ce22fc5b880d90d0e0cd45818361062a4de245fc26901720c742b38855043221b45818221174a1f44337854d0ce62e3c3f38b810af24ebc51747d18ace21543e885410de20c4c2528edb25d601d2436c31507024de23e8c78b19d63b6c97546c583ea0a0410646998be2262a261c315187e11ac0f7801b060b013496a42818ace15043f78eab00ca005a05cccb3063a0f3419c802b1aca0494479891318ce2f7c410850f030e0c1436a80b9050221cc78d88c5114e130c1b6897b0e860ec41db81af016a1f440ad44c3863a09a405c88f3024a319c1e6882117be143c659833900560c1436a818705023c6c5e686f30d3235941b086c51696130c5738369160602a462c46c584d22a14479812518ce0f344108bdf0a1e32cc18e833900560c1436a818705023c6c4438d6506c2244c20a8363251630b47cd8b03051602d45d680a910c22f8423790d48987047c63383cd10422f7c2878cb3063a0ce4015818711e60a045e8890b024a0c1436a8f1b017235941bb849d98ce2f7c1348913063a25ec05d874325150a06659831d079a0ce46338821030e2f7c6b2826912260aa426183b7035e02d4140861126e6056c461890d0d8a105424e46c599660c741e6833918ce20840c3891317be0aa41db80b5098606bc140861102b6009c9b985850ed61a646b288f310320c9c1b58d2702161b145718811265d1b162c2841110320e8c362882f1e4e4764530927b247a048c59e8fc724291b1630d8585082220645cb8a75247a048c8fc8feb1f8e47f2140ccb3063a0f3419c891318ce2f7c15483b7016a053c26181af08221dac1828821030e1d6434c80cd1aca2064193828106d6349c1b6810b01be228445f815b0bd20a343628ad7167620bca1e46cb90aa52d2362c3a30dd61ba411584a301964a340218add15c62b4c3da885509090a06659831d079a0ce44898c6717be0aa41db80b5098620840c38d6504d22dc420a828101be228c485849d81760dda140c69918ce2f7c3ac830504d21dac5d9831d1226130c20a8b4b083632cc1e6833905520edc05a814f035e02e40668d6506c223cc08f8369009a2c0c506923d04561ba496a8bad094625ec36686cb178e032c2928043003502e61828cb3063a0f3419c8c671042061c5ef86991aca049413488f31226161c05c82810ed6) (ReplayFast.packedGroup 6 0x263c05185879bf22a822bdc029158a02948698a908ac72b04295c513155201dc03c805300f6014402a849d09d2263a261c029158a00442618ac08a2700a456280a515220e240148ac5120e158c5588513153a12740148ac5014a2a4455280bf155a181c550852b257e2ad44cb8995054e259c6338ac91e82411c68a80cd077e367c54a456380522b142e888068a5701dc03c805300f6014402a849d0e26263a289c0a5152200a456284c326ae2b02261c07700f2014c03d805100aa12744c78719154112760528a9100524ef4562444d98da005a223c7871896352220fc31529610b7631b8c2884871764820402985ba2a742268a9500521ff44f6887f088e090c1e08ac9101e2a6216ec41f15521274558865500520b7224ec49d014a2a44550871d157250ac41784c2883f144c03b807900a601ec0288055014a2a441c08be1083d144e029805500ee01e403d80511c3d11562a48c3e889b0294548837b089900a60148a9d06ce2a5422a8ab100f601e403b805500a2014c2898aa90caa158c295898e8ac702945488c1f221914ae0148a9d06ce14ac54a451380522a741b38a9506e62a340528a9100f601e403b805500a2014c33e8255083f263c38e8aa08053130c22a802915922a8442580a515220c543948ab50f0e3f94198cd05149500a62898a9506da2a3422a8ab106c200a432a833115522a94837861b15320f342b1402988aa2ac42898a950146029c34a836d151a10c41b080a5152201ec03c807700aa01440298997132a23fc0148a99107620dc515906f083e263c554892511621bec82d43318c9a195419845638146029c77988208a270294548831506c2144c2958ab9009a341a295c0a515220d8403d807900ee015402880531f061c449b74513954214ac03885128a572a84875947b0a2702945488729156a33ac001445588aa2a341b9849d153914463c8948881271edc049449d814a2a4424e8ac1062a2a84026871d1a122ae222ac45509872b0424ec72f154111561b0844d152a0d9c54e80a515220c5442a882f0d8a30fa226c0a5152231fc7c18ab4876f03cc6bf823321ed0c6e1fd915e84db176c7b78bf703824d62121c3d7088d063e6ac8ecf11363214108825f26f647ec17483bd102a063c010412b86fe4242052c07700f2014c03d805100aa02944c7872115410296029805500ee01e403d805104862a841db9059158a004408b8ac9152a09b40528511270630e45fd8a9d151a2a9455483d7263624b422340a5a0b22b14136812b0432045c54a844d014909b608b8a9506c20d8c40188511539029608b8a9500222b245508261014a0284051826d048a1c1c9bf8709095a115418d85cd0baa265c5528a8d116e413222ac117152a004456480a1014e20046a787d7153a1ba41eb848b088e24b44a584da889b2ac40088ac911ce23ac633826913322a6418d88151a9e2ab48da8a9c851f4c1c11d423f81fe032a095d06302562b24008828e825708fc0958a9500a601ec02a807900a201dc9b880a10146113424e8a9d0a2614ac558856308aa21447c28ee3151a2a9406c861b026643f440e4455847e014c03d805500f2014403b9371014a029c56083410faa272c63388f308aa130a2b1caa9152a14ac558823f00a601ec02a807900a201dc9b8844d093a2a74102805300f6015403c805100ee4dc46b38ac08a57014c03d805500f2014403b823f26e21134289849d153a0294053851115820d043ea89cd12ce1c9c55a86ed10fa09945fe848b151a2a946448aa88a27127454e8369151a144c43e8ab08a27144c8158aa48a27186c7e792be8a230284051887d18722a3455280d9026622d461e88f31e82130e54c8815155912761eb836320be111a226c07b00f201dc02a80510eb21bac6fa412b847e4164562812b06920d2c1b08391077e2a74223892f139e1132095d059158a08fc095844d889a0aac560444d80a601ec02a807900a201dc9b887c70682130a095c49d151a033482c8ac50142028c4e688b7026604ac1b0836f01fe0d1454e8c17089a200a261c0a5014e1f543ac875b0dd62ad224ed059158a0e5c084828e876f1ccc560431b956247fc95f865515562aa211fd063047e0aac147423f847e0a3e7c88ac0847f08fc03d807900ee015402880530dfa090e9b7872d154108fe130807b00f201dc02a805100a6275c147936f047e090c1088073058e1c9c56087b106361c2a1d5c8131531087e3bd821f1bf90a3e54a826113ae0a3c3748f5b0eaa1c1a147c6e7043e098440980891531087e3d888110eae144c7538562840729c451f8a6c834b199c3318b7482fb14ac34840c1871e083205dc2ab28c102e6675878b2421020e63380bb04c202e465a80828177030463383cd01762084659832723d23b0402c849d117d02e60608c67079a02ec4108bdf0eb202e44898cb3063a0e8c13080830c4205f46558617076645a41b0836d06ce2cfc208820315a62cec5308b410bb23d2459e857b0db2477a041cc6701762f7c1e688210a1e02e4159802d11e6244c18e88730a2223144bd81a5083a105453087d10106003482e41a598ce0f3441080b912264a2c61682030be2020a060cc6704d202ec5ef83cd1042143c05c82b3005a04944798913063a2a145a58415251630b4101817d111e21cc44389bf131203044bd85f11f16)))) (q (q (q (ReplayFast.packedGroup 6 0x35e4101881514bd002601a8a8506e6001c53c8255271e00245368be1107a0d449d985c30b96127453a4009806a2a1401c803b14d201f452b800914a6029c53083730ffa27ac654812f007e033452d93010101029e040807d14ae29a40038a79014e278447094312115029e01a8a850012294c03e8a5710c61ff452d83611f05020601a8a85014e29da004c00900fa295c534800714f227844708ebd2115002601a8a85001201f452b8035150a29943fe83610e5229dc0408a6106ce3e0c52d4081800e29e403fc25519b650ac895922480fb00d444c8a84807f00e401d8474806b299401a8a6d00fa195453a81fd0bae00fc399830080fb00fc0038a790e6642cc52b403f805200d453681fd000e29e45408c3914ea0044544808100fe01f401d8a03007e19542da8c9d12e223fc63389971dfa35841878a770556368c52d894317a2154c4e18d3f0f5d0c3e0148c6700222a240038a7900fe01f4501811714b609a40b58553090a20820fec30f14a607f453b834d14ea1cb43928a571cda2a021a6ca6903fa29dc24a803514da00ec3928a8100222a244d0942512c507f61878a53069a29841ce8c0d10fa2a0453a855d03f90d361a68a5b061e294c534803514da020403f868f072e2a04008884f1512195c53a4397861e294c1cb931d14e90e5e3e3830f14a600d4218868f14da29a401c803f0d0a15741cb84db09161ba442e8d670f0229f21cbc03b284a251a1a6c00714f20c3c529811728f20e5c5408a750aba07f41a68a6083fb29a401a8a6d12422a2430d81fc869b001c53c830f14a6045c540843107520e5c43d9479022e0d3442e430f806a047c02684c306c20c3c40388030bc2213c4298a6106de0d9452b82c314b50c3e2618361023e013401a800714f229dc2898a5b06ca0da4530830f14ad144e2618361000e29e408485128987130c530811f14d200d4536856314b60e448e18f028987047c026803514da29a40038a79086214ac53b856314b6045c16184c28ac715c401c803b01b204bc45988e1207914ae01a8a6d14d215c40038a79007200ec24a808d01b2296c3968a571c4e144e3928a80806b00d453b8a650a26001c9de8a788a271cb452b4301a1ce295a0bdc43110b900d60038a790b4e299452b803502f629d44278733150105ee180838514c20dfc52d800714f2449c52985a714ae299401c803b11be22d46338733150200445448d1504d2182c0bd816a806b0c041c28a6106fe296c0038a79224e294c2d38a5714ca00ec4008ee30ba229a453a8035116a30f43998033150200445444301800e29e42958a5b022e241c2898a71100e17444088127060114ae0038a79120e144c538881514be201c2e88a7500b6294c53480d9063a169c52b880d06d22a2430d89de8a27001c53c88070ba229d402d8a53120e29a453280390076144c4b4896d129a22f42958a5b01b204bc1b485a714ad14ae0038a79007200fc08b8a810e66157452b913109b5144e3038573000e29e4649858d14b6122c08b8bf309872a041d4c73314ad001e1d4800714ca1c848528a56893b00e401d81df1cca1ff2243c67326b50eae1c38c0a814f1ca4532403d846e3394005c23707f22faa003c00707510026540872f14c9001e24e800b0012029c00388510755001e52b800714da00f401f871b15022fec025816b090e1c044098a7c890f001c5368bfb14ea296c5308a891356319c68a84858c1605ee40a8a70814f002452b8011014d002e0048a57001629d442780a78e362a02005c6f3001629c405f800714da1734678400b8ca2330c7038a8114fa21444098a611b7a297a004c0092126296a004c00714da1bcca2580bf14e200245308bfd10a229d46668a808013512c53482a715124d045299345294e29d2003c3a9007e00f40538a710af200ec32f85b712ea26bc380897112ee319c040800b0012001c501848514ea330c54080111512182c2fb85f9090e39c441087750ee605ec8564487814e29c42bc803b007e197c2db8975135e121453a8cc315020044544803d0e0225c44bb8c671406121a242c0a70b52080c01f803d014e29c42bc803b0cbe16dc4ba89af0e0229f437987970f3a2a04242849d94ee1c4c5324485909e36b46fe86fd10261212243c0290c1639c441085f70bf20ad4281817b1e35029e05383a9950a1c7453240a78de6029c1d483ab95021c6453243a9987202fa053c03d007e029c4ba89af0e02204453e40a794ea195401d803f0b6902962fc83a91075028e12a910d06f62a3a050d485162501ee5c68011171d01e66f983cd13f224049b940778eda135a02ac6ed09062fa2029c0291d1625c461e8c67208e42e47c68f711da901465a09357173100a655084c3155a00a4562849d017e0294992848b090e03342eb85630a262aa403b807900a601ec0288055131e028405180a70972136c4a788bd129204ca052c029158a12742898aa900ee01e4029807b00a201544c780a515222ac432a8e07193a2af46b0879d15824d5c54e84150755130e2618ac90a262aa403b807900a601ec0288055093a263c051852b1562182c2c3452b80522b140528a910a564e045604563893a00a456280a515222a342bd80bf155a17c45588e6d0ac517c62898aa900522b1424e8a8d0af602fc5568aa509862b24308807700f2014c03d805100aa) (ReplayFast.packedGroup 6 0x16c59f8181022a0694428826d17190a9e9a0804d1b0d06060d2805b167e2d4c4288180822b069402d8b3f10a63aec5ba8847022a50f45b28b8510a22e345c88b5309823722136c5a714dd04560d2805b167e21444298b85171a04542e68b7504da359c5c5941f0f0509b60d2805b167e214c5c28851022a1734a4d8ebb2166069402d8b3f10a62e1442881150b9a2dd45c694991ace295a08ac1a500b62cfc4288b53171a137c08a413f846e30c4161804d027e34ba11fc5d521ce010413680fa8263229c5ba405b8262378c0d282a7172204c411f8b8d109e2e1432984110716314c02d8b6506b22dd407f8ffb265a25c211fc5dd135104c609885dd15ee06944278bec8263177457b8adb06de0a9c5c88431034a2e1442e81df0cae24fc08b8b110c862d4c2518049130e1d643bd8ceb0fae2f2c40b870713f2096c45b80eb02ca08fc0984987822e1bac4eb821f102e261c517825b28d2148c86f899c930f045c37589d704760b1415f8987085a45ea4c3cf450a46391a49fc5dd155e2e2232bc5dd15ee2b6c5c28431034a0a9c42e8b6517224d1458882ab1a7a2e222eec5dd21262c422eec93f16ca0a9c5c8898721a24d042ee8b751cb22e14a1e8ebb1a2a27cc60e90230cad261e49f8b6516a60a9c5c88431034a28b456d804d268a2e144278389171a221c0b5938b27921c645c4493f88620e2487389070bae2dd45c28ebb193a104480688131716394c7038b888ca732745ba42a78ca60a9c57b87fb127e01ea329c0110ca6223e40583408ca706944228986834b06945c88011147a2cfc4058341101e35e40b541a5a14a2bdc5f68a3d167e429457b8a2d10061a3c648836115b62c441eb8653170a30e45fd8b5316ca39645ba80491c96221c0b581a513f2259c45b8901191236ac803820b02e2123444741a596ca2c4451e8b3f145a2f2c67e8a570dc6239c52981a50ac5295e4098b8a94a7239c43088368ca7200c1b08af7147a2cfc5168685268a2d945a98ee316ea3aec3298bcb0eb20b9a329c3d703be37a4310861f13f227f448088ff1332082c37a90231a82194c3d98586949b16dc4734a3d8ff630cc5c742478af630dc1234a2f9e461baa04acbf1094a0252296c071094a2f3c29685a4941725dc4b84a039896521a01ac787109620ac62584470069237e3c68832820f077c1b788df020e04ca4fbc289050e22ca4f7cc792225277e70d809093b7382c0df81bd06b1273e00d842b1d1a26c4075819b052e0ef24d8ca350ab626c4027497581224dec70d449b8082126a275c97509d527360d785f887c301cc1f049cb8452413a4e1c0910b4126fe04d8097278126f67788b1493430d0c2d2498f8b4a1294875498b9b1e4ea49e449899efe2bba4bac9530b0d25ce2648f0e92cb4dac525910f0ad523d625288f4929f170c880855a929b434c0268d8718ed252e5a8873316fd25263998b98928f0d4c065492f80de502c15f8bea826b03cc1be85cf026924961bd8f829243510c8b0490fa29e1bba29dc93115d9148e48892251f42006a163c4a50a4508f61638023047913de4078b2888c318a448784f70a76026435a86b708c2382a487c629231523b61a088ec921b1e5c66d91d491eb1e2437848f394721e8c51e48f181162072476d1f1176523aea4a8eee91cf1dac3b4848491bb1a144d98d7491b74b8c2e1474984621d2200ec9970039234e2db8484918b158c242402980522f1a461c0291e3502de0148ede800f001c01480b68cbb001c014865c917f001c0148ff68d57001c01486aa85f300a400382f8916700a40038fee8a6f00a4003853680af001c0148056916300a40038ea2914f00a49734899800e00a4a5642af80520aba449c029000e234a447c029000e4002259c007005212ca3b1c00700521d8a446c00700523192023c029000e011a056c029000e02b224bc0070052125a445c0070052298a061c029018522260148007281105de003802902ed14a60148528910f001c0148e9c90fb001c89b487b8052001c6a648758052001c43a4873800e00a495648718052001c951486d8052001c6874869800e00a477548658052001c7184861800e00a47eb48098052001c6f847d5805242d23e8c00700522b1a3d9c029000e3f2a2ffc007005217fa3c0c0070052388a2bfc0070afd1d560038fa28e3700a47ee470b800e00a450546fb800e3e2a37cc0291f25182601480070c11048e003802902451bb601480071e3d1b6e014898a8db3001c4fb420f800e00a41074557800e155a365c0071d511b1600388648d3300a40038f328be3001c43445b7800e21822c3c00700522f122bdc007005225922b1c029000e224a2a9c00700521be2295c00700522232289c02910e5136e014888e80c700a403144c38052222a24ec02917a11216014888688eb00a400388888753001c0148d0c872f4a445a0434d99d64bca187c4b911d10c066bc8aee85c34f347ba8afa84073b6c85e8e02834306842cf41fd9db61e120d0cd1b0951029e84d91fa81030734553407d81ca0d1a01fc2e1235d007600390231b46007201dcb8d0c222dba004c5730c0e315a003c00914c201f452b8007223e29e201cc0eb02be068201aca4b10660c4c7204009801201f452b4009800e29e466d87970012294c75e80348013020400485a9000e29e466d8797006b)) (q (ReplayFast.packedGroup 6 0x39a4376402582d62c2418e8a1d108a15cc32188fd11c24fd436786d110063f6c1b08b3d004a197c7ff86c502462102321c687214a2bba248c971187a36442c784911119166655d90230b0d137626e81e2808b01145d389e7008a2e9c9de93688a43218424244f3940a158c95244dd8a56234215ec4f3091246a207bc1cd013d011602280f718722ee45b082bd008a529407bc5990a4203dc4088341107103de29080f709b914862cc8bb916c2148420893930579166607b8b830a4201142cc91970c8610448ee9393102a4dfc08a825b1eb6195c9df4643808a14848cb884f01ee42949bf825b1eb64efc2418c110e09148607b80450c86148461c881128c914862cc852123ba03dc5c18647817e326c08a46438b3249bc290c0f7102a4a1c5d7881326990116022859901ee45545a6847d902a1fca022c59908fa524407b8b8316c22e748aa8115008a37e43488727175d011608a859908fa524407b8ae917062d845a686050a422494988837f2102011458290a106de012407f89788a430454290859908fa524407b8ae917062d845ce8b4d163e0d944988b370c86191c39393bd26fe5284582825b1eb62ee4024859b094625e44c380ff19d61dfe0b280ca8c8f045407b8b830b322d345ce8931166e2ebc6ea88131769190e07b85990a422d8440090e710ba2c14323904921ce4dfc4c385a104b603ac67545218b3203dc23e8ae922aa2e745a68b8316e61784678852088fb03dc5c185990d1e314c42e847d05564ef4321804b26fe2cdc12d8815277e045432bc48328661c1223ec0f7237e2dcc5c18b61173a16648aa8b4d175e02fc9588c9d1f8e0454a1e897111fe105420c8417061e25dc4cb85870bf2009c23e8fd28b3303dc2cc8baf20ca195a393c99711fe1c3e74585dd9e5a28fa2ccc599022a03dc5c182050bba194ea198cda8b3303dc5c1865304ca2e7410288110b322ee232bc205189d194e83280f715362ee45ce8b83102216666b38bb489e320540b593bd011103de07b820501ee194c08b865715d22c7c5fd8b9d0b3213c42e689c50a4513c65a684f116e5166607b8bfb169a195c5748653022e2c7c5ce81150efe16645b9943d2819166607b8653122216642e693150a46132408d8e4f130e39441af8ceb01d623aa32bd1270ca72d842cc8b050c8f1c845d7459981ee2fec5ce934126ae2ba45a685a70712241c5b980bf022a50f43bf85731b9a2a8c4cb8b1f12ce436207bcbb901ee166432385a70bb9191e5ce8baf017e1dfc66145dd97720af45b0459997722d842e890e7057903de5dc8b610b9a03dc26f82bd8e662c1207bc5cd074e4c745a685cd1772241c7718599004602741c4837f160a2c7c07b869d0ce6385c4e7816b23ba0c741e08dc1125a240450340f7920e0dfc2e6809d263a2fbc87483530bba37ac07b84a50a7a085c76d80751c1207f210bc22f27ba0af410b45dd97a61c1c4a79115150608bc0fe4599a63a3b8c2e685990d3a19cc33a8e172092024453f80eb009e13844d84599920e2fbc1c4837f27860462290cb1f1d5a50f4278c815264e05aa25fc21104bd117e3c48a3a858701d4875819d068d00c640c864d07160b0c0188599097e3aec05f881527aa17740508391184a420440390930bc2191c3748795269214843018ab708be2adc278929a8c8f0e4440385e1184a2054323864b0a3a43ba323c5e12102180c848823921de01c42508ab708bf031c03e845f10f117760188ebb017e4ef475d881502d6166404444bf897e1666018838b1d7602fc40a82ab247e05aa260cc77009500c61c5820509820e2c3268ebb097e20541c88807278a507c97985dd0b32166c9bb8603006245b404c929a8bbb0e448e9834900ca1b9c2d244c19d760e2c699935722a24b049de871922a512fe8a491510e1e454c75d82410e4e12fa1c5c38b1d750e6e06980db11a50e2e1c58811239d0e2e1cb881502d610548e6839b102a05ac1c5881910ba0aac02c80a087374b741c5881910ba0e5c40a816b082a20441cd44bd9ade1d5a1cdd0d3009a473c8e683891a0e1f7c66d438b992242946998eba8587204475d426d898a396a0c0c387251a0d6a0bdc6510c9a3ae46a28b6482630f6470089f4822b04545c384bd0982060203dd0a502622c4403d8b6502f60044428884f17222cfc5c28d1513fa26648698adb03be0e24483942882f701ec5b28b8d02f62e44422944b170a2dd445c8181a77a2e220bdc07b16ca05eca528b8482f701ec5b2818113fa26645c6868502f62cfc1cd8b53120e3aec6e4417b8d0a20640bd41a58b9a3ff452e8646826301ec5b2938916a604545c3826d072a01ec5b28c9716ea36140988b91101e211c0b58ebb1e2504c65c68b53170a157408a8b870eda3f3c6c1407b858601ec6c28b1080f704545c381a515b60b0c5a9849507162e1403d8b91145a3c342ea813085872d4c03d8b9105862e344288b3f09822e247138b111a2a27e44b381a515b604545c38495224e44ea260c11517922e1a03dc38b170a069456d8115170e1fec03d8b53092a4d0489d8ebb11390e2e0d2932115b50b0e08a8be4834b2d4c0d28b11022a2e1c1618b8d04db389c13642c3822a516a136c7131711069606c8115170e1fec5a9896f034a2e44392807a834b259c4fc818126ae345459f4181822a2e1c4f28b8c822b) (ReplayFast.packedGroup 6 0x63c8329203263a09049bf825b1eb64efc24584830e0a1e5c180922d063a35e45698c01167909060079065031e20540b5881117f648641a080891fe60c020c7c58525b902de18e888706ca00bc6478a2880a72dfc58d839f15ca337c5a4400f801e08140078053016e0bcc08a86511b7a05ac120818f064e194430d883b20462aec20589950d22123c21b857b208e2294153440b8c360eb6633881311e1063e15583270c3619446de816b1076408c55d8411031e0efc82389fd054e2664450848f0ac5063e8ab818e854f15cc4fc89f313fa259c49989990b1e17e46e68f17016a0372120c0530c3602dc17981150ca236f42b98585054e09043288dbd02d60e9e41b839d90263172153c053016e0bcc08a86511b7a20ec55d8411054e0e7437980530c360bcc08a86510ae6003c3e38b15074e37344ca899318ce37443e843a78ca215cc56789f11e920d6458780ff09223fea1cec05305e6045432893bd190e1614382870704b63d6c24193be85e7003c2c282f2816f003c2c280b7022a0bce05f8815055605ac96e804a816f287400787c700a6186c2b98651016e0e8c1798933107620dc8118e910bee17e42988157075a161c49a874708fe1f4436686c485e7014c30d896313e6208491a83bf05e502de02986510ae6186c093896313e620841df80b716120bce1bf8bd8816f014c30d89f3103a208415a899312c619442b98a1d19263a5c59c8dab0d22422405b4127926620ec0938836854f19442b9861b0b0a090668a89f3106e24cc8118abb0bee17e42988587004e056c6ae4127a04617dc2fc81af0a62015a007c053001e00c409382410c36486c41b900b054e40dc32b42a78b0a02fc4fc89fd12ce266452a8dc90f3a2d62120c127001e206412082a705e64dfc1a783551006217466e907c85e70a9c20880530c36003c0188127048220641798815084221746da868f22fe27f44cc8c9d22690a9e2c2800f103236bc2c2800f024e00c4120838506ae096c40385e1009605ac8788d89251a131c69b424190320e2412a8803223a2172093c00f0b0a049c1bf80311e5220ec41b84110f2e321444d86011b11049e559837f1f06161405f8115001e00c40298ce10c36517c7108bd52655003e02985850c36090409380bf022a19440079025214a0a9c09f400f817e003c6784127848220642c293bd224e049c1ce800f074e3304685885c873b20440924127a24e161412093bd00a6194408a8815102205ac09383410b0a35e47308cf91071049e09383a68483014c30d839d09b227e44fe89671332102c8938d330481102e26c89f912ce0e740298585017e045452a85730ca211f440c8f950816217226cc39d00a6161430d84d9001e0e9c478881314a205aa1d3c8190f060e9a26cc815102247021cec0530b0a186c1ce881d10420ad49a093bd017e045432884d9142e2d6226cc0530b0a02fc08a86510ae6186c26c8a41175651cc52a8c3d12ce265438d8c73204643242b144d99b92265c4b3847d99863c921ced34113fa26644fc89670b0a4ef405f8241822a29547688651192650d20adc0b502f20562092c341106d045e0ad80270b0d01ee06c800680b725c465d4053822e016c03d839d181a2e6402988110229045e02d807b073a303408b8031282d045e03d85d52022016a05dcd85054e090203dc117173201ec9a88b9280f7161408b8b9900b602ec589839100f5045e02d80bb181e2c4a05dc05b040a2e6402d80530ee213c408a405b94622d0405d8b1300b62b745ed8125102a045a092c5851aba045202dc11f0b0a016c2ea90e701f5016e05d805b16262d042c28b770062516423e8a310b0a04546ae8c9b000e20dc0698419082e25c48108529124d045e443816a8177206405d8125022e4c42092c0bb21264e6205dc8971726206415580bb23ae2e6202dcb5500b61c945c9405b96262d043e3881900a6016c40a885d02d6200c092892b1c9a0e2457c40538bd216140298b4109b22c4c2d3864f15b9169e02988190f8e217434744d990321f1c98880538c2215cc2c285a7072213644fc896700a6517403dc80700f617822d3c0530b4d102e025907102d5014e30885731462102c5bb8031293a327c5ca8a3f1936408c3cb8705095a509c02989710b0e25dc4e645a78c2215cc5ed858f2746259c3ae89f9172e204c95b44d98c2220743b68b930eb217a43e3858500060e4426c8807001e178226cc3910c2220743b68b930eb220841df85850dd23c7476c807d094243ba03dcb550b0a20643e384d915f20e242d38dcf288202fc321807a8f070e14403800f1022049a3b8c585017e2e145aa86438ae618446b88b93172a17a43e384e916ee1dc44b386430b1e2f6c1c882a7001e201a3b8cb950f8e1b5c3088a3113f242e48238dff1f1a311441c8771172e0f4432bc81302d50f461e886ec8c873e14308857312ce163c6488bda8a7f410c28b853e804b0f2c012804502d6004440583411af1104e7618af08797203c0224025808a203c0228025108a30ca012c80d108a00440128d8513110096a37801116922ce44058725168e00441a0816b16120c7408a8ad3143a2d0ca2294931676036401283c907963f6c75f8b3d06c2197c32186cf0da2195c47089331082104c385841b1165195e4b188fd1e55190e32f831d259e43d44208963096a))) (q (q (ReplayFast.packedGroup 6 0x2e3c3f7851b21d62d4c0608735009a06fc57b446380ea38dc28841f990262ffa0dec379187e118c0fc81bd2535227663089c2876f04545c7837106e62bdc1db8ada91371c745c448798e222e2238bc72b15ed1b8608a8f688c13182416c45459d2a044c37090ed222e15142e446098a5619ac5c38115171e182459f837327b22b6a304c23719ca04545c7911f00161822335c115171e1ca45a9417d92ba05f2295c115171e2c441b68adb06d62bdc1b3852b167d182638b8b88848f0b6c123452b822a2e3c43c8115171e2d4c397807f17190b6608a8f6a83633d9c57b4179822a2e3c0bc8af706e21ff20bcc897022a2e3c1b3837316222b6c11b85dd2601045e1e0831d074604545c78367086240346bc8dbd0dee02d4220843f211214dc16988a10a56263408b89e3113632cc489866b066a18248ca81dd03be426208bc11518922e3a05ac3c1063a24b4495890112260cd41d8919505b206c405a8179022d226e44e889a914723dc181489d822a2e3c1b38b29063a0f044f18cb3066a27b443f891308624034334843f088246540bf8755016a428a44dcdbd1651225e08a87fd171d1c5e38b8b8c908b04544228b8e911b1c445c348799712211638e8b5290871ff44f08c1d254223123f9cb7316e2348c59d47e38fae0ef22a1c54309f11f7e91287068faf369414e47c1a10202448ce479d86aa2a3a3cac38d1f051e0e4f589990baa123c02b401d994e175400e45319a2a33b429844919b7a20dc3d384908a630f5c00288c906761fdc18f85f90bee20dc0bc853109211dc64cb89f91b461a3440e88210d9614243ea4725894a247a38dc6c90e0a2eb2366c02702b51a3e3c386ff047251f2345d2992821188e31186150c22289424e4623945a2d94311849c849304545c7872f16a506fe2b3856910aa4af48758249037e07cc04f917c8caf1ca45c3464f843e1ec46024643961a43b45b1460f83ea0df41f2842108ce215415b45598ab21a2c15784408bdb00ec01245e1905e178a2eec0ef17d5176e271860f0bed17564f589992951169e1bc85690ace30fc651457fa2d638da293c315256913c623187e308cd136642a8315270e429a23fc83b106e10c4910803b1fda1364305847e89b320dc218803b1fda36f427884d9022913c6218803b09e2314c05f44f1906e3fb41eb84f10f462b840ef8de889e320dc7f683d7260637a2274c1d5007620dc19390e7009605ac533811510263fb426cc83707ae003c47984d9001a037e0ee8de8801b16644518d1513fa26644fc890107ae1244006831f066a373406f44d998e61e9c5d444919a2a27cc499883b0832408c1eb85990af6009c2bf85f902b6274c19081588827187c4cf41d5968a003c59d803b064e2ce420985cd00622cf425c81d502d6012c13489710b6a20ec07f838919cd07560ea847f902a04520eac03b001e2cec20985cd167a00c42ed8ad316722d145a08a0f297632747e3897103aa09a423ed02300ad104e8739317168900ee01d85d721ce104a21bc3d713f2345440f80d10c2e239a209c03b18722aca029c26919ed00ee00780bf16d6014c01d840b801e4c2a01dc00f16ca4e0401d947521cd034655d8c450ac5014e0078b3b1a2a27e447f800f017e2d945b58b4f00a62dbc5fc85d1134a2d8a029d3e9001f014c00791c301a10a9e51f8b7e81a3014c153800f01a217442058c3119a1034620582a7254e014c1bf840b054e1614068841106b203fc20984370229104e493841312e110de96e8cd081a3326c08a8811054e0342205c00f00a651e4029837f081620642c282a7027e003c3428437100e4ed4a2086a908fe045423e8b7f19ea1ccc57a447f86fe205440892ff27aa180a23ec05306fe104c32f8971107632dc493443780a60a9c09f8ab28827014c61e8c670a4d102e648805285e743746bc42a7801e465c029424180e64d2a0d5c19d0d7d052e0f6810f0295063e00d85670ce63782097c6731919014e007881900a6063c120884f214a0a9c08a85730c220bcc0d58b5715be2bec02480d906d21f04a29816b12da259c45e89f9025e345407f8fd5168506ae17982a7022a18442b98241001e213c852818f00a606ac4fc89671202104c110872d15aa347c0b8813917fa3eea0d5c1150c2206ac47842f38482003c42790a500a626f2153c241001e213c852818f00a62054401816b20ca0d84408920301164ba44fc8901137a161418e85ed259109060298cd1031e014c2c2881925ba4ef408a93751ab615cc30880d92746514c045896713f206ae6f98656831f4c7400740d1835620e2029c18f022a003c02985d117f6439c80a800f17f641942e890e7263a02240b5881301a22b3456a873328e5034606c8d6916922d1c3ae93a280a7003c832931d031e045430880d1214a213c0298241054e4ef459e84e916890906308800f214a213c0298b0f09d24ef458b40d1831e0454308857314ce09045858aeb16122c3c56780490cbe392c5eb8dbd05e60344180896313e622ec6c843018cbe24cc60e85990bf2009c0ac42f38cbe0c3c47485dd162d090608a86110ae609041538ad3167a197c68f812712c50a9e30885730dba27e44b388ff15763474308857315b22b5464d8fff124e40a420b8528848304542c28819074646c44218415016e326c56c418f8b0a003c05f881502d6) (ReplayFast.packedGroup 6 0x27ac4f68ca9133221fc222844105a614dc15688f71236256c1f1805f030a062434b87d319aa15820bdc1d905b1045e08a8b8f00162cfc08b8b1102f60dc41b98af715b607669ec88b282f717740058b3f022a2e3c0498b85022e2c440ec8b91082a28b40bd8b650ffa278c4f589ed0baa30f4489899910fe35e46de85570ab22b6c1be850503ba182427d82a5087e0f0c24288611e310a9620a8755087a009c24e82a5138d18261be8cc728f651c2282c441088a1a5c1df83c3078a14dc1a38485019a14142ca455980162cfc20a8093170a28b40ef8d47088a1a5c1e183c50a6e38ac2424557822a2e3c0058b3f01262e143fe8dbd1af227b443f89eb133217742ea8415145a2e1c2ac81df1a8e111434b83c3078a0b4c29b855711ee1cac1814559970e024c0058b3f1b7a3aec3268415022e2c440ec8b9115b6044c33e855906fa18245c4825b13ba31ac07246099f363c622acc113022a2e3c883887882f717740058b3f022a2e3c0498b85082a16143fe85d51b7a1bdc0bd809300162cfc5c28dbd1af227b443f89eb1332105451681df088a1a5c16985870ab22d4a2eec1d91722002c59f84151076002c59f8115171e024c5c28499078a0f0c3028117162210545168ebb0cb6196434487fd13d627b4654887f1af2111416985370b0e228447b86f916ca44bc56d80b310162e2c5a98eaf25d9126620a8fa71b7907660058b3f082a04545c78093170a18241e38fb9107506fe9f58498810b0c842f8400b8bba2e443b98b8b00162c4408a8093171e18244228b8903b21ff44f18083165206fc5c680850f52408c41c8ebb082241c45158af70e562e1c2918cfb023639440b480cb0b86179c2cd8f5c810b024c5c281150bba2e445c78609108a2e243fe89e318ce002c58887731d2e28b45c5841324f2018c4ae81bf093a020c59489eb13321e0c042865b21121a5451586a30ac11e0e37086590b0d1dce0058b110bba2e4408a8b8f0c121ff44f180830cd7204c59441bf908a2e242ee8b9100162c4408a8b8f0c121ff44f18083165228ac0df41d9916619ac0e68093108a2e240058b110cf60764594883d00b1076604985dd0cd6068c3268b9100162c445c28a2d10262e2c0ec86e193c6319c23a88368cd7024c33f8845275e2e222eec8451712002c049880f223e177232bcf390f9917760258b28879f0b6c02b4249a0461e0a005c24900162e321c6c76b079e27d2005c00b022a2e3c5a9804d0e6a1ca457b8b87071a0c546eb400b822a2e3c5a987350e522bdc5c3800b227e08dc2ee462389964ce21dbc37906ad0ba620880ff1ca10766304889681270924049417988024aea049c0930cd62e1c3048115171e21145c48b530ffa1cd44f18af718ce20f45de80ab076d024e1748b8b0cd62e1c5c686230126076459f8a2d16ea05e44f189e118ce4b84725889907b23e92174cb8d0cd62e1c1748656876f27b443f862301262cfc0ec8cfd0c121614594900d078e0eda174c77b0f621c1c10f82e9102602be05786ea8c472e440498623101e4032311c8390f2e202c5c587a31712336c16c43b78882207c21f88210b02188c3aa41d996ca07640498b3f022a2e3c1b383b683b32d4c08a8b8f0e5e0762113c5cb220507665c6866b170e024c59f8115171e1b8457b89251622045c594880f17222d4c51681d915b60e1c0bc8ca710ca1044729889a83b3024c59f8b8d0cd62e1c3708af7124a2c4408a8b8f022e2ca44078b9107ae2d4c3428a2d0ffa348c4fa89e313da143c6338cb310fe076436d9279171648f444d41d987ae01740ec899b1d1e0b4418f88f911b2089a38bc0e701220e82351c73515ed195e5a9811511362e3a1dbc3b71621098e3f486a30fd506c61c18d888127098c0d8885501261f643b98b910e2e18143f786570d751fbe3268c8703611dce3ec87db10aa1e3463d8c4b0c7e07cc23486bb05e207342a6801a8e2f18240498759022a37b45c74657812606c408a8b8f03e607bc67592250ee5024e5a98115171e024c32b459790aa3a7c501409390aa06c408a8b8f01262c4439a871d15ee2e2418a841f244a1fc45c885970c121fba26cc315195906c60d88249171a1c5c45984d905b122ce3358b868e2f024c5888717172209245c688b30ad2436c594808313c62d4c0d88115171e1cd457b882f10c62b6a459c3bf11661d6438b8b910c1204544fa8b8e916709245c688550fcd1c5e1248b8d0e2e2e1c3c38d9a8e2f06c41248b8d111a215445987171b361a943f284688e2f22cc1248b8d10aa06c408a8b8f0afe20cc63d81f308d20c5438b48b384922e3462585690f1a1172446c855111a312c31e85690f1a1aec22d87ec911b21542958d9b18f61f9473c452b90aa15fc41992eb18f506fe3988af68363024c2958093162204545c781bf172206c41248b8d0ace108c3f7cb290f97020c62641b18f9606c413147cb90aa098e1248b8c836306c43f741bf836210440df87cb171a45c42bf8c7b04c64baa3e5c4110f9506fe20881bf187d108e21192ae837f159c3e58b8c836306c40df8b8c836304545c7831503611f2e7578f18837f104404981bf1846336c5c441bfa93220e440987ca812704545c781b104922e3408a8b8f062a06fc0498b89007a22323b9c879170d146e18a838d08c914463b9849c837f09245c68855022a)) (q (ReplayFast.packedGroup 6 0x35ec58c8811007605ac20a822c8033175c6788cd10076486402985d7004a206401d8af515d60ae42f6809d263e51a477780190e0e1ef440b4053807605ac012829300a6085c58742b98bae201c99284a50c52412483d803b263a19b440884608527175c01d816b19e20a4a153c61507a108b664d800a842f30e478a803b02d6022480a40fb81f601120fcc213057107664b88a0e834b03ac64c41518ba2326c5b1412f9676181c5a041278af2257c2d8403b902a00ec1e540fb8062486a01dc127070a00ec07d8c0d025e204c1a0800b100e173451f80311e61049e0a8812f01f6002c01d83a31026314c09385cd21ce0694328800b0116076c4ca860b106e45640ec822c83b7319c73841d98016182c6e889fd1332381c92641a597261c545ca41278716022c0058585106e20ec7f684110c16207409389f913fa03fc0fc41278716022c642835907120a9c4fc89f313fa24044cc8837024e3fb20a8c813103204bc07d815110ba42945594151825e03ec01d8151172e2e540d285cd0716381a0d2d0e72731054600586510c1604bc07d803b02a224941c48907074e07541eb8de924fa10e423f4151807605442e68cf100161944305803b18a603ec27483a682a300ec62980fb02a20dfc84090a112ea0d1c1f7834c82a303ec00586510076314c53383a708fe075207dc12f1032002c01d80fb18a64ef44098151034a0aac0ed838b26fe096c7ad84a3130e1d643c58ceb01d605940ec89470196182c07f879d0fc60efc41189f913fa07e647f8999124e44d20eccb1316822ddc0ec87970e0a12b47458e7f1795076e01d88131056150c9de81f90a4625cc4ce898704b61e2c28f81690fc507661c58836834b2064005885d19223b8c10b8db482a300ec40993bd070a30341a08907147e252c57a40fb81f628ac1c28c0d19a103ee409800b025e03ec0a88819054e27f44cc89f3126627e448089a70076076462993bd14ce16141d181a5071620dc0938b1314622e4c57c8b4115ba2ddc5cb83d70442082c2bc8c9b0f4e1b0c3d485310dca266c2cc85ff0c2a11cc3d941279266299c30581db167a15e409341db8c16076c6e68ace83b7182c1eb802d0a62076c57d8b79174215e400641db8c16088410e8aff159a076c24842a79ce2207c58983d71681069601d85cd03f2069491287b7133a1c0c98a41f98076241c216842b069e188c00c41a59fc2148c383825b02d20694254807303f1069601d8ffd034a0f840fcceb10fc50766097800b277a204c0ec865102490546097881900760dfc15581f910ba318c6c288130682002c51f8138825f002c01d85d702a230e409790e719a104be01d8c390bae439c4098341025e0a9c10bc2170e66252c7098b5a85b3275c20783bc842f2bfc7098af4825f00ec2eb8cf118a602740979355263e4fec4e78eef03fa0d7c10b811882a300ec2eb90e717f22aca07dc813011500ee409803b101e01140078af3102a054416c80fb0ba22fe400782ad9b862d3a07dc045001e002ca1e93cb001e2db46ba8b6f001e2d9c21880fb15ae077c6f483d705590b66407804502a2003c5b6881516762ff41c293cb1aea397a0a8c3a3102a00ec40782d9008a003c69a8b6d02a22c348cb8f3482a30e8c40a800b0076203c0228e59001e34d416c815116c62db41e18e1316dd0f0e40a800b101e011430b803b001e2bcc51283a3109e3c245a78ad700920da41e18979147e326c49387a90f4e06a44b8805718ce294c5e543c3902a002c02286170c2a00ec0078af3144a03fc080810307863f542dc43c394a62f2c4fc89f3120223fc60e86f50f6616620a8c00f16c62db45798a251e6e05444278f09169e2b5c1b79197161a1b8c68a89f913e623fc4998c1d0dea16c4298821b0cb90b66022800f1a6a39645b68af3144a002ca1e8b671e6e054400682ad961a0aac7358b6a82a3003c1028b3a801b34541b189f3106e24cc3d3800d0bf217dc298859902a2139c09fc21b0d8900ee4078389284201140078e57027e4e045b38815287a00ec5b48a251676002c1c483a316d64f2c15682d92182208468083db093a0cee622859885b327e44fe88ff133220ec348841103be0d6456b80ff124e190a156c3d7106e37a43d581dd001a10e441d413f807601140078e5727160e2409f91ef27924c74026413f808a003c72b930e80774e2c022800f1cae00ec40a93cb055900ee8528045001e213c01d813f16190ab6022800f106e4ef44099308807742941c4931d109e00ec02693c883b3484c5cc402d805600b419d418982d62cd20bdc4e709c6234a08bc53b15dd045618882ca81270d6c73790a08017002c08b8b8a801705ec58882ad1722002c59f8115171e024c5c28a2d02830f5c1b38d230ffa27d4310861f194e1dac432849d1a82105c3c14117822e19aa055c1131eda172426480ab1e920d7c7288141128e05a4777417b80162cfc0498b8502f62b6c0ef8115171e0dcc5168d410312105c1568b910ffa278c4f589ed194e319c4cc887f197a04c42b181d91b46141c24242ad822e13da0c4c093170a002c59f8d4102f62b6c08b883b10721bdc156818917210ab60058b3f01262e140ef8115171e0dcc51687fd1f7230bc4f589ed07b2266443f844505a607664388ddf1cf506260058b3f01262e140ef8115171e0dcc19388190ffa) (ReplayFast.packedGroup 6 0x6400780bb16f6009425b908f172902ee00c802502a2003a04ac59d0a6502260298721003200941c8800f0de602244838011001e009400c8af5129a3382018c019004a003c25b8391006220344238c631d7500c600c8025001e12dc1c88045120e00c2044c019004a003c25b85a901f6011401880110032009400784b700a6330c5cc87130de6004400c8025001e22e4995921b012a2c02028cc9d15f100461028018801f00640128391007605ac02880bb011200444288109008a376405f800f0062002ca1e8e59144a2d9c900897111fe319c4bb89971ce61b2a044c0bb004a092c05d839f01f601140078051211a2d9c5b188b916d6022400588111d0103ee61a80188177006401281d5003200946078025003206f4028805316de2d9c01280bb0016135c3b68b692126381205dc0bf00a62dbc00c802501f602ec70240fb80a2006401283911e0501468328018804b00640288025007605ac9de86a081131c9c694405198660062012c051003221444008019004a02fc0289357007605ac2eb804a80a300944088025017e022410d80508113022405f4051804a203407d402580160094328821700a208b410b8051161a01140ec8024845b2dac0088e5c83b300ec0b58083132a1a1400c93a726ae0162028c051004a004440594770015014600c8051004a1a1401d816b008a48fc012800b0c161944029803b02d608b40ec855d1172407458741d980a600ec0b58b1b16fe020c0ec422d801600943058053007605ac58b8b7b1756020c4ca8f4680a33ecc00c4025842e00940288b670437173400c803b02d60ebc26f86a080a3174410b808900a22fe45b740518032214c01d87c718ee46da012c217003201440128265161901465ca8053003210c499d871900a22be2012c217003200941328b6a804b002c10b821b007605ac012808312e22694029421b803209945b142178032003c0228847004a00ec260816a80a700ec0b5821700a62d3c0078025008a00649ce804a842f00640298b4f03ab003c0ded271008905461c8890680a7014c5a88907003210c46d9408984ca0062029c01900a609945aa405380a64ef4029815100320e1460686850b5200ec0b5808916163344095c019070a38b46068253124204ac979825d094a43ec8ce85150f820d0c78784c70379054600c803b02d63be443b86a080a700641028b5d11722d6200cc0530032085c00c838900a6054415c401983aa006401d816b00a602fc0a88ebb1f89014e9de805283ab014c11681d504d200ec0a894b7043508b6869804d0712262c0a8c03b02d6054400c804b277a0044116805303ab00640a8803b008a439c2e680311f0200ec0b58dbd03a9014e00c815100a508b60088045001e086c01d816b017e0aac59d4151847e05441ca822d055a0ae648382b8855b08b40a8823f003200ec0b580112712011405f800f1f6a2cea116c22d047e00ec911821b00320e2c75c880d0089040e2bc8127126e040c4db829282a30ab40228019047e0d040a88031045a00ec9114341847e2aca156c22d00220d04156422d807605ac11f834d017e002c116821b00320d3c0088045287a003c59d8ad7078e077c3288de8869f08fc1a682b9843602fc15c800a869b202c1bf8907008a0064018823f007605ac193821b23ce2044005860b1262287459e8b39141e23fc3b8422d843608fc2b6800b0ca200ec0b58c53069a0044116434d84360ae6328803b234908fe11f82b90022223a15cc23f055b203410d88c100150aae498800a85271d3c4fb874c847f0aac00c9310845b01140078f96843708b41bf80190436014a116c019052600ec0b58b41082a08fc8ba8019052608b211fc019043600ec0b582ad047e2e62156c80300320a4c01d816b168210543e3885d101648aa149c01904362be45aa890716ce003c02280111291094e86a8a3326fd08fe084804a8437006410d8b410712241c9de8b67001e0114008803b047e05aa10dc019043608b60088045006200ec77f816a8437086c01d816b00324ccc5a0421b803200ec0b5821b008a00c477f421b803200ec0b58b41082a00445cc922b04a6004410d811f009a0e249e4421b80322d0401d816b043608b45bb8415193609a6406800a845b08b400c934115b908fe36b8d78845b006410d80110d25086e00c8add008a003c5b3822d0436014a116c01915ba011400790d316cd086e00c849a842f2acc0a8c03b002201140a89215001e2dac2e68019007605ac11f8cf1162e4594041892a82a30044022840b007605ac483801906fe012a090c1550769014e01d907c80330094007803b02d61fec00c8b3b082a014c0908b0d02a20aac61885d11af220ec47688111a690546012800f017e002c0a88c308243014c012800f00322cec2f6812126422b5a090c025007605ac134892b078e105408f8365087e0bd40268d8e80a700ec0b58025001e006459d8af300a62c34134892b1c9a2dbc090938315ad0486012800f003200ec0b58b3b15e6014c5868269125639345b78b4f082a0f1c1b1843f05ee11044b8831d144a33cc5fd8b630dee22c4445857b0436033c09085ad0be1014e00c8025001e2bcc5a78dc317f60094007801915e6014c15582ac80a70064012800f16762d8c01d816b082a191a00cc5d717f2529401d816b052600640448d6b2432))))) (q (q (q (ReplayFast.packedGroup 6 0x6f41fd834f031620cc4258d7504a5062e18d823906f228ec161415d864e0aac1568f9b1072350437b883b0f421ef40a887a903ae194424280270df21eac06d83d502ba062c49547bd90721ea46a086f70b0d1ee673582b88a43148441b47b3904e10ac12e834306ad1eae15581bd055a20e437b87a10f2e1ea40eb84850cf24a723d0cd410f3f218441c479d90964a7a055c0ab0f0717843dc8fa08bc318ac2f0801a8ee73af43b6c2bd0e5a086a3adc84b214d1cde34982648e4f0da40b5471b9af20aaa38bc0ff02263fec10246838d061a8c10d911f0e2b1cb415e46838daa0ebc34182688e1b105413286e39f36054236bcc9d04091b2e155834f1b7a0622363c2651baa0542351c1510d431c4c10d46939c0e05420ebc1dd03ae2312344c8c105711a0e36a83af0cff19dc33dc80f031119e60de838519b60af233bc2b912620aaa2fdc7a70f521cf42fd815502a62312090c73f02422182338c9770ce2139c2fb467192ee25ec441832310d119be9e98f568cdb0994129875b025519ae38685c8854309943ae8252822b0c449ee87e9054208d408a42a185d60a82330c381062a332c437846a873315cc6aa9046828f0e64236819b028d11860ea82050af2197c15c86070b660bf42568c1308c1197604f87de8c9f096c5e0462384aa188a176c67d05da43b2274cb3909d21c745a24649a0fe4d6a2a2c0230a8902263108088834f19540d3458b8fea162a15bc421056d074e2b994528373074c0dc435186a21e720f3c37d03cd191e3398bd28bd317a434146438bd2205a31ac5e90cfd18ce2f48648803f17a400f40218bd2008227cc5e909f113d62f484f482e717a40b9400ba3ea002a0b3c167001518c6318800a8c5f18d4005416382c6002a0b6c16d001518b6319800a8c5719e400546298ce2002a301c66f001517c6336800a8bdb18bc00545e78c5a002a2f2c62b0015178e314800a8bc319dc00544ef89de002a2efc81500150be617b82f88bbb0c7444440c3805a030a2a2c37d0a89176e3bd864e816f0f0405b453f9b3a14fa2ebc023145d17462b98bd6856f0e0c15b45cd813637922d6d0c110f506e633081b880f30c7403c456f80e2235a2b6c36519e5157603890728ab34e6c2b745579096523a086c5cf0219150e241942e8a3315cc2ed439b80560e6a000c0010cb9125e0e6851887fb21341fe402f805e125a29dd07f231906c661f81b08a670de494d453186f6508a28fd3f30571145696f81888a0f120c8a1410b82160af2282c0ff1d8913a659c83611d822c241b68ad309d2043c62f44e99d8213a427bd22519b513a63978b4889af2d243978b3881430d9c05040f79fd603dc26b41a98352015a271c6030015028658580a116120dcc5678ec106c2044c5858c5f0e3a4b6a050c0a10e3a2c5c7608361286e20ea1b3cec106c20d9c27194211689138e1b3941489bf4d6c83f825109ad006600c92da89af044c1c3835a8983094c0a884b78e32086a24dc7eb0fce0c3411f403ba5c600ea248cdbd0555003e007907488ff003c2f04479801e1c5a230c00f0e35111600787f2887b003c8a54435801e2372207c00f0bcd00a600780288817003c81f43ef801e48ba1f1c00f1de90f86007926c87a3003c21a43cb801e500a1e1c00f27a10ebe00793ce874f003c95443a1801e3eaa1cfc00f24e50e560078a968723003c928438b801e471a1c4c00f22e502a600780a8870b003c7b1437f801e1cda1a7c00f13650d3600785de8687003c1d04341801e216215ec00f16050ae60078b9a855b003c52242ab801e2d2a153c00f10bd09960078bb284a7003c5db424b801e215a11fc00f10b508b60078bba8437003c5af4217801e1792102c00f1701076600785e283ab003c5b841bd801e2c720b5c00f15cd05460078bac8257003c5d241258da6109c23c4109801e2e6c05d80fb8ca20386408800a81bf35048118562817f15c430d88211bd227e44f981df03ae259c47f8c1d0b1e16c483c80bda04614a205dcdbd014b204c0c4408987b6037a03bcec50af202f4828895912c217e2029c15309090116190817a8077038c06540318aa62722012c00f148a2cd45d9815702a605ea00cc71d161500465908b07166e348c0c4400f8032003c05f880b008a0224070800b004a00ec43b80bb002212dc02993bd025604240188b7f00ee2de2018c0e1001602fc40580450212182c01d803102d615e407d897118ce25dc052828c81f70094007803b011221dc05d80fb0f2e1f3c00c8391017e4ef425b812b13ba0244070867b001600447458927095a03fc15e929a821303ec0078025011200ec43b80bb0f9e00641c893bd096e04ac4ee809108de0384005801114622e6456e8b7717261e7c3d0812511fe042449386c70cb904960088019004a003c25b8b99017e202c0228089007621dc05d93bd02562e4c3b680fb0f3e2ddc51880e1001605ac4fc881d1252207c1538c9a821302240078025007621dc05d87cf003212dc5bb80e1001615e456e80fb00222e643d0879f277a04ac518839113ba0244237816b11fe24dc49383230cb903ee018883681c3204405fc01100620492044c089017e002a044c08901f60112044c08902122e7c05d8b7b00222eac00c8025001e12dc5ca80530c1603847424109803200940078011129a2aca05fc0890022) (q (ReplayFast.packedGroup 6 0x528c2518217034a148a06fd1db055502ce0598189000a05ea059c265000a08b415582b9001a40c420a83c11256244c1d8873f069e20fa009c095198e129464185a4800b1a0c095800d05720994156875910320a843b58769047e0014302881b0c42121400980df016606f206fc2ab05720d9410d80df05f504162ef818881bf077c4828cb3133224ac6c5856d1d66105c2b1401384ca04ac15c8013016304140a8401382d6206411f882b0dd61ba452584a3057e259403a826f01e2078486a400584ca1da43b582a105561a0c0958585001a0ab43ac801301be06f41cf8d1513f2240400282bd10561bac9fe86e9043208ac0ba84a3067202c467184c2820b0dfc7034005870a0e9400240df903208fc0594013903208fc13287690ed60a84341812b001a0ae43ac80130167000c21d40138556077c15681bd073e0d946f4812913a6196c32c841701aa2312006c265002600340b580df057a02cc15582b9055a041420a841708320624407820f045a1d743b58107132a319c410887107b61482083c1df0d2e1a4424784f30caa21c42bd804913f222b445b8106820b0aac1b782b903be0ab40828189101e083c116876b02520f6c3d08484820b0dbc15c8a7b035a08b2059c3ff064e04142c2800d02d6004c15580df057a0dbc34182b904ca0ab428785090312105409982d1016504ce1b781df1c020bfc4aa8441078a0222059c1df125a22dc09987a1030e228405945098d0604ac1ff81050026037c3ac880f045a08fc150843b8dd620ac21d44ed9c0e136e32885de87ff06f406f804b0312003440787aa841f1da40bdc80f04590416006816b0026037c0ea8105037a012c15c82ab268a19ec116410580260414150817a820b1a0c095800d03aa037c00982ab057205ac0ef87f70eb2041411c86e90916083c116823f0c364dac2c685511991083e3fb82b9069e083c744858c85a3012410d41058d0637dc09540df801a05ac00982ab0d0604ac15c875901be04140ea9345000606f209ac8731f350416341812b0eb2000c341812b01be03dc0098261055600340b587f704ca1d640de839f063e0c841b286eb045608d408283ff00e904163b4876b0eba0ae40b581df055a05d447384db0b6e23ec23782d101d6059449680cb11fe03fc08c8205087a16c207bc189063a24940de40df845a03dc06f81bc81ef1a0c0958759000501de6bc8188801b1a0c095810503aa047c00982ab0fee0ae413282ad06fe01dc65081351ede15240de80f7063a0af40c485df101e08b4305800c887708e44b2420f8c0e09a2082c105002605ea0d6c34f107505ee116816f901e1b2a0aec4150cf5041603b801305561fdc34182b904ca0ab43ac881905421dac3b4861b020a0e8c0b7831f064234544fc89fd12ce266430e8d4102ba123c20b820e82df206411f812b04ca06f40b7843b02a105be001934312223d449b54105847e04ac1f78797001e1f9c4888f5080ef01dc116843d00260aac6de867a81bf0c7433d40bd8dea086a049c5090a1e14340b7408980c627043bc4077887a081400982ab05720994156808900ee239a03ec5610d1901de1328d610f4e037a009c7f70fea1a0c09582b904ca0ab4049811f0026075403b8189064a01f4116876b0ed2186c05e8105040a10f43388971132a05ec035410585720c740de90e521d902f611681d50572186c18e81bd07060c9408f87f70fea369c4b889951d221c5c24780bd21da0bb42f0867d1c6a104427686e2817b1fdc102843d017a16c203ec189063a06f41c18323064a075408f82b9055a0fec658831b0c125014066823100fa11bc25086c50a8a22ac102843d04d21fdc3038d8112c623844998faf0bf206b408240778bbe203c15c801303aa181c0499071087a081408f87f70fea0994156822d0eba001c4b8899500ee3ebc0bdd023091e34e4294401381261fdc341812b0572099415680130df218c48ad81bd063e0c848388205087a203c116876b0c1605ea37cc0130d0604ac04985df0c63062418e8383037a33bc079898e8027024c37c862d0c62177c0c48013063a06f237cc0930d0604ac37c8189063a0e0c0de8cef0b3a43ac116845f05411be630280930fee0994156915b037a0c7c1909071040a10f4407822d0ed605ee37c821b11ce05ec2db85f714161bd239bc2bd0c970fdc0a8447d857a0fde390821a83af193439b409384ca075c116876b02d610c43fb82b9055a024c30283f7037a0c7418f83210312177c32886f902f617dc4bb89952192123c23e883a87ef024c0eb822d05421a0c095875906f20fdc71692f287ef192c06bc45f0585024e0eb822d054205ac3fb868302560ae413282ad0f5606f404983bf07ca0fdc87583f903120c94191821b0f7a075430d882113f2259c2c7858d01ae123452647bd894a268454347ab84ca08b43b5816b0fee0ae4156831d063e0c840c485df0c16194437c817b0bee25dc4b0899513fa20dc86484748df308b43fb87ff13e620dc1eac933212d03a63db87e681271a0c0958379068a08c485481d7045a0994156875907aa06241928323012605d407488e708de16da049c379068a08c400190a9064e10c415c82ad25e6075484d861b223647ec4b3835901261dc421493fb08790f56854837919ba31c48fd8ec91241075e341812b04ca1d644078189063a) (ReplayFast.packedGroup 6 0x203c0c488550ace49542a683150afe0af4a448833037a0efc967822106d23f9a093c80f031209a432688551e8607d41c18e35037a0ff489e831d20fe006c102855706b203fc09340c990aa41fc213830d02c2280c4198569019208542dd835708b230a20b0c69f105a11a20afc759000a215412f815f02a2058400d830d0fe21a9410d830904d71c8415e425f8ace290a0b0c15110aa43cc853847c82bf215401b84e103de072c60b8e5102be0a3c375415f84aa288a009c855002630fc2b386bb08a61502009c15f10aa004c00d856725d601d4189850108ca1edc1c08736802721540f7846924b6119c35d81cf057a1f841a9821b0e0e004a0afc18902c2057c00d81730ace4baa0afc855106608b40f7846908ce1aec35c831306c20de403a81bd0436282404181d512e2172c6fd820521f2057c4d28d7d02a1058642a816103de058c465416190aa006c2b392eb00ea2adc6dc83130a0211943db838104be0d7a046c08d0bbd032642a826b06b1031e42a84d8811b1d643ce83af000a023442a80c7223e0c546659128818f436c2b4879d018e06f4116885502d60af41b480c902c2085483f86bb0d6a07442e5821b03aa012406c9450842b0c3417787ec82c3436c2b4842110aa430c1af8459185216ec35d40c9a1b62154064830d1959032686d856910aa032435d81ef08b60852064d0db08422154656845719ba29ac0e58036811b00143ac879d075e031c0de842110aa05ac0b0846908ca07cc0f7836107020af4064801f077a0a5414b82d101190326210885508d207bc0f982150fd2026c52382eb06be0ef401080c8842b21542a0801a82c300143ac879d075e08541868421053a006c0b083bd03f21baa14ec8550ace290c9754215818e06f40b58315057a0da418683130842215403a85690436012414e808d077a007c0e3949e811b05ac0fc8215150e1bbc1af81d5091603fc06c857301190a7611d86ea818f108442a837907ca31c4615846708ca0d1c11c823103de0c3414e83bd0bbe0084063434f8ace180c35d417b8d9e05ea17dc169039d0b9e0b581d51f52086a153c855062a07bc656924882ab058c27141538ae60224309815302aa24544bf83b90e8a17f20bdc6d1073505562b98fb7126e1b443a1874110d2245a083c91507660ec40aa81530e7e0a2424288410cc6158a049c8550a4e0c54853804d22520bbc13d40818ade331a01ecca1243e3dba006c92f0fd609bc99a40058d0604ac3ac8093037a001411886ea800b099415c80050542094c21a822c800b1a0c0068265000a075401e8093037a05ec153875902560204374848b05f6041c21e83a4820f1ba44888dc50c8602ac173834f0a0e133c083862b0016138a1a7d391023614ca173c23f05cd0bee09587590dd2122c153834f04d215cc17d858c874b08142b88d9105fe258a153c2b90c36181c134822c82f700140ea82b9074a0a9c30d817a854f1a0c09587590dd2122c00281d50b1a258c00281d5001a0ae42ef86510ae60bfc1324093854e062404982a102f5024e01e868304ca00340028081054e06240ea8093074b15cc2ef41878c9a18ac2f0868d244a154424d40ab8f0633ea049c2b909b60af404982b905fe23f44b182bd03aa20dc3cb873b0e7a3f844ac818712c218741d28d1d0bee02ac0b540938f8e075415c8205087a15c404982ff12c6264c47e861d074a3644099868d123a20dc81184f309a21cec6d843a58f8e0ab43ac86050c3608b4044879d07a60aaa17fc9350e7620da17dc2fd12c61d047aa42a781020162109c4a1179d061e095875909f64312040c683007a1d64040825304ca061c757420f84aa49d20c3c18704aa4e3a0c3c41102561ba49cb883d23110206341812b007a020400281d5001a09940c3855f040a15c4095875905721ba42458213045a186c10782fc84271d6c7f287b71ea1083e39d8d60835b23042ef418782660c540958759122220e43cb93e282671b5c15c408185561d64341812b000a00f400181bd03aa0ae466d92251c521ba412a8bbd0906010c0c0835f02d6104472284af031100f604085df0312003c38d81890d0604ac0028737010209940a886c9001e075415c8269045a0a8430d803d037a0e2c82a89fb0aee15d441b88391372196c32c80b18836154c01489571ef90206040826480271c840a840058d0604ac1328759000a004c11682a10ed61da4058818902660ae437484a5030e012c87192f2830f054415693fd02ea12747cd8c73024504ce4158dfb02660c549fe8e2901d6061c7238bbc830f38a44888827292a006a099c6eb031204cc118804a826737ec41581890096024487590a88163004c11682a1000a1a0c0958759016220ac37590db1bf6037c094c911084604cc094852282671bac9ee8213276201d40b083bc8253025c0b481f90779041e912849b2215037e4158dfb21b61bac21089bf0bae07e41de816902ca48949e080750e0a14f449740b184ca177c040c7b902a1004e341812b000a00d4476868904d1001613282b9002602c4009816b000a08b4341812b101e0aac15c8189010224c431640818556062420a8269010202ce64d82048103173c0f08ca11ede044c82480e7099639440408634802700141168683025609943ac811f016606f4407859d0026062415380df02a21bfc11886e925e6))) (q (q (ReplayFast.packedGroup 6 0x3762b883c5055e130c0178587114a164c0dc80dc858f24dc4bf85f70e7a05744204215800a1d6410a83af048a0a760a882858d4204aa122ce37109204ac122801b244a0c1c3f4424584360274353872d057a0c443f8421582be00143ac8215048a0a143748cfb099d0a1600d811b1c6e21243e282850fda1a9c04e4285857e46843774245800a004c13280970a46054400786c9012e148c0a882cd1c6e179c30282ab101e062420a82a303aa15cc40c86d50f8e0ab410d88410cc619942a989c10ef2140c28682fd0b1a0c94191896909661204014421582be075400982ab000a09943ac822d042a0d4c122801b0a460b340a8800f07de0e9c142811302d60a741ab82ad04360b1c0de837b04d50b1e6bb8436853b0bbc1718a370d5a1faa142c35f05de0b8c2e186a90d4e1fb2122c11b0346057c0028759002608b413282ad048a05d40f4819311ce073c208879e848b08541a9845f0c650856039806f0c66085408d809d0b921aa4353824509921fc426782bf0de1091687987e6842b148c0cfc00f0bbe0fba0afc0050eb2178c31c863b1db60ebc0af8f6f0b96142c04e8523009e219c6db85a3047238920afc15f031b28fc102415f8f2e003c093c6e9018b4624382408d8c7618dc49085cb0b86142c04e855b006e3872009c005018a07540098edb062618e41d7863b0eb205841628bea802703140ea8127000a21543ac908702d602340cf815f084e30fc22584530ace35248b883af0a8e0b1c009415f800a067c42a875902be280c14e883282bf00140cf81ef10aa03140ea81270eb20ebc01b815f0b96170435a90490ace013a0afc15f0eb200140cf81ef006e03140ea812710aa421c0468189040a085400d830d08ca06341bc81bc842b08140af8759000a0ebc0cf81ef006e03140ea812710aa421c0468189013606340de837922be146c85484bf0462277c1ae415f8eb200140cf885508b61fc41328759000a0ebc0cf81ef006e054436480c503aa049c2b386b302be412402785c0833f03140ea8127000a2154843808d04ca1d6435d86b90b2e169c2b385cb075e30fc0cf815f0d92054437486eb0bae46245de828e833f215435d8567187e15a4843816b08d20c3400940c5824e001442a87590b0a067c0628833045a085435d85a70ad2159c0de8c3f08d2119c189830d06c20e0c03a801b02d602341f18189023628240b181ce842b067c3ac800510aa031441983af024e07bc0fa808d031200dc10a842708a644a210ac58510aa09140de85a70a3608541c8424583ea05ac0f981d110aa20cc1168585010622d412286b5050a0af4826821a850b0bac23f424583ea05ac0f981d110aa15a410d8075209a0c4c91b82bc818b067c2c28127000a21541328605048a179c71b863d0c7e15cc189828503a207d4357816b0a560314232836107020de415e81bd01b20b9a062c1ef244a054436481f502d616142108427089e062418481bd19620c6c1198921259612fc062835a861315cc06c8308850b00141228e370626179c2b98605033e215413284691aae11b42108c3f037a0e0c0c4828502d6054406c86c906134b3ca1d416190aa1fc42a086af02c10916302819f0b0a049c00288550eb20ebc1168245050a00dc61f81ef24b611a4233831306c20e0c1bc835302d606f406c8309040a197c68f8a0911d2258c0c484ad126635f4441814f0fc50c260f78855023633ec72884cf051e1bc2122c19f000a1d6410d8151061209121a9c5e50bda01d2184c5670d5e30fc92d826a848b054442a87f1062a09aa0cfc19f04890bae9ad8381018e0b460268ea500e9067e0028f9d075e1d640cf4245848a1614093800510aa1d6416882eb0a4610a40f7811b107a1aec60b8e5119f615a4147858885d70914093800510aa1d6439b935b07020c54127c04d25aa44a210ac855037a0de42d3824f076e085425f42d1824e001442a8759075e312c2cb829d8ad20a5e22d87f0848b1d640028245050a054442a8541062a11f2142c0050ace21543ac80e8848b1614093800504ca1d640af840b0d920544122819f833e1bac22f9312848b215401b81ef1c6a0f8a0afc205048a15c40af424583aa09141fd90eb10560eba122c1d50eb2001412286391db62f741d74245837a075414281890eb200140938205187e091450183af031a1ba437582958bae46241628bbd0475091661f88550ad2450435d888d048a07bc9124285824e001442a90db07ce18dc2d7808c848b30fc42a8431111a312c14287c50ad2165c10a845906ad06360a8800504ca08b4041821b135612e43908701057a09141c08315105e013413f415f8b0a049c002875902be06f41fd85a721d60ebc51d839082bf08141df80050eb2057c0c490db07d60ebc06382bd031a05ac04680d906d2181428e8d1f12da239430686f0831b06c4325415f864e08141df8c3f024e001442a875907460c74967896311fa057c1d788a902d607d41c194b5227a0c4c00d840d021e06340e7415f8b0a0efc42a8c4b0ad218f435d86b503ea11fc0b586870579049e002875902be0ebc205812682c330fc234412790aa049c83f8427061a058450185690fe1049e093816b101e0624134812b10aa08142bc8295187e19842f482bd03de072c62d8359037a0d8418e92cf044223f41998dcb077e35240ea429582d6) (ReplayFast.packedGroup 6 0x486339812082772124419880f198e519c120809b06f60d5c1ac912906f6159c137825f209e1aec35a813b13b5041e0de8189063a10540ea82ad210a24040838268832304ac01c86a28243212441985cb0b3e219c040c4ff0336172c42485c5157e02042ad406985560e9c03b4039802601a41d782a9007201cc3ac80050582014c09080990dd2150c241809d0999048603483af055200e41178235268601bc3ac800500260b0404b8099045a014c3748dc503860754090907f038218a2090c759000a004c0298069075e0aa4160803900de4d0c11a822f055608b40c8809703f202643748dc503860af40de83850432099409081890c8610545fa84e311fa053c6139194838702646fd8043038605a406584e308f2190c1d3835882d3002c0b48642838718a40e384e105b2190a01cc2a90eb200140098069075e0b0404b81f90322014c09386e9038620ac03a81c503d235f401c41c38eb200140098069075e0aa41608099055608b40c8809703f2049c3748dc500a609940e28d7d0242190c31484e302c620c4005412183aa177c2168611077a04840e381c30b9208120e2c0991b8a1c0c0e2842d052a0ef20e2c6430c52138c0b18ab7038a0d7a166c5070dd100e66fd8038858f026408d86750b92150c35c41278582025c04c8cdb062e1fa43f586b1013a049a160d22519b63e8400d856729061faa154c0691bee0eba14ac1c306bd07060e08204832301a41d7875903221baa10ad22513221c120c8c069075e014c00980050eb206420e0c6110429064637481911222148c08d8675013a17240e0854283231ba416280150132371414a84a1090601d45de870903224cd41f686430c52138a14ac2c50dd200540cf8099287e129c02181c1a3023ac41d3833d06b100569128cdb0e0a3e848c484c70029067e4158dfb0dd60b146a1807503fa50fc86a89bf292a095418b801b244a159c3f5406980a6004c0028759109220cc05e806903aa09a407481c1033e331c2b4820904f20dec120427b8036489476e42798692276c35d8d2b0bd10826200833d284251f20cfc0050eb201a40ea82690026014c4248833017a203c07482050af20aac0c48415077e067c37f82950dd1067e0de831d04ca0ab4095840b0eca1d9c0cf41c1800a1d6403481d504d2004c02988491066203c07482050af20aac0c4841504ca0efc156908301e603c48a781bd080a1bfc18e82a30256102c3b2819f926e041a074c5cb013a148a034c0690ae609a2034c0530eb2001442488330de6004c03483f3058a100416081890dfe06f4095840b01120af4054827904f60e1c0264089a38a0aaa034c5850eb2014c0028849002620cc05e83bf10320aac0748569043601d41fa8cc702ea065c0cd8189082a067c04482bd0e5a04ac37f86e9266a01a2044c1bd0f8e0224729889119b5022618e821b055a0d84044419f837a0c7415584150ad201d40ba821b10321f1c156819f06b60d840e08089870e05ac06c90850f9223f4482850f184e311c1d885910552125404441c184360af40208343028a174c396937f0255067e37980a904aa4cd437f818d8e5a04aa074c759000a21243f885850eb200144248053017a03a412a830b003606340cf81c1039a1afc89581d8833f1aec35a81ed03b1063612a907f28da1aea074c759000a004c424936a817b159c0744053802600143ac80530ace02f44248e37031a1edc0cf87ed0256086c1888714831b001405e8e371092014c2b38759270a1d6400280bd02a238dc424880f04361a840958115822a09aa05ec00500a6159c0098759075e067c00780bd0c0619cc0c6419f81361edc66d87eb125e0c5a05ec3af00a6026c04c80050eb2003c05e85e31db606349ee853a817b0014132801300a6054400780bd0d52086c364822d0ed21dac292809b05560ab40ea813512ce23fc6df819f0ae624dc157820504121d8c324816a8413082473e8700855f197c92b419f8026067a0dcc37d1dd902f611687690ed6159c292809905560ab43ac80bd03aa04d447f81b9040a086c39089a5057a4df41a941b98132159c05e83ef0436177c29282ad055608b43b5876903aa04d43028abb1f36104420b856311ce259c15680dd1e8205ac06d90ed037904d64fc813481bb15cc36489671b7e24dc3b1858d0412134c38040bd8bc606347b785cb0f49014e002875900a61a7434d80bd0c723b6c23b83ae817b0014029864d017a19d413285230d2502f6132800500260aac029864d0372075410285710c0a0ab42f481a3042a38dc06e82a30256102c3b282c7101e062420a8325064619c44b888410f521e9c05e8028842b09940ea801305560484116415f9d0621f2029c15f042a014c06e822d040a0754302801305560014132812106a60abc6408104855f004c1558265045a04842b889f30bbe06241f7873b259e4d0c0de41b99b7a0412090c571055a197c09083db02a7239c81186aa8243197c51f882107aa27ca06ec6d503aa08142b8860500260aac3e3800504ca0ab440c85e71c6e18fc40782a30312197c20a933d037a0f0418e8153058e14643a1898312320ec2029c15f03aa085410285710c0a004c155800504ca0ab41d7812b0816179c3b287670cbe0b1c4078189082a0c74192832310821cfc3d487a70bf625fc4c18967123203741da812100a5)) (q (ReplayFast.packedGroup 6 0x5be32f8c9b1b7a47647098b328167306464d8b7680d3202c0b7909d055602cc034415d998e0fc43c884a5121e1692034c8ed00d102ce0b782ab1092203c1348189082a0254663856f0b9602ca04ac8491a9202543c78c7b0f1a03d4101834b24ba08f20a1c93104d104ee50d8188817b37340b5409182ba050c345813b0c8202f41b0880f02f209a40b98091082206020f0c22904ed02461ac91050236006c836889d0122166c2de8c8a837750848ae418183020dcc60c8b408303306456e417380e2272c2d2849f0232296406591b302e505e60ae81430d1602f409d8641009a085c298889c828704ec32080bd06c2248c079819502f208a42d2849f251a032c0dd814304e606020bcc13b02ba1c9417040bda13a02f40ae868b02f208dc1f0417986c205743458179017a01349bc827d04a233620bcc0bd02ba0d840ca83450d1608dc0bc837315ca1c8c56f417996921c8c5a1413b82ba0d846638195068e0d1407a807504661a2a05ec63906c2212405e8cc7068e20cc07a8c7a817b18e4855880b04d221241b085690f1a15bc2e5817904f202f409d4179909220cc104813b0fce1f141778d5082bb0574102826905560784079816b009a0dbc15e81791c82203c15581e101e605ac1b782bd01ea0d84136834510164aec133822904ca01d444e85cb0572194415482bf06ae519c448912124450afe70380a88553441c349426d85560784079816b06de0af41b08cc7229e0aa42cf85cb0572194413b809104da441c0a88e0710160992136c2bd02360afc1ab91050152006c703826d04c90afe1aa91bd085d09de126827720d90aa62cd849f113a2964126827786b609dc0e482e5085d07861b08349068e0b141f88cc7080639040f085a10b4a05ac24f836f057a272c52c8119289a05cc065415d855609a40ae8c9a8547409c15542a18e260542149c1f50bb20b72145c1b7149d09160ea85730e72001415688d5126e21044dc897f083a1d3c14986130751075e9cf91b8804b1ce4145840b101e062401281510bce18e40ea85731c6e1e3c3028849000a0ab40eb8567031a0f2c15e8245062208143f4865f0f2e1e044b1858c83af0a2c4078189004a054471b878f0bce21243f887e706261e5c3db82ab048a075c102428b901e06242f3863903aa15cc71b878f0c0a212415686ff136a1ba410c8239057e0b1423b82bd0a0e06f40b0869b0d4e170418e82ab070a081420a83c10cbe0ccc4808698822b121c1d38d8c804b1bcc08a82ab0f461b242f3863903aa15cc71b82a30e7200141508937122a26dc3a6933f09ce203c0c4841512a20a2c3328024854338dc3c7880f04361e8c2f38e370312254418e864d0cbe06f4102840126b61c4c0958239050b1bbc6ce834a822b21240a8873904360a1471b8f9d0f1e1c4c095880f02290a1610d82850f0e280c063826a852b12dc12942919ede3d2422a8ca085134b141d98b2684df3064134418d831a086a012c18904ca00143a782890e9a0ab414984e5004a0f1479d8028803f0f941de801f0bbd074e3088bc303a506ae03a90ef068e07640d542679f5a0242120c611158508be96b8cea80a7174c83f80528457193432f82050ba6014e02988da842720dc6cb868c823b33ac0f883e909e1026e3b7849c80e70f9c1f4910280a7174c9aa401d8ca2182c00e4039864e0dac08540058eb2001401c866d054208b402981d511da18e440782690312130410982050cbe01cc04d820f045618e42ec822f1b7a0aac2968a0280e7084c31c81c31b7a0aac501807100e6129408e86ee845f18e4a44871a8457167c2528a030921084e31c82530c8e172c27f809d0036167c82480cd04ba129450182ab042606f41e0831d044a0af41b18fb11c99089666d939f1079084e048926729020a4488141d78cbe25420e1cbbd23121ba208ecc3f03ae118c99a823b1c2a0d5c1af87c30706025c08e41078cbe139425a85551ffe23fc29c405380720a841168053020d06467808926820f23b41028a3f04d1014e2c280390cda0a841168253000a09943ac80530ce606440e18bbd157e05440b58799101e17042e481890f7e041c8d386ef045608d408c8e370912280c38d410784ca00e4129875f0ec20a8411680050eb21efc2a786b10aca1a9c4198a03077e331c08382aa838700e40e141d7804652241098a028323132c26040dda4860372029c039054208b4029825311da06440e2c21b0e660af20e1c2bd04361ccc129419180d20aac1c08ccb01bb099c1ac40699af219ea029c03911da30fc0344039800a004c02980390322070c0eb813501ba075209ad35b0b961e1404e90490b82382c02785670d6d037613280130556014c01c815103221d6400280810386075c00780dd1af2041206ec22d0ed21dac15582ad01ba311409a40dda6b605ac30882ad01ba086a01ec5f10ce641fc33a85cb0f0a167c8248867007a29fc12b864322f208c44e741c38072004c00782ab1af207060c48205147e177a040c2ab101e06240078269082a070c424826904ca05443648833101e003c0e0808103aa15cc0c483bf05564d6c0b581c5045e1aec2b48cc7037a0c74112422f90921acc88490f31ea507169ad809d22121ae2040c2ab1092203c0c484150386172c040935b209226ea0e1cce904090706155880f1ae606220cdc9a50409) (ReplayFast.packedGroup 6 0xf240bd40e990921e1c3748269001a203c0ee86ff0432043c074857309160b043fe89e3187a1634302883304060b142028127032e1e5c6bc8a3f058e2c9a074cb25161a105418e83c1197e0bd43f487972529021e04393f0812315cc3099204810f0034407808701d2409c11282e11d7a02443fe89e3196604e45968b1515be0f046894139a7da1054858883881d3028c17040878272409c134880f0d0a08cc0438ec102ee477c20a80e9160d021e3428255047a05dc2088415164e197c4d18086847b0d9c04a41778ae6326c5878fbd258a2c9c1e08ee11eee24dc4958915258e11046bc86f7232a0b4c0bb4233801a08f209cc0a3046609a4407813916f2477c64d4139901e028c09c84150e562bb209cc2690146326c09c423d964a286c5b14233910a2bba114c2a5087d03a6931872b0d86105c2b98af514223dec32f87fd0642278c4f092e101d21662087c36101223b0462f810f09ed08965b4820f8e522d3a101ce3b11bd08066f78b1483bb427c34741d79fd610ac324418185560d941c281808377078c70041a19eb231047b9419f8ae220e469c83ce83030af426f816a82f305ac06c836518f9053e0a783b480d7202c035403180621eba035c06b04ca2d6c3978bb08287336c41e82f1041d01ae407806b0f360fbc407806b02431cbca45406b84a62d24119866f121a20e2034c797095a459a006c80b001a0aac40781890e1a0034407818900d206f4155812100d6050c134817906c20d8c5f082bc82f30ae43288415037a06040bc882b0dfe0864488856b082a0f0418e8cbf05ea304c3f541818572194420a878702f323b441f4143801a0aac4078189082a01ac099400d801a01ac0348b09101e2c8402c8b4104d2194441b879719b6050a006c80f001a09a4035814390160822042c31f01090036034806b014204840bc878710561bfc10c8143101e09a40068c511a4d00365958651106e1e5c383870518f200320a1c06900d62c4c4078143160d05e6035880b101e05e420a826f23c105e65958b31166605be3cd88c104d10576185926881d325dc46780e90bfd04864078269024201ac33b818882773af40b54121854601ac40782690202461479e806b101e09a4080918512625002080c65117261ca497240e989ce1b12059c1dd168101ae31c806b109202cc27f85cb013a03a40808e0b0f0e148c09086b8820302cc035810101d3172c31c859f177e121c24180e9009d040631c80b30b96167c035809d09fe203c424880b0342382c24186bf0d72159c326827b244502ce035880f101609a405987871a92067c09d40b3901e09a40808269101e01a404a8367016504ee911865f167a0bcc593413796161c7458b4101855604ec10240b384d201a43fe89e113c6244c407880b012a02cc0bc883a8167197c59e8b271f7a0f0420a92cf0bea0a2204acb0f0cbe3e02035c06b012a18e42e5859f177e120c04e8487003613fc0738257026e4e84433409580d613fc31c85cb0b3e02740348e0b012a060435b880b0c9a41fc339921b04ba08941a1835b06ae16fc0eb409580d613fc2e5809d1c16203c31c859f03021adc326880b04050246274837325b101ae4078269101605ba034c095198e19040348101225e0574200806b167a2ce40dd8b41193a1c74208892306fa2d14886864480d702440348095198e1904080912f03761ff44f088e106fa0fc413480b3082207743288a731e0201aa0eec415165506ee84e8100822f48349114101812a331c320815d00d2409c04a8101101602441148069198e19040ae87fd13d632a48cd89ed10fe329c1f883bf03761044104922723b210548868b2b15a22f9c17c8116837730640b94101812a331c320815d00d2409c04a83f1198e040404880690c8205743fe85a909f60efc0bc89e313d627b44898ca910fe466c21f8441107620e437b908905a621d40ef81dd054a2b42080c229012a331c32084fb07e201a40488217113a080413487fd13c223840dd873902022ce45698b4116422cf41cb80b3083615e40358c1d0dea0002080c9e111c2278c4bb80b3047a07dc20a81010a6a3a2c59341bb93c223841288b41167a02cc0dd82e900d509464f088e1016610440fb81bb082a20d47288505164d08a604a8cc70c82057420083f1077e01a4048826710162124134878d0ad215bc2e587fd13c227b4470887f045209b45a18b3915a62c8459e841b0af23074128426d91c2105459389271d16197c51f80ff095a488c3cb91071dba494a114c229087e0bd43f84267812a331c320815d07c109464938e8b1d2612c4000423d95b2286c56841018832105c20a8587164e254c4938101015908ce20a8b328453326c59e41f7947e20dc3288b768377488c059920f072d05ce5aa87291725025604a8e410b3a01a495d82e0812b202c4078269012a07dc034817303761e1c37494a325e61bac6fd859b0462326429182098a3e194491141bb85c24f6c1bd80a303762d620fbc1f71f7e23045a041f7a3c209bc328893123d6476204ac173101e065404a84ff0b9603d404e859f03ee14fc41481810d6e1934a51820389fa36f47e141818a2e15620b9c269101e06540348173042e168407a816f18f6065410b94a3016605e68ef8729244d05ce134880f012a05be0b78b47167a384c5a4416f82de2df45bf8d7b164d)))) (q (q (q (ReplayFast.packedGroup 6 0x22c00682e104aa030427b89f5225610b49014161818200e20adc00102c22e9a006c00d02b6086c095923d0e29056e0068005001a05ac0ea81bd02b60d941b482ab01820af20adc1bd01b2000411681d30bbe0f42006c127044a00d4000800d174e2b7c045836d01b23cfc0e985df165900360b7800d0e522b52006c08b06da218c4fa89e313d60f741ef8c671952056c72488f123360034242416f800205863948b60824f12ac58a410787d20972006c7fd13c632cc61e80d9144e1bec2c8858b0019040e4098004819300045a18ba701162f2a060c855062a0e0413384f6806b48f4170402f862a3422006c16f295e0c7c190802e80030584006800107f600d40c58787291238dc189823901820a12000c00d006a062c134880f10161a141378431019218e41218245088e280c0bc8253024e1d643c982ad057a06f41328189043605ac102817511da01242bc81070cbe0da418e81030d9e1b44420841d083600042b1877d12f1091601a818b0192090c31c826f0a590326064816182f2094c13781c48193062c01a800d0f0e213406481f5070638d489e83fd0036097c2cb40c9831600d4006878701923e7471b831302c103260c58035001a1e1c134884d1066280c2b4824501920a5c2cb42458ad207641c88c2903de116c92a85e88317062c139416f81b21fe20abc24504c900d6006816f109600d41fd827704e61e1c0ab427782de00d4006837906360fec425818b0f0e08e406b8832831709bc1704157831620ca01ac16f001a09dc01a816f04ee09a413d8279040a15e421e81bd0f0e203c0c4831d0572202c13281d50c0e1ba4245846105fa36442d9841d08361b3c36889631266220c2978157005109e6006816f04ee00d413d82b902de09dc1348651037a203c0c4831d1016099413c824582a2003c364824484f7203c1378d6d02de09dc006803504de09f4151880f051200e48f48b2704f62c92144c2a31016203c134826f05110a8e137902e84fb203c1378d6d04fa05bc0068277006a202c407826904de09e4144d1e9252e230213ec00d02de09dc01a826f15f23fe413cc00d109609bc29186ff0852046c728823b051e38d40378a8b081d09de407827304de012c7694273825609bc3b6416f82f2094c15c880b02de0992137c27704f209bc006827704f21e1c7f2831504e509ee32a865684f309ec13c93f084f7003409586a1223e054213bc179043609dc0bc815104f3447c006427782f21c641294273801a212c3c3833084df0034425841e84db4fc414e426783de10a4235425d884611a2093c5cb024d07c61c781f101de053212bcec901c9094636885dc80bf123c346869109e6017c36c418383061b6211ecc3f01b908ce61f8d88842b2bb439a8b22841f196c02b42038346015a0adc15b1741049e006884d0c72167c2ae84a5024d0776944810a81230c7432f8c3d1966244c4bb8ee11c8602447c785190da21c2c24e886909ca1d2c09183b8832f2c342b88b0e82f715cc7504179801a19bc88f8eb4824f1e4c5014089a4521d3a03ec60700d719442b989e313c227ac2ea8c3d12ee1f444cc80250b1a17dc8118c4508e613aa006c80b001a0222012c61913090036407826900d601f43c38025001a383c0bc860702f61ff4050812706c23e0c457412786e2049c4928afe824f1944093417b8ae6376a0bcc025101e2cac5a08269041235e43cb8cdb205d0206303865118320cec55d8027010226544f1869108721ff2040c573187a02020afc04b02772bb438f8b2e825f1c7c57c407d80fa022613480250cfd021e0de82b9082a012c257813a80fb0a8c03e8269010e0094006808917262da40978ba0811302240adc72916b5022603e800d010e09a41078089025f1ff4093c6070ae620dc41d8abb1b7a1e9c21c85990d22009c4cb899512ce02064bb858f02b6220a03ec269010e01ac3e38025001a278c4f58c3d12ee2664811807d16762d045a38b43025e14646cc868d0baa13ca03ec269004a021c41b89e312ee30f40068abb1b7a01f45c98b691742181c2b987a70102163a03ec9e104d2009455d808700d61f1c006807d16da2e5c2b986070e221f4203ed023106e278c4bb806b0f8e1aac3d3895b024e146404489eb1332278c61e86071b3201f2093cdbd001a203c59241019ec22e5a044c02502e5021e13480250201020644186cd0b3101a664a8a28804b202c043826500d60094034815104361c4c0958787010101a6043880f031201ac1328025001a075442482690ae6057c193820300d2022409587870dfe1ba410a8833058a0b1c0f484048113086c15583c1063a022424a82bd1d7a05e2034c087055600340ea8573082a01ac0128849040a197c034812b0f0e1bfc41982c51826049a034c31d0556105404493f9108201a415e415f810e01ac0de80a303ba04e63b6812a81131b0c04440879016021a074c493091a057c2424087827201ac04380e902ef50545a2413980d62124043878701d2203c09c81770ffa00661b3801882ef27b443f92fd082a35e43cb8c5d25e21fa209cc06b03ba021a074c80f0f0e003437f86e903ba0864160848b04d2043c0748b3b168e2c845848573063a04e459e8d6315a64c1406c906882732c24374848b0432197c09c89711d1612b45de88ae827315cc61e8cb312ee3b842c88d650a32) (ReplayFast.packedGroup 6 0x407c3768f9a847308e43e5827e84732c9415f825d14322cbc59887fd0baa1b244f189e90dc230f463389af0cb2085c4108f9b1282158c196871d05b611ec4bd4117862a03dc08b82850ffa084c07041178e721f1c11c87cb022e09ea11cc7390f8e2c9408bc7fd00fa038207bc117020606f407b804b047103de15c80f705560c2411cc1890572204c0d6c00f035903de0a882b901ee08e410282f390260bf211cc17301ed085e74b8413042d03de18a8151057208b40c48083132a03dc102813b9baa358413287970ef61fac2a88d2901c103de0c4822d1d22054463983cd01ee16142d480fb04ca004c3648e071cd63e6c5ef8411083627e41bf8553120224dc500820b08de160a07dc77b1bf603ec1794117822e04bc08b804b047204ec3fe881305f209dc185c4ed05150be62ef89e318ce1944305883724d6317447985d508e90b9e5ac873515f904be0978b948473045c0258239051b09dc38f825e8473147c09d84310ffa07e62ef86510c1608e208bc1f905f21ff44f18c67022e2c4c5878303073a358208bc2f90ffa278447081f904c21f1c08b827304ee0b9c13782c713a2204c030411785f21ff44f18c6703f2020c08b88131c66147c68a860b0bbd045e9018b2b022e0a3407042c784ee0b1c703828a85f30be409b430396122c4c1428b072406126491a42f984fe040c0fc823f0ffa278c63387cb0606147c18584a509460be47148a4b02320c4403a80eb0efd0c2e3fe89e318ce1ba417cc75905f10c0e5908a19165605046918b310c1603820fcc13703f209fe13b82218e3a05b210bd279090907e60818115023a204c0b9842107020c54026821704fe4b54506821103f2088425284a321b64ff40b283bc844329749b1411d88420e0408e8e291bf64a3407380cb0dd2059425293fc82e710841c0907114b22a7c83688131bf63a6467583e924b6399c1de41158f964bf2081c303019204ac3b680c9055a08b409581bd02e60aac3e3839f04420624081800d022a177c329820482e703240b9430381920a7208ac5cb0c8e045404e83a701ba006c413834284471f7435b4221863a020c20a892b1076404c41c88b103f614dc16982210446228a167c42103ea0a4c1c1938c82bb0ef4746878482070f8400680c902560c0c351822d073e0aac15c81bd055a16146a0815d087a08146de9023106e06243cb8103179627e44fd89ff134e240447f89b910fe204c132840b0f4e21842c3857b127223bc4568cdb057a088439686e506660eec3fb831f064202143a882cf08e227647f8415d85560ae411f81bd06120624185865104361cb40ae82bc861742cc3b64309845a020c20a8dbd1256406c1bf430386060f82183c94321823a5c24e4303819205cc14e42fd9baa099217cce710bbd0bce41d841114010bc649989cd0fa100f6017804a8003000401e4169800205a20c3c001030d0bbe000864285d70004319401180020042174c00108890b9e000927e85cb00047bc42e3800216e216fc00127ad0b2600082c885b3000494742c78002455215fc001242d0aa600091dc854700048c042a18002292214bc00106810a2e0008bb484970004125423f800208fa116c00104590a260008b4c850b000458f427d80022ba213dc00116e509e60008bb884ef00045d7427380022e72137c001170509a6000840684bf0004582425d80022cda056c7750a2101766338d151796143c0418977196627844f68ca711c221fc0238fc71c96334c2c3856312a625f44c088cd0eee017470082b30c4e078c19b80ac8427194410940c981924fc2112c8550f6a1f9c3f48567044905b60008b6081930f0c064409b8cbe278c63387ff1fa2207c64f809b0b31057612a816d244a188c0ae801a82df2cac60d8b21028248f48f2416d82da046c315842d28da073a030c001169a292459b91dd063a0f046bc8dbd0dee02d496381fb08820b4c29b88f7060601740309045212a0a92093c2e1005e0f82064c12705c205bc12e8ba30ffa278c633923d01910976170816f005e2e8a0b7c7fd02de0b8409389e318ce020c12e825f16662d241eb88132305097e0008c670e522ce41eb923d21fd09760b7812713c6020c170802f04b9084e4f5899913c6319c738860b0eb2084a12eca2b1665092647085790cbe28fc60e8d39204600c2122c9e10af2197c85d87d080d723842bc806b0516326a121cabb10c252ac355423984923062083c1f3020d01ae0358861147d0896186801a83a7002c0e7406b91c215e464d8a3f1a723ffc16f8030806701ec4f1400d87c2074c035812b0d46000403582ab001a0ae411681bd03aa186c68a89f912ce00cc0b5839f02561dcc05fc001057208b421e80bf0409074e035821b02560a8403581738256086c017871480d70894006806b014205cc58a8b57007200bc38e8b9e82e7003403580a1095600e401793f080ff2b748388b2a805f00bc03f804c80d70004006806b174e451c5c98b150ffa3d7c4f183ad165901ae00687fd13c6319c3e3816f02e6186c79788f100d603820c6c61b06560ca46628da0806b21540fa913d0c91003601a812b001a1a8a0c5c3df0c4a036c4e9417187be189406d87c882c308640b84035a7e2003601a800d031a0af4045c25509ee336c6e9912a806b00d40938161011505e62f885c282c305841b3408b82b6)) (q (ReplayFast.packedGroup 6 0x1a60348c4c8113087c3bd930d015d00a62ef802880ff4a843fe89f513c62784653876b18ce4b84439804680bb01744f14029805200243428031045a0ab40de815103aa062418e808312e226ac031821b00fe08142b884b91ffe05c407082650026003c3648701011224d416a828712c6224c6d5849c817f215418a8267004d01fe0ea85f1037a08b49ad816b01b20f44070801280c708b4041892b079a0c7415682ab0316221c20a8d7903f6110437b87ad09b900c6031827e805300a401885df045a0aac08181bd055a062418e8415116208646bc86fd001d00c62ef802900fe1ff44f189ed18ce244c43f8031142a0a145848b07161e480c91a881f1c961054652850f1cc608a2018c03104fd021e05c8e29289d01fe01480090bc6040c2f8813480530024081807f02a2086c014826a80ff09fc2ef8063822a04da018c9e301064bf2014c315018e178c1c0802903ea07cc168402990aa0d3c61f846a804f1dec112400980c6002411682b9004e1944018802905560e7c11f80b3106e24443cb90b3088500a60138009006207542b982b90ca208b430581bd00c6040c03f808104ca004c0438d4b11823e2418f832113e61e9c3d484e7005224cc41d81af1105021e2b98651045a099400988c10482015e3a38f888063002415c80270ca2040c031882b006208fc0a0403185721944116860b086200bc025808104ca004c46081db0f4e1ea44ca883b0062081448e80568063080c2914027801208b4031803103aa009c155839f0166021c08240b3817e0752018c009057206f401382ab06120412013c00900c600bc0258104801300c40048b1304e62d0401380b316ce03de3088d22816700245aa80b30e6a2be2059c10300c6009c018800916822c4c11f80b301ee42c40fb40f790564ff413983d71222204c2e684f9003625cc0d2940f1c5102ce0138031001209cc5898b2b01663b1c3fe4027801209cc58987fd13c6020c2ef8b2a801300c403187c70262057c32880f7050a0a2413d87fd0012181c4f189eb0baa036c06989771332220c498848f02b2009c2cc40f78ca21bcc30587fd01ee348c4f18da902df28540038b0c82bf040c031882b026200c411f8651028320dc3cb8cdb1f4227bc38241318262050402585df04b9050608180630262020401885df009635b45908a1902822cc2098c031026205bc14287c704c2057a0b7c7fd13c6177c63392350606186c034413184c200c43e38131050a057e2ef80608263018c01881310bbe1ff44f18cb318ce0c0c041816e8263040c41593fd0c5e244441385e10036058c27180e1285a2ef2018c03100c600bc817412f91ce42fc24240338c2215cc3fe803318ad00c60188063025305b401781178e6a097a018c43100c61bcc3e3803101ef00743fe40318bbe00c403f804b0862018c37987c7164a0afc3fe89ad13d608e400e87591332061c291811b1c6a103a018c07f0206018c41587fd13c6319c04080f721b6177c738875901be37ec09486ea803b182c4f589991952329c328801d106e408c2ea848f040e00c4370877081ef01fc02582148103087c4eb86fc80ff00bc031c0f700c6012c03f82b9031202041558109035902060ea82b9045a054421880a5010101fe031812f0f8e040c36a80f700c604c403f804b051a186c08b801080ff01fc5b3413180c604bc031828d00c6012c3fe815f086207e2096c0d90e3e2b32058cb6b00fb1c7c579406381ee018c11681bd0572075403e82ab02124d14007816b107220dc2088feb087901f60ea82b9045a0544218807d0746204c040c2650026003c3648d4b107227ec4dc874f18e6381c16b820e80fb0ae4116861b02a206f4081818907160c741e688c913f227ec4e982191372034c7488c730dfa099400786c91cd63e6c7db80b080c703dc3e3806300fa02041398b6716262d0469186110bbd02063e3810301ee018c03e86d500fe045c13b8289074602042ef41178ffa27ac4cc89e318ce30f408186d50f8e186c4d68c750baa208424782b5022e2c5c5848cfd19a622642b188c3114214346ef858d0b2a077c968411793c6319c30d882113d6266424785d5187a31d444a83a3206a0cb45a2881324d6464436487a31cd6085a03fc7fd13da21fc4f18cb318ce2c3413d8a2516d62cec17491451d2e31cc1eb814119a6350430f85631186228409882b303be2a4a03ec07d162609cc3e58b2a80fb098403e87fd13c6319c181820900fe01a203ec2610e721ff44f18c67060601a403e807fa7ee0182034c27b01062c92031c0f70862045c1d18e5700fe1ff44f189e913c230f463389af11c201a40318b95162609cc5bb9459196a4a8497088131fda2e5c93c89d5033e130c8cf8084820330f43088d1f000d018e07b81171cae01fc3fe89e3187a01a44f5899918ce10c43e3842110260b1c30d89ad034e208415a8b0f16f62df41df83df0826496c031871d03a205f203fc11701ee395c1098813172e3fb45188273162610c40808839036e1ff44f189eb18ce32a465a8e4924f2144c46881e5074641c4a35807f17b604b2109c7fd042609dc409830a84270c5410985de842f275410b80570aea102416b8752822f045c28f4239964a09740d38b26822f10c407b8117047228545868285162e2c1c58c87fd0c3626b44f18ca70ee20e343b48c670cb2) (ReplayFast.packedGroup 6 0x28740198b3a806301ec4f14001826e01fc0158013006201fc000802b0052004c00482211e22025c04c81030f8e075c3fe89e313d6319c654919b00f62cec08d842d17960d641af8759049a09c477288670de101fe000807f001101f628683d91185000609b800105ce3c44000c02b00260024081807d000200c203ec02b0052004c00482210f8e075c03e87fd13c627ac654919b00f6395203ec1030003000431b863b27f900c613b8b6b01ee2d12015c1370052004c00487c7006209fc01587fd13c62784470807d016202bc4d28a2102022d3a057ca2900f62d8a03ec27f02060a9c03e402b802600c413f80290f8e02bc3fe89e3005602c651c8b6b02022dea015c27f00563c42057c013006209fc01480090206023403ec07d0f8e1ff44f189e113d6319c65487ff2336204c7888b7b16b22ea4049c06b24f204ba046c855018e204c18a90db012618ec0f992cd0119024e0638ceb00ea08d4049408d862a031c42a801b27fa159c75592ea80fb215416740318052004c0048031084a013c031827f02060a9c3e387fd13c627ac654919b016201ee61e807b1e81018e33a81ef10aa174c0888de10d72073c2b4819305d5013e33a81ef10aa172c16e86b91e164922018c27f0052004c0048103009e018c3fe89e3187a00c4570907716d500c601587fd13c630f4018812d1e81018e42a81f5031e0c3465692cc80571f1c72b86110ae61ff462b89e3005601ea027c00910aa040c2e58073009e18ec76d8ceb0626018c69d869f0d5e45c4046854b0a15018e42a81f5041a497c234801b20fe1142027c5cb00e6215460190490b42006c211804f061a04f40838a348063395c03e4029802600243428029006206f40a88189015e0aac031841503aa326c03f8204815f00c40c4822d037a020c4b881510052004c004821b033607bc42a867500fe02ac2e98de102220dd435c8569062a051c175407f8b960272014c01300121a140818031045a0ab40de815103120c7404183cd125600a413482ab00c610546de8abb1af2075464d888b1162449421f82b1001e0814066821902fe0bd429b84850ef607f41658615050609d2014c1030012004c0de822d079a0c740a8802903aa184403f40ab83aa08b4504816a8053004c0de821b045a020c4b881510336002442a8103002606f403485cb045a0f3418e81510f0a167c8248c03019a129402784f5066a00a448188fd12020994002800f137227e436492cf0e9a17bc412407f804e0994002800f02ae1b242f940699db60c4c31d8ceb1bf61fc42a0869b009e142a023c63b17d500062e5859f094a41243c281350ce6000443384f500531dec3da8757053229fa008c25d164a184400840138bbe011c0de822d020600a4004868503120c7404183cd125601a40d1821b015618142f185ed03aa33ac057820512d63fa42b880d301b6004c15583ef082a404c03f8dbc802708b40c483cd063a0ab4044801304ca20944fc89f312ce3edc49b8c271b560942057c5e303aa0d4c11682ad015e02740b586a90d4e221c3f88313055502ae00480690c52011c0c481bd045a00a405b816b0156030c05a81d4818700a4023822d037a062405b816b001201a4055810301320c7415680c3055610546bc88b10f2e08644028704818718a442a8089026207bc214937f0d72096c7ae828f0946166ca4a8bea815708b40de8189055a02742e581d5110e02ac15540b7808e040c0048029037a01a40d1822d0312020c495831d0d0a047c057815f040a07542b8817102820aac20a90131b7a01fc6bc40b5816e0aac42a81ef07c501a6023822d037a0624041892b079a0c7415681030052002434280690bc617b40ea8ceb006e0aac1f7818b082a07ec8098dbd110e01fe8928537219501a6014922500123e8400d81030ace2444301870719b60aec382825b09c6131c0b3892f04762faa023c5df008d018642a80c721b6149a023c02900121a1408186d50f8e011c50a8285160e018403f8b092406105403485850ffa27d44f189ed1cc6319c43f92350b02143c36d4069882a2c3c1428a15161a4a843fe89f513c627844f68e63187a319c43f80690b02230a03fc0c10dbd01a64708285071a2c3c50a8b0d032e4a8497085ab1a72210c3768ed680c30a1458386850b521ff44f6887f0a4602ac0d18b0924064a4c20a843f05a622fa023c0290de6002408187c7022a01a402382a1051209bc12e82a900c20f046de8d791c960c7437b80b5258e110417b85370eaa21b4466807f04fa1ff44f18cb31c863594105813e80ff09bc342811f02be078c0d0827a808f01a40048029022a1a14081920300fe1ff44fa89e313c2329c3ac8c671966020c470923518362c9c5908b2315a2011c3758e4b082e086474d833301861fdc7ff856280ff057c3fe89e30106038403f415f9056178c2ec80b90b421baca2780f118dd01fe50c8b25164e2c8403f8b3080d3002401481150f8e01a403081598e6a05b2034c0090052040c08a80af0be2148c04e811b0b9617243fe80690992278c659808316422b440b08be8815f174c0574115822a04a20a0c38303ea21541a782328263178c42a882b27fa07cc1a793fd104e006c0b184e3128a0aec00b8e10822b31340418b2301821cd457640ab922217c42918c3f015607bc08d8e5103a502be98f8e0d02f1))) (q (q (ReplayFast.packedGroup 6 0x145401981d50c3601e410c9378806708b47488c73079a0c740b585a90b0a03ec1328005009a1b247cd881f141a104420d89f9043228042bd8901126e0ce423780cf113d009e01d800902a206f41168001004e00cc155839f0212013a019c11f057210c4838818900b23064130841b083a0ddc63985631211009e1b0802705560424007883908223d22013d0710066062401380588077002414e4033822641c409281888013002409b4013849a3c1a004c00100120db40098ae0805b1dec3da87ea802700041b680118e3a2b52004c1370002028483881130012004408f801306c200e4013851f005709fc00080a108621f1c305802b165e0b7c5b582d91832194441b831d0ae60e644f982f105fe015a015c60b25f61c749ae92e501062654765908900bd009e1d58315022617842e48f49187e152c262853d0fd633ac0b3803a80270804006801100020db456f871115c1004600080a106c20a42004c0a10da6049401c8b06800f182c5b340018022001c0008013004e00241d1802b0066194c1a1817b005a011c11681bd0556086c15e81d51c96012436e8611283617444f983210601011e6988c9b13c210444708190806705ec102826f161e2b645b186111b8d00ae0048027000200440038013023e00ac016c02d045a06f415581d5040a1b7451f89f90f2e3022016c6f30f8e34c44f189e111c200b4018c70f04dd00b60b78cb318ce00cc1eb80af17961ffc016865f02a60922015ccdb177a0e1c7228e528013009c008800700261f1c004809500aa00c40234009800e0044013800100260024045802b0129015615480548057040c3e3808126fe096c7ae848b00560aac0c4822b1b7900ae0bd802b0ffa0a8412e826f04f60a2c12f809113c5015664d826e804f00440038103000200240308855002e009c21481ef013203049bf825b051e1bac5f58055020e1f6c382406182060024000801301120bba023c029031100ae0188b0d161e18444354029837a05ac50481d4804f48947d0870503b2006c263854921f21ad435e87e7033233aa00bc0c110aa07d41c1913d002e02640d84017a44a006c38387050ace096c26387e7251a33ac07193de802300440818007000200240138029005610b400b83430c9e0d647ae84a30085005e04c882b27fa336c12a81c30c7607a41af81cb002d00ae008810300020024003802700521ecc409882b0026489400d870719b61c142b3825b098e24bc7ae87d700ea00540b280eb0eb2032c07f8351077a0efc015822d040a207c73f8926805734c44fa89e100da09ba014c1030002001c004882b002600a49fe8cdb0c761e5c3db9225038607a4226402981020bba013c5d9017237ec37585d7251a0b0407381ed224500460008103000e004c004801103de026442a882b01824dfc04082ef04b6492406f8f5d0fb60312008c00910aa040c000882b000e009c00890db01be33ac31d81f324be34ec00d87e5275e4baa008c1030012004c01382ee800f040c00080130012001c014802b008e0044030834300c710b450f40618022040c0048001002600a4015842d1079004608180090002004c00380290056011c33a806100221ff402989e319f60d0c659806900c61d649988285051209ec13e831d26c101a608d835a80c7014c1a1811b04b60d648d980fd00e201bc253808e80c306f4055818880a7336c3cb855f1071011e33a80970ba607b408880530b8e44cc02a8041042205143838e75033a088c35c402b9222489400d939127623f8441393a9020600ac3c484a71eb900ae08182cd0fd500a62e5809d0b964d54488922500364e849d8882701020bbc014802b19d61e2c07581fc805736949d488270e0e28dc37587eb04760b14356815c8053244400d93a9244a02e4131810c800f040c000891100260024014802b03de19d4023800703aa05ac11681bd1412018c0c440078012004c0008103005210c436a87c700c228541428b0b161a18442b987fd18ae34844f189e1030a30f463380070b1a36ac40e87d5056a03a43b186d111850186081802b0cea07bc488806100c7108c67d811b1ca20bea030c1030f8e00a409480318f961ff450c80311649011e4888c3f00c500ae01488551222006c9c893b103fe209c2838f5c8053148c2e5885503de19d435c85c31db6011c0e493068003004c0148001045a06f401582ab073e204c027c151055a08b41328005001e1b245e589fb13724cfc076874d1576381c7cd82d709ce17ac2bd80850be500ae0008151037a08b401480130012040c01582050cbe013c0ea861104360c3c06c816b00c209aa027c00102a200a400481030436013c10d8151011a09aa015c001037a00a4009802b03aa41c40b5805d81b2204c022404f854e09aa022c22d1e82258c5f1857302a20ab41328005001e1b246af89350e9a0f741ef831f008900ae08180090052215403485cb00e6013c42a87851806167c00d8423094a0c3409e810724c20572000c01300121a1408186d50f8e00ac000827f026e01ac01987fd1a46278c308805d016101ae3e3817707ae01ec51c8b7b16b21ff469189f513c2185c124806b11cd01ee0bb85850d0a1b543e3805d8ffa27ac653807b1952081c669843700ba431a03dc3d713c627b46338cb310fe1ffc68a8bcb005a2aec66980d10c2a23340dd84848067) (ReplayFast.packedGroup 6 0xa402580430f8e10c437987fd13c630f40288007001e00743ac802a80a3010c3fe89e318ce0184028881c80c3010c014804b0eb2017a01bc855005b00dc0f7802c809309145b1402d80020de4016842908cd011e023804880a3012c01489e318ce0004940881f077e01541bc805900be08bc8fe84f10e6a1044028405f800200e41bc80d700021ba48d38f1d0026016401690a901f2138c9d7868100bb072c299402d80021ba48758d05094211743db802d24490166000837900af244411e401380020de402a8041002608cc488834c80ab1e5400040438002010c02540538002010e41590eb0072010c03a404f807206d410f404b808a0b82024c00106f2169c1c886290c06340a023c0010be221541bc85a70d7607bc912804701ba328c2778e18808f445c3354045806600a201dca250075007600e8b66800f1844003404381ea42a201ec00121da19f412d809f01ca46ca01dcb2510122dba01cd343000100d61a9862902a9003e3fe8c69001d00ce0518000805b010c299402b8ae6231a014c00127e224940084027a5e6000200cc00100e201bc0f983f90355004e0008379210207c467589210dd212840a440119e220b9a004c327000300040088009002606f4155801906c20e141b282bd02d63af41028e53082220ec32f883901c223b200cc0010026094c00c81c50026002466d879703820044009871a8033004c000825300320714004800100220a5c00982ab037a08b475e8cdb107a050c019816b0f7610440c480831256255415c84970b9600a4070401380260004006801106ce00b4015802707ae00d43978b511442026c3fe4035805a00ac013801106ce0024379800114822dfc5ae87fd1a46278c4f0861718ce024c124403399b62ef4722883c805b00441b380c900120004029866e805700ac01383d7001200441b380c9000219bc66d8bbd0a96503c0e1402b80561cc42ef801106ce00b40048053019100b600084488057177c008836700021f2c59940278022000426b4009800200242604017898e4a32008c01700220004013825314560712013c0010022447c1c4401980020f8200bc01102a2000414a40118022447c004400d801a09e2007ce71001d004e0008efa80230004337400fa1722d9a006c72f02d9002675a800180020024379800d001e06f41558679070a0d943cb9225057a02a40b5912b085a01da007c001001a043c004400d801e002400080c1021600349448727037900360008009001e030442a8361002e07d4006913d0bb20a4c020814d029603c4912801b00ea159c18985010d7e0194106400f80121bcc000800f01420aac33c81bd06c60d9491282bd015205ac8958ebd082204ca007c01100020024017810b037a0da40b58361007a003c0c4401180020024017803903ba0d840258b07001f06c486190f10f6e1802004c00106c2003c00881bd001205ac1b48365057a0aac18a8855003202fc063824f10aa33ac16481f3187e0a042364009801200441028151037a08b4007800100260e14155839f057a006410d84b9004e07542b88fc70056099400286c9179627e447f8dbf07422b2c380831f048e3e6a015c1d5043600ac4b882af01c100ae156822d0f8e020c0808104804f009c02785e3010d009e3bd8dfb1c521bac073823521ed004e0088001001e004c0a883f70215006614e8011826e003c000836d00720d9c0098ae100020db401c83670022004e42a8315105e149c0fa8281187d003e0048001002606f415c8205087a003c0b5836906ca0af41558019062a0ae40a8822d004e020c0c48813000a076c2ef4027840a0ae41168995027500660de8151001a04ac389812b0b0a0ab411680190d820c7404183cd0976265441d8c55024616b449d89f9037e269c48089370afa1b1410e86e506720354056400f8012004c21e82050572054400782ab1b7a00661798188801f00640048013087a081415c81bd0002086c007804b014a1b1a007c15105721b1c218811f057208b400781d50c360c3c4098c9d1f8e0cbc06d8189083a106c36c8de88033047c0048013087a081415c8151037a0ab4116812b043612e43638c731ac21eb400c802701760aaa013c2b9045a0004218837704c2012c0c485df297606a464d40199212242c2b1830713f223fc0d985b4802704dc000836d004e4fc4000803906da0024050802d005600e41b684310032395c28f827f031a004c51c8b7b16b2454c5d488a709a63584471873b21e900ae40993f100020024050836d007200b428f802b01c100b6218811d001e006613f851f25fa020c4b889951d22004c5bd8b5922a62ea46b090230f4e15ec456905b09aa360c0c1869480271c749a98b50801f047418a877b1bfa37ec3758e29094a4a34073823527fa1b4c14d94950f6a12f401640098002002400c81bd030206f4000836110aa00d40b58369057a0c54133829d017e031c009800f009a075496a8ea501b241fc00d8075008a159c1a992ea803304dc00083610012006401a836d004f0044570400f860a14ea004c001001206f40a8803b004e05ac1b48365057a0aac019800f02e6017472b400f80120ae40a8803b004e00cc328822d0c1606f4000816b06ca0aac1b482bd071627e441b8967001e324c07d81d4806700041b081bd02d60da415e836505560c5415c822d0bbe)) (q (ReplayFast.packedGroup 6 0xd4c2b88009055601a42ef803504ca00140c48ceb078e105468c8dbd1af205d44fc89f30c9a19a4333879712ce309c15d8dab003a138c143814e80170004007801f00ae005400480690046148c08d867505de33ec01a800b002633aa00ac007000600241558001021200140ea82b90c3620744fe8999003e003c01c823f002a244402b85cd0fae006c028801700c217840e681c719d6013c1774017800e000c007800100120aac084800503aa0ae430d881d13fa266400a8911047e173400d811b005e103a004c02100122154007801f000200ec0328057003233ac016400980060034003800103aa0ae430d8431003e1f1c0108205087a15c4996800912e226544b390231a7232ec6c18025219e13ca00ac0070006075415c861b040a10f46ee80b2800300ac00f800f0072000476d8017005220ac03a80270b4a128c86a825b292a00543bd86e7009a0bba000c007000600a415c82ab003e00e44158051008e1d643bd802b0c16194417781db0002265405e402b801e007c2ef80368053014c00f402180b2003a00fc00302720046019800f800609b40a8821b00a209aa006c0030559001e1168003801e0034008800f04fa008414483730052012c00187fd13c223840184003801e001c001801e8043003c003804b007a007e0ac825e801f0114337804b005200e43e38021002201143798007003e01a42ef868b0ffa278c61e8c67001e008c015881d0eb21ba400a848b03462204024402b80220114345804b0ffa27ac654919b13c6319c61e80210daa185c02182e2801f012c010801f000e0114008868b0bbe00e4007875900c1008600880070052012c022866f10560104013802106c21ff44f58ca92336278c63389e10bbe015401d803e804f00ac67580268063007c144801104fa09ec00380690bbe38fc1398031004700e4291842d0236018c33a805706be33ec0b4894700461f8a021c04300ba2db201fc039105601d40ba800700061f1c37988af007e010e121812f11ce284a01fc01115c609240338b7d002e2e5a00fc007003e004401d803f00be010c0538cdc80d301443d885db1bfa141c382405d8c22411c85c807d1101005e2e5805d044d000e00b800311ea33ac015804c80cf182c71e40559026001a008c01100aa0f82000c1b900010026004877080cb169c000405fa152000202ed2670001015e78e80008007000c000404f9a4a0002026d1ad0001010e033800080830fb4000403f98e2000201ece2f000100ee1bc8000805703d40004023867e0002010c3470001007e1f28000802f08dc0004011800e007c011801700220084000801f000e008c01c802a804300041be81b921221e2401082c08057005c03087890371008e9ec8000803f007c1704021885a4f8200fc001072650849f840178002001c1f28017280a183c0008021000e0f9400b9405003d00860008017071e001c77683e5068e1d2407284a10f121ba200fc24b00020e3c1f2842118e20adc23281eb007e0ef400f85df068e0084072401785c2001c51593f0800f001c3378001000e24941f0401399fe0002003c001009a001c1b0801328421a2c011802b0072420402080171b1219741a881ed03ce4f7c675825700e9005e00090810f6e519c382801706b100ae0038361009a5084170402380020134003801306c200aca10868b004600e4848804100c233ac11786e701de05348ce834c80470004015800700260d840269421008640e4345803b01e6065449189dd05460b9401184a9072900ee01d8371110900ae0008013009a001c1b0802b0d163d2417694671c7200be0898c6b007900ae000910d220e00aca33889080270004026800706c2004c42a85a700ae00bc0328039003201d4675845f0fce0e443db805d2449004e026800706c200bc032804f05de0004009803900be33ac3c4822f07f20b0c9d690a909e203e421484e12772138a032c127009900be000800706c238b4017882b124100be026802f05c10136008800706c24fc47c1800080870a241b8825e80772bbc57c843315e500ae000837b04aa441c75e9121009a078408c4007800200ac003816d124a045a01bc001009e00e4415807501ea18bc2d284a3006e096c80b8259053e5202015c00702b5007624286ed0f3d001e000804b008601943fe89e318ce001c01d861100562072003c0650ffa278c6338007003a4be40708120803b0004025804300ca1ff44f6887f13c6244c63380070eb2000c0709231003a466440d92c3127a474420a948d087e07ec2208f4d14820a92032c0290096013c177804b00ca01443fe89e318ce001c10a8d19115d00d60008f1d0dd2469c01a40658002012c02180291e3a013c01c80070eb2000c37491a700c200d601c83530dd61ba41608629006a138c03a84a102d1018611f947e8087012c02180558cde014649280008087010c0258029009e0bba023c23f12c9010e68b804701c2010c003812125f1011e0008043009600ae3ac802a80870004014804b0072013c415807501ea18bc2d284a30ffa278c63380370462405c6c986ea806f059c065894509c64ebc6dd81cb2781001e000800700962494337402b800619ba00ec76f0ed22ec2003c04b005201540218007003a00ac3ac87fd13c6319c85c8f9e80570004014804b00863c7401b8006803b00e41a98046800f) (ReplayFast.packedGroup 2 0x1000600440e240018002000c12940018006001c00482ab003e003c01c800103aa002c1028571000a184432f8dbd0312015c41d8a3f08221e5c03487d70e0a0c64256805a800b000c003800d0016081400081d50436007c0078039002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470043 : (runProg 6 (evenMask 217) (s2470043,get4 s2470043 0) p2470043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h63 h64 h91 h100 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470043 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3881,Z792,Z792⟩,Z1525,(R u125 Z2305 125)⟩,⟨⟨(R u7 Z294 7),Z3341,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1003 u116 116),Z3971,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1661,(R Z2433 u127 127)⟩,⟨⟨Z478,Z3566,Z478,Z478⟩,⟨Z1184,Z4044,Z1184,Z1184⟩,(R u6 Z1914 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3739,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1406 91),Z4129,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u57 Z2083 57),Z2784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,(R Z3915 u100 100),Z860,Z860⟩,(R u91 Z1561 91),Z2345⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3412,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),(R Z3991 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1725,Z2467⟩,⟨⟨Z528,Z3608,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4077,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1951 70),(R u52 Z2657 52)⟩,⟨⟨Z682,Z3771,Z682,Z682⟩,⟨Z1427,Z4148,Z1427,Z1427⟩,(R (R Z2166 u105 105) u122 122),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3931,Z896,Z896⟩,(R Z1610 u64 64),Z2372⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4007,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨Z569,Z3642,Z569,Z569⟩,⟨Z1309,Z4094,Z1309,Z1309⟩,(R u71 Z1994 71),Z2706⟩,⟨⟨(R u71 Z721 71),Z3817,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,(R (R Z2217 u105 105) u123 123),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3953,Z951,Z951⟩,Z1632,Z2395⟩,⟨⟨Z446,Z3500,Z446,Z446⟩,⟨(R u71 Z1139 71),Z4026,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1858,(R u52 Z2554 52)⟩,⟨⟨Z609,Z3706,Z609,Z609⟩,⟨Z1375,(R Z4111 u100 100),Z1375,Z1375⟩,Z2034,Z2757⟩,⟨⟨Z760,Z3858,Z760,Z760⟩,Z1502,(R Z2271 u100 100),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3104 u116 116) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),Z3900,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,Z2331⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3975,Z1019,Z1019⟩,(R (R Z1687 u105 105) u113 113),Z2439⟩,⟨⟨Z501,Z3581,Z501,Z501⟩,⟨Z1194,Z4050,Z1194,Z1194⟩,(R u6 Z1921 6),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3746,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1410 91),Z4134,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2126,Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3186 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3919,Z873,Z873⟩,(R u91 Z1566 91),Z2356⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1742 u100 100),Z2473⟩,⟨⟨Z548,Z3614,Z548,Z548⟩,⟨Z1270,Z4081,Z1270,Z1270⟩,(R u7 Z1965 7),(R u52 Z2661 52)⟩,⟨⟨(R u7 Z694 7),Z3780,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1431,Z4153,Z1431,Z1431⟩,Z2170,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z161,Z3304,Z161,Z161⟩,⟨(R Z922 u27 27),Z3935,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1615,Z2380⟩,⟨⟨(R u65 Z405 65),Z3454,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4011,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,(R u57 Z2499 57)⟩,⟨⟨Z577,Z3653,Z577,Z577⟩,⟨(R (R Z1319 u89 89) u122 122),Z4098,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2713⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R (R Z2222 u105 105) u123 123),(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3321,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z967 52),Z3957,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1637,(R u63 Z2401 63)⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z618,Z3712,Z618,Z618⟩,⟨Z1389,Z4116,Z1389,Z1389⟩,Z2051,Z2761⟩,⟨⟨Z769,Z3862,Z769,Z769⟩,Z1510,Z2276,(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3148 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2335⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3981,Z1031,Z1031⟩,Z1701,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z507,Z3589,Z507,Z507⟩,⟨Z1202,Z4054,Z1202,Z1202⟩,(R u70 Z1935 70),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z667 70),Z3757,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1414,Z4138,Z1414,Z1414⟩,(R (R Z2141 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3199,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3923,Z880,Z880⟩,Z1587,Z2360⟩,⟨⟨Z368,Z3428,Z368,Z368⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2478⟩,⟨⟨(R Z552 u44 44),Z3619,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1286,Z4085,Z1286,Z1286⟩,(R u7 Z1974 7),(R u52 Z2665 52)⟩,⟨⟨(R u7 Z701 7),Z3799,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1450 u61 61),Z4158,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2193 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3308,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z929 91),Z3942,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1620,(R u63 Z2385 63)⟩,⟨⟨Z425,Z3472,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4018,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,(R u57 Z2506 57)⟩,⟨⟨Z587,Z3661,Z587,Z587⟩,⟨(R u91 Z1354 91),(R Z4103 u100 100),(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2011,(R Z2725 u61 61)⟩,⟨⟨Z739,Z3830,Z739,Z739⟩,Z1491,Z2255,(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3325,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3961,Z979,Z979⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨(R u71 Z1156 71),(R Z4036 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3718,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1393,Z4120,Z1393,Z1393⟩,(R u57 Z2067 57),Z2768⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,Z1514,Z2283,(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3911,Z845,Z845⟩,(R u63 Z1544 63),Z2340⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3987,Z1043,Z1043⟩,Z1715,Z2462⟩,⟨⟨(R u91 Z516 91),Z3596,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1212,Z4058,Z1212,Z1212⟩,(R u70 Z1946 70),(R u52 Z2653 52)⟩,⟨⟨(R u70 Z674 70),Z3762,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,Z4143,Z1418,Z1418⟩,Z2156,Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3927,Z889,Z889⟩,Z1593,Z2367⟩,⟨⟨(R u1 Z377 1),Z3436,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2484⟩,⟨⟨Z557,Z3632,Z557,Z557⟩,⟨(R Z1294 u58 58),(R Z4090 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1979,Z2700⟩,⟨⟨Z709,Z3806,Z709,Z709⟩,⟨(R Z1454 u61 61),Z4163,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2201,Z2839⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3312 u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3946,Z937,Z937⟩,Z1625,(R u63 Z2390 63)⟩,⟨⟨Z437,Z3489,Z437,Z437⟩,⟨(R u7 Z1126 7),Z4022,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,Z2547⟩,⟨⟨(R Z601 u5 5),Z3683,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z4107 u100 100),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,Z2022,Z2753⟩,⟨⟨Z751,Z3839,Z751,Z751⟩,Z1496,Z2262,Z2888⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3333,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z999 u116 116),Z3967,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨Z469,Z3546,Z469,Z469⟩,⟨Z1174,Z4040,Z1174,Z1174⟩,(R Z1902 u69 69),(R u52 Z2598 52)⟩,⟨⟨(R u6 Z638 6),Z3724,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1402 91),Z4125,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u57 Z2076 57),Z2779⟩,⟨⟨Z787,Z3876,Z787,Z787⟩,Z1519,(R Z2299 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3895,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R Z2324 u105 105)⟩,⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3972,Z1004,Z1004⟩,(R u65 Z1670 65),(R Z2434 u127 127)⟩,⟨⟨Z481,Z3568,Z481,Z481⟩,⟨Z1186,Z4045,Z1186,Z1186⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨(R u6 Z648 6),Z3741,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1407 91),Z4130,(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2086,Z2785⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3182 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,(R Z3916 u100 100),Z863,Z863⟩,Z1562,Z2346⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3413,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,(R Z3992 u100 100),Z1057,Z1057⟩,Z1727,Z2469⟩,⟨⟨Z532,Z3610,Z532,Z532⟩,⟨(R u57 Z1234 57),(R Z4078 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1952,(R u52 Z2658 52)⟩,⟨⟨Z686,Z3773,Z686,Z686⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,(R (R Z2167 u105 105) u122 122),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3301,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3932,Z897,Z897⟩,(R Z1611 u64 64),Z2374⟩,⟨⟨Z391,Z3445,Z391,Z391⟩,⟨(R u70 Z1099 70),Z4008,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1772,(R u57 Z2493 57)⟩,⟨⟨Z574,Z3645,Z574,Z574⟩,⟨Z1312,Z4095,Z1312,Z1312⟩,(R u71 Z1997 71),Z2707⟩,⟨⟨(R u71 Z723 71),Z3820,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,(R (R Z2219 u105 105) u123 123),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3318,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u52 Z958 52),Z3954,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1634,(R u63 Z2396 63)⟩,⟨⟨Z448,Z3501,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4027,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,(R u52 Z2557 52)⟩,⟨⟨Z610,Z3707,Z610,Z610⟩,⟨Z1386,Z4113,Z1386,Z1386⟩,Z2035,Z2758⟩,⟨⟨Z761,Z3859,Z761,Z761⟩,Z1506,(R Z2273 u100 100),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z808 1),Z3902,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2332⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3976,Z1022,Z1022⟩,Z1693,Z2444⟩,⟨⟨(R u91 Z503 91),Z3582,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1196,(R Z4051 u100 100),Z1196,Z1196⟩,(R u6 Z1923 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z656,Z3749,Z656,Z656⟩,⟨(R u91 Z1411 91),Z4135,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2135,Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z3187 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3920,Z875,Z875⟩,(R u91 Z1571 91),Z2357⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u100 100),Z2474⟩,⟨⟨(R Z549 u44 44),Z3615,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1272,Z4082,Z1272,Z1272⟩,(R u7 Z1967 7),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z695 7),Z3786,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1434,Z4154,Z1434,Z1434⟩,Z2181,(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z163,Z3305,Z163,Z163⟩,⟨(R Z924 u27 27),Z3936,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1616,Z2381⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3467,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z4012,Z1105,Z1105⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨Z578,Z3654,Z578,Z578⟩,⟨(R (R Z1320 u89 89) u122 122),Z4099,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2003 71),Z2719⟩,⟨⟨(R u71 Z730 71),Z3827,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2250,Z2862⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3322,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u52 Z969 52),Z3958,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1638,Z2404⟩,⟨⟨Z454,Z3514,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1875 u5 5),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z619,Z3713,Z619,Z619⟩,⟨Z1390,Z4117,Z1390,Z1390⟩,(R Z2059 u100 100),Z2762⟩,⟨⟨Z771,Z3863,Z771,Z771⟩,Z1511,Z2278,(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,Z2336⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,Z1704,(R Z2459 u64 64)⟩,⟨⟨(R u91 Z510 91),Z3591,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1204,Z4055,Z1204,Z1204⟩,(R u70 Z1938 70),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z668 70),Z3758,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4140,Z1415,Z1415⟩,(R Z2142 u58 58),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3924,Z882,Z882⟩,Z1588,Z2361⟩,⟨⟨(R u1 Z370 1),Z3432,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2479⟩,⟨⟨(R Z553 u44 44),Z3620,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1291 u58 58),Z4086,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),(R u52 Z2666 52)⟩,⟨⟨(R u7 Z703 7),Z3801,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1451 u61 61),Z4159,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2194 u44 44) u59 59),Z2835⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3309,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3943,Z931,Z931⟩,Z1621,Z2387⟩,⟨⟨Z431,Z3477,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4019,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1802 52),Z2511⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,⟨(R u91 Z1356 91),(R Z4104 u100 100),(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2016,(R Z2726 u61 61)⟩,⟨⟨Z745,Z3833,Z745,Z745⟩,Z1492,Z2256,Z2869⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3962,Z980,Z980⟩,(R u1 Z1647 1),Z2413⟩,⟨⟨Z463,Z3522,Z463,Z463⟩,⟨Z1158,Z4037,Z1158,Z1158⟩,Z1890,Z2594⟩,⟨⟨(R Z630 u69 69),Z3719,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1394,Z4121,Z1394,Z1394⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨Z781,Z3873,Z781,Z781⟩,Z1516,Z2287,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3912,Z847,Z847⟩,(R u63 Z1549 63),Z2341⟩,⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2463⟩,⟨⟨(R u91 Z519 91),Z3598,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1213,Z4059,Z1213,Z1213⟩,(R u70 Z1947 70),(R u52 Z2654 52)⟩,⟨⟨(R u70 Z676 70),Z3763,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4144,Z1419,Z1419⟩,Z2158,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3928,Z892,Z892⟩,Z1595,Z2368⟩,⟨⟨(R u1 Z379 1),Z3437,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,Z2485⟩,⟨⟨Z560,Z3633,Z560,Z560⟩,⟨(R Z1295 u58 58),Z4091,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2701⟩,⟨⟨(R u71 Z714 71),Z3809,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u125 Z1458 125),Z4165,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2203,Z2844⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3313 u127 127),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z939 91),Z3947,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1627,(R u63 Z2392 63)⟩,⟨⟨Z440,Z3491,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4023,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),Z2548⟩,⟨⟨(R Z602 u5 5),Z3689,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z4108 u100 100),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,Z2025,Z2754⟩,⟨⟨Z752,Z3840,Z752,Z752⟩,Z1497,Z2265,Z2889⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3335,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1000 u116 116),Z3968,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1655 1),(R Z2429 u127 127)⟩,⟨⟨Z472,Z3550,Z472,Z472⟩,⟨Z1176,Z4041,Z1176,Z1176⟩,Z1905,(R u52 Z2600 52)⟩,⟨⟨(R u6 Z641 6),Z3733,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1403 91),Z4126,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u57 Z2078 57),Z2780⟩,⟨⟨Z789,Z3877,Z789,Z789⟩,Z1520,(R Z2300 u61 61),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3101 u122 122) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3896,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1528,Z2329⟩,⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1009,Z3973,Z1009,Z1009⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨(R Z495 u27 27),Z3569,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1187,Z4046,Z1187,Z1187⟩,(R u6 Z1918 6),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3742,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1408 91),Z4132,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2117,Z2786⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3183 u58 58) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3917,Z866,Z866⟩,Z1563,Z2348⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3415,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z3993,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,Z2470⟩,⟨⟨Z533,Z3611,Z533,Z533⟩,⟨(R u57 Z1235 57),Z4079,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R u52 Z2659 52)⟩,⟨⟨(R u7 Z688 7),Z3774,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1429,Z4150,Z1429,Z1429⟩,(R (R Z2168 u105 105) u122 122),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3302,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3933,Z898,Z898⟩,(R Z1612 u64 64),Z2377⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4009,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,(R u57 Z2496 57)⟩,⟨⟨Z575,Z3651,Z575,Z575⟩,⟨(R (R Z1317 u89 89) u122 122),Z4096,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2710⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,(R (R Z2220 u105 105) u123 123),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3319,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z964 52),(R Z3955 u100 100),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1635,(R u63 Z2398 63)⟩,⟨⟨Z450,Z3503,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4028,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨Z612,Z3708,Z612,Z612⟩,⟨Z1387,Z4114,Z1387,Z1387⟩,Z2039,Z2759⟩,⟨⟨Z763,Z3860,Z763,Z763⟩,Z1508,(R Z2274 u100 100),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3903,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,Z2333⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3979,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1695,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z504,Z3583,Z504,Z504⟩,⟨Z1198,Z4052,Z1198,Z1198⟩,(R u6 Z1924 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3754,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1412,Z4136,Z1412,Z1412⟩,(R (R Z2138 u44 44) u58 58),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3921,Z876,Z876⟩,(R u91 Z1572 91),Z2358⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2475⟩,⟨⟨(R Z550 u44 44),Z3616,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1275,Z4083,Z1275,Z1275⟩,(R u7 Z1968 7),(R u52 Z2663 52)⟩,⟨⟨(R u7 Z697 7),Z3787,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1440,Z4155,Z1440,Z1440⟩,Z2183,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3306,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z926 91),Z3939,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1617,Z2382⟩,⟨⟨Z421,Z3469,Z421,Z421⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,(R Z1794 u100 100),(R u57 Z2503 57)⟩,⟨⟨Z579,Z3656,Z579,Z579⟩,⟨(R Z1321 u122 122),Z4100,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3828,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2252,Z2863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3959,Z972,Z972⟩,Z1639,Z2409⟩,⟨⟨Z457,Z3517,Z457,Z457⟩,⟨(R u71 Z1153 71),Z4034,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z622,Z3715,Z622,Z622⟩,⟨Z1391,Z4118,Z1391,Z1391⟩,(R Z2060 u100 100),Z2764⟩,⟨⟨Z772,Z3864,Z772,Z772⟩,Z1512,Z2280,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1538 63),Z2337⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,Z1707,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3593,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1207,Z4056,Z1207,Z1207⟩,(R u70 Z1941 70),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z670 70),Z3759,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4141,Z1416,Z1416⟩,(R (R Z2143 u44 44) u58 58),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3925,Z884,Z884⟩,Z1589,Z2362⟩,⟨⟨(R u1 Z373 1),Z3433,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2482⟩,⟨⟨Z554,Z3625,Z554,Z554⟩,⟨(R Z1292 u58 58),Z4087,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),(R u52 Z2667 52)⟩,⟨⟨(R u7 Z704 7),Z3803,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1452 u61 61),Z4160,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2195 u44 44) u59 59),Z2836⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3310,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z933 91),Z3944,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1622,(R u63 Z2388 63)⟩,⟨⟨Z433,Z3483,Z433,Z433⟩,⟨(R u7 Z1122 7),(R Z4020 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1805 52),Z2541⟩,⟨⟨Z596,Z3666,Z596,Z596⟩,⟨(R u91 Z1365 91),(R Z4105 u100 100),(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2017,(R u125 Z2728 125)⟩,⟨⟨Z746,Z3835,Z746,Z746⟩,Z1493,Z2259,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z3963,Z988,Z988⟩,(R u1 Z1649 1),Z2415⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨Z1163,Z4038,Z1163,Z1163⟩,(R Z1900 u69 69),(R u52 Z2595 52)⟩,⟨⟨Z633,Z3721,Z633,Z633⟩,⟨Z1395,Z4123,Z1395,Z1395⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨Z784,Z3874,Z784,Z784⟩,Z1517,Z2289,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3913,Z854,Z854⟩,(R u63 Z1550 63),Z2342⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3390,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z3989,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1718,Z2464⟩,⟨⟨Z522,Z3602,Z522,Z522⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1949 70),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z677 70),Z3767,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1420,Z4145,Z1420,Z1420⟩,Z2161,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3929,Z894,Z894⟩,Z1601,Z2369⟩,⟨⟨(R u1 Z382 1),Z3439,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z4005,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,Z2486⟩,⟨⟨Z565,Z3635,Z565,Z565⟩,⟨Z1306,Z4092,Z1306,Z1306⟩,(R u71 Z1991 71),Z2703⟩,⟨⟨(R u71 Z717 71),Z3811,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1475 u89 89),Z2205,Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3314 u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z3948,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1628,Z2393⟩,⟨⟨Z442,Z3495,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4024,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2551⟩,⟨⟨(R Z606 u5 5),Z3696,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z4109 u100 100),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2028,Z2755⟩,⟨⟨Z755,Z3841,Z755,Z755⟩,Z1499,Z2268,Z2893⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3337,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1001 u116 116),Z3969,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1656 1),(R Z2431 u127 127)⟩,⟨⟨Z473,Z3563,Z473,Z473⟩,⟨Z1178,Z4042,Z1178,Z1178⟩,(R u6 Z1909 6),(R u52 Z2601 52)⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1404 91),Z4127,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u57 Z2080 57),Z2782⟩,⟨⟨Z790,Z3878,Z790,Z790⟩,Z1522,(R Z2301 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3899,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,Z2330⟩,⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,(R u65 Z1679 65),Z2437⟩,⟨⟨(R Z500 u27 27),Z3570,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1193,Z4049,Z1193,Z1193⟩,(R u6 Z1920 6),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3743,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1409 91),Z4133,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2124,Z2790⟩⟩,⟨⟨⟨Z35,(R (R Z3184 u58 58) u64 64),Z35,Z35⟩,⟨Z868,Z3918,Z868,Z868⟩,(R u91 Z1565 91),Z2351⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3417,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1741 u100 100),Z2472⟩,⟨⟨Z538,Z3613,Z538,Z538⟩,⟨Z1269,Z4080,Z1269,Z1269⟩,(R u7 Z1962 7),(R u52 Z2660 52)⟩,⟨⟨(R u7 Z691 7),Z3778,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1430,Z4151,Z1430,Z1430⟩,(R Z2169 u122 122),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3303,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z3934,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1613 u64 64),Z2379⟩,⟨⟨(R u65 Z399 65),Z3452,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨Z576,Z3652,Z576,Z576⟩,⟨(R (R Z1318 u89 89) u122 122),Z4097,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2712⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R Z2221 u123 123),Z2859⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3320,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z966 52),(R Z3956 u100 100),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1636,(R u63 Z2399 63)⟩,⟨⟨Z451,Z3509,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4029,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,Z2586⟩,⟨⟨Z613,Z3710,Z613,Z613⟩,⟨Z1388,Z4115,Z1388,Z1388⟩,Z2045,Z2760⟩,⟨⟨Z766,Z3861,Z766,Z766⟩,Z1509,(R Z2275 u100 100),(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3904,Z814,Z814⟩,Z1533,Z2334⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3980,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1698,(R Z2457 u44 44)⟩,⟨⟨(R u91 Z506 91),Z3585,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1200,Z4053,Z1200,Z1200⟩,(R u6 Z1925 6),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z664 70),Z3756,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1413,Z4137,Z1413,Z1413⟩,(R (R Z2140 u44 44) u58 58),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3198,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3922,Z878,Z878⟩,(R Z1584 u127 127),Z2359⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1747,Z2476⟩,⟨⟨(R Z551 u44 44),Z3617,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1281,Z4084,Z1281,Z1281⟩,(R u7 Z1971 7),(R u52 Z2664 52)⟩,⟨⟨(R u7 Z700 7),Z3789,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1442,Z4156,Z1442,Z1442⟩,(R (R Z2191 u44 44) u59 59),Z2829⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3307,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z928,Z3940,Z928,Z928⟩,Z1619,Z2383⟩,⟨⟨Z424,Z3470,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4016,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1795 u100 100),(R u57 Z2505 57)⟩,⟨⟨Z580,Z3660,Z580,Z580⟩,⟨(R u91 Z1353 91),(R Z4102 u100 100),(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2005,(R Z2722 u61 61)⟩,⟨⟨Z735,Z3829,Z735,Z735⟩,Z1490,Z2253,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3324,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3960,Z978,Z978⟩,Z1640,Z2410⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4035,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3716,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1392,Z4119,Z1392,Z1392⟩,(R Z2063 u100 100),Z2767⟩,⟨⟨Z775,Z3866,Z775,Z775⟩,Z1513,Z2281,(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u125 Z3155 125) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3908,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1543 63),Z2339⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,Z1710,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z513,Z3595,Z513,Z513⟩,⟨Z1210,Z4057,Z1210,Z1210⟩,(R u70 Z1944 70),(R u52 Z2652 52)⟩,⟨⟨(R u70 Z673 70),Z3760,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,Z4142,Z1417,Z1417⟩,Z2154,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3926,Z886,Z886⟩,Z1590,Z2366⟩,⟨⟨(R u1 Z376 1),Z3434,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2483⟩,⟨⟨Z556,Z3627,Z556,Z556⟩,⟨(R Z1293 u58 58),Z4088,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),(R u52 Z2668 52)⟩,⟨⟨(R u7 Z706 7),Z3805,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1453 u61 61),Z4162,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2196 u59 59),Z2838⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3311 u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z935 91),Z3945,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1624,Z2389⟩,⟨⟨Z434,Z3488,Z434,Z434⟩,⟨(R u7 Z1124 7),Z4021,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u52 Z1811 52),(R u52 Z2544 52)⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z4106 u100 100),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z2019,(R Z2749 u113 113)⟩,⟨⟨Z749,Z3837,Z749,Z749⟩,Z1494,Z2261,Z2887⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3331,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3965,Z998,Z998⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨Z468,Z3545,Z468,Z468⟩,⟨Z1168,Z4039,Z1168,Z1168⟩,(R Z1901 u69 69),(R u52 Z2597 52)⟩,⟨⟨(R u6 Z635 6),Z3722,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1400 u27 27),Z4124,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u57 Z2074 57),Z2776⟩,⟨⟨Z786,Z3875,Z786,Z786⟩,Z1518,(R Z2297 u61 61),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3914,Z856,Z856⟩,(R Z1555 u27 27),Z2343⟩,⟨⟨Z315,Z3408,Z315,Z315⟩,⟨(R Z1054 u69 69),Z3990,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,Z2465⟩,⟨⟨Z527,Z3606,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1950 70),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z679 70),Z3769,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4147,Z1421,Z1421⟩,(R (R Z2164 u105 105) u122 122),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3930,Z895,Z895⟩,(R Z1609 u64 64),Z2371⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1768,Z2487⟩,⟨⟨Z568,Z3641,Z568,Z568⟩,⟨Z1307,Z4093,Z1307,Z1307⟩,(R u71 Z1993 71),Z2704⟩,⟨⟨(R u71 Z720 71),Z3816,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2214,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3315 u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3951,Z947,Z947⟩,Z1629,(R u63 Z2394 63)⟩,⟨⟨Z443,Z3498,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4025,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1857,(R u52 Z2553 52)⟩,⟨⟨Z607,Z3701,Z607,Z607⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z4110 u100 100),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,Z2033,Z2756⟩,⟨⟨Z758,Z3854,Z758,Z758⟩,Z1500,(R Z2270 u100 100),Z2894⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3339,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1002 u116 116),Z3970,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1659 1),(R Z2432 u127 127)⟩,⟨⟨Z474,Z3564,Z474,Z474⟩,⟨Z1181,Z4043,Z1181,Z1181⟩,(R u6 Z1912 6),Z2606⟩,⟨⟨(R u6 Z644 6),Z3737,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1405 91),Z4128,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u57 Z2081 57),Z2783⟩,⟨⟨Z791,Z3879,Z791,Z791⟩,Z1523,(R Z2302 u61 61),Z3097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470043 ok2470043)
