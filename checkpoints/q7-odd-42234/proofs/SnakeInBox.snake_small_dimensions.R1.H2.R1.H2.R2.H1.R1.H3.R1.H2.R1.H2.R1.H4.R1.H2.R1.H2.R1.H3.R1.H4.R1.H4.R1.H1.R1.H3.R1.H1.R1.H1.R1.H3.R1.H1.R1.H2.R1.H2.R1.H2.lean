import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 8560118009301034123428) (lf 117661971955796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532530700077023300) (lf 13208364209366475784230)) (node (node (lf 3422740499) (lf 3490145) (lf 3422740499) (lf 3422740499)) (lf 3557187619) (lf 53331750395977) (lf 7315742765)) (node (node (lf 1269787) (lf 14227767301) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 136903762026649) (lf 17249018089)) (node (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (lf 11806195463340117327904) (lf 12913153249393756520526) (lf 3244303))) (node (node (node (lf 172037) (lf 3424579) (lf 172037) (lf 172037)) (node (lf 102266125508770) (lf 139652339056726) (lf 102266125508770) (lf 102266125508770)) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 83418980732527781374738436) (lf 3391851) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363446580124630417428) (lf 5839151123) (lf 61030076833839)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 12765561280206010400794) (lf 208914457788476)) (node (node (lf 55528357437477) (lf 136350717116456) (lf 55528357437477) (lf 55528357437477)) (lf 13356277955) (lf 1585320401457348640) (lf 3490073))) (node (node (node (lf 92369178402948) (lf 3195211) (lf 92369178402948) (lf 92369178402948)) (node (lf 11879686315) (lf 16107995236) (lf 11879686315) (lf 11879686315)) (lf 5436448843) (lf 132506789388489)) (node (node (lf 10256777044238822162438) (lf 3449251) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 101167352037526) (lf 14295802005) (lf 141303419363561)) (node (node (lf 10805813397) (lf 15435874311) (lf 10805813397) (lf 10805813397)) (lf 499757) (lf 6241869909) (lf 141304358969585)) (node (node (lf 30239321546787) (lf 109963377180726) (lf 30239321546787) (lf 30239321546787)) (lf 117111478853827) (lf 9445746396616225063072) (lf 3162407))) (node (node (node (lf 112161730035844) (lf 3408215) (lf 112161730035844) (lf 112161730035844)) (lf 4228243499) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 10330428900450345598996) (lf 3539327) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8120639541) (lf 122060220711062) (lf 811059)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 121510733455517) (lf 3416479)) (node (node (lf 126456052375714) (lf 125356808634426) (lf 126456052375714) (lf 126456052375714)) (lf 56630687948871) (lf 59930162274341) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 8560118009301034107016) (lf 126458065109076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 114912455614661) (lf 130857454854342)) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 1270046982634954770) (lf 14630469637) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1531963) (lf 136903761928345) (lf 16712016057)) (node (node (lf 6644129827) (lf 98967321215016) (lf 6644129827) (lf 6644129827)) (lf 1441185969377509408) (lf 15101321435) (lf 3178773))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (lf 58829979639883) (lf 13282196222757233557544)) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 1744981) (lf 69826438291503)) (node (node (lf 6241361947) (lf 139271) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 121510733373595) (lf 210015244632126)) (node (node (lf 88255274378863047984037892) (lf 109963242962996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 123710025179345) (lf 3244315))) (node (node (node (lf 368657) (lf 3178833) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 16108011622) (lf 11879686309) (lf 11879686309)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 12282175639) (lf 3391869) (lf 12282175639) (lf 12282175639)) (lf 3825655861) (lf 52232641372183) (lf 141303419347177)) (node (node (lf 14832607389) (lf 17046683655) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 53332555767885) (lf 141304291852512)) (node (node (lf 56628540153895) (lf 123157516910646) (lf 56628540153895) (lf 56628540153895)) (lf 7822338331541218279556) (lf 6778806307) (lf 3375401))) (node (node (node (lf 647215) (lf 3539287) (lf 647215) (lf 647215)) (lf 7449600047) (lf 5436465227) (lf 130307900137643)) (node (node (lf 101715094462613) (lf 10200743941) (lf 101715094462613) (lf 101715094462613)) (lf 3825541145) (lf 119311441764505) (lf 2040021)) (node (node (lf 6509830169) (lf 17046683665) (lf 6509830169) (lf 6509830169)) (lf 11732696719070832541742) (lf 1008927826794610844) (lf 3547567)) (node (node (lf 89464347826477860678582308) (lf 136351925076026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007083520195) (lf 13134568224772871192612) (lf 3195187)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (lf 128107132035269) (lf 130857387475110)) (node (node (lf 46730922074131) (lf 3359079) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 131955422757064) (lf 132507057823917)) (node (node (lf 12550643867) (lf 15301640197) (lf 12550643867) (lf 12550643867)) (lf 34638576115739) (lf 1794139) (lf 141303956054201)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 140202699612375) (lf 3162391))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 7315234859) (lf 125359358771296) (lf 7315234859) (lf 7315234859)) (lf 12175328519692063703115) (lf 128108608659625)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579666835947558) (lf 1531274456545771540) (lf 140203907735783)) (node (node (lf 4093878293) (lf 12214255623) (lf 4093878293) (lf 4093878293)) (lf 33539064504365) (lf 122060556427418) (lf 141304358887615)) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 55530505150531) (lf 141302345474265) (lf 3522845))) (node (node (node (lf 630829) (lf 3227987) (lf 630829) (lf 630829)) (node (lf 15906218149) (lf 136355146301546) (lf 15906218149) (lf 15906218149)) (lf 7315628109) (lf 1925227)) (node (node (lf 14429642899) (lf 3506557) (lf 14429642899) (lf 14429642899)) (lf 3825655849) (lf 1540278906820018198) (lf 141303419117745)) (node (node (lf 1826977) (lf 12214255633) (lf 1826977) (lf 1826977)) (lf 103916332482716) (lf 6510321693) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 16107618358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412670172896167501956) (lf 7181459523) (lf 3522857))) (node (node (node (lf 401425) (lf 3490139) (lf 401425) (lf 401425)) (lf 3288703017) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 101715094446217) (lf 12080021509) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974297) (lf 136903762043081) (lf 1745077)) (node (node (lf 15100813465) (lf 102264782405656) (lf 15100813465) (lf 15100813465)) (lf 17114325175) (lf 69825498701915) (lf 3178765)) (node (node (lf 97318121824421) (lf 119860189937736) (lf 97318121824421) (lf 97318121824421)) (lf 126457260597442) (lf 1062977070777794724) (lf 3424565)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 10994736881380318609451) (lf 126458199326806) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7969930299079227113608) (lf 57731273498665)) (node (node (lf 46731190542357) (lf 3506535) (lf 46731190542357) (lf 46731190542357)) (lf 33538930286629) (lf 5704933443) (lf 1080994217999302828)) (node (node (lf 12550627475) (lf 15704342533) (lf 12550627475) (lf 12550627475)) (lf 11584825526706189451290) (lf 51133398212635) (lf 25502253148)) (node (node (lf 55528088969251) (lf 125355600674856) (lf 55528088969251) (lf 55528088969251)) (lf 5570617411) (lf 1843297) (lf 3326231))) (node (node (node (lf 79790579942186610048679940) (lf 3457353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009381) (lf 136354475212896) (lf 4094009381) (lf 4094009381)) (lf 129207314768067) (lf 136904835915977)) (node (node (lf 47832447000599) (lf 3473779) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 14832836821) (lf 139654084813030)) (node (node (lf 10805813403) (lf 14362001415) (lf 10805813403) (lf 10805813403)) (lf 4094124061) (lf 53332555817045) (lf 140754603065534)) (node (node (lf 8412526037914533249156) (lf 16107601972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55531042054213) (lf 8302034753247350751392) (lf 3359011))) (node (node (node (lf 1679493) (lf 3473749) (lf 1679493) (lf 1679493)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (lf 15906480331) (lf 59930565173323)) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 1564823) (lf 14362001425) (lf 1564823) (lf 1564823)) (lf 4228341807) (lf 123709890978005) (lf 3260675)) (node (node (lf 127005875314855) (lf 116560715481146) (lf 127005875314855) (lf 127005875314855)) (lf 47834058006599) (lf 59930162520133) (lf 3260715))) (node (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (lf 16107577516) (lf 7449731143) (lf 7315742821)) (node (node (lf 7969822190145161576596) (lf 12482723845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 136904298930389) (lf 8121024568)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 4228325409) (lf 52232909938767) (lf 3293453)) (node (node (lf 128105521160359) (lf 128656283091016) (lf 128105521160359) (lf 128105521160359)) (lf 57729259987013) (lf 61029808365607) (lf 3359031))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 8560081976655523119240) (lf 119860995244116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532526851584983048) (lf 131407277777063)) (node (node (lf 3422773267) (lf 3514795) (lf 3422773267) (lf 3422773267)) (lf 3557187603) (lf 12396576851988690042896) (lf 7315693645)) (node (node (lf 50029725442067) (lf 14228168788) (lf 50029725442067) (lf 50029725442067)) (lf 1116994424628740264) (lf 136904298930377) (lf 17249018073)) (node (node (lf 3422871587) (lf 16107372568) (lf 3422871587) (lf 3422871587)) (lf 1441185969646010416) (lf 12913288357932669026382) (lf 3260687))) (node (node (node (lf 303109) (lf 3457347) (lf 303109) (lf 303109)) (node (lf 128654404575394) (lf 123159932829786) (lf 128654404575394) (lf 128654404575394)) (lf 1663051) (lf 66527500738601)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (lf 11363464594523139899412) (lf 6107586627) (lf 69826438324303)) (node (node (lf 2214830107) (lf 16644087928) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 2089087)) (node (node (lf 55528894308389) (lf 139649252048936) (lf 55528894308389) (lf 55528894308389)) (lf 13624713411) (lf 12986944728738600452128) (lf 3522841))) (node (node (node (lf 109961364447364) (lf 3244363) (lf 109961364447364) (lf 109961364447364)) (node (lf 11611234469) (lf 136354743648356) (lf 11611234469) (lf 11611234469)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (lf 855785096552431766) (lf 990910679573102740) (lf 132507192074449)) (node (node (lf 14832378013) (lf 15704342535) (lf 14832378013) (lf 14832378013)) (lf 499741) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 56627600613411) (lf 116560447045686) (lf 56627600613411) (lf 56627600613411)) (lf 125907571876035) (lf 6913040483) (lf 3211559))) (node (node (node (lf 385041) (lf 3424599) (lf 385041) (lf 385041)) (lf 7449468971) (lf 15906480325) (lf 13355929156955920744490)) (node (node (lf 10330428896601853558792) (lf 57349) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638497305) (lf 123709622509781) (lf 679987)) (node (node (lf 2214830105) (lf 15704342545) (lf 2214830105) (lf 2214830105)) (lf 69823216705591) (lf 123709890928845) (lf 3449251)) (node (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 98530627489893313900199942) (lf 13134568226422340206660) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 128657088397396) (lf 1400875) (lf 1400875)) (lf 119310502125765) (lf 130857454854310)) (node (node (lf 84672462880915) (lf 3457381) (lf 84672462880915) (lf 84672462880915)) (lf 3959840803) (lf 132506252353741) (lf 132507057873101)) (node (node (lf 1270064574820999186) (lf 14630821978) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 34638710399027) (lf 9150593986187843240088) (lf 16711884985)) (node (node (lf 87650737709102135901454371) (lf 100066832859176) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441184869865881632) (lf 140202833862871) (lf 3195157))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 3288703019) (lf 16107913306) (lf 3288703019) (lf 3288703019)) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 117108525670547) (lf 3342701) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 51132995624981) (lf 13503516619794991923246)) (node (node (lf 2214830101) (lf 10200743943) (lf 2214830101) (lf 2214830101)) (lf 4094124085) (lf 122610245001371) (lf 210015244501054)) (node (node (lf 95119098552483) (lf 116560312827956) (lf 95119098552483) (lf 95119098552483)) (lf 46734143692867) (lf 141302345490649) (lf 3277083))) (node (node (node (lf 630801) (lf 3211601) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 136354877866086) (lf 12685025453) (lf 12685025453)) (lf 7315529805) (lf 132506789159081)) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (lf 31339772813353) (lf 1540282755446358086) (lf 132507057856721)) (node (node (lf 1319067) (lf 10200743953) (lf 1319067) (lf 1319067)) (lf 103916399665309) (lf 6510321749) (lf 141304291786976)) (node (node (lf 56628003266595) (lf 125356540198966) (lf 56628003266595) (lf 56628003266595)) (lf 8412634141899923931268) (lf 7181492323) (lf 3408169))) (node (node (node (lf 1216014783430656006) (lf 3359067) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 1450033) (lf 5436465223) (lf 131407411765419)) (node (node (lf 119307817394327) (lf 10201636888) (lf 119307817394327) (lf 119307817394327)) (lf 8120639529) (lf 123709622509769) (lf 2039989)) (node (node (lf 10625756950164750401552) (lf 92369177608216) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 12819325111) (lf 1826911) (lf 3383707)) (node (node (lf 89464347826474012186542088) (lf 139650460008506) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023060679) (lf 13134568226422339960868) (lf 3227955)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 58827831861283) (lf 119861129461846) (lf 58827831861283) (lf 58827831861283)) (lf 114912455598217) (lf 1908841)) (node (node (lf 29139004465171) (lf 3408231) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834789) (lf 131956429430988) (lf 1080994218402152652)) (node (node (lf 14698127515) (lf 15301910628) (lf 14698127515) (lf 14698127515)) (lf 11584834534455804051498) (lf 52233044189267) (lf 136904835801273)) (node (node (lf 93469629776035) (lf 117659019165736) (lf 93469629776035) (lf 93469629776035)) (lf 5570601027) (lf 14967070935) (lf 3211543))) (node (node (node (lf 319495) (lf 3375433) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 120410282221763) (lf 136905372803303)) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437260579666835947542) (lf 1531270608053633044) (lf 140203773485287)) (node (node (lf 6241361941) (lf 12482723847) (lf 6241361941) (lf 6241361941)) (lf 33539064504349) (lf 120960977551514) (lf 141304358756543)) (node (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 123709890961569) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 3375445) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906349229) (lf 139653681234026) (lf 15906349229) (lf 15906349229)) (lf 14027432139) (lf 61030211084387)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 3825655833) (lf 1540282755446259734) (lf 9445818464107210014928)) (node (node (lf 1269911) (lf 12482723857) (lf 1269911) (lf 1269911)) (lf 103915929829532) (lf 6241820749) (lf 3195139)) (node (node (lf 88859811084653856798556166) (lf 136351656640566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630279) (lf 7181459491) (lf 3162411))) (node (node (node (lf 663569) (lf 3277149) (lf 663569) (lf 663569)) (lf 11215841098488869093392) (lf 6375989323) (lf 129758144315562)) (node (node (lf 101715631349897) (lf 12080685108) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297269) (lf 119311441666201) (lf 136354744402100)) (node (node (lf 123705863938201) (lf 109961363914776) (lf 123705863938201) (lf 123705863938201)) (lf 139650796044470) (lf 53332690001999) (lf 3195149)) (node (node (lf 101716168335525) (lf 123158724870216) (lf 101716168335525) (lf 101716168335525)) (lf 126458200121538) (lf 1892455) (lf 3473717)))) (node (node (node (node (lf 106663500726404) (lf 3547567) (lf 106663500726404) (lf 106663500726404)) (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (lf 8560226109437932765320) (lf 66527500755017)) (node (node (lf 46732801155093) (lf 3539303) (lf 46732801155093) (lf 46732801155093)) (lf 33538930286613) (lf 5704933395) (lf 1957999)) (node (node (lf 14698111123) (lf 15704563818) (lf 14698111123) (lf 14698111123)) (lf 11584834533905444192282) (lf 52232909905995) (lf 25502253116)) (node (node (lf 55528357404707) (lf 126455112319016) (lf 55528357404707) (lf 55528357404707)) (lf 6644359235) (lf 53332690051105) (lf 3375385))) (node (node (node (lf 79791760533807327459983364) (lf 3490121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234853) (lf 139653010145376) (lf 7315234853) (lf 7315234853)) (lf 119860459299010) (lf 136904835915945)) (node (node (lf 47832446984211) (lf 3506547) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 14832804037) (lf 139654017663206)) (node (node (lf 10537361557) (lf 14630469639) (lf 10537361557) (lf 10537361557)) (lf 4094074925) (lf 6510321755) (lf 140754602934462)) (node (node (lf 8412526040113556504708) (lf 136351522422836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042086981) (lf 9445746397716005191840) (lf 3178789))) (node (node (node (lf 1417373) (lf 3490133) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 14027432133) (lf 59930565173291)) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136281) (lf 122060287959238) (lf 9445818464106941382832)) (node (node (lf 1826967) (lf 14630469649) (lf 1826967) (lf 1826967)) (lf 8523341883) (lf 123709890977997) (lf 3293443)) (node (node (lf 127005875298467) (lf 117660227125306) (lf 127005875298467) (lf 127005875298467)) (lf 56630151028807) (lf 59930162520101) (lf 3309867))) (node (node (node (lf 3422724115) (lf 3375457) (lf 3422724115) (lf 3422724115)) (lf 16107577512) (lf 7449862223) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 12483338298) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 123709622493337) (lf 991288)) (node (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (lf 4228259873) (lf 69825364451415) (lf 3326221)) (node (node (lf 101716705222821) (lf 16107765832) (lf 101716705222821) (lf 101716705222821)) (lf 57729796874309) (lf 13208364209916567371846) (lf 3408183))))) (node (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 8560118005452542083208) (lf 123159530176596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532530700077023240) (lf 128108608413863)) (node (node (lf 5570256915) (lf 3375461) (lf 5570256915) (lf 5570256915)) (lf 3959873587) (lf 12396644407632502292496) (lf 7315693613)) (node (node (lf 50031738724379) (lf 14362001413) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628740248) (lf 123709622395033) (lf 17249018041)) (node (node (lf 6644097059) (lf 136349643374616) (lf 6644097059) (lf 6644097059)) (lf 1441185969646010400) (lf 123710025195735) (lf 3293455))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (node (lf 128655344107691) (lf 125358956118106) (lf 128655344107691) (lf 128655344107691)) (lf 50032947060803) (lf 57731139051561)) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 6107586579) (lf 69826438324271)) (node (node (lf 1946378261) (lf 17046683653) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 122610379350219) (lf 69826438225983)) (node (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (lf 13624729795) (lf 1585320401457250336) (lf 3162395))) (node (node (node (lf 109962438189188) (lf 3260747) (lf 109962438189188) (lf 109962438189188)) (node (lf 12684992683) (lf 139653278580836) (lf 12684992683) (lf 12684992683)) (lf 7315497035) (lf 128108474212521)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 1761367) (lf 141303419363537)) (node (node (lf 12684861589) (lf 1966087) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 6241869901) (lf 141304358904033)) (node (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 7181475939) (lf 3227943))) (node (node (node (lf 647185) (lf 3473751) (lf 647185) (lf 647185)) (lf 4228243495) (lf 15906611405) (lf 13355938164155175485482)) (node (node (lf 10330428900450345598984) (lf 1089543) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119913) (lf 119311441764553) (lf 203416228479026)) (node (node (lf 53328528777241) (lf 1966097) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705583) (lf 123709890928797) (lf 3482023)) (node (node (lf 26940786663461) (lf 128655343566906) (lf 26940786663461) (lf 26940786663461)) (lf 98531217785703672605851654) (lf 13134568226422340206628) (lf 3309873)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309887) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 32438747504683) (lf 16107864148) (lf 32438747504683) (lf 32438747504683)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 132506252353737) (lf 132507057873069)) (node (node (lf 1270064576834265106) (lf 15033171973) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 33539064487979) (lf 9150593986187843141784) (lf 141303956185305)) (node (node (lf 11208532131) (lf 102265856147496) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 15101321431) (lf 3227925))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 3020251173) (lf 136354072559706) (lf 3020251173) (lf 3020251173)) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 46734814781461) (lf 132507192090855)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 4094124077) (lf 122060556427466) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 117659824472116) (lf 99517145063587) (lf 99517145063587)) (lf 55530236715075) (lf 141302345490641) (lf 3391773))) (node (node (node (lf 368669) (lf 3244369) (lf 368669) (lf 368669)) (node (lf 15906250925) (lf 139653412798566) (lf 15906250925) (lf 15906250925)) (lf 6241755205) (lf 136904835670185)) (node (node (lf 118209782161559) (lf 3441021) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813337) (lf 12617996332616565440534) (lf 141303419347153)) (node (node (lf 1319063) (lf 11274616849) (lf 1319063) (lf 1319063)) (lf 103916332548268) (lf 53332555767837) (lf 141303889133792)) (node (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (lf 8412670170696942895236) (lf 6913024067) (lf 3424553))) (node (node (node (lf 139273) (lf 3391835) (lf 139273) (lf 139273)) (lf 3288719405) (lf 6376005711) (lf 130857723322570)) (node (node (lf 101715094462601) (lf 11274616837) (lf 101715094462601) (lf 101715094462601)) (lf 8120639513) (lf 136904298930391) (lf 1876181)) (node (node (lf 10805813401) (lf 98966247473176) (lf 10805813401) (lf 10805813401)) (lf 140200551866551) (lf 53332690034775) (lf 3211529)) (node (node (lf 89464347826477860678582280) (lf 116561655005256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023044291) (lf 15906709733) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 123159664394326) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107668906181) (lf 66527500755045)) (node (node (lf 46732801122323) (lf 3424615) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 5839167571) (lf 1080994218402152620)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051482) (lf 52233044189259) (lf 1153058409375531192)) (node (node (lf 1351717) (lf 119858042454056) (lf 1351717) (lf 1351717)) (lf 6644342851) (lf 17114587355) (lf 3227927))) (node (node (node (lf 581639) (lf 3408201) (lf 581639) (lf 581639)) (node (lf 4094042157) (lf 128657893703776) (lf 4094042157) (lf 4094042157)) (lf 129206375243971) (lf 132506789404873)) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 12544200348022960848916) (lf 131957436268774)) (node (node (lf 6241624093) (lf 13422362631) (lf 6241624093) (lf 6241624093)) (lf 4094124085) (lf 122060489179290) (lf 140203773386943)) (node (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 46734412161093) (lf 141302345375905) (lf 3211553))) (node (node (node (lf 1286277) (lf 3391829) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 16644964472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 14429905047) (lf 3359103) (lf 14429905047) (lf 14429905047)) (lf 8120639543) (lf 12617996332616565440534) (lf 9445818464107210014896)) (node (node (lf 1564827) (lf 13422362641) (lf 1564827) (lf 1564827)) (lf 1564735) (lf 6241820701) (lf 3219847)) (node (node (lf 100616656707747) (lf 139650191573046) (lf 100616656707747) (lf 100616656707747)) (lf 47833655337027) (lf 1876069) (lf 3195179))) (node (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 7449731147) (lf 130857655943338)) (node (node (lf 6789122479188201341064) (lf 12214255621) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 136903762043033) (lf 2039929)) (node (node (lf 123156108116120) (lf 116558433779736) (lf 123156108116120) (lf 123156108116120)) (lf 4228358201) (lf 69825498701911) (lf 3244301)) (node (node (lf 101716705222823) (lf 125357748158536) (lf 101716705222823) (lf 101716705222823)) (lf 1646665) (lf 61029942616135) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3359043) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 16107880534) (lf 129205167038635) (lf 129205167038635)) (lf 8560262138234951729288) (lf 66527500754985)) (node (node (lf 46732801187861) (lf 3228009) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782372) (lf 6107619411) (lf 69826438324327)) (node (node (lf 14698373275) (lf 1966085) (lf 14698373275) (lf 14698373275)) (lf 103916399583387) (lf 12765570287955625001034) (lf 25502122044)) (node (node (lf 55528894275619) (lf 128654135607336) (lf 55528894275619) (lf 55528894275619)) (lf 6644392003) (lf 53332555735073) (lf 3408153))) (node (node (node (lf 79791760605864921497911300) (lf 3539273) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365933) (lf 126459138850916) (lf 7315365933) (lf 7315365933)) (lf 128656552321218) (lf 128108608430249)) (node (node (lf 10256632912558071889926) (lf 3539315) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 104465954168998) (lf 121510330671253) (lf 132507192107241)) (node (node (lf 12684861595) (lf 15033171975) (lf 12684861595) (lf 12684861595)) (lf 4094074909) (lf 53332555816989) (lf 1153061708313116862)) (node (node (lf 8412526040113757855876) (lf 139650057355316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 3227941))) (node (node (node (lf 1679517) (lf 3539285) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 14832771277) (lf 61030076801067)) (node (node (lf 13745439023113) (lf 3473791) (lf 13745439023113) (lf 13745439023113)) (lf 3825639465) (lf 122060287959190) (lf 9445818463007429755056)) (node (node (lf 1827007) (lf 15033171985) (lf 1827007) (lf 1827007)) (lf 4228309039) (lf 123709890977949) (lf 3326211)) (node (node (lf 100066833784994) (lf 119859250413626) (lf 100066833784994) (lf 100066833784994)) (lf 56630687899719) (lf 59930430971973) (lf 3457325))) (node (node (node (lf 5570207763) (lf 3408225) (lf 5570207763) (lf 5570207763)) (lf 3691421747) (lf 1712209) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 13422362629) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 136903762026697) (lf 8121024568)) (node (node (lf 3422855203) (lf 125354526933016) (lf 3422855203) (lf 3422855203)) (lf 4094107681) (lf 69825364451407) (lf 3162383)) (node (node (lf 101716705222793) (lf 136352864600136) (lf 101716705222793) (lf 101716705222793)) (lf 44535120437257) (lf 13208364209916567371814) (lf 3424567))))) (node (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 8560118009301034123400) (lf 125358553464916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101532530700077006856) (lf 131407143297191)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 123709085556937) (lf 13429720636300764741676)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424494424216) (lf 136904298930329) (lf 16712016089)) (node (node (lf 3422904355) (lf 139648178307096) (lf 3422904355) (lf 3422904355)) (lf 1441185969645944864) (lf 140202833862875) (lf 3326223))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (node (lf 128655344099490) (lf 126458467762266) (lf 128655344099490) (lf 128655344099490)) (lf 58829979623499) (lf 66527500509225)) (node (node (lf 117108257235091) (lf 3195245) (lf 117108257235091) (lf 117108257235091)) (lf 12685090997) (lf 102157552558725185994768402) (lf 69826438291535)) (node (node (lf 4093878299) (lf 17046741118) (lf 4093878299) (lf 4093878299)) (lf 104466155389082) (lf 122610379350171) (lf 210015244632158)) (node (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 111063963566275) (lf 1585320401323032608) (lf 3195163))) (node (node (node (lf 237585) (lf 3342667) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 128658296356966) (lf 15906218155) (lf 15906218155)) (lf 5436448837) (lf 136905372803273)) (node (node (lf 118207768879251) (lf 3375485) (lf 118207768879251) (lf 118207768879251)) (lf 1515577) (lf 52232641470487) (lf 141303419363505)) (node (node (lf 14832345237) (lf 16643981319) (lf 14832345237) (lf 14832345237)) (lf 4094074909) (lf 6241869853) (lf 141303956250849)) (node (node (lf 56628003282983) (lf 119858981978166) (lf 56628003282983) (lf 56628003282983)) (lf 125908377215173) (lf 6778806339) (lf 3309863))) (node (node (node (lf 647175) (lf 3490135) (lf 647175) (lf 647175)) (lf 7449468967) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 10330428900450345582600) (lf 1089553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279119897) (lf 136903762043093) (lf 2040037)) (node (node (lf 6509830173) (lf 16643981329) (lf 6509830173) (lf 6509830173)) (lf 69823216672815) (lf 995415378645057692) (lf 3514795)) (node (node (lf 89462576903014139050622984) (lf 16107651130) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 118210990497987) (lf 13134550210374361710628) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (lf 128107668906183) (lf 127558852591782)) (node (node (lf 29138736029715) (lf 3539301) (lf 29138736029715) (lf 29138736029715)) (lf 92484965266054652776169490) (lf 123159329734856) (lf 132507057823949)) (node (node (lf 10537361555) (lf 15033475168) (lf 10537361555) (lf 10537361555)) (lf 34638576115755) (lf 9150593986187708924056) (lf 141303956185273)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 4765294659) (lf 17114603743) (lf 3277077))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 4094009387) (lf 139652607492186) (lf 4094009387) (lf 4094009387)) (lf 12175328513094859710530) (lf 128108608659657)) (node (node (lf 6641530511650192507012) (lf 3309935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93694038668630720082395158) (lf 1531274456545771588) (lf 140203907735787)) (node (node (lf 6241394717) (lf 12080021511) (lf 6241394717) (lf 6241394717)) (lf 499771) (lf 999920078253801626) (lf 1720444884026638398)) (node (node (lf 125905424130211) (lf 119858847760436) (lf 125905424130211) (lf 125905424130211)) (lf 46734412128323) (lf 123709890961617) (lf 3490077))) (node (node (node (lf 630813) (lf 3342673) (lf 630813) (lf 630813)) (node (lf 12684992677) (lf 16108044394) (lf 12684992677) (lf 12684992677)) (lf 7315497029) (lf 9150634525732254580904)) (node (node (lf 12282159251) (lf 3473789) (lf 12282159251) (lf 12282159251)) (lf 66524279136309) (lf 1540282755446358038) (lf 141303419314385)) (node (node (lf 1564833) (lf 12080021521) (lf 1564833) (lf 1564833)) (lf 103916332548252) (lf 6510321741) (lf 3162371)) (node (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172895966150788) (lf 6913024035) (lf 3457321))) (node (node (node (lf 270353) (lf 3440987) (lf 270353) (lf 270353)) (lf 3288719401) (lf 7449747535) (lf 130857723322538)) (node (node (lf 119307817394325) (lf 11275378728) (lf 119307817394325) (lf 119307817394325)) (lf 101717107974313) (lf 123709622509721) (lf 1876149)) (node (node (lf 15100813469) (lf 100065759117336) (lf 15100813469) (lf 15100813469)) (lf 17114325179) (lf 53332690034767) (lf 3227913)) (node (node (lf 89464347826477860678565896) (lf 117661166649416) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117661167575234) (lf 15638241477) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 10994736874783114616866) (lf 125358687682646) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443769540) (lf 57731273498697)) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 6107603027) (lf 1067481769849749676)) (node (node (lf 120409073885339) (lf 15436128358) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 51133398278171) (lf 7315628093)) (node (node (lf 29139809902627) (lf 123156577386536) (lf 29139809902627) (lf 29139809902627)) (lf 5033746499) (lf 17114587351) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 16107962464) (lf 7315267629) (lf 7315267629)) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 47830433718291) (lf 3424627) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835849238) (lf 1531274456545656852) (lf 139654084813034)) (node (node (lf 85837127663781805736280084) (lf 14227767303) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124077) (lf 1810525) (lf 140754603065566)) (node (node (lf 6641602578041397330052) (lf 128654940913716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505183301) (lf 9445746397716005191888) (lf 3277089))) (node (node (node (lf 1417349) (lf 3424597) (lf 1417349) (lf 1417349)) (node (lf 3288719403) (lf 17047617662) (lf 3288719403) (lf 3288719403)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 963870386017198226) (lf 3383707) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339772715033) (lf 122610110881991) (lf 8892402629997261095088)) (node (node (lf 1826971) (lf 14227767313) (lf 1826971) (lf 1826971)) (lf 4228341815) (lf 105180088500219139439820828) (lf 3227907)) (node (node (lf 127004935774371) (lf 109963645616186) (lf 127004935774371) (lf 127004935774371)) (lf 56629748359235) (lf 57731139264549) (lf 3244331))) (node (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 11879678120) (lf 6375989319) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 12214902838) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 123709622493385) (lf 991336)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (lf 4228358177) (lf 69825498701903) (lf 3260685)) (node (node (lf 97318121824393) (lf 126457259802696) (lf 97318121824393) (lf 97318121824393)) (lf 44535120453701) (lf 61029942616103) (lf 3522869)))) (node (node (node (node (lf 73733) (lf 3391811) (lf 73733) (lf 73733)) (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 83417800140907063963435012) (lf 3359083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608782356) (lf 5839151171) (lf 61030076833871)) (node (node (lf 120409073868947) (lf 1966213) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 12765570287955625000986) (lf 208914457788476)) (node (node (lf 29140078370853) (lf 16107503656) (lf 29140078370853) (lf 29140078370853)) (lf 97322144410151951708749891) (lf 1585320401457348688) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307651620) (lf 128658162139236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1679437) (lf 136905372803301)) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 104465954168982) (lf 14832803989) (lf 141303419363565)) (node (node (lf 14832345243) (lf 15301640199) (lf 14832345243) (lf 14832345243)) (lf 499765) (lf 51133398294605) (lf 140203706269886)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3309861))) (node (node (node (lf 1679533) (lf 3359063) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 18143619768329) (lf 3506559) (lf 18143619768329) (lf 18143619768329)) (lf 3825639449) (lf 118761685827734) (lf 811091)) (node (node (lf 999903581619568790) (lf 15301640209) (lf 999903581619568790) (lf 999903581619568790)) (lf 8523341879) (lf 121510733455565) (lf 3350935)) (node (node (lf 126455112851618) (lf 123157785346106) (lf 126455112851618) (lf 126455112851618)) (lf 56630687883331) (lf 59930430971941) (lf 3178801))) (node (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 53331750412361) (lf 7315742797)) (node (node (lf 7969822190145161560200) (lf 13422862408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 119311307448473) (lf 8121024568)) (node (node (lf 6644080675) (lf 126454038577176) (lf 6644080675) (lf 6644080675)) (lf 4094042145) (lf 69825364418639) (lf 3211535)) (node (node (lf 6789194545579406164104) (lf 139651399532616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 57729796874249) (lf 13208337187768711561254) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb45d58bad81aa13825d5c01907da2ea60ee860e974f28c42768a16974b2e944f984ed13dd2e96278850314292e8e23083ce974327fc3128a44973b2e745204b9f85c600dc0734b9d93f618944cf4b9b913e27dc312899a913f185c30c898e8a371c7c463876b113e22cc32f851b0dc92e6628285be972f189c37e4b9585d61bfa5c9c2eb0df52e4631a860a971f0b8437d4b8b83aa0b0241cc8b110712de630d86f696ef076c1604b498ada168259ac3d30c212be61b18b5495cf246433c891095b709741c4488b86be1ca23b2c92115b62b9c59a86e916922404445876510b22be45afcb2b12092d360df82c095f302d459a876111d22d7c16386eb11e22d3447a82cb15f12d7e28084f512022de44824b35858e1c5437486eb120223c43b088e909ea24142838b5f12192b9e56d892115ce2cd2581cb670e312b9e16382c911ea2c0c573890496bf0cfc5af4ae78dd2240419f8b5f15cd2d9e57288c696071d8447480b509ea2d3256dc92117161d8447486eb11e22c0c4828adb16ce008c010833f16ee0a925b3c71516ce141c4864adb85f223d413e802300422b6a5c6c6af15552c0e37588f10ec223a405a8023004213d45818b4d0e2a23d413e8b7705412c0e3b088e909ea1bac47880b50046008417c88f504fa0a843f6876b11aa13745b3856b121a2c0c5c289249717248457386eb11e22d9e3748b6712012e262ba8b8496cf0cfc2a58b6696ef2ddc3f94b8796d217a25b3c02300422d9a5c2c35f0e552e0e2ba8b8196aa2dfe56884ca96fb23044314b7b952a132a42fc8d710bd2de6595885916ef1d944458b4896eb2b044424b49923a2b7630986330c7e2b7448a47618ec224841768b4895bb2b744884b498ec21bec4904b2187ba17ea58fc2e70df52c4617686fa88df11b42374acb804a008458f42db85b61bea3c3c8790ebf01ac3af87868ec32d243b04ac7866a0c52448c89111ae20ca3b0c7610dd623c401180210dd224043b38b2a8ec3241405a8761158e13b4278890d11fa1b9c3758b21122223c442c82cd05c61d9447a88ed11162c4448a861715b92b1e1638b4d158e23d242ac855119621f23b0c9050ec22b2a5b9c6e309651d86273890109da1d844864acb816a24143748901004600845658761804a008400f816901ce1e743b08855163d2b2e48686eb159623c43b3c85b067e1d9c3fa82a496e30e841f84b6f8e0a0afa5b6c6a70e4d2dae1e984e08d1f1a3c03047d18ed21f423e6c8c10f992da6572888496cf0a945b2cb610e392b1e1668ac696c70fac26f4add804a008c56e4b6194da1fc25afc54b168e2caa5aeca6d10ad2d6e2e185fe96b307643054b5786da0c825aac5750e552d4e1f5860896a32b9443d4b4f8046008400f80e7054a1fbc3ce4b4d89ba2d2e0ae82be96930b7c5634b4790b61c743b388d0951b2a3446a4b458fde204a237c46f0e4d1fbe46587ee95972b2c4848b438b0a13725a0cae50e512cd659a88f0967f20d4443c8cb110d2cf653f87c88f43220c3d04ad595aa237a59dc32906412ce634e8600966f1fe446b88108f4b230c3d24b358dd62482599c4ed09b92cc6395847b0e512cbe2c5873a8eff01ac085877f0f4f23143d34af995f223b2596c4cb08f21c9a56dc2a10fea1d9c42d8b2b15b52b9e573890c965700940108b29892a12ca593c2f3057d2c96197871c8f9f1d943e74b238dca1fb446b88b29643009401086e912022c7e2a584b6963b1ac439c4b1b87da138258cc8cb11912c5e29d8b158ec2232438e4b1395ca1fb2588c2f7161f07641604acb804a00845654b0d94fe1fb2585c5710e552c262b584dc960f12342df4b0589c62c0e2c584dc9603187437e4aff8b26138257ec4390a692bee2ac85308fef1da43fb4af98c92247257bc4b315eb1d9c42d4af389662bc644588b110b12bbe42d8aed91061fd2575c8cb10a92ba654d87f295cf1d1c48e4ae591ae2352571c59109c12b8629d871c95bf0f6c2fd4add8b86179a56dc6e912011f1645f87c495b30c4c402c76b10092b5e011802105412b261f58ac895ab100c41dc76710752b4e1f084cb08f617ea568c8631182236a417c8bf105d2b3e2e586e4959b12742bc83e109952b2e24b84b29593139426f4ac78dd623c2562c7ab0fb322b43ec4ac384fe0cd414e4ac191ae224255fc3b90bcd2af62e185e4957709f446a88db0ed61d8c3f688110ffa0a7c1c280db05652ae612b8214956f20fc4618824956b1ab433a4ab38b8a19e432f4ab18b8a19e453b865f155f231c556c8d7113d2aae3a08736955302ec5514aa792f6026c4d84aa58ffe225e4588896954707340e78a7194e20032550c36f0b2e1cfa54fc14906412a7608f853095371d944454a9981720aca54bc3b9095d2a56546885e952711943364a918ec21fbc14f4a8f8ec221542584a8d8ed6214a540c00d034a2a02545c66f0cea094c22c80608ee71dfc3aac0530eaa1dca544c74f00192a1e21c8672950b0274541c00d1503014c3a788c30ee129fe46b87f894f729ec3be4a7d907e29ee461884894f30d8c3944a77867e1c6a53ac3eb09b529ce1dc89f294e301ac3a988c50efd29be3bf806a94db1d8c4664a6b874619b2534c1d70c1d299e06684de94cb07643074a63807e0812530c2d50df5297e175898a94bb0b5417089a494b7295452086151491) (q (ReplayFast.packedGroup 6 0x1e0e3d881368ef71ebc09b406b8f0a01aa3bbc78300d5014e3bd80528eeb1dd4029475d8eee014a006c75d00191d6e3ad800c8eb31d6400647578eae003255dc2cd157530863128c20993f170c64f4bb78c2e2eda554c03115512a8e0198aa299cb1bec51c474f80461d3a59cc5cb1671337e1808ce499af0c0466b4c338c3230ca05fc031017d09ce038827282d701bc0b540a1804202820d3c023034d06a601181a8818300c406040bd806202f20e9c03303a5074601981d087c700d41f143e5806a0f921dfc025077d0ef601283bc8077007c01d4039803e00e2242c0730909120e0398482807b007c01e409f8042027a5d7c24319bd2e8e0168bae957300b45d143cd805a0f32057c029015d02c601480b0845708ac55c43c9805a0f22059c029016506f601581bc879f00b41e743cb805a0f2a1e8c02d07a106ee01581ba837300ac0dc41b7805606da670c02919c1328622a8ca0869f00b41a74d2789da136a3a7c5c30b9a173c00681a90e9e230c3dd4d25848209e2691c16905be0e12690c1490ad22b3e02f8352916b232c45a8ace9a3f00fc20f4d1d859a2a6268dc6e7140d229645888a49a330d9c3944d17807e03fa68ac29d0fe323043f84d13893a2dfa688c57b1405228646588a09a1f07c43054d0d82ae0c82685c49d14013426345868d00c11df63be806a9a0f091c1114d058b0e1cea681c56b0e7530ee1ee8c3a9a0315ac23e85a499ff154467ec3470e3933ee1348267056133e604b8347053d33de099829e8ef3014c43b877899eb15ec679c49d099533c636f85e299df14ec501445f8daa117c36d4ced84fa02e416682b51836134a675cb1910c133a62c284da8ea71d4c0064ce79096209e462882699cb1934671c5090e293386043813b0161337e0c781ba99bb00fc07a4cdb83220c7a66cc3d30c11335e01f850901f9335629d871884030ad40ca81bf0401334e30781bf0569334632684f10e29333e34e872694f7120c53d806a999b087c18f4ccb8b221cfa34ac49d14051a46193831f027a2a2a347c6910d1d1a4e349805f0d2920ae461882a9993076415e4cc7850a0d8c18a4cc583b60b12631cc6317bd04b6466887f0aa204b438e4cc38dc233066408728997f0cbc4f24cbd88be123a5dbc5c3176d32ee1688cb9850a32de1ab82b0996b22d43724b3f967e100a54bc497152d32ce0d18cb18772325a657c3710e7532b613f827d137d32ae1b88ca98b2e1cea651c1a3194630ca653c15909c132962e185c5148d1df6461877c99472ba414e4ca1874610f264fc5fb16ea178a60cc6e51832132a64ec74d0e6d326e03580bd0f0622b43cb4c9984fe0a7264bc4af15e2179a64ac8cd0e3d324e33c871899232d7425748579182215a647c6b30e6d222646088888f3f23043cf4c8199022372646c3a50a69322e1af8c8984fa2efc1648c829863170c30c8c30906f230441b4c8789ca29d2096c12d0b4132162e5869d1849320e46687fd0565200e40d88029903225c2fd4c7f86aa1ca263ec0170112300263dc69b0cdd232646588c898f30f7463bc4cb0bf631d644b886498e7308c3934c718e3231be46688639182218c2654c6d83ae182a635c03703d531a634d87289193232438c4aed87a6132a42dc85b15da0a7a633c3a9095d31961ad872898c7306c1594c618b8a17923c0c78100d5317e34d86d896a32d442d048819106220262ec017023e300262dcaaf0cc1316605a84d298af05a46088c4f989e168262ac3290e39314e19a871c98a30db439c4c4f90be21ea626c6130ded312e38e81a311a61fdc14e4c498d7219b2623cb670e39311638c8c4396ce1c9a620c33f187f168438e8c3d963221f261dc5cb0bf530e613e829c98170f4c6054c378d361ce261ac3770b4130ce0d18abc9863068c2f34c2f8cee178a616cac110a530ae1f5863909e2107a614c1690b41309e04d82a0984b07242fe47fd91821ff2611c8db112b230444a4c2183460a745748abe983f237c57a84ae983b033407e4c1b90ce220c4004c1990c2232c45a4c17892a0f741dc84cb152a12ba60ac3550e552dee5bd8c049827068c1524c118172133a604cc09053d303e34d86d6981b12542574c0b8d3617ea604c85f0fd9301e34d8736980b12542584c0383b6183a600c43d0a692ffe1ad8b0a903323841c287698ed220625fec43d0a652fee34e85fa97f315d43934bf78e3e29b6536888897eb185437b4bf387ba17fa5f8c69d0bf92fbe1db85e297db127c3a84beb81722fa61ab82b297cf19e438d4be58932126c541467b8b8a19ec1dd85e28ff31fe446b879a97c71a6c3044be1801a1f0c3a9c8c50ea51dce3b9806a97bf02e42684bdd847208cc1c54bdb84fa0aca5ecc6650cc211142164b2981362ca25ebc32b07092f561708ac28ee31dc40294bd38ad616f25e8c2cf0df52f3e24a8bcd813612c25e5c6210ded2f261aa831e95132bcc2f147518ea22a225e3c3dd09952f1604d88d115ea12c25e1c2c70df52f0617086fc977f0cfc38e4bbd85ca1bf25ddc09b053d2ee61dc85e30ec722243b188cd0e312ede1dc85e315e212ba5dac06b0d561e1443b88ae9767083c109851f0a3a0414083842b084e2a0a46acae90bc920fe461883e869f0e8c22a83ce869b0d3c02d834c8ed71c74463876b11aa29e25d8c1d9040d2ebe23083c89757) (ReplayFast.packedGroup 6 0x1eec3d38e4105b2042c704804d013a1754151817b035138b62888e2c9c8b09fc6f3829f1c8702540854e2d8a96314c46687f110ae09fc19a8acb1c5a0b944a3896714de1e9c720810b013a0a8c25881971c31390624d8095096138b62a58c53119a215c56588d11102231c57287f104fe0cd437d8c991bce0cc414f894712ce065c04a8e2c9c7f225c3ee4e3d8a1218e438a4e3b8b86308271cc6e714612cb62bf8b2c9c6f11e42654b7f8afe2dfc5b64e358dce2662719c93912b238b2718c94b125638b2717cd59147138b61d78dfd8aee37f21d7c77d075e29ba715c5c5136d38a604c80e69c4f07244d24e258772100a711c63516a50ebe3b883af0ea538862e485c70ea5387e2ba8dea9c3b1a7451a4e1b9ba22f3470cc49909361d4a2cec7f50f422bd43f988391536026c01b83b91bfe2e7c2ce84069c2f1df453787810eae1dc46e883ae9c2b06441104b098ff62364159872b016a2c226f8c32b1be1384e24a8a209c230d5c4ea4e0f90b63012706c7e7110a1792705c0cd16c538264cc82e712d615ac2ba8993019a13742798bcb131d2d8e2798b629c0f0ee42594e0580da01c40f74e03862a380608085309bff0ee431284af0dbe2afa1d7c499075e12ba6bdc2b319f635ec05f4dfd88de167a6fdcdf3042d37e60858ac5042d37de2e28a1a9beb0ee425b4df3893217443f44df18136348c6f7cb45053d37b610d866e9bd712542674de9892a1fa26f3c27f0666379604e829e9bc70a7c09283149bc300dc2034ddf834617aa6cfc8e10ed2236440388db0fe209fc1ad832b1b3d1dfe131877e9bbb12bc1dc89a89bb721242414dd987d618d46ebc6ad0c1137561d484b29ba718cc51b4dd18a9a15243aa4dcf85ca0cc613f8330961b2c3446b4dcd88d210ba6e5c49909361d426e4c5491b65371e04d896a9b8b12943ab4dc385ca370631186f89b7f25844a087728c4f189c4fa4dbd87ee167a6ddc4e91b73033426e4db78ba2128c4114db5838e070c5384db38902167a6d8c0cd057d36be37b8a5486630cc46d6c19f053920ae41588249b5720fc3b84da99102167a6d3c47d0801369656887269b470f744fd4da18ed223826cfc29f062a348c1c2812300f2042c0508d9d8f1a1ea26cdc363056536662e5869d104623643934d9786ca1dca6cac0a11b271d643c7432d850a35da11fc1a1065a09c4107823e9b23041c5414d8f915e1aaa6c6c07300de16926c5c5c30b8a278c35989e49b1328c450b856d1449361e6ac8a0e9afb0efc006882887370e6c23584b1095e02541fb84471af936163f688d69b0709fc4114bb390362ab45d986609acb35940844d818eae1ea211fc67d047d35fe2e185c91ae535f61df882510561d442e783e49af71e543c04d799a6235de41188d89ae317242e385c3006a12bc60283b9012a35c26bac27f0dca1fdc46b4d73806a11c46b8c3e5001a20c26b7c5491adb0eec2574d6b935e15b44d64d69940a280c2b68a0096270d6c46b8b130e55359e6b189e09acb1e9c5374d638c461bda6b0ca6f0f16027a6afc49d099d357637d8d5b85d60b844c442d99ab60b6417289a49ab72624167898a9ab30b9437d48d78656235a6abcd571ab2288c2bd8a149ab315c42ba8a129aaf28ec510856d145d355614282b09aa728e429d8a2c9aa30d5c19783829a9f087c3484d4d97ea28626a5c9cf0cf2272a6a4ca3b0a7628ba6a3c21f1a1219ba6a2cd090cd9350e31a86089a8305a42d14bf18b962fc269bcd371a7f0d6c3954d3b9a7634f65298679148934ee5298d35148934e665286790bc534de5c289be9a6b17142f14d33949e19e45204d3186c61caa697c6c10d9219b2696cd2d13160b4c4b54d2d85d20b444b74d2b946214ec5124d2992f202e44e34cb581a60afa651c2410cdd2ebe014802d098523060c788c0957b25b417c89a49237068c561490b93960be44be48d784fe0b740d1829c91970d5c1688382918b19b41238674918705a4174838a9183090c0db48bf966e0e0a45ec1a1157922ee30c8ca29173247c00d48b7920e006a459c903003522c6491801a915b246c00d48a791fe006a44ec8f30035220e475801a90ef245c00d487191de006a436c8fb003521ae485801a901f00ac5d74045804e0112020c0270081010e0138042807701b401d403980da00e201ec06d007900ee017803a807300bc01c403d805e00f2029c80f00a50036407800c8f33203c3cc406b90ee01aa3adc8770eb51dde45687768ebb22b43ae4759915a1d62422c8ad1089129e45f84a68f0b22fc3c24757917e1d5a433c8bf11391ef645f87bc8f2b22fc3ca478d917e1e323b7c8bf0edd0a3e462828e90a323144534841918a21023eac8c50fa91e2e462878a8f5b230c3d647d391861f4a3e0c8c30f811e4646187908fd323043f447b191821ec2411c8cb19691ee646587b8826f232c09b4821919621b2403c8cb100d1f9e46b87e68f5f235c3d7418b91ae062a40dc8d710d51e0e40d87829017206c40547a390361e8a3bdc8830ef5207e4418870903b220c433439f91620e7a11fc8b1047d1b9645e86e48fd722ec37247e9916e1b923f3c8b30dc91f7645c86e4894f2144253439f90460e7a3dcc81f073d1ec6410839e8f5f20741cf428f8fd20a3a3d6c7e7051d1e163f5828e847f1f7411f418b8f72062a09bc7ad026d))) (q (ReplayFast.packedGroup 6 0x30f42cf4e8f8a76314a746c85f106539ce16f8e729d1702d46f54e89892a132a743c4f114e93a1640d887a9d0702bc2964e7b9caa0c5229ec53d1cf53a0652885c5148539fe1ad8e7d8656348a73dc1050a3d39e605e84d4966b06fc59a413b806e100a057c1570a65021e09d8087015d39de4038812866709fc1994cf78c5e2d4a3bfc27f053e0c5418980950efd0cce1998cf69ceb11443aa4e7384fe37c2737c20b0cdd38be19b871b04620c4a060c36514dd013602689bd018226ac3748e2e917b1a1445e4d9b850a366a719c35b19dd38be02689bd137603044d589890dee188c37689b28183262406082e91c5e03044d889891c660b444d24e3392da26ec2a5835b1c66393646c8e4996322c92719cb550e5626b42b58e2c9c5f356c0604d498da619b416cc453091d03064d886fb13760d6c06088c711a62c64572876916aa1cac4d6856b05b225b4677c32f02d20e1216cce2d09ea26941428b08818326c42a58b24809b013406089a319de284472689a319de28446a48c53119a1fc448d82d899df38cc51d40c1809a03044cb899506b63962060c2dd018123b62a58cee8183013413f83351c5e265c4a688ed125a265429d85711cb2314c1b288cd118e1fc440d8ae519320a7c39386fb1342030437489908183125c04a87e90a3a05fc0604e2f809a38bc5118ce51c92399e3748a0490c7236c1ee88629c9315046298e49119938be0268e2f0dd238bc733853b18a623343f8891b0df63912733ca2d1b821bb45124e2f84fe0cd41ad8e59121224ec4ad8a030a96314c463880515ca0c4c3948b3104c638ba72cc53b0ae2314c494cb670e550036217884700a624a40064d878dce24fa060c475073a29c2026c04d0182268c5088d871c9b0b947264e5580fe042a6c3c04d018228444d18d871c9b1ba452c4de38ae629ba6cfc5c30c32179a6c3ca111b820b663768a44818301340608997140a0b641728d8685b3281416c8d878dd228e25a7c5570eba21ca16cca051b821bb451840c1809a09fc19a835b018226444a688ed169e0b6439588db11b21fc458c880718a633fc38d83150626153c11887750f1a1ef473982e70dee08c46cf80a1054605ec6c34d9f800e01e41518d878bbe06a216cce7305b20b9c737896a969f1bec73940c184fe0cd46c380c105960b94171865d0e56236c46c87f1100e0c541898b1904fe0cd46298cff0e36153c11886e91242259c3ba878d0dda290c0d182a300f2028232ec6e9094f274c73389848183361c25386e90181129e13f83351bc50306288827f066a03045a788cd118e1fc44028ae515ae3264198829f062a0c4c5aa87290e56065c03c826302161ea43d5878d0fb2028410b865d0fd2129c0028e79163e259a5a7c51104fe0cd4629854f1cb22d3c6cf89210b372f4447a40c18a2209fc19a82ab0b362334463879f0fe220145728ad719320cc414f831506262d54394872b032e01e4131810b0f521eac3c687950fb2028406082170cba1fa425380051cf201bc03680e48b37144413f833518a6153c72c859b169f1cac46d88d90fe2201c56b8e768b37314c19a856b0aea166c6cf8b4f120a36ec4744d9f9caa39d26c3cd8705ba09fc19a8d9f138639346f1ccff119a231c3f888051bc539364ab89010a2209fc19a8e7b0e56236c46c87f11632201c62983150a9e393273dc93712ae2404288827f0aea39d473c8a01163225d427a8b089b3f24dc4ab89010a2209fc73e8b550e56367c73d8e789cfb236c3f8891b1a3539ee67f8b6119f139e62bb827f066a39d446688c70fe22014572829f062a0c4c394808f0efd39d62bb827f066a314c38d854f15b21d543bc8a6f115239d439488db11b21fc44038e779c9a0c5273ac27f066a1a9413183130d0e20243f8891a95b309fc56c4d9f8556144472f856b1b3e1caa739c6e9134139c646888810b4136ce2a78db29cdf15ac2ba8dbb132539b6536871a9cd701dc25084ce9cd31a745254e678ad615d46dd8a1e9ccb1ba44ab4e638dd2346a730c65b042d397e4e189751c5a280272ec6e9126d396e06680fa9cb3259c4ab8dc10dda257a72bc7f50f42038a72ac6fb128d394e64c83311ca3065c5414e4f894201fc2674e4d84fe0cc414f875d00f2392e3d5810a9c8b1bb4521404d809a28ec4d18e3385ba152c62988cd0fe21bec48d8a591c131b9c522404d86b6013470489970a22391416e895d121a09fc19a8e4b1c661ca2725c27f066a098c18988091c931fc448d8e389c8b265c4ae890d127a144416e8e449c8f02541514e4584fe0cd47178b311c67236c46c87f11632201c6f3833118a60c542a98e451c631e943b84e2f84fe0cd43bb877d0f5638bc629871b0aa615543b88ad9866208c456c87ec9c5f09fc46688c70fe2201472283149c1338bc4cb404d84fe0cd42a58c53118e2014572831506261ca43958263009a152c62988c715ca1cac2bb8729066a09fc402831304c60c544688881119a1fc442b8b190a222b2c7208e09129a24b43bb8a6f0f56042c04e82a3096205ec70c4e0985ba3822716c4f51b71382642b8e410e5615ac394826316aa1fc4288827f1932379c198829f1c8a065c04d87a90f5638c471987d909ea085c58484dd1be603344988756809b15dc2a58c53119a1fc442b851104fe0cd4716894d125a26843be8a6f0df6) (q (ReplayFast.packedGroup 6 0x1c7414e86531c8e08ec2a986868383004c008800f181223ac7aa830110e223dc0e481c111ce23941af8faf166201ac4578a6f0e520cfc13e82c90052009c00e82b31f4202ec07b875302c20e1440a8df30d553ebe19f835f04fa0b2446d88e11f5b1fc43fe8769053a0ac40f28fa8925315042bd8929177d3eae0098011001e30244758baf0a0e3d54180887111ee09f4164835d04de071415887fd102a3ea619f83829ca3067c7284de5867a37927d3c7450e6d0f662bf83d909953e960b080f697af0b241ab8bd69f471f7c1394fa191ee09f416480130022003c05a8153056605641ab8f9f864221b25d7c0130022003c4588a6111ed175e47b8c0911d609f416480130022003c27d833f175e14dc2ac886b093a1ba437688b112262efc46687f10fd20a742eb86f89eab00a40138f549f3b0ecc3ab4f9b8e562cc42c04f9986a60c82604c8f7001e004c0088c091f2f29844584c0991ee09f416480130022003c604890f1ef23e5619f809b0a963e4e14f87f11f2323345df4f5f84461abc45c485b8136216c5e74c0991ee3d7c48380b904fa0b2437386e91226240c19f809b1ef6302414f856b0fda1fd453f8af50f420acc5e780e106be14dc0b089270e8616ea7afc0130022003c27686e912063e4429b85411ebe21aa7c8c33f11ee09f4164809b053e1fd457a8f8f002600440078df51f0b229c48f86471f09167604d859c8ff3038c3fc82b49f1f1b9c4894ed98346189476c4f8d9d321c6a7c5c1dd0c213e26351877c9f0f04742984f85805a009c24684eb08413e0e2b8872b0a3e0d547c0c10106413dfe1ea8a709efb170c60c4f7b8026004400784ed0a0e140c483888311fe0ee47964f798dd222ca64ac7e919293dde1c8842c98ab31541904f599eb220027b8c4971ee13dd608e85350cd60c9a7b9c3dd17bd3dc604d8f0a8893111c2248c0c9edf3dbc1c2812f025630127b7c135026230127b6c4f309b922b60098011001e17142e188ad0d66245a7b5c35f05613da658c871915d6208c2ec84ae9ecf1bec4584f65816a058407a4f639b961eec0d34c5f8b8607246aa87fb0ffe221c3e78839112e178c0f684070bfa19dc135847d18bd3d862e385c90ea116760d1859d05413b661dc8abf05421b7c76c4c318026004400786330c9221dc61888709cb700a40138e5a9ebf161429881531685395e72b82a09ebb22e47a5c63f1e96244a7adc7eb1eb320745ef4f578e8e22e2604c495013630246084f5581fe053407d4f5382d22f3c7a8c8550b413d3e6da85fe9e9b004c008800f0c9222e27a5c0130022003c31986490c8e21dc4388e3b11fd3d2604e8f4787760ecc5414f41802600440078f409e8b1f9c4634f43892a2a566088a9517993d0632388b89e7f15d469b4f3d8d0a0d043904c61834a318279dc05d00b61a5a79cc4d118eb31d42ff489187ba187c01b85ff1122101279bc1c901720f7430f803717be219443487cf0f46200c0f680e506f60ada79ac64708413cce1ef83e114e13cc624b853917993cbe08b85329e5b125404d885b09653cae246841e9e530e841f94f27891a1702792c8230ff52a4654887fa9e470c8412283269e43097c0c082149e3f0cfc16e81a31e39320e1af827d190629da78ec8890fe2179478dc6e105393c661b6831e877b110c1de4ed79dae178a78bc5310a6a052422b80609e2b172414087e89e270cfc16f82a51e022a060ce8a809e230d14342871a9e1f172414088229e1b0bcc15e4f09806a1d547844f0b866a1504577c29f15de12c2784c47714dd3c1e159826505693c1624f83d509a13c0e0ec82f704093c060478283053d3bfe19f82df0fe22224152829d012e023c37082810bca179c3418685075a2a0a322c6451dfb00fc20e4efb8dda283a77cc57d16d93bde356860a9deb15f43934ef38af6285a778c4970a3d0cc6198899e9ddf05ec11682169dc305fc0d4433186623b825a0cb41118d391e7238a6e9bf704a45a74ad996fa1342198c35b12ca24744a28eeb05ba0cd413f8ad9119a231c3f8880515ca2b0c14f833106261ca45988197012a098c3c0806b0eae1f6c6fd4ad9866a09fc629871b0aa6155456c87790eaa22a4777868712361fb44028ae506261ca4598826314dd3bbe13f8ee30fe237cc14f8eed812a394a771c80911b63b8a775c6e914193ba6010801f0eca2b5c72b88e89dcf1e8c4344ee58afe287a771c3130cae1ca2770cd5914a93b7e463881b0a393b7640588d29c0f2bd43f54bbb85be2eea3c3c09b1c0d16063c385809db70e941f74ed995de12ca76bca9b0fb93b560178033127e068c0f54e059c0a068c4af4ed3876a1002768c03500621342767c053109d3b362758a749d970f74764c5fb0dbe132a763c2e91c653b162a88ec386721c72760cb7d10ae37ac06d8c049d7f097413381ec9d7b08ec38d4337866e1c6a75dcbc3057d3ae62798db89d6f07246aa4eb58b9e070c2fe4eb3874611541e54eb18ae226ba61ecc3d0b453abe61e85a69ce339c46294ead8ede1dd2755c16901413a3674684009d53125c2574ea787aa3a52752c077017d3a8e2e18a4c9cc306247304ea18fe20a7a723c1a31c8e3882576c49515d93a7e58c87fa9d3b2d846294e9b85c62eea74ccb61053d3a5e3738a4099031a9c1ed8c8116d93a5624f84ca9d272c645844e9198a6) (ReplayFast.packedGroup 6 0x229c2818f410e2900a60158fbd120603ac4878f5d124e004400780130dd6227419f8f7f1226239c472801d077200a47bd850709da1b8c4418907013612cc429885910ba215c42f88390fee23341ec82a5177e29dc78885df0aa615540298f13109e0f5443bc485080100a67bf89130772004400780130dd6227419f8029004e1c5448f8c311e9618cc442888d0dc621dc42f8af50966026c4758e5b01f63ecc6044f5d8022003c00986eb113a0cfc7bf89130e863f0c47d827f1ef63d7438a4fc380aa3d961b68f558b1e1cea075c0550052009c7b288eb1eaa03ac06480f49ecb3d944938011001e004c375889d00aa3ef4481802b013605a47e182bf016a03843ce8aeb1f83152c7e04fc380aa0d541b68e7311f53d96008800f00261bac44e8fbd120600ac2a58bbf119a234442b8b7d11023d9445b8e5b11063f067ca86e317993d9601480270aea2f3c70f85a11eca23aa7dec6e91f793efe2bd872a9f7b004c00780111f733ee44584fbb893a15b426740eb80aa03ac0a782be9f7300ac37d4fb59efe2fd44894e5b80aa13d472d4f4d8a963032015c011001e004c1638fb512461bac44e80550052009c0158fb905ba0b7c47788eb1e9a081415d814f01e93ee602a8fb512460b1c15f8011001e004c375889d00aa0b7c06488ea9f6f152c5df4f038c763c0a7dac2c71efe244c02a802700562fd448b8fb511de076462682049f6b3dfc6b189129f6701540098011001e0f4c1ee88b7019a13bc26f4fa1892a13427cfc2bb09c13dfe0098011001e1b9c4588f7f0df53e5e39f86c10e753dfe0098011001e1b9c45886ef05c222727b3c0cd09de2d0a7afc36d0e7d391e0b4809b01c1379638d8dad9632204a604c0b509a2241a5e9c1df05892be615e82c5019a0c1a12cc26504b12b6e0c181790539096612c838291ef0a2424d882290db11ac24248518b4e11b4241471380ee2a0a2ebc3ab1505015647b80130022003c02a8f96838b00dc3fd87ff10022bac41c87a1103a30346f080e51bd614dc23e816117a507061d984ae80ab015437588f2830b150438e4057892e1504258405591ee0154493835f00ae06140e088e10ed221420e0c8f71f42241c02a892703822e24487418580aa249c47b835f04fa0b242eb40579f42241c0e0890f00aa249c2ba88f706be3024475827d0592239c4728029004e00740c28b8f12461404284890311fe125402b87fb10021ff457587ef103a220440a88db1ede37ac1ec8dc91f4a1cb405a875501ea29bc0b08ada80af23dc13e8c0911d6061402a892700ae0d7c1648029004e0acc05a80f502c2052c0e288e10ed23e7a0e2c1c1030a00a460488eb004e23dc13e8fa1120e0b2402a892706be0acc05a80f50296058405d82b1121e2e3c49185011206125428488ff00ae15d447388e50026004400e800f15f21cb44368cfb06423e7c19488150fe22df414e83d9099605e47bf418591ee0b240098011001e1c2c7b3405995ca2e2202bc14f181223ac013802902b203d402b80590e2609da02cc14f181223ac013802902b203dc07a81c11f42241c47b8055124e0d7c487857504fa0b2447388e50026004400e800f030a23fc723850106021c44481887100b2125434d872d11b6237c3f887fd16fa22046d68de505620f646e481c50ee501660c2805911fd061647b8c0911d60b240098011001e14247b3405983823024475805907ea123c0c288ef0e270c0472341858522004c008800f03c60c0c38986db117101560098011001e0614436836f0522003c0098011030a21b47238055181223ac01480271f66003c0098011030a21b40ad81531ebe1cfa7d9c0f70e1603d202ac05700aa053c0a58f9890a323dc60488eb04fa0b240148027056602d442880f69b5b0cec6d64fa586760a7411983829c8f23dc0098011001e2f44458485182c2053c0a58f9e830b003c0098011030a22cc3748e471161061647b83570382243c60488eb04fa0b2401480270026004400781851eaa391c491830110e2152c6448851016a3e945eb41858382243c0c287fb16323ec20c2cc0911d63e8448381c1121e2e3c491850911fe23dc1ab827d0592355415980bb092a0cac47388e5003a152c62988cd118e234c42b87f10fd220143b48f6f181a32640c28313076a0eac1168a829f63152c6294fa1981223ac47b82c9002600440078fa109ea3d9a7d5c6af0e993d7e02b80130022003c7af83269f3f23dc16480130022003c1c28bd706523e7a7d0cc0911d6032c013802901ee054426e4f8f816a3222756c6370c15391e5e888f6975f3ab401c48ad88ee17ea0e0c00f002600440e088b7181223ac2778029004e05c406580f68baf0cfc47388e5003a1fec3fe8b190fde205446d8a77177e0a747d483850e522cc411d8451025e09743b941c1975e070449387430522015c02a83530bae23dc0098011001e0d541ab886d1a1a1cea2ebc33f175e070449380130022003c60488eb0a0e3d5418088710bae240c24a88f704fa0b2448f8f4b0dce244c0d1829d0fda29fc3f382b10b8622b40df860b122d214619f88150fe20a740d18f8e83833eac0098011001e30244758baf0a0e3d5418088710bae240c24a88f704fa0b24148805700aa0d7c1a98faf0e522cc442881c10561214647388e514de214419f801d0ff62c643f7882314ee)))) (q (q (ReplayFast.packedGroup 6 0x1c6a816c35f173d3f162e18fc4a057087c3375029867e3c7c813c8cd0e3533c6575888719e14096295832084b70e141c5825b04e5408e326842099e333c4257502184fa0ad280fc2ed0dfd40762e481790bc9406e00c83ee97c32f840e84b918d622e4280cc6830ee52cf615a8b3d03d5347613e8d1ca02f311c39450158a961c62809c6330c1131c62ba84950a9631c2794cf351e52107a11ac23504e5404642b8056a01f170c2fe4fc185be3f02806c35f0b8618640e48fc70bf9402e46d8b7d1bd5402629d8b03200f15c45c25005874a0fc2801c4e909b9400613e829e9fff12742bd8bc6919323244304ffd86863fee2aa871c876b154c1da84ae9ff3147438c84230cee19b27fbcf69077d3fd61aa8c689fe70b4c04d833f04fa2a447f14ff18ebe21e42c14fef81360a9271bc47b1c6d2cb642f8ae516593fb604d8feb977e3fa65ae80569fcf0cbc38d4fe586820e0a7f1c35f15313f8621c852c94cb18c45324fdf884614b23d9c7b302d52dce04d8b729fbb08dc1c141f9858a07e415f4fdb823e0c927ecc6790bc93f5e76784829fab212c2414fd3912e23745fc4fd1892a31e27e7cdad07093f2e0b48b509f93047c2994fc798461ca27e2c54b17713ef616588ba9f730f741dc84cb0bc6221c4304fb590461fec54c4f85893a35dc7df4cd999b2132a7bfc41f1e52108246ac6250346235446b4f7d937e27ac64289e49ef31da41c14e7783be0b02465c357050a232c73b83129e9f087c339434b86920d2c0304f178aea1c9c265847907c93c4e560885f1d92132c35386df093e12847a74ec99582217c7644ed98b263a7608d85309d2b11940a480609b8b128c6e24d6590421474778872b08ea01e409282690eee1e0453787ab0eae3884084828b1045148e291851d0252359270dc8890fe23c6c2f34d4f891a13dc2db4bef8d062fba6a3c729166209745374d45804a008c2f54d0980a622ac3434d018bb63c6a422c42f108a1eaa604c27d1ef92e7e13e82c905612bce0b3854d0b412a2e54082b10566072405c897e9503286475b89da92470ee4544491f871e3a52007c00f1e2d245e0078d469227003c6a7490f801e351200dc00f00351a3e007868e8d23003c3484907801e3422030c00f00c123fe0078a8a807b026c0b480290676039c70d876d007923ee0a4813f064523ce2bd872691df13fc07b48eb88aa10ea473c22704a9239612182208e4315d42cf4055867e1c82016c3bb07662a02015c4d108ee133a014c19d05020a8200ec09b114d004e17b86490e29004674e8ac2801f3dfc489805500260044007802b0052007447582f905ea00b245bc6b30e7122ce4258027806e37844368402803b00ac0098011001e00a402a801d11e60bcc4588f7f12260bbc013489d8d0a0d0438d48718d5a19b200ec00f0026004400e8fbd11651d9e31b8b58805b22c4013cdc110e1007604d8f7f122600ac44e81a30ece00ac00e891701362274014829101b2078c183802d004e12ca453c62507722bcc7ab402d9efe244c0d180130022003c3718495054222dc3f988e515363b6447f4027913a00a414880d903c60c1c3858f7f122600ac44e801d122e00a414880d903c60c1c009800f00220ee44538639005a009c210891f091a3f0448748e58c7200b401383eb09e2107244ec8ef00260044007805500520bdc7dc401d80523dfc489805500260044007801d05ee3f1219dc33b034a0a92441c3dd10d712742b684ca8993164c26e401d802600440078f7f12263f145cf8923121e152c43589070026003c008805500520be44418b9f05e6227404d802b1246243c0b4887111f61e7407080b7092a3dfc48986190b86224c4308ad30346239c472801d1ea6325c26483b31e9d2e7e0098011001e22cc3748fca92473dfc48980130022003c49188b30dd23f12491cf7f1226004c008800f10e21864014802b00aa1bfc49182f305f22274441809b173d04ee30c83dd077204ea5cfcf7f1226068c30c85c3005a009c0098011001e1c2c19f82a50fe62a6c55f88a7123e240e2468f3490d73dfc48980130022003c0148055005621ac5cf890f0b0a3d9c7e38013001e00444418871113a0c1c37484ed1206137404d80b511f61e7407180371f092e7e02a80130022003c4388029005600b4013891f1f9222747da892305f21ba4441890302d2026c47d879d10fa30245cf88a709e213746808f349cb703346dc84e109e60fc247dcf7f1226068c44387ef1866367c15282a1047a0cf4789486b80260044007887110d6396c47d8f7f1226170c0158f791f9223ca7bccf7f1226004c008800f11ae09fc6e087ed0fce248c24b8f789f870cac13f88ba9cb7396c7e14fcd9536233c53b4fcb8022003c0098f7f1f8a244a7e1c5f31f853f260078013002200a47bf891300aa3f1e1798fc49e273dfc48988e7003a113c1d98f130ee13f165fa88b09f87015400880d517a53ece06a82c49ef70d1c04b82a49ebb15fc5b64c31893a30c27abc1a31db21b8455f4f4b8d3a1ca27a0c3ad0b8e179a789c8e5003a0a0c14087509cb70dac02a4b4d816a2d32723c1bf040930c62bd84ce981301540098011001e02d40668e471105249e0b480e08053004c007801100523ee21eac46f090903ae0b08cdc805303ac4878011001e004c7ab80eb121e004c008800f0052) (q (ReplayFast.packedGroup 6 0x2a5c4d750af8d36428e746856b0dd61b9c62189b2a0971ba437589ab092e3a342b586e7136619e42e2894f11e224bc40d8bb320963bc2746c6eb0dd226ac2a58e8c9887310c649509f8dd60c442c689aca13b0554298420189e208027dcc6eb20b60c444d64e8d9362150418889af0b0a26b2187c6eb0dd226ac29b85410a5a26ba186c6eb061a42744da430d936e1a744dc8aab137908be37583110dd226ac24a894f11e21b9c4d985c50cf20c3c46d88d90fd22c64450871917ce14dc2a985410aaa26bc29684230cc62acc1318187061a08bc3b887d304290c3e37586e7136619e42e283110e6e26f437489ab092a253c4978fb91926422c46788a51d1a1c9c3948ab30cc215fc2bd842304c226bc537852d0faa15742ad830f04520182746ce8d1f7319447dc853706221bac37489ab0a8226bc29684230a621b9c4d985c50e6e26f424a87291566228c45287e9119e2f9c185811d134d3ee637583110e6e26f44db84c50dd226ac34e89b9136a18cc3048e8d0a6e15044d7852d074a10f41f784890a0616da746c6eb06221cdc4de86a30d4a253c4978a6f0dd61b9c4d98c93119a215c2e286790dd226ac24a908b11e224bc7dc8289050e3a327dcc6eb0dce26cc37489ab06221cdc4de89b90d3a26d431985c50cf212548458c93119a215c7dc8889134a2d644c4909f051e05f42f285e90c4a0ea44d48503091a3cd438a85bf01e6010284fc6e90dd626ac03d8c049f731254478892f051a0a2c746c1c10ea50c3e3308729030e0c3c10a4c6f9a7e269a188c6eb214615ac37586e913561b9c4d98c6f136a26e43a38e8d06221c1c32389a9182e14dc0a885c0862315ac84f86eb18de26d437389b313721d1c37489ab1d1a1b4c0ae86eb0dce26cc37489ab0ad6427c63789b513721d1c7468fb9049a19dc2e1849502a216240ab89af0a82305c38c908b1352231c2818ae510361704395851f1d2a0c44856c321134d42ae7f390a996ce34fa853cb191fcd429634e900c9f73170c24a86db0db2184c32386771f7226a2746c49508fa12344d483b907ba185c7464c6fa13e17cc85087470c66182c30483d30b121bac2b586e9135612544a786e7136624bc4d7854102ba055c85289b718de324a852c5410ca22ed44638719030a19dc19486d50cde0c841208e14976b2b9440d872b0e4e147413484751769428637589b8a13f15ac37486eb13561b9c4d9869b213e163c4de872711b22c6485085410b1226ba850cc93136e1ab44dc509f8ad61ba437589ab0dce26cc4da909f2142428e2c789bca097412c4d350a18dd626d437389b30b861a6c37489b90e4e1d1c46d8889112a17ec1e983dd1352140c323848d0e2a105c20f83a9069e178c69c8677136e1b74339824103fa09da84fc56b092a184c30b8619135226e44c485030e8e337c38a896d05ee26946088b7d11b6163c5c289bca13b182431989b8a1370ee41ee90998c2e327a84bc495176d42563238503082d146634d83550dd61b9c4d98b8d0d6232944db867906de05541b889a7134a0a1419787dd0fce1fa445288c710122acc38f83150846146429a89aea127269c14289a4991b1bac37489ab135a125440e83d3099615ac2ba856d137a26bc4dc874115561cec35883f302aa3232848c4570879080653a8200a11f15b42cf4be985922fa2846c49521173d1438c508993c2068c4c6507785920b744c55073882e0e941f9420189ba0804840505180b615a2100c6e70dd2136c26e908720ee41a4380906d20e640142108705016a1314375873101aa032c0a986b5008214c421b866b0a6e15a4193805b04f226e44f386e90dd632b48288c53119a1ff43f8833f0592080461c508782b21cea83bc6e911da1bac83f9077119942164d2896d134e420e169835719dd42060ac873ea0ff2efc4dc507789ba032c3749077141941f630b89faa0ef215c3759076a0f7282483cc9b514663f044bf5077937228dc83acfc1130523b64768a050a82288a839c4dd20e3054c29a506f89320674542506da0d614d4296813f08ba15a2835c453092541a61a785350a5a04fc23085689ea305a47a88bcc924f026c16f8926a0cf0874832c14506a5418e17b83270322077a746ce8d178d2a465488a98985b17ec6168c0ca0c33ccc265505f883a107c22d83cea0b71d0c82d8b2ea0bb13d44bf505b89da162c82cc15909b9415e3a18736a0ab0ea420e505381aa1372828d05109ba035406589a51392270c7ca896ea0a3271450089ad142a0afc064904f9f2a25da826c67914361abc50e504b82020c9a1cdc6df073535c624a8d709773185c5dc4fc58c2e3f122cec2e30b393c2e24b8f0aa0930a448244fe385a63f8a69cc6511a71318633e8c609773170c5dc4f578c4a3d5a2cec6250b3900b6011802c9e6f0b4479b4f33806a3cca785c27f1e154126391804c9b6b00cc6da4f7184fe3dc2641c2c9190536fe48a8dbe9f870b747e14f9585be3e526b9c3971ae535fe1ce8d7e97f7172c5fd48bd8c3222f2823c6b30c210ef61c883bc9cc308c473048e5831e2392822c6b114a9410e4d081d914954106053808a8f471e8c42e503f86c6355281ec33f18730b2461c503b853a0a9414180a0a0730db415e5037819a0bc41605035866a3e32819c09b059a0a7a55dcabb170940c62bb8b6c94d30fbc534502f866a) (ReplayFast.packedGroup 6 0x4ac4dc8b8d137a1ba44d5832d135a12545bf85c3129e23c449784230f5e14dc2aa85310ee204743be89a706ca1aa466047af892a170c6068c9710a62b0442f87e70f5e17fc2fd84d102fa099c0408a70865b1bac11789b7025626e45c689bd136a1b9c4d985c3129e23c437489ab125e2af427884dd09b602d41f3832d169603540a980d102b22694193801b134e05dc5834c718602345a5a5c12b09ba02d4375822f136e26e45c689bd0dce26cc2e1894f11e21ba44d5892f01aa054c06889a5003605dc10f89a7160f0d8c1428b070a6e150429889ae960f1c6484588cd118e126c24c87fd15ca1d5c15c87291662099c3c0432d825613c426d83e709ba1bac11789b713722e344de86e71366170c37489ab0cee2c1c33686730d3603540a980d1134a14d400d89af043e125c4d3832d14f12c1e33b812b09e2136c1f386eb1372191c11789b718e219bc5838b4b0e2a1d1c4d886e90dd626ac2a5812b09ba08bc4db80d501a2006c10f89a7210a36b45924c71825613c426e80b50dd608bc4db89b9171a26f434d866b019603540a9815912da269419389a706c60a1453c88db0ffa0b4c1594b4b825613c406584dc960f1bac11789b70cee19bc37389b30d0a1a0c09584f109b60f9c26e89b90c8e2e344de85c3129e23c437489ab125e0b1c38286d30daa1224120843b00c2048408980d501a205643b8800f134a006c1908177134e372c1b1828510462c2255ec6eb136a26e409586e913561b9c4d989a90772185c55e86770d061a1458389b116961c1c381870b09ea25b40218d61200a13846388e2785b21b4a638c6e90dd626ac37389b30c2e0ee411789b7025626e45c689bd0b86253c478869b18e219ac2fd900f01aa054c0ac83db07ae26941938aa3134e23dc6d3c8d914f13586375822f136e04ac37389b30b8619b4339869b101e31c42fd900f07a606fc270820501aa389c4c44c718dd608bc4db89b90d361ba44d5854b02562e344de894f11e224bc4498899112e2bac44088dd095e12dc6fe8729092e02641aa8d97135e3dd44d34b4b8dd21bac4d589a9160e26c42a589b50dce26cc30b83b9045e26dc09585c309ba136c1e990050cda1a6c2fd889302a62bac29a84af092e26ba583c6eb136a1b9c4d989a90c2e1ba44d583b9045e26dc09589b90b861d1c27684dd09b60f4c802866d0d3617ec44c814d1076369c2df4abd8dd626d437389b31352185c37489ab0772170c0958fc50bc626c454d84ed119e136c38c9005061d030e061801a94eb04ac375822f136e1ba44d585370a820c3c4d785310872054c188c11b198a006a186c04d134d04ae375812b045e26dc0ab815d1d1a15ac18689a513721abc18889bc8e7329d438c430d8dd60c344dc470982b62d2a186c2ab02561a6c746856b0dd608bc4db86af213e26f44d8815b02ba0afc3938fcb157904ae375822f136e04ac33b866f02ba26e40ad8739061a269415f870905ee1b54557c24104ed0c36375830d137a3a342b58aaf134e39346984aaf8dd6055c0ae830d137a3a342b5832106521c7453ac8c715ca2e1239cc6eb02ae056c0ae830d137a3a342b58705057e2694188cb8511b22c6438e8b25065242b2095c6eb0256427c4d8412b8dd604ac4d686e913560c4424b8593135d0c467468719118e2b944688881119a215c188473581060422188c6eb061a26f42b587270e5609a4746894f0dd226ac37389b3125e167c6fe84af088e0ee453d412b8dd60c344de8e8d0ad6253c37489ab125e125418889b10e32233446388d110ae2df45728b2d1102301470f8bf916aa168473580db04d204ac6b0430d8e724282117c6eb045e0c347dc89b10dce26cc33c8a750b2a26bc66a86eb061a08bc2ca89af0e6a1a6c37389b30cf2171446788c7114a412c105866094eb1bac117830d13721ce63a0851982ba1ce2186c6eb137208bc3a086e913562aac39d86b10a3205640aa8495092e26b44d784dd09c214d42789004845f1bac37389b30cf2194437489ab137a428c53a89ad045e26c42a58575188631c434d83d3061908be37589bd14ea26b44dc90b321461ba44d586e713661d1c2468503045e16fc34d90b7135e052c5574a75a166428c37589b909e213740a68a7513621d1c5834a75a14642cc27884dd0dd6054c4de8a75136a1a7437489ab0dce26cc2a58c43155e3ac2859d0a30dd626f437389b30cf2171437489ab13520ee485989b50d3a185c2f1888515362ab44678ab308460c3c38c50b38dd626a485989b10dd626e43a386e713661ba44d590a3137a19e485a89ad045e1a6c85b89af155e04744d390b998ca2d9c7f34aaf8a6a14c4211853715662abc64950b78a8215ec62150b58dd626e43a386e713661ba44d583b92146194427684dd09b6054c0a683ed0b7e16ec2458537087a324c29a88cd135e215c75450b38dd626e431986e713661ba44d589a90772428c33c85c50ca2152c38c88cd119e222442b88a50bc617a460684b7095e18940ca89ad011a125c4c489af215e42cc0a985350a62108c22b8ab3087a1a6c1d2830ca1671374270870b09ea0fb4021801b2163075c10250af81a2046c0454c8d9c4632346a1509987724262851c6eb137a1bac851869d136a42bc4dc86330c123a3437389b30cf21ba44d5909f13621c6446688d110ae323471185931352))) (q (ReplayFast.packedGroup 6 0x442614687e6975f1acc39f40ff811a03fa068c0d109c12d4e3598b52901b059c0b48bae86d320341b44d918c62182a082c1051b21441e1a7841aa20b0dc42c7873e848b055c1938565048a088a879c597220a0dc4879873f0c0e3ee2882c37101aa331487c84e0a2070cd481791019dba0c5287fc371165d43f606482c29d5b1ac475650fb887219b287cc3ed00353ece1b88fb2a1ef0cfc1c250f585ea011407b4e2982c638a2879c0d309c143c636d86d3049a09da877c7bd0ee943b62cb80d50c0e13827bccf7911a543ae1778cc8a1d30bbc58750e7964a0c5429b8e00962f0cbc6778b17102521b6201886d080d4396102824904f13f5e58c8cd49f1316247eb4ed3892a306273ac6a51f11351e2248ed286eb152c6a3871d06ea1bea5a8cc3516a90dd62ba837506fa2d445aa4d478a9615d446388d115ca220437d8b5506f21682389c5410a410c2e298852d022e10dc03041e5867e09641c1829d1f4a07940e9830b035117e61af85f90b9a1c4a11bc33f102a233446d8fa9070a29dc5df82371a8e04bc73a4b4587062d1414e50e385f20bdc02050e185da0b544b750df8b8243760a885b68e270cfc164827d0e52236c46c88e10fe21ff458c876905620acc5df8a771f4a0a7c56d813308a21c4a639c69d18e62fc286dc8d70b862c8a86cc3ef0c1d435e36785baa1ab109c3b94c5b8b8a2f9c33c8c5aa1a70bac4c94fdd847a3f72868d0d11332187451e50d18c2a188c4cd50cf947214e451650cd825626ec3778a42a1970c7c190821d022e018260ec2f5183943262b0855f00c13f662e28fd8a18f093c0dd50c585ea36c2861c2df1e01430633c8bb8a17f0d7c52b445d8b7616fc22e8490a17b36b47f350bb8a96324a85bc6390836105c28480409a1b0564160456582ba34322b1c5630aca018285ac72d2167308c80750ad8abe14ca851ca43162225f2850c1c90c3e17fa84fc3a50875412e2ae85309faf10dc646c0610aba32327e5c63b0c153ee606982c49ed318ac3054f298a821c62758c5c517ce19e464986a50bca2fbc09a82390ee53a3608b83249c9b08743374ddd8d3a26da063c0a7018e03e26c9c15d1b713586176896c9703057484e4b4b892a2e023ddc9bb05aa2692196cd93013d0c3e52d86f686171f043dd422f839207340d3412b8dd626e41968633045e26dc356860b1bae04ac5c689bd06160c3c3818747136215d44d683ed09ba2d2c33b866f03223306068801a96971b9c37589b30dd226ac4dc822f136e0cb4356830b02562e344de830f0e8e26c42ba89ad1c4626a41dc870309ba02d42a586330c1606fc38c88cd1112215c3fe84af0dbe1b8c2f1862513122d644d2835f05712b56466885718190c3e37589b9045e26dc19686ad0c660c3c36989070d1a0c2c3058dd702562e344de8ad5135e044c29a8531001e0e94334855d028e0c944d889a70aea26b4857801b03ae013256ac57b0ae226b44d884ed02de16fa187c30b0dd626e41968633045e26dc356860b02562e344de86e913561b9c4d98ad50cee1a344838b4b061e2ad438c8e15119a044442b8535135e15ec24b89ad1c4637725a5c6eb045e26dc4dc868b120e0cb43198dd702560e9421d8b4b191b044c2984b4b8dd626e411789b7120e19dc19686ad0a6e157438c89b1197a32344684ad58dd626e41968633045e26dc6eb86ad0c1604ac336866f0daa0e9422981910482385421d801b00c20474298800f028e0c84390c15901150c2e37589b9065a18cc11789b70d5a0c2c4d68e230e4213b43818d490dd60c2c4d6872109da26c437489ab0a9613d44b686770e3229d6468888118511ebe33b847d0da51c86375830b135a1b9c4d986e9135626e411789b7065a1ab471189a9077218cc6eb83ed07a6182c0958b8d137a137406580d501a205644b689a50036244c0eb89a7131234c4312803715a90c2e375822f136e04ac4dc8b8d137a1ba44d58495065a18cc6eb83d309962df446d872b06aa0c2c29b8541135e14c408e8a751a6d0c2e375822f136e04ac4dc8b8d137a0cb43198dd707a61ba44d5849509962df446d872b06aa1c9c4308b1915d6253c47886e7136624bc1858f68865b1bac11789b7025626e45c689bd129e23c437489ab0dce26cc49789b5065a26b43d7854b0aea305c5838bf91eba1aa45a5887d0e421d7c42784830d061124616cb5d0e312d2e375832d135a08bc4db812b13722e344de87af0dce26cc37489ab11e2253c4da8b0717f22d541aa85750a9612542e1892f15d62c64411830b981a301438e83b31aca0ca418589af134e04741904b078a9615d460b849511b6236446f885716fa2c644408c0d180a132c38c871d0e420eec09883e10d0a3f5a3d7c32d0dd626e4095822f136e26c43a387af1352191c281848d0e2a16dc2df8143120e1b740b88abd9e5221de0fe80408f5f1bac19689ad0dd226ac24a822f136e04ac4dc8b8d137a26d437389b30b86253c49783b90c2e0f745bf87af2132425c2f186a90aa622343af883b109e21da3d7c6eb136a08bc4db812b13722e344de832d135a1ba44d5849507ba2dfc37389b30c2e0ee44a788f1125e19dc5838423157a1ebc2a089ae960f1bac19689ad136a0f7437489ab0dce26cc30b83b9045e26dc09585c30cda0c3c34d8c2c957b1b9c37589b30d0a1a0c4da822f136e) (q (ReplayFast.packedGroup 6 0x494e2f780af24a622e408f8fc9069e056c260808aa4a72a7445c52519d663a0a887c0af023a443a927c27d13a149361af89cca49722843305249843e0c9a8b7c9cb06be45ba923c54b1415491669c8a6d17cd490e5288b951339429650c8993143642944e2523386be274a8fad0bf13a145262c39148881b1abc89043cda46634da057c0af0dd247d405785ef079a1934323840ca3eb1bac0574f7d919a231c444889515ca47d453c8f7c91173ebc4455233a4662362206c40d234949066508e82a47f0cd474d440d815e1ba4206523d8346004291dca3d1336235c4da523794da178a8e6ccbb1d3e2c92206d1b1015e0ea42f783cd081a105432391cd246e46b63758a0d245e46b44665239a3fa282291bcd05246b44c45064d058e863412057c5ef015d48ce58c922a90c728e44fe8a59143e48644318b54a15342a45925231964a2d9c6324cbb839232ea917c71d065e2efc4d3522d865e0cfc4d3522b964a279a914c5850a59489e05c8d9a81d30af407482c4a44b0d6c4eb5223a27e1bdc52889fd141e287c34e85cb1fa1488616382c29c2338444f5521f93be48762a589d8a4370d6c4f15219a26a2962709ce131421472663291c913bd485e2c4853123da052c36086c30b79485617089bc860b010c18281fe98232864608897ea42728744c189d11b462f7a729c5cd1ca5484618c831504c2085a907c9c1178e2732906ca0914022f1c4f6520b9b1a2572904ca150a962802903d0ef034d48161ab89d0a4070d5c4e15201850a274a8ffc495182147f62a58a32a3ef06ac0c951e98236006a057c0af2255478e24a8ed6a30b0d7c4df43cb866a0c62057d1d70796473c3258455015e47a21e5d1e30796184c43884111d060d3c37884c123d61b048fb8589230947de30991f7230947ae741843723da14c40ad8589011647ac8a051ed8226046c8f5806090e33acc438864ea3d737b400d5093995a424a856ca1b146a47945aa43cba3da16248f691e30c260f2c32591eb15720d3c05743cb9d660f2c1e68157215947ee16a9189134947e65228a531a7629b464951f7882a10442db51f59396273c6a58d34a3db47b48f091a8a3e727a45218a5113fa26844dd85c50cf223528f8c4e3168547be1ad89e0a3db47a4834864b23c6184c8f5c6f1230947a675983cb08c214b28f3c9e906b6459a8f2c35b13c9478e8d8918ca3c3156455c518d8b2a3e5a8c1c6791a722a6c8c69182a3bf165439f51dda3721c746498cbea3b742144d851d994921a7452751d788c212ec1e751d58bc62a6c4678c93149d474e4e582cf1365474610e8672a39f190c32583caa36f05748db4df79bee285a8e6c59109b51ae610e86b90cdd46c62f791b0a39705748d745258a4a31228e4cbf913b53b761978edd18a5471e4f48c53137546be21c91aea38b157403051c1941647045084bbd937a2ef44d151c3918e2b9437b872914b147067a58a08a37f26e462989e6a37b05640aa91bb8116006a76ecedd062546e659289e09d6f1ff437c89e91342292c75b89d2a3632e0425d91b0a36f05546508534a36b125464b51b38dee283c6068a1ea36305741a791af82aa14d28d6c857181a28728d5cc231e9546a6650852ca34f2b6c0f2518f94b2463c37c51a58662295a8d1c27f22053df64f18f7d1319468622a83a307912a064e28a811325467e4f489bb04fe0c528ceca5914a227f450f8a4b1e960f746118bfaa3373cdc4b85199941e27a45288a1f149626ec13f8495232f172c6bb8f4a866326e419889e6a32b01344f55175a2ea236a8c9d089134d4646378804c9bbb37744da518f93aa0b3c4de4c9f87ba327a2d4c5a90b561b628b9d1731a7d46364678fe6837306e412a518b8c763e2a8c4c2e10592274a8c3c7fd0df22f6c4e95185809a460e37b89e8a30334cc38d51638dd6458a8bfca45142227fc5268d3d1f8a28ea8bec41108b60f421a8c05d00be0d42206c40d07420f328bdc33f136545e652289bd13aa268c5268d3d04fa0b2c19f88baa2ef29844ea5129a252236226bc4d707dd45d644485e6a2e736847635171a1c21be28b7c999147a28fc4e58f4b184632128b6ca491e96293a8b5c6ff14a945a64038ac6a2cf2da452c516582ba05542975163809a279a8b0cae51e95457e13f8ac6816303ec07e8141016145762e585fca2b7279c4dc8a371ce6260a8acca0d22af125450e515593b612544ec512da25a281a8a9c889112a453c8a8d1392299453e51f8a17147a27d41ee8bfaa29b179c69c89b7034626725b4ca511486292c7a58b691a7139a67348a50a29728fc34e8a3ca2931d142db51479ab61bfa8a2c6f71485450e37b8a58a28309dc3a486d8a27f1bdc525512fa25e285a89eca330aea286289dca57143a15d451b4da39b46292289ccca5147e172c51e5137944228ec7a68a10a26b287c2ba8a38a267267c5208a551b8626e2898c54b146d44be2ba8a30a25b152c518512b8c2636ba894cb1914ed449e2f783cea24b116c1e4512395460ac2890c061086e243a746c34b1d19447e0ac911d82a60c9a88dc541144d44661ee8495080220ec3f541eb83460b740f551179142224a88ac1c722271a842fe511188b611842e0506f957e390425b906f095d443e6508532a21b1b6436982410c8609da885cc0d095e125c50950b1835a42c25ccc48d1731) (ReplayFast.packedGroup 6 0xb3c4e045258a4a1bbc3218a590c262ef2292c6ef0a4a17b434486410c86184c62689fd13d2351c0264e538ebe213c8d84d47937627a413f83351342292c1ad91d50fe23adc8f38a1f05ba0f7441b87f110ae09fc19a8967128e248414f86ed141e379c24a8d47012a394c3f451e79ece261474d8efa9d6f26844e982cb1d6d475640488db06261ca463dc20b18f5471619a827f062546c62018405088e12128d6c6f1141d17b637785eca33b058c3b95161908203022f6c6130a4a190c32091610bda1bdc5258a51137627a41ad804d066a46747a5858511b214c4403918f8202467a2f6c5ed22c32ef452c45ed8a6e1bdc5258a51238e27a4463835b22c114962f68524a2fb14cc3348324a28748cc52c513fa19214c2899c52506de4632675cceb177d449e4f6854b13e52c0e5818728a2430f9c1d34fdf8a6214b408b843300c13df629b8fde990b047c54e8f23064214d4864904b0292115c2b44863823a003e791800e8a4b1494895400f801e0c82292c6410a4a313452589fd0b12164c51c8a1f0ad61bb42b28a0f0652152c24a871d19d62f1a292c5250c82184c62686ef149626ec6428a1f0dda283c24a811d0a6a10dc29885371efa003c7c490cb06aa218a7bec11d043a3c8c33783550d363df2642c11d0a6a40143768f75194e3212828c30b2097156c8e24f75823a14d480284db09c2032c2874dc9a00a1382642c11d1eea412c79191208a4b312464285250ad6190430986ed2445321630986430c8214942b585850dde1bb437b8921128e259c5258a0f134227f452889bb1472152c34e8c730e4e070c46d88d911be215c44a8b1911023904208901519fe37241eb868115051496376852498ef1aa43be4af98d3a31da445c1970502070c0c5487180be4142292c6130c861904292888b0dde450c89f914714a2486434e88709117149432086430c262be429690050dde138426d850f019a463c8a38a4b134229444dd89d30d3a222a57cc5250c86184c37791430a6e321457c8355228e292c52889bb0d3a3df68e18bbe95f33484190831f027e15a402f822319b62be2642c537228e292c4d08a5113a649946424d2f8eae1f5a624c61322851c3e4b18943123208da292c5251f0d149e12783528a4b184c32186410a6e175429286ef23aa149c46691470bdf2efc86645278a4e451c52583dd13f914963208525200a49b2293c895228e104452c45258ab6157403084e102b2054c791441194962fec52843d18822118405783d10976149a1e8c41109760f4220ac63d22650f462f7841108c202bc30983d10c6a36ba057d1270bde02bc8d88d2f082a34148344415a35a449c20884610bde0f44697864d0a4a0f3c00c841522fa0d3c057853723620ea430990690a6a054c0a58c4903be16fc38791f9058647647be91dca35b449c20884610bde34bc292834f015e14dc1d4861320d2157403091d11a6644e48d64d2fa24e17bc208846107a210548be834f015e184c83485351a5e052c2df87451b5d34be2088461224e17bc0579069069e14d41e8841522fa14dc1d4926f029616fc8f38d2f1891479e30991e723f149be89385ef069e02bc936c11d0a6949ae19f89baa4d30d6c70852679326286450d89c503924572932c8931632451c5df89baa4c726440e489c2a4bf2efc4db51d5943e356c37c8a1ea35b475452051638b862c8254fd195245e2d9c8e445278c5a18e41e845258c7e191c1e840af815e104429384612362497c29285850b22498c8d6864d22c62a7c2b451ada4c6104423085ef07a123ee4cf8a4113ce26e44c181a305c60042292c525236202bc682925f0822149c23085370752498c2b48149064246b2292d25f015e104423091b10bde162493183cf07a215a400c864d0c72016c292822311f6458a931c6e9015d497e057841108c218fc323925ea307275c4c789f7197627028a2d0a913bd02be3098daf0822118489385890ad20524057852723620ea430985ef07a218d432591450642460a930cb1923b946ce4dd89e9066a495a057c0af08220ea43098a6b0d36164c89385950ad614dc8a1872711b6215c8d9512789761042057c411236202bc23091270a4e3c8c864525f8dd20f42921d1392485496e4e4854b1385491e9238a34a487222444a85e3229d22e6393869d1171435e86b85b8a307460c921525386ae27828f3c6f723cd49464f5832f24b547ae4d581a31321473e4db8a0b146a249c4c0510f867e3082208c41107463a0a812cb8513953d0e24a8bc694bf0b5452f48b9970a273a438d1470e4e29444fe8a4b143e236c2e58895164111564dc8a1d141a48d44e88f431305104692080af1f0e11548d880af0a56494c2f784110dd20d3a22ac4110c7e191c9284411a21e02bc8d8925f082222e420891b1015e443c92f852b24a646c4057902524bd1046057910f24c210448e7845524c5104693091b1015e443c92f85ef10e2193c20891ea8a573d3c2959248a3d7498c22a859524c614ac193821d0cd601840a291eaa4c3443c05791b11d06115486548b9a4c61154931852b24920c9c10e8061028a498445c52638a660c74339526182b6022a92fcf87015d4976357873ea4b729149228a52a4b312546cc525794a2491452152539f9222e2438c0af2362443c2f7887124a6495610f811d064d21c631a863710e1))))) (q (q (q (ReplayFast.packedGroup 6 0x221c2b586791efa351434e86a312c2250475889f6a2fb48a4725d00509b504e682585bd027214c218dc6e309363d8c0bc817b201e1c94354831b06261ddc0938e4aa2cf3c443b84c0b88720e9c605890ea283277c62989b0a26b017c2ac8fe1242d435e298852d04ab054c6e441ab8356086c12a4e8d887223126d5cb2513c52f4e21b8f4e962710dc0a380608e431c846424a85887249b2294ce8d00c1119e14790508673122c93f428f869209d410e81b104a9038623386c9189a1494521864f0c26144414789e9067214ac2b580e124e2464219ccc4d051e27a429284670cee290c525864f120e1a2c855812113d226842b583390de2435c02643398ad627a42e18967128e24841fa8613141e2a1451c85750aee4a842948d9706712a164f4896712424a6c7f39297118e154c572875525390a3e62685251486193c3098511162631342338677134214945218a4b0d1a241c3458a850de20a3c4dd4a858a4a292c52189a117a6048433b85c312ce251c4908613141e2a1451c9015254214a446688c70eaa2254572928516da29ba542c5251496290c4d08bd3022e184c82590510b0a36ac4dd81a3253649ac16e8a849b570d2c8be4bd3822e048433b85c312ce251c49086130ad644fc5079051147215dc80a92a10a5223343aa8895250a29ba233cc4d0a4a290c32786130a22119c589c52b01c21444309852b0ad62944525869d1efa499486b91348a57292c528869d12ce24846d5872718461042070ca0f0a4a268432785251486294433c8a4b0d3a42e44f480e1051f3f3461940e1949614945218a510d3a40344e9929b0ad6170c4b389210c261444184828f143e14ac7be840f14721e7444980b5019a4a842089115130a3c240b482e901320382147ca4b1486294434e900d2536170c4b38947124215fc24a828f06c229bc3ea8b13042a3ad40c388b511252c4e33c866118b6228c1a1888925150a3e5258a510d3a290c2e18967128e459c7a583bb11b6236444a87e911422fc488a8eb5051e29ba295ca4b14a21a742758f7d09b6224c1e9841088cf14943278c4d08ce268452189bb034648cc94f926b05ba2c4c8a089e9254605740ad852b17a54a8e1b5811d1e4644fa87dc91321f622c294fc9bb134215ac86b9219253e274c16589bb24d6450294fc0d5081d4a462c98c84a467119c9194a85941e170c4b389471242287c24a92910b862a1446d8b6d25112a163f88e1b1e2a1fa415283b305062a12948c55324ee29b438e5289919a4a1e11b927986c249ea8a0c967128e24844e9914318723b963f8823688cf1bc42334c7f8d4e0f842fd4467989a14945218a4b08ce193a3d8c88911024a4219cc5c306721aa47e39284867329bc3c0882f067114a645e8685253d0ce63ea86510eaa048476283390ad223344638531112a20140809279042e0c5a233ca0f0ca2170c4d08967128e248430985112536119c29489e9215634fc854868311b623642aa854b0ffa22540298775147232ec42389d32512287c3d8843108e21a9c2fd47b18b861254411828d05161d5c1d983df0f6114a64d0929b0b86184c2948a390a964a8463f928300be12248a0869b0e4e236408e8b1918a931fe4b3894712420d5439588db11b2225458c92851ffa1d5453786a7201a0dac4e94529891a4a34941815d0a51119e1e8856b18fe10dc2448467251a14dc90c91210a6a040477289e906b60cbc5929231118e1a6c402867104160c5a772cf4f023e22c263fc56b2536283c1e885c312ce251c49086131dca28e490c854b0aee4484950928718fe27a459288cd11a61ff43b48cbb1d8e274c75c898498ff4a0c9518c7ea50f4a6c46d88d9112a2c649429286a547259c4a389210d361aa45378755024201842b48ded153a22c2950c68324ee4a7e53690149dcb15ac94d8967128e2484309852913d24a5c2aa85530eaa4a7446d88d90ffa225465d928513a64a649448ee4a53b0d6c4b3894716621ca43548a6ea53722f4536889ca533221c45e8772a52f27a419786510b86259c4a389210c26144438e9231119a231c23d86a911121ff493b8cbb13a64a2450f849514de1f9c420828d051610c43a98f3307661ec2294c34b0a522a747f088b1043e4a5608e83248a53412c10e8a871fb60c9445885291e9d4a4e864830aa24310e489052918b3e1df442484830776112c2f1528f9d8a365a761c5551d85393634d8e4ca51b1a2c1e8927ea51749dc3aa528989d603545a152878aee29bc3aa855106861c72942c1c70d52403a941c34b21954a0622885e2a4ff1a2c21b855b08cd49f601a80330bfd3f9621b846684e309c47f24ffb868e3fea617c613075230bc057527b9ffa1dca93cc00b03860f8c2ff527787761a0c2f1527588e63dda6d5c72711b2228458c88db1112310c7ec8d3917ce2acc2268239026a11c46d58f76851f21043ea828ea4e70cf41c2467d84fa208a147c28f001210b432f86650cfa3c82938c5591a9d499634e889311b22fec39383d30ad64992937c1a31fb130964cc8c251395499627284da9efb228458c8c931efa2aca86bcafb09ee15640a590d6a4671494379522385d60bb44b5407f850a457c5f4807f154547e62c48530a3cf229446e4525989a149452a40c5818a006a75bc5cd0bf5103e270840f09b9351e13f89b8977b19dc8ea45ed9352) (q (ReplayFast.packedGroup 6 0x9d419481aa815f0374626813901a2038432585250e4e1cac34d835501be047c64292911e4643240578fc902b61bc421b90410a1a0a3a06fc91321f622c434689070872432479740dd8c2603843258c4d13fa034452585251486170c6408967124204e425485110b321b0450f83dd01ba27a469f88db11b222243f88b7d112a2c644038bef16b606fc19b86f1178e3a9c26989bb238e1b8c05a8aa9169e274c1998129058e2b1c1aa82c281bb03843258c4d13fa292c29281390d82287c1ee855903fe184c0688a430b8632044b38921015e1bc406e88db16fa22545ad8ea709a602d455489d306d607e206ec9bb07ba15642cc85c31902259c4a381e30e4e1cac34d86a906aa0a3c27d898524d6450c16f87770ebe01ac439884f0fca16a4409883510c246c45e384d301be0374371825b0d0a3e322d4c599095214444438b1917de2efc53b85570cee048495185a900c11dae4fa8b79147916a613a85a88d9710e460581170ac214ca360c5590b0a138c8be433980e601b44ac83dd080902be0578eb31e5e241a147c4c32196419c34841398ca2034429280e10c96184c2888c4d1242251c4b38a4b148627f450785c319020a3c4dd833910c22364393872b0d3604e469f89e882730d5450789fd027228e47e28f430cee287c94890fa82730d5450789fd1e86287c9488585027243ea19cc3b90b86221c58c8abf24ee3c447fd819d0ee21dd441f8dcb0862208c141875707ae1ee2147ca0f051e27a419c84a791b234fa19cca0f0b8627a4309864b13fa0ee44438b190bc619dc69f88db16fa3d0c50f83391472152c85443398b0a1b0419c428f8c9627f4147886111b21c9c395869b06aa4a0c34590fb1e864a4450f428f851e184c32589fd0b8632041dc888715d62c6455f92770bc6065411d84a711b6237c5be88811e86287c3658a390a961c742d084b706520234154816905f62612365c58520a1129e4b3894712421c9c354927a8823067490843b797de1b7c1da4305866e4a3a0ffc48b2519034629280e10c96184c2888c4d128e259c5258a4313fa170c0688a510cf21a740ff8a0f0de226ec18289e9236640bc1db83ad119a233c4638895114a2b94208865f0e5211dc8b0842c860b294418d8a4b0d3a170c4fe8967128e24841848eb1112623642088bf10e5211dc132806b0efa1f6c182431b98c229b478843058cf23c8462d8661068e228c3b8888917dd07fe5258a510d3a290c33c8967128e0ee47e2909916d234e464f8477110a1604560826517e1034662685251486292c2e1856b01c20c6c3df830501a2432489f852d086e0596089806081a327a44dd85251486292c2e180e10c9627f44b38947124215ac309822900b61a3413a913507a228e42bb8e01119a222444a8bef181603442a886ca81a3231c40288cd0fe2234451c8577243208a413f83350ca2292c4b38947124215ac365876b13a6129c6dd8cf9012e059402182c705461dec0ca810103fe14d40ea900501a222c23b5c27f066a0d8c3b58cc7238a1aa4092806b05461f6c7774e018aee26ec4f4827f12ce251c490856b238e14dc2a78531251e31dc080916911b10c164dd8967128e24842b5864b0c264a4c346827525462a140d589d3049e09f48a19189046e461c3fe87e9016a131c5cf8a1f037e400c18247bf8de20c6a365c7711b2e1df435491c288cf153c3418718863731342928a431496170c070864b13fa184c50783b908ce0c6c4dd86cb1e221a1491b46cb9242251c4b389e904fe170c36588cd1112215c3f48bef157e126c24c819d0eae1dd42aa809d1be91b2e4f4827f066a0ee42e1871d0a6e154c36585e7110a223c3f387f709560a8a365c9671ff624843b887d304fe0cd432885c3128e15ac0ce8dcb0fd2202470092108637313423389e9141e038432589fd0a4a290c5258967128e24842b581e30c261444148831b147204e462685110c2603840f185251242251c4b38a4b1486192c4fe8a0f08ce27a4148831b147215ac365833886370ee42e192a10a963f1434287bf18ee2334463888910ae2254402831a8f7f0ee42e188db11b2222442b8895100e0c6e55f831b095d0ce61e883388d9731342338229052227a4070864b13fa14945218a0f0772292c2e18967128e24842b581e30c26144436088cd118e222442b8895100a2fbc55f831b095e1fa42aa828b240d0c6e7b18179201e11ec18d46c184520a444f4864b13fa283c1dc89671242078c30991911fc23a747f38ffd11621a0c3bc81771bda1efc34d81a722ea3192233cc4d141e038432589fd0a4a290c5258967128e24842b5861308ce26ec6468a390d8204e636486cb0d1a04e448346c18d824142646c3b90b8615dc950854b1f8a323434288cd1112215c8374c8d8b863c447fd87710efa1aa4646889311b23dd680782650e5132361dc888715d641ba360c9bb01c2192c4fe852514860ee452585c312ce251c490861304521b045df88cd1112215c5f7906e97cb12dc257809d17c91b0654285370a962a7451c88b11bda1b04361811d0b7a053c7914467989a283c070864b13fa14945218a4b0ad60a3c23386771f8a414451c446781c2192c626856b08ce3dd490c428f8d1a0a3a63bc5771d8a4a3c3b88c770e5106ae10e8fdb035622c219cc3391919464629b8b24866f1a1419b4eb19632) (ReplayFast.packedGroup 6 0x276c88b90b8a2d30ee469c888515820f745fd9250a2a327645058a0714221b0c8a851619ec6454633c90b8a2970ee48a8428f93b2282c4e18a07132226ac33c828e9bc3378429584411092121289ac4ed168644ce26d900520e1445e510869d1435442689c8b211126225c44388dd0e5247041dc8d3a9bbb37744de4f6393f21a744ff4cf1a2962912361ca0b0d3a28422ded0fb0dd216f487d87410e6e1cec7b186490c7e191c30983710d361b0c9048cf08d87440489c91090dc63b2c4f289d913ae278490f8679176d16f687d86e921f61d0439b8f630e760dc431f86c30d361d0489c86490c8e184c2de8537029e16fc2838cf1220244243718ecb131a275c8cd89be9d973b2c14289cb1382352c1dc8c9ea20344e44f19101148d33c634d89ef1402285c933904d077233c44495109a21212547659154a2131f74372889710062c848c14ecb93da270c7658990a20328f45048a1913ee273433c83b9050a478a87dcc4d015e29525e9c09d17a542362a5908ca0df0a141978fe706ae44026f4cde9143d419e4e88cbb133d0296052801aa03b28dc50689b9124e260a7f2c2d5139d3ef68fd86fa9bf30e0c12b8df8958b2b140854f89938626945e6896e9e5f11349404c7da0963e242964089811231f429a84570a6139be29b909c9c93053c0ac80fc9a5f170c5204a93a2b241044e846bd886e2a4a10bc1550e7d02be0578595015e085c7248d2f0d79392610b8c4d149602bc73786410b22161c51c8a1f0ad627a44fe86ed141e3d0c2a58e4910c139be62689e9042e19044fe86431342292c0578f63143e0f7473789d3050a292c70088b106ae172c3fd8a510d5e1b3a458c8b114953b2e1ee8e009cdf0dc47cb4e0199762a9485046bda2661af439b4d2f8d9244ca624c36f190a006a61dca0923fa36aa603c9e3139a0cbc79745bd8d86053c2de4be188ae14d2554c9d924c635544e14217815e16540578f97015e0dbc10b428f850a0cd47de4217989a27a45258a430b8602bc10b85870e8a3b2c50f828f141e12547cb85a9865e0d541b889d3050a1fa440488cd21cd0a3e05782170e8a161c6268a430c2649c467c8a510cf2301c1474217989a28e44f4832f1496290c2e18947124202bc3098217141e152c38e88cd118e2344444885716fa225444092771ec6287c7a68495180a0ee41d987e715a601ec14582850ea6274c425837109063e5c2b5859e845f170c2a5871d119a222493b88c7100a215c1dc8abf1f8a12bc25b86850dc6126418a8313024a05ec2d44217989a27a41978a4b148602bc3098217248a2f9c46688c7100a3d8c117918c916332ec4e9422f912a2df43fe88890cf227a4197835506e2274c1428cbb06262684108822f0ad622c2117c8950ffa222411748b1943e259c4a389210c26078c32589fd07ba30ec1d68bc716b6134c34f84a1203a0f465548be0845f287c1aa86131fb219e44f4832f0c9627f41ee8c3b075a2d6c350869f203a08bc29886f1231d08be1aa89e912ce251c49090c904520f444e9807f045e1ef43c043d183c6259c4a382ab03a21f143c04217989a02bc528821707a233e2367c32f1632201c7f383130cee39ba1e8c595015d085e0578595015e3134528925d189a28e452886c9015e290c700906711261fec1e886cf0d5e27a452588b1042e268465d837113a5085e50f85c30c26192c4fe83dd22c62d6c13386f1042d22c66248fe523da14c210bc9e9137609fc1aa8a51128e248429b90c9235e471c76e82291bda22c4466818100ea1fa410b849f1a5d419e05786af189a27a4665835503fe204c3fd8e7d04fe26142748dbb09ba274c05a8be89c0327a41978b19100e2c9429b85950a621bc40808e01233d41061428822a01f0b9448d433992c20ce44aa4fdb9fb627d2801c8d713213f6e51e8a071e86285a7e4c9ed13de26a424a83049ec7164474e8f969e5f0a1418a4ecb9d3a2cba762cfe713c13a762c8815902aa3a7429a4eb1a3ba487c89692470cf23f9a753c9991976272a74ec40f1b9138061aa8f9699f31abc39b4c4988723a0a617cac323b5309e9048b2513b5302e59289de97a70254016481990323d2a3dfc7bf13712da63718c2695d308747ed40af815e44aa3dfc77b13cd1ee617089b48ef70d6c195827f23a91b2e28282fb015a05cc68b46c180fa02822f3c537098516a63b8852b9b9644243a845258d162f4a286d2150df902be0578c48866f179c5748c38860b09fc3f3428f93fa15645218a4b0b8614b43608423143e197c88b8c3a83571fec1584139892a270a070cbcb13ed03764ef827f136103464f7857513e502be29286130a2203440578c4d0a56290a057cc4d015e27a406e8a390c26038432589fd01a2292c2928a430b8632044b38947124204e42888d3f11b623644448b19100e037c5f783371d8a1d740d581ff8de226ea0d5c7ab04fe457c3f48085810a042a06fc88716322fbc18240af989a037451c861301c2192c4fe80d11496149452185c31902259c4a38921027202bc46d88d911122df444a8b1917de037c50f86f11d9626ec3548cff1e221dca06fc6130272313452585251486170c05788db112a222461786cb01be4a4492a88b081bf03842928139189a02bc46c8b190c26292c52185c311b622544448c2f0d96037c0ae8f8681bf14dc864871d0d1a))) (q (ReplayFast.packedGroup 6 0x42128f1c27f2382470c66f917d0b86413e91788cd0fd2125482751c3a382478c8e0835b2385479609586eb0a6e44c4026919518be276c4ec89df0a124792842cf5312e130be4f18a4d1466486c4bf8dab1b5a33ba562c35b212648bc19788cd118e234c3f887e915ca20143b4849b1e961ca41898315210a30bc3548eef1bce2b12763ca1112ea26ac9178dad1cfd2aa65089203132225d45548b371d8d47964b885751ea546c652289d51c2646c279fcde106b63cfc8548b250aea234c4bb876905a633ba79fc8f512a227145838f3ea3c7291470989ff23b3170c1dc9152a38703446f085c30772185c8a9832f092a24144ac8939045d47065088a01236b15d485451b391f2254c8d989daa27b278c526913d215146ce4f589e1137e2c1c5c451b1964a170c1428f449ddb28444c88a011dda25d28cdd15113c1463e02689e2a31b01344ec50678c3e2662586c99f13ce292452089b9161a419a600c017180139de0698e76a2b728348fa915aa2fb27844d98a45140e28c44be835b1ce5454e70384aea26327844d990491489415e4de89ff1346384c6594c5fa32a01344ed89d913ae454c4ef4aa59416286c70f8a3481bf037c52490fb0dce317a540d267154a2a0245fc8bf173d3a7671f8b2098bf43ec3748c5e80ff0d5c03f4c5f98be037c87d917d20ae3a74326840f210e1d0c8c68a409d3b3a7487d505798be037c82b8a4121f619346ba505781be29048be90fb18be037c3098a1d141a463c898869b20ad35d62e189e722b2267c6ba89b8a323290434d918f8b86279c50e915913f626e48b1827f1c7d46364f3899f246a26e40d182dd002145f606f90fb0c2645f43268707222e368c4f38a411da704ac19a8a1d14ae283476989fa9b4734cc52b91d91482287450689fb1b4642628c3c3b90136233442b84b6a2fb317c06f91a49d9f231c38f43d593ce287452b891d12ca28348ac8a4113f626e42e183b904fe360c76b917d22322364342844b0aaa3b3c1ea517d93ce48bc46689b904fe45643f4469988ca1a628b9ca111442216c4c34e9da22e1c3474e873aa2d30ee44ff513193f648d41dc8ad524552a4e4cf89d115261fec65d459d94821c8c50e8a0d226227ec89d8c1681bf167487d80df171a317c87d863f149a1924772c9b512c2250448a899b13c6486c91d82dd1dc934ee1718f2c951730345ae8daa838b278c1428a1912fe0b5c05c81c51515167687d86e921f618fc06f8b8d1a7629142e189eb0c8e27fc32489a30c2628442ce91351c261bac8b489bc8b3b43ec31f80df171a34ec522864713fe28441dc85c313d619244d186131476152c62f89bd04fe0cd40d1859d184246d44c382cb144238b44ea4eed8aea45ca69dd0fb0dd234ea6c2c27f247d34ee87d86471a7644d431f86491b0a244449f89f512be281c4f08999142e125437589b304fe0cd48f782dd046e215c3f887e9076a0a7c6f385cd1dd9361687d864701be34ec89a863f0c92184c2e18c5f1b0a23e44a989db131a27648aa893313ae269c8c983dd07724a6c16e833f192e2dfc70d8553251136162e186490c8e45f44c78fc91b0a26a28bec64922ea0cbc2e1917d22ff264c4d682dd04fe30828bec32f0c263b4e24a83dd0772170c095827f1b063b4c76b87e9112619dc8b1872523a945d64808957126e26444d588d705ba0d6c7724f5b850a3d6a80ac81d0fd520f61dc83dd06b6170c8ba813b155a20d4419883d11ea221c5758ac10ed234b494d8bef1ede40528bace0112dd45a613f81a30fce221455f516187722ab2899c18d0035378689790a89a77378487d80df171a192432391331a764542068d12701a242a2661c3dd16fe0d6c2e18893110e2c644118bef1ffa330c354929897070cbc1ad8b83120a256449c822f14012e0e1ee8b82a2a3276c4ec89d713be487c8a950158b8649f4942901507ba0f6c4ac8772a26743ec31f80df171a19243238613222e13d4375804d11f2254c49989d7243e269c8c98971245e3bfc4665117a266137280ad27d214217ec4a886a70ee5378687d863f01be2e3432489e11a77013462fc6eb21f52b76856869d2391037e87d86e9222e43ec31f86470c26037c51e8a33148e28244fb86790b7b0ee40c0d0bb14da34d206fd11721f618fc2de864722fe454489c86490c26037c75888cd118e222444a8ae515ba49f462f818113f248947a54181830227944b18cbf146a47941174c5f947e47bc7a54aad806e0d8c16b8c5e83030ee433c869d1a724264442888d153600d41e983db07ae2b04556883b119e136c5f88ab30cc2405427a8181132e24344ef8de112f5327e19a812a81bf037c64f89f913fe27d48938f6301a2310a64fd139193e291450b8cf1225e3f4264fc3b91a76327c50d8a35248e454e2ba8c16993f19e434e9243193e233490487189a7744dc5788d3a81bf44e45028a0113b224044ab893713da281c50886c30aea2fe464088d901be442288bd0fb0dd243ec31f86470c26445c4f18a3d148e28244fb83b9065e491288bd0fb0c7e16f432486470c2644d488b89f913fe275c8b089f4a22f454489c9117148a285c678914f23de12541ee88931986208a88bd1510772445c52989191286258c4ce8a1b197e479494d849507ba44245bf91690d061bac8a98ddd05ba4a228b4d243204d445e33c91691442) (q (ReplayFast.packedGroup 6 0xd6c7014c2f865e170c7748c2f01360a7c3f987ed0fe2225c3f38fc90da2384c4ac893906b608da617c9871256252c4b9897706b608dc44a86d0861b1d1c38a84ed1a0a2e34555869b02560c347378c52958b28244808957140e25d490189c313da28042e1832f050a0b4c30b8a990ff6221c58c880717de2c947178dfb06292aa60ca8abe91f7234c3b49082845f1bac11744ad85ee23ea117caa9045e12b4100911709ea2b1451b854b185e23348df4c2f90ae41d44dc4ac5895a2832554c4ad146e12b452484ad1a5e12b45068aa91a8e279a554c54b245e23348ab87e88b3b0a147928cba861b424c1868155084614d2256c22f15561a6c5c691390e821cec375815502b20dc429a85312126108c22b843d074a2b8c758830d919a233c3f488a5061a125450b8ab314350c365038ab3141508be117859d061a12b4562430d946e279c18691a505ee0c048ad430d858e0bcc17e82ff061a2aa22cec22f14921bac06f822f146e1d2c38a859d09e213d48be812b246a32322cec22f146e1bac8d280df0b39302e84989b913a2260c8df8335059a026c74c459d94ae16746058a0d0a96279c50e85751372260c8df8e711d822332605c509007e41a48368420895b0b1c5269239243636ac6178b191c5a13d417f909316122732117c22f095a435c29884f102a61372186c54b061a27548e689a2861b152c59288cd11a61ff43b48e3312de32ec4b5422f845e0b1c2568ac5061a243449e895d146228144ef8a3b142a170c1ad8495181626c406e8c898fd208da605c2f305fe272456e897a861b302c644854b1bc2013479f830c9bc30bdc1808de098170b1c17982fd05fe378490f854b155108be117890d127a257450289df14760cbc1ad8c0b0dd626c406e8e0312f638b427a89c909ba0b2405a8e7b846e1ff45f44e0385be026c6c1cea1046d31de30b9244981708bc5198a3b1462170c4ef8a0512ba24f44868a15092a1bac4d880dd1b061fa446c88cd23923d7453b8ffd113a1aa480c4add850a208c3fd8fe28d9b12542e18b252462233435386a910ae1fa43c084af05160a347ce422f8dd61b3411789e31412293491c921b1b5626d413f8f95163225fc71684f5139a2b1e1648b08953f2a7c4de422f8d9a1bac11789eb142226f413f854b1f2a261c71684f513aa38447c784dc845f1b3437584ad158e08bc26e81530a6108be2a5922f119a215c27884f5159645f4646892f129e269c4d4835b045d2b1e4ec890112ae24dc50389ab04fe0d6c2988101158e440c403880b0d061a1446c88d318ee34fa366c6cd158b48e489e47af9a7e360c46c46cd8dd612b406f851118162b1438a8c890a9648bc3d788c715ca201409591c915ba14c48348f3f0d363f84080827f07960fcc10584170d9a19ba644cc0b13b228044d5827f065e0d6c5aa88d9100e380a605c9eb1422291470989bd04fe152c5df85c31e892b16605854b0f5e14248be85c3158a3cfc4d34c0b93b2281c5009187065e15d42a8854f21561a14480895700a6213c3bc87e50ee21e9450892090aea34fc470876911be220446c880711b62df41ad8c0b07ea1424776897503c605a42d28387090601a41394c0ba412449c90683dd0dc639ec26947b1909a120a3d7d19b23861b8c06846d1892a170c3ee8a9b0772185c8b191190bc61a6c3d744ad8f6214dc28886d1095a24f44ae8a31140a277c51d91451816170c918847b119a1aa464486eb01b932263f484950b011b4629b8a09149a486c89e8dab119a215c3758703025641e426e8e2d016a32244e644ad8f6214dc36886eb0e061c14095911709b613741f3907108ae10f42b48121028e050c25689d9245e0cfc46688570fe23f044b88e2d1a2e26fc8c98c38895b013413f8d1722fa3b1c54f835b0b8609fc3288511245e3b7446688c704161fa4572880509363194563810b0d361aa43d5866f0fb219dc777827f245e0cbc84588cd11121fc42f484ad0545317e30c8fd8845f0cbc30b822e8da31ec4438853701be461c38186eb0e0a04ac8348f3f0da2317a79fd18711f2254c4ed89eb22aa27842ba8b07245e1c9c46686a910ae2df478a8e4120c11b46026827f0da2470a6f0d1872366461c79f91b08da300fc79a841d0da20fcc10480190375317e8be85c3158b2b144c389bd170709fc7ca4ac5958a09fc8274ac5a36a26b2068c0d11bc2185c5c14a9f9f2a261a3d8c12b0dd614dc06f905d0e2a0b1c3d8918f060230ba3d8c0df0e2a0b1c29b85110f62137405a907108ae15a40908a9f127a257450289df147645048a2832f06b648c446688c708f61fc4402877e953f0b1c2888a9f158a48bc19f88cd10ae1fc47e089711c5a0c04849908905392b1654f82c7009a0c0417b917d0b862b144ea8e1119112a7e4ec918d06023b1a3d8d151230e4214898804d232a2a7c2e18c5f245e254c4ed8933131a1a9c35483f5119a23442ba86190f61461e8e089d8a0bb04ac29b918713c628245268a33243644f4739905ca30f04ac375853723c6131427884f522fa32345028ba52282461c4bd4c8d991a27644b8922f242f2d747e04c8d9d8e09fc91788cd10ae2b2c7ca892b12e6252c30b8987191a42a28f2c09b1be9478e09586eb0a6e479484291519462281450a80dd2282170c24a8f44a10b478c4ed89d913d627848a8857519be) (ReplayFast.packedGroup 6 0x8be27684dd0e86421a0e2c1c5045e0bcc89a43d587724912179c1c5045e13b426e80b500fe0bcc3a180d514ae24744a2896513a24814095830d850a0b2473d42f3838a08bc27684dd00fe037c38a86eb20b60bcc8d28cdf02a614c429b8c0b14190a3e1428335059a3cb20e2c07f148201fc4f3807f1492071403f822f20fa0a3c3a18ed31b450a3e03f822f0b321bac1ea86eb23221cda0e2c07f149208bc281807f0b860a3c2e1822f00fe0c340e2822f0a0601fc06f871506020bfc58641c580fe071452446cd865e09fc7014399850a0b4c5f541c5845e140c03f85c3038a0a3e147830d8e86456418642f385ee0bcc8d2430d8dd604ac197827f0fd223348c08fe70cee1efc52b428f80fe037c38a86eb05ee35d20e2c07f143a0a3c16385c3038a01fc18682fd15250c3624a832f21261f9c3f6812b053e026c4c1428f845e140c0e2807f01be1c543a186eb14ae260c4e88ff31371071603f8a0c82770f4c23e841680ff08bc3a3807f09da137489a848d029a16fa03fc22f061a0a3c06f807f05e60bdc17c813b13c245544d3898d12e200744eb85031516262a09dc30d00fe438c17c82f705e608bc147832f027628f450c89b5133625fc24a827f003a34ec4fb83a90a06240a09dc30d00fe0bcc19782f7055608bc147813b122224fc4af890b142e26cc4cc849504fe3a6c3f687e722722e3452291ef1c0504ee186807f05e60be4117828f058e1d1c37a80df027604ac545898b185d04ee2e1830d00fe0bcc19782f7045e0a3c2cc813b22fe2e9209dc30d00fe0bdc117850317360bcc17c828f058e1d1c37a80df092a2a2c61788f1125e253c4b689a9137a26241ee8b7f0276330c3668835250a15542a9929880ff08bc186828f058e037c03f89e313c245544df85c3038a141c17f8301113e269c849898d221e275a0e2c9db13c61d1c06f8971038a275c281883c838b0ee41ee8f3717be263443082fd15d62ca44d3407f845e0c3414782c70e8e037c03f8a3d139a28641978357050a12540e28399153225fc17f8301113e3b945cd8a4d171a44021ccc32f0ff61ff458c8823194a2e345268bbd0e35071650c82c70a06141c4fb897f07723cb44da82fd173607144cd407f845e0c3414782c701be01fc488893f12be272c50b8357050a12541cc86d105fe0c0444f89b3133227d465d83dd0ffa380411b9139171a2912368c2c7142e12541cc897d01722a643fd88011046207489c84d1171a0f744c589f48733140c28389f512fa0f747ac8a9880ff08bc186828f01be170c1cc86d1065e01fc17f8301113e45fc4f7407f938a0a141ab832f12722564482874701be25dc54089ef0772185c03f8a211c062ab44d682fd13252a063a3883d891a262c2df814f1a091b462e1828f0e8e037c24a883d05fe0c0484988230ff6224c44f86d12305227e3a3848d173216dc0798f35083e0e848f0483d8b860b1c3a380df113e262c41e8c6293171d1c24685b720962af436e86db0d1a1aea44fc7471a0a1bac095832f2126053c2dd85bf0a6e123442d8c628733170c117830d051e1d1c2cc80df0a06141c631889f120a256449c8ba5138a0cbc30b828506ae01fc6468d471c060bf44d6407f938a0d5c14286170772256448285c3058e2e345558a1b0d36413469c8a8121323b5c44282fd07320f6c5608a7f100a26b403f85fc913f1d1c281850718c6170c1638aa9107b32341ad8a8921260a1417e89c11316227c41e4aa98b860b1c3a38d05171a2aac1aa869b1512424c17e889f1d952a2624a85c310461fec4498a990da22702147ca07126e255c48089d9058e2aa414784dd016a1bac095905b04fe28441ad9175046e0bdc3fe8be913850a3e4ec8a07051e0bcc17b917515162842147ca0914022764554832f058e1d1c2cc89c324060a141478a89091a16dc29b8ac4851f281c4ec82ff060245d41478b8d14212b164ba8a99162a1fea554c32f140e282416385990a0613b42838a8905e60bdc4d59175132209fc45d8a110cf22e345054a898a222b12186c22f0e8e037c38a84ed061a278c4ec89e122aa1d1c38a850313ae185c1dc84ed13b60f742e1850712e224cc4a988f900862aa44df812b1516026c59482df13d62a2442b86830d0a36ae5bf92889553185c1ee85c301722f7c79b8f3910c226340df88871552081200ec2e30039351e5d289c522c2264a631c96f050a351a186c22f18c60c32646ce1313fe28844c389d507ba3d6a631c0df0e8e1c5428384ed0a061bd4375812b065e09fc5458c8d18c624544a08961141225fc526921b1c053236095827f065e244449f895f1cc625f46468a4498c709fc6318c2f05be351e2e1897312ee1254697ce3f0da130be13f8c2e98c7010c4808957126e25d44f68a0114220b7c1ee861722ea0d6c11b8c07912a3bfc5ad81951c8d2a2e1b88d04861b08bc06f87470e2a141c27685030b321444562830d147a2e9c4e5897d13ea0d5c169849501720a141ee8c62861b1444117859901be1d1c38a850309da141c562830d12fe273450c89f7065e0d5c1698285092a2a641dc87fb0ffa2a2c5758b19100e208c40a855509662f9c6038e2f062617240488df8861b1bac2e187470e2a141c27685030dea424c1868d2f137a26944b689ad15bb125456e4d2f865e30bc16489d512de23d44a88931191b)))) (q (q (ReplayFast.packedGroup 6 0x493c3f4469990e21a62045c5651e4641940454eed857e418c1624ee98e561c9c1aa869b1225322613e835f05923222707ca111476152c5108e0f12d2252442b87f1226e2f4c14e4ee596ce2f9a76eca111476384c4ea8d3d0a963b4e13e908a828b1bd473b8edd0aca055c0ad815d1a420c9c791853306a601740a2808b1da53b7637a84571ced1c865008a09140e270c36189ed06be185c8844457823a14c429a84571a4221c42b48325028e1c84769ced3087a00641114ed38872087c00d4ecb940228144e18a1117123b1e5b38bbe9d430dbc39d4d79850a35e273bce770b06292c75085c321993a8673b858313d23a8450741e183c20812750ca1f092a28e44a38921219a227c2a58b250ae6233446888571bd222047a68d6f180a0a3414583b907661d4c3ac884b0f1e120c2d3816902ce027a73bc583025535f644990a08893173c2e685c30dbe0cbc2a5871d119a234442b8b7d11023d345958c051e863b446f5859f00ee11246be4c1b98360e6244fc54b092a2c9446688d110ae2df43f4888116563d346028ed1123e0a341458af30b421d440b487af8f12027a2c1c0d10b06227c2c389e9141e287c24a8a4b0ad61ebc2e185cd0b9e29641ad832b04fe251c4b38921215642a469f84510aaa236c46c87f11632201c71787b48f5f1ebc52c489f81a2292c73b85c3141e287c2c1856b1472227c4f44e7781a239da2fcc5f91ed53a763248a8881a3160c2c480d09d23140c7934e558dce2dfa6b8cbbb130d2dfe5dd897c81a3160c5bf80d1143228242b591fd1466278c48a86df177e2334748889f10ae2df4265846b1ae103462e18c7b0b2a170c36f8291009a39546ca86e7148a44b40688a309cab0a44373917c913f1b7c148854b245e227c74888cd004a215c5be839b099532f636d8cbd0da92dfe5bf8a1913c6282424a8d2f146536560ad815119ad347e255829e99f30b7c4b74ce5859230e414f819d1b292dfe5bf8582991b0cac13f8bbb11ae25aa5bfc29116fe277c90f85950dce3cfa63dc6e713c12dfe2b5827f0b2a2dfc63d84950fd234bc46d8d3f147531ee90490a914412dfe13f856b0a2228444ab8a01140a24048548d3f21560d6c228855111b623643f48b19100e12848af8e2f0ee21e940854879893e0f7c60c4875849e17c2405c8a50fb916a646c8c648b0701fc52a807f1496160c2e58a510b86290c2e785cd13d20cac646827f141e251c4b389210d1216a44058a590ef61fc443a85530aaa1ed243ac35b246231ec5bf480b991a08a463e47c38a0a123468f47b58ee21dd43a887bd012a0a7c15182dd035116a63a28cf88b0701fc4f4832b141e287c24a827f0fce231c38d8b2508a219dc7fe87e911b63234525829114aa16a42c18a5906b647548cc458394aa0cac24a827f0fce231c38d8b2508a214dc7fe87ed1776261441188610fba225c372880b102216644a38967124214443918ce513fa0f747a184d1016a3a7430f858300d211ec30081bf0f6a08ec7178c3919320d5491089d28f6b1d543ae80530f6a1f0c3d588ab02d639543438bd70796084c0e845838b0621d443c87550ebe0d647174e9d904621841ee87dd112e2b4c74e85ff04ce3fc2672c48d0a0a45222d4c94712ce248433c868514a21d542d48a5918ca1aa44068a6e8b531abc3a285a90e79323603f8a4b1d42172c52889e9052214446728723191a2952760c09d0a9a12c2750c07f1cef28e450f8a0f092a34bc4f44dab892a36aa6b2c4971ac9380e19f8e02952309f45484015802a39da00fc06f003d3a562cc9048848b05741224e7b8c2e458a389c4970e2539c635985970e6d39be3598e478e8638fe28c87369c670acc05d9122807b0b7c01e4d65804235923bfc47b0efd0c361af830c8e43047c39045f9806617e21cdc035073522fe16488be96ff09fc76e480d87c22dfa00fc01f101938b630c9284897b12f49204e018b9644526fdd0f501f1080682d82009bf314e48474df184fe40d25f4c27d17d1222e2e7888a879709fc1e54de189c633a2063c4e9018d368e24690949b030c24934422f8b0a08ba6bac44324e9351e2218f7691d70e8c4754d3b84a63a52697c27f0a963d146294cef80de01c41c5472d86c21aa43964ce59242251c5258a0f1472287c4dd8a592432125413f832b06b634fc46d88d911be2df43f488071102387c2e685cf233e2bcc72a8e4f1b01330e35081cf22b932462ba8cce991b01fc6468c91147226c41708ce4992332444dd89bd0d5e1bec8fd8cbb86e21cfa648cb8f04fe037c5258a1f14b212542a58fb10d5e227c46683a91bd2170c52186890be223943374c8d941e2e3c4d54c7180f24842631cf45245d30be06482be982344e44114c0b982227325f6ca0112ea0e644e14beba2e626f25dec48f0db92e9614f83050fd92e0e4e189a5139237c44b7407f8dce01fa55ecabd14212c564e48cbb132d2b161098bd8957b26f44f58a3b1706261a556c4a117d92a4604d82cd15212aa62848c709527141c5444a8b8a0e0bfc38a4a8986021c52366c35b0d992a0616482d312d9262e5028a01142226ac4ba835b1cfe36845aa4903919a48ba44fcc91245d20f60a1815e8f7f0d5c4b746d1a406270c4ba82d3140a28044e1897519de2cdc1cc42f3892a170c69741c58e8e140c38a889f131501fe03f81c513cd) (q (ReplayFast.packedGroup 6 0x1acc2ca8baf0e6e46bc53483ef208e182431b86c902aa0dc4337913f04360772534c6b30e6e1ba43a644918dda3b142ca91310dd245142ac8afb0a5a040484e873b0e8a34cc0a5811b09222e746d744918ab229a41d284330c1e12440ec85b909f645244f4914ba0de274a8a4d0e10df545168a291310a6e16548a4869b0d621ba452a874d0e7605541b885350846477437d88cf1fca22945598a40a293165476290a4a28b165484e873f0d6245062ca86e9213a44ae3a6873a8bdb29542f686fa94d329a400d45ed8bda18848e94ec58dda184c898912b0c6e3b127c5c15506e2413429a8019074a3e2a762c6e90de2451c8f94cbf9a662c644509181197e2acc762512b8dd244aa898c59522621ac489ec36f0e7d44c62ca9131226b047457d51318dd244663a68f3ea22b294433c8a42a2071884311898e8f7f1efc4b850e387d2105a852c73f02aa413429a83a50c112aae39f8155209a14d400c83a52315089e3588aaa81af0dbc08e80d68373089c0dc509b82a60b1283bc33f21e93a6674c8054a0a306745564b3785662cdc87b504b902a233402a91da9fbf48ec4f14f6383b20bdc6868cc89eb3003c431c59506de218a76ec36f1a4d115e22b89b2988f1ff45ed4bfd988e1c9a045ce1307a9003e007808b0032162408e815d0aca49243758d21159e2ff271dc9c50272132a67cca1d22b2132a045ce3b19f21bac007811d02ba022c00d84391d063b2e69083208117056c0ae808a9c77003c08e815d1a4f3d641934cf98b12003a62eca411306267c00e89fa88bb22242f482970fd1115e50386b716fd003e22b807f08ba33e4007801918b9003e22b807f08ba33e4543801b24da0e94007807f08ba18cc22b8cf9150e3e1c29b870f0dd61824307869b023a0c84095835506d6077454991152205003e03f845d0c66115c67c8a871f0e14dc00d8fdf0e1e1bac3a38329049634ec36a869b24da04741d2800f0c1e0d541b581dd1526405c8814cf98d5a414447fc21d0d1a19ba22ec45d003223fc62ec11d20991c3e87c8d2688bb1c3c03f863908ae1c04383845d029e218a387c8ff00fe091c543870f00352ba60a7845c91ff2ba410f845720a2016c6428355023a14c447f832495d3115c828805b043a2a14852801b17020d5457488ff8a6e0ca447f869b202e295a543c11f150e2a72567c05d159d2f864e48b9f1361294e4de8a53148a171476e4a8797c23172390c65f23ce1ca206bc0d702ea057a387c3a524d91ae692d8f888d6f26cc13e89ca87ab28444ff89bd1346261c00e8a4484a73b2c4d542478d6e1822068ca07142e29148978e8880ff03440a2858700fe0dbc68241c5950233e2068c1450dea04ac0e280d10b0a01fa0e2c1c5028a13b42c284dd023a056400741c5828a162435c86e70dd604ac0a28a87038a438c123906722f245bc7b1872122320ee484d833f20ee0f5492287250e1d091e87181450d721d1c375812b0c922a4c431835522063e1c29b855d209609d488a869b0daa094c1239294838b191c0e24da382a60afa543c6b90dce1bac0a290e320a2087434691d1150e19bc1a783f30d36368c8988a931c7604746428531064a0d5429b8329202d2a4e3a38649152544c608e8c8518fa14c41aa821d0d1a14dc192866f22060ca434d90168d731b9c506812b0d72438c4e8827d14ae44e450e84950fd247d446d916c8d731ae40a250e3a1c60512893c5cb0cc11ae62c4811d1f0e1ae463e5103942228844ea89bd130e0cfc5484d7784fa35da852c5891909419e5cd906713e90f568528a1113fe29141ea8a52a14b45bc7b187210772429445c92452206236a833d0671479426e8b7911911b61ca4852924d2016426a891c72b16ce1c6a88cc889112a452c8a7500b86be352a71dca4d142227fc52289d5137a268c19f900b04fa38ea88ac33f202d443e13b824104960c7a884c25103753f7e8258fdea2072df45058a471e8627e2880c7ed187104e609c89c4a06709f481946b98d72087469d8324a1eb09f41648f92990b2a1408e8c852492006a871c11d06d63c8c82591f8a133026c15146c38d86282248cc9191286258c3b95095922224fc4af8772962b2c544ef508fa0ea25c2844c2770db93d8e4fa89f71ec6263c80689c0a0eb152c83a44578dd6115a842c679136d41f62a589a520ea25ba83cc71d0e36491c33c912c9a3f09f419f835f05922c2458c87ef1046347c38e5075a42e2efa831c36b057d41862a58719177e497c33c89b2953f2a7c4de48b9917249343954fc989ba3f24827449384fa380a22dc41f083a116c249505d86be0aca7cec97505a6270a0a2c1451f3a164c03f504f82a6413629a90910a612a7e13e8a9ea06b0bdc6685019a3562fea805c2c905a226225edc2c917b53fc60d985f08ff3026c3fc4fc989b613741d290709f3b1bac0a2859308ad094e1298352971703345c54e079c0e2f327c7d00b199d3dde42b87e9095e0a241438f9c828b1bac0a24525843e0474192852506952dee24a8b7a9eb71af40304d8d8aea152c24a8bbf1ea6233446388d110ae2df457288811c823b4470f8b851b1a326a7accf2304453ade1ef8eb68bf309f416485f919113cfe2ca8ea09e6f09f43f44ee793220b744e1926304fa3daa757ceaf00a9249e4938ee71bd531261b7811d249216545428c489e4f) (ReplayFast.packedGroup 6 0x1bbc4d347bb94c22732368ca6113851afe5fa8a168c0728245fa8a06897f17b44fb84bd8c4228f21e3c6d113b10c0e53089c485632c6475841658ffa2df41588b351d1103a64fd8dbd19f1035e53089d0818f031c07480d70b0e1d1493840d78de20f1c86480e901ae1abc2b089071bda3a3429b85950dd2031c0b2801b097a1cfc1aa814f06e2056418187ba897b1cfc0a7837102b24524181c4ff014e0c0a1e3c0d70b2a03a43578ec482cb391407440d78de2031c06b83c1078e165407486e902ca12f425f86b1194214b429a9071029614dc301913f236e006c47786bf03aa0b12477c03f11dd12fe06b8595236e1cfa0b2c0d70b2a328493640d78dda12fc0b290c9045214dc06b859501d2031c37486bf14d21cfc34d86b1150e13948294a878c06078c4738921128e294451c89bb13d2290c50f926b130a471c7be82df02d2231c409801104b63c7c3ef48e791ce1bea534c0d702ca14dc25f83710d7d239e3dc8c0117ea26ca3ddca39137627a44c291c71b5a39f235fc6e90b2a2e043dd44bf8dda031c27f816501ae165437480e9015e1afc3588603007e1084362873b210e053c25f88ee8d7f031c06b85950dd203a405790a50c062bec8ef8155097312e429a416581ae03a41a685950dd2031c057852d0a622a1c0a98a691a5a046c0aa873b058a0afc35f86c7060e07540f988e702c934b65348c498b2a32ea600cbf5163e25f2534c0c70b2a14c407486e9015e035c2968a870dda04045344a8789fe054c0aa84dd0e761cfc36286b120e5035e2ca8c491a5a15848648c0117022a1c06b4c7d8b2a44f2624c5950dd2031c07480af09fe04741b7913d0a6a1cec25c86c5082d2e0606384e51f912bee27f8efc8c07180c88a8afa815f18d40574b0da1a21be257dc9bb13d2290c5258fc313411eee93087fb229227a450f87bb13a529a68a489e9222a452a181c0f911de00fc18147bb87322612301d0d1228d121e4a78e051299107616f8df081d3121c2c38afb023603a2209cea713c103a637880e9090e161c57d80c70dda15647f086e909ee10746248c7d00362e040a5815304362ebc2dc8a5b14aa104c26088ef0f760c1c30147bba3ee07548b8441d81d2121c2c38afb018e1bb42ac8fe109ee130c0438c4902aa054c5d78b0501be0fcc20e803f01e2180e15f8b0c897700fc7bf44878b2a1ba407486ed14d2296c6d74415a3121eea074c4150ab2161c2968ca1082a161c2ac852d0dd2031c3768d3315f613dc26186f1011a021c25d815302e2085c0aa85b90e7e121c21e801907d203a48498ec9137649ac8c48f8c81d303a415f860301e21072764ca5d0df2184c307841d007e077225dc4150b0e44d220ac6f1082a12ec2ca852d1942105637686e9082a295225cc3a5209910567649141097216547c5853520d6031c374855f087a0fa420a84169f1716543748155225505960b28f878866006a55bc3bd156e351a78fc5c520a20c122c8c44d088e167a1e8c3e9074d0d66020841a818f031c1ac83d10d5e16547d340c78dda1ba42c883590b2a0f443578f1f13d2031c06f8a431d8a1bc429b85612192157c4dd91c7120e123c46686d70fe209d446b89a09e3f31241ac4ec98dd20c3a762cfe10a5a14c421b8113120e47b2722c6af11fe4a4a43cc5cd10f1378e08583189bc306fc5ad43d18dd20f4452a447f85e20afa1acc595018e0d642ac852d200a37842ca83590ab22bec08086e908fe287c52a8745226a32bc4f489d3065e0a141ab83151012052c3fe85bb073213ec4c2447f8b2a0d6457d83d10e8a055439d43d1818e27ec5bc8a48842f1ad410b435986b2165406391170972031c86b43598de21ba42c88ec513d2031c50f8a511496172c4fe8967128e24844dd827f06b214dc8e38c63119a127c2508889112a391430b8fd91cf60674350869f14e10d6637485911d8a27a40638a1f14a2292c2e58a3913fa1654298810108fe153c2a886ed1376292c5288967128e248452191150c2e468c18d83590eaa378c1e8447f93d226ec13f8a3912ce251c49091c718c6231c468849f0942201444083cb0422084c3a98de314de11fc2cf4ec58b221ba40638a1f149627f46968537219230044e986f114a2172c4b38921137649ac5df827d21ea23343f4807d112a127c72283dd0c2e39ec5ad869f154534b62ca8f8698030db48984bc199961afc39d41b184ea06c4104476b85da260a2f6c6150c3627d22c8c6ed018e1bc42c840e181c21daa2c8c0e1147a27d44d9861b178103865fa80e087a3292c5218617222a0f7452885cb12ce251c49089bb24d629dc92b88cd118e0eb44448b7d112a3c7c7648fd9178e134c2ff869f02f212841e8449194ba1bea063c6ed092217b47388ec50e8a16445d78c01235e1acc3748f8b0a6e1584864855f120e123c3378ded0482006c36b86f106e2053c30986370606031c69686f7148626844f4923d13753e2e84e8bae9d8b17b42488591175e29a40ac91f098031acc55045ed8dda12442c885ed0d62332c85286371f1517b624885910bda157c6008ec4a27f046c8264c0182aa0564600904d15fe006487c4ec58dd212447628591225517b624885910dd214c484e8ed902a62bfc1f6801b198a1bc42f68daea26304747914ec58b2247c40a98afa89231244762858715f605545d74ec58922))) (q (ReplayFast.packedGroup 6 0xb5417589b913a2267c7be82af86e243aa13dc2d513a107961958de70f6906e614289e682cb1654657411b82ca1b9c0b28595018e01fc08d86b30e6e2ebc1138f5902aa05640dc853109ba0794386860a8373031c0b28f590b2a01fc08d8baf0d66089c0aa81b90c72182c29881e590e21a6470a866e8373031c0b2859500fe046c3598737175e46bc1f787010c11046e0b286e7018e059403f859502361b3c13d81e5018e059403f8595023609ec358869b13a21b3c39d8f5913ce218c1ab8285020212e429a8ae309b6108c05a80cb0e1a32fc30787fb037e0abc16989828237031c0b28f590b2a046c39d81550a6a108c03f87370d6234cc1b8869b13a2279c142857282371ad4398811b02ca1d040638f5900fe1654834906d0572202c0dc431199c203e215cc2b9209e0c4482642b987d23d8c85b41b982ca1d042ca80c720da41a435a811b1a663d6403f82b9209e4134080814b0dd61c14381909319c203e46d683c70372412c837885702721ae215cc63907d21c0c20b41b993b627846c5908c82371ad439881650e82031c7ac807f0b2a41a415c81b90a6e14c47418edb023506e6063859520d21a6c0b28f5900fe12b408d904d0a6a14c42118433197e15a43ce814302be02d406486eb2039046e34981530236044c5938cc5069a006c1d38f8700c23d8c0dc44ad82ca031c7ac807f0b2a181c25c8f0d02a60b0c17c84ac901714dc90f85310202218a15cc0c702ca1d0435a869b13a21cc47ac807f0b2a202c4f38863020212e429a8531084632fc3fd904d08660a141ab85690c1e050c0df815f016a0ae2431cd331c09202e38081648d6b05942ca827b8e7e0dc4063807f155642920dcc27b037115ce5209159149e1714405865e84272074268416582ca15cc473821315c6056435a421391ce084c0b2857306e21ad6665840d8d5e2952109c8e7042615cc51c80c7141e152c43189e902ca16544e98f8b23962c941f888d318fa1da48418984842715cc4738a39018e283c2a5886313d205942ca8511175e1acc73883eb06aa084c3a6815913a62c941978ec509ba0a1446688c710e2143c42b87fd100a103406c831506260484105866f0d121b24722860b096e06fc03c8b9f0216367404f457391ce294443180c702ca16543678ccb0d3623ec4e980d515c613742b98a4b01be1ad45e08a7b14862a1c4388c0507ce102c82685f10236297253dc0c711ce28e4507854b10c627a459288d11102233c452832f12ce251c0b285952182316c55989fd0422108c63e852d0a6a2614438811302d201842d3843f08d229ea47dc16511ce28e40638a0f0a96218c4f48e7715c6032c4c288fb164939de473886313d20a142ca8a39018e283c2a58b25065e0d5c4638805062a040425c4c9d8c561822473c59511ce3e9c64e88e70b2a05947c591af02b22b8c1f88c7d22913276473859502ca031c5d786b302b2053c0aa8c9d1c462b8c26e85350a62143c21b8569028e42bc87c8e17008a2f0c07a4e1783ae3ab265bc1bf1d5931f60658f6c962b2c545194c05818e2dc41f8850f0dde17c400c90c5036d2a1e06a8ae31db246a474185f1074a29768998fb28ae716540b285730d9f05640aa84b915c5079606a90ed15c633147dc90f882cb05940f28595018e297473b8baf235e0d54359873713d2287c5078a39042605640a789d3050a1d34367854b18fa1fec592860b0c120e6446681bf07de261442b8cb7180a0b1c168808d150d29762ca81651f4e29742ca81651c2e3e9e1b88f8b8e7e3eac39d4e178f7605942ca8baf0d661cdc8d78159029e1d3463e8dd70c160fbc24886fb22920b1c52f81d719bb029466e4c7d8d6618d431b86c907de19bc8238c4983220772196ca05135639f44ba421386e22eba0f2c36f0b2a32140b2402b8eea1dc43ab802b01763c1a0b2c0c711ce05944318e7682cb165406388e71472287c62487fb14a2283c2a5857306aa05941488c7d13d20cbc59288cd118e215c4028c0506e2287c4a3892113a60e641428315062637cc092807904260cb20b2c5950ae617cc06388e7143e28e4507854b1892204c3fd8a51092a26ec5df88cd118e1fc40b289e906e207922b9c73f0e761ac43a641e584fe274c8c48305196e0d5c2e285d303c9059606388e7141e28e42a589bb177e233442b8e41143e125476087f124d6165462488130ff6259c4a3892122321ac47af873f13a646241aa827d173e05947d28adb04b215cc70b4c4994a2031c507854b16322efc85d90cc91cf31247c588e70dde1bec1b882c716220b84617896c91cf1bec1638fa711ce41461b88c2e9f4f3e9c5fa8b1112fa3f261b8847e9f4f2c441b8847f12fd3e865198bf5146131267c585951f421ac46244fa18e9a32ba7c5cded0b2a035c35886f70c26429263ed1190d6231f27bec6f70dde296a78fc5490ee1090e121822288ff032423f4efd806a00c47d0893880571df43a880bb00553b264f28357139d3a9e92989ca9c8b27f41dc8a4294e728145398a309c0b41bc4e84dad9b5a277a6d7cb19100e36ba6f6ca5d0f7536be19790e69b5b272451a8a310cf241ba696c9df06ae2722600ca41179627ea5c0cbc32071297637d86ef14b91eee3dd8bf5166b1bec16a89ca95f741ac8834a8799ba2682224c449171e227a534c031193523be5fa8b8f13c2) (q (ReplayFast.packedGroup 6 0x5342dc445988b2427c33350c98ae22812860ca45146215c451250bd8b8a293a287c4e109ba0fac2874ca782ba329a333c6670c1142ee0b29136a15f1ab434586d708a619b274fce9f1fcd42962a0910aa13b1a2c24586d2a133385477b507383b218dc77b4b699422268c4c389bd07aa0b8c5b4506f89ea1c52836ca0f0a8228b20c4c80910de233418a83130a3a1c7c0c4839d088a08c4082506b8b8a170c4c08e6f12fd41a65fe8a58988328ac50e89b9130628dc2b681690a76310253aca311b1229d2832c9db050a271282ac2f11b61412e06a8b04a08b1ac471150278e8a162c39e4f2f8a0a00fc7975023892e422a568cfbf15a230c280ec81b118d307601f8db902a23072689c57b1a253fde0188033204224c27f1c72704d21caa57cc57b15f13f4e4a5894d12ce337c4aa4c8d85220cac14e8fd3191a47aa7ecc99511ae28927e9cb7f140d104e3fe87e90b86104a7dcc3b912e53ece42a84b09f5b127428f4c57893a315a7d5c03f20453e9e2a9867f0e313e2e2c884ae9f0f00dc7294db58d1219ba2fec6e105020a0c3ab8db50f021aa42fe4f7d833a3714411424d849a09e27b6c7df1e7f058c12d4f2f891a192c20f4f2b84fe436a6d2cc310af6369278fc27d0c1d3c765ef827d20293c3624b8c1f200d3b662a091529c27140c7094e7786be0b2413e8a9e9c27191c7954e11893e17444114e0f8292159a702c54b142137ae65e8deb21e135962788d5187d62d8e26d815b09bd2b8e04c84b0955735943934829a17a3542397c0cb16c51c4e53283ed03b23ee400d80d519890eae46d872e852b10a434f865e8263256c063896880132c645758497030a1c64257823d0262113c3b8875d00a61e3c41488ab0756002404f829515562b8c4114009801201ec7fb43ab95d6125c257844f10420ee41d586871556027c03d8079104619643894aab95d612bc2278e4115561d426f8c5750ada275406389c69b5336a446f4def9fa62c826f6cf1d204d37ae247805f04ed367669e80c7197d362e2b890a894eb25f453a91b89b072b948034a7b943619e453d4ba987422ea26c0cb85138935c650a849514092d2e2ba8b4a9a0b2d745924ccb8af63a22431ce13018e1a5634a8863140133267088d81230927964f08be713c932fe51286791451328e6948a1299370d7c4e3469590c61a52649c97718522852599c58d1665039e3d180e698c303240b680ad01e92f0613e8bc098130cfc7c64c059e4641941904beb970a0d7c62388da97830cac6f78bd6973331948c2872896e702d407c450d948a2dcc2868a5896e70fd40b28a11148a215c52b8b7314762f040d1819d034a268c3248b99142225a44a489251c26125c6e58a2f0e1a13d44c3809b1bea153478f4bc190ae291450883f502ca2dcc51d8bc10fe2222455f86131742268c5cc86e31c26125c5178f590e1a27ac27a8987066a42625e0c6df1733152c2574b7396e6295a286c2910c4214325b9c33f07ea05945088a450fe222245b98a9313460b740d18ba11e362afa5b9c7f110ae261c5b98d70965f433c5074b278b1a36e2571cf610ba21a1a555cf0f05021a1c2e98822953f0cfc6c14a878a7215b45248c1713f61934284803f150e274460b89fb0b861274095827d1812454c548c3d320a92a1e29c856d06021bac54889b9057e02d45434a918a721bac4dc856d1ec6292460b8a8713f602d40a78cd6950f12742e18deb10c22bac58c882300ae0a5438e4a7b938a41bc4ed4a5d87060e14137919c91f71d7c41884951bd6132c64d800907c91afe35f8a1891cf218c47684b090c7125c24a8a12835b06b40ea8204901733240ec8d0c8e63221c7ec819d18c22c642e28c9317ce3cbc149834710461dd46e28b4e880f125c517401f90b22bac41c887d080e007c2d3470d8d9e1c54386874714ad1c36367807f0256003c4f58f6313aa1b9c5228335142228ec2a58c53119a1fc4819898711a61da413f82c921ea2f5c707808d02c2032c07c46cf85ee1b3c0078e1105fa26f44ea8a110602261c4f5832b15221c3451046cf85fa26f450882f713aa09f41808987058e28bc24b833f0a822eec5f587ed0d9e1f9a386c9bd13aa09f44c38a11001e27ac1958bbb0fda29fc5f480b516862af2367c6eb137a0bdc4ea827d14220c044c3809b0dce29142e18a4d153e0cfc2a08a3b177616343fa8ecd15ea37d44ff46b99a6e2d9c91746b5867e0d7c5df82371f5a234a34cc2df067e150442d460f85be0d7c7f185878ffa08da2b9c9e91be226ea206c1bf0c1908be1438d7282cb28448b48a448237391450740c782360594682837102ca1b9c063811b0b0e059403f8227045e45646828f590e8639bc4f387370d3634cc52789d114820cbc14285c50ae61fa421188cd22ca0ae629b871e82cb0ae4307811b0b0e059420687368d270b4c4c245838d1a328c36a43999726267a179c6ef129d06ae45a81aa82cb046c2c3860f02ca1b3c59741658d320ae43078f3f13d205944e98285018e283c50f849514a21a4c52588b50ff6160c08d858701be0e644c28171173227f417990cc8d330ae452a46938572183c08d8587208a1cda307c2b902361d1452a459592e240cc4d342b9857216540b28dec8b2b0ae408d85870e761cdc358837101ad12b633f86810ee90f1e1b6873a8573046c3a286fb05c2) (ReplayFast.packedGroup 6 0x93610489d1137209f452b84f512ca251448e90bf05921b9c5208237067e2c243f88b190dd21c6c5068d011a3d091e0d18233846e0cfc68a420985f213d46dc8a67046632d4104423389ea364a104d0f909b23312103c1951e0500f61048a4f018e28ac4fd8cd5119a215c10387f10f3e25944a2891d03c61b9c3748a41141a171401e849713063c9c112c6e904662832104c0c7145627ec66a88cd10ae081c3f8879f0c9a25944a2891d0b32078c11286e70dd22904506803d067e260c01f8209032a30e44e882339ec630745438a1c841308246928279049a017c339909f15f508960638a2b19aa233442b88d30ed21fc429d864d128a24742cc81e305220b1c18082f7130627447988169067e310413e8a0d21ee0e2c14e8f0116a61bb41ae823304e6292452087e30e9e06746e2908a840f142427e89831e622832101c5f303f71ba403f41c59c3a28ea0ddce6d0bd506e6540896f05be26920c9c9c91be2271206ec6e9002f01fc04480dd03261a6c00b419380fe18ec04480dd1aca031c284870d1ec61bac00781c51526064a00bc63b0c1618240eb83e90036365400b40dd80fe18ec06e8b5901120c0403f863b018e06e42838a9302e2162437582470972054c18841b9818e01fc04481f101ba18ec00786eb14a606e42b581bb1a6d06e60638a531992182c30481bf07a60fbc1d281b9020214bc29b825303f6236c46c87fd16322f845a58c2683f7294c8498cc9215a454469b85c51d62318c46681391ae21ff45cf8d6a8373294c6648dad0562218446c80d116aa29ea06ec08900fe031c007869b01ba2a4c37581b9038a07c627a80cb099107165298b9903770ac446c41b98602032458740dd80fe3d8c044830100fe18ec063800f01ba141c38681939a6604ac8948b9881bb031c007874b20de290469990bd0372283450e908d146d022603f80dd0112164c743408980fe1bac06e863b03e2022402181c503f61074063800f04ea089414781928113010c14786eb00fe03747b1841d0c76081c10180890032164c385904f09b9022603f81bb2212017c30784ed0b0a2d0c044870e8c1f0b1c063800f1992424c55e8eb1177a2e0c58c871116110a3e03f86eb01ba18ec14741c580fe1bac06e863b038a0814147c1d703e301fc063800f227e43e457f8b630c12164c05a907109da1a6c211917d1d622334467879f114a2acc8e741c5883a031c007807f0dd603747b18cc90c7607c47e5869b0d8e1c542768abd16823ac206ec6eb00fe18ec063800f01ba010c0e282f703b23c0c5d89135049206ea0e2d093038a24044ab8937142228044ba860f135507160e289bd134e25b471589ad15ba26920e2ccc9038a27ac4c3816514420a3c4ea41c5a12607144808957126e28044ba860f8c1e270a0e2d093038a461404d898b1a9630228c2c92b129623a44c0897312fa25dc11b8a9f0b8a19e41dc849508b9262e19f809b17763fcc60487f114363b8c4ed40dd8dd6461420e807f0c76031c00780dd0a061d1c24687151ec6262c34d8b990b1223642db8b190a6e48ba4c5c60b03ea1b6a06ed17d1d6223344638ae5215a171433c918701ba262c4ec40dd81ba285483a89ac81bb2b9442b84950fd203747e0857518dd461e4ba897112f625b44bb827f2119461603f863b018e003c38685031579107669986eb018e003c4dc8a0d1306026c20e89e6a27f164c00bc017227d06e60dc89d0a3070fb4304518184fa1ad616e86b4a2ff23b47f54fb7930e2f165e28fb6a2f327644b889d7131a00744f04e5986c63962547cbcd095e3ee44be479d9c52150c547879ca2eb0b7c1748988a2e7044419351318a7244aa86ad1311421323e2b88cce885310a486a48b7916e057464751718ad62e328b7c27f0fd531d61ee8c75178d1e1e3c3896a9aab0d5c6aa43c7878e0be41b6815b057d43268648a02a2db289424b8a06a2d325d424b8978a2cb271424e89c6a2c726f452289eb13463cac5265161942e276c4d689931e5628628adc9f51352275c4c78f2b13ed3c3629c8f0ca2af0d6c4ee515194622d5450b514f931a18944eb514b9c56115c2e289811776282a5c1d093170626fa2cac9bf0b2a2762715ce2b136510361e9840c9f8726b47e189929fbf27ac13f89bc819f033c00d4407880e2842779cef31449104e84987f108263f7a8a3c473042a01ac3ed4f7993c247bc8dc832f1ef145164ce86791331450655f89d69f733ee44ba4da99b5234fa6b5c9ad1ad615d406389bca24b09dc36b40a98152006a204c409224944f640582c705ee44f2109c2130fd544f637d8a58a1fb0bd487e513580324362603c617180d05360a7814d05893b7e76f8718a26726bc4de89a5135a26ac2bd85410e7134a66948c83138d0ec63a983b10ea935561428f251aa935de6bb8b849fdf0cfc7f751318a7228ba22dc509007e1934058801707e6116a14bc88910ae1fa455f8297096944ae4fd8a97148144661928155063d3f862cf8109108b11a44224a959362285454a897a9ea326bc5118f5112f132a61b78ca8988b15c462240ab8156006a54ecfe1153a006a88bc72b06aa30ba670cce11809441e5be88570d2a239c9064fe99fd23ca22ebc49700ae12bc1da80990122175a876c21f0649439e29d8edf19a9436e1f483c1082d435e52c923113d1433e1f68b628ccf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba437391790a06123486e8e90966f1ba44ec812b166e25c4188c311179d2cde37489d90dce278409586eb01d226fc17c8507245a2efc46688890fe2279c3a38a930e2a26348c986130c8e0b7478d914081d32bec4f486e90256487c7638afb13d21ba437389e1025626fc59b80c716c6276c4ef89dd0ada276490f8bbf1ea62334468897110ae2df44408f4d152e3a242cf83a913ae0f4c23e80e90c8e142420b4b6386e2035415f870b16a7165c26e4b3795f627a4374921f13b204ac4ef89bf166e276c8478b4185f213d46c98db0966f27ac37489d90dce278409588f912a624cc24a857516aa0d54584897105f20afc05a8e1f10c22df45758b191e1e39047a68f11025a3d1a584c6e913b241d40954afb937e2be657c8afb166e278c58486ef17ea278259bcafb15fe2c2658f89a695ff07641778d0d21d52bee5c7897105ea269c37789e117ea202c4f14af9931a1bec17289a70dde359a004caeb0012015a3e3c4f318390a8614180950541074e3e381d2876338842f285e3033a0ec255ec4eb16c52aa60678a8d803646ea543c4ef1b712a061fb84ae94f7170c63a403d804200f252ec2e914b9079613f81e48eff379c3bf40158412005225cc2c909711e7604c879c94cf09f459b462d898a18b2529c5cb15f1293e2f98c7693f70b245e049a580322ea210bc157042d262e16f8fee852b172c14a470d818e1c32473c1191a4d1dee356890e821f1acc336401b821e006a08cc1190035034e069801a8147028c00d40a7814e006a08fc11f003501d603a801a8e9f25d40c289788e1f0b7c008470189b2260a249c91d128a259452b84d91372260c4e890bf09262832363c4d9188118b6605920f099e2f1c05c89728c1f280c4ec8975162e28122f5c57b06be27122ecd11b141116f67f3921e8b6b381451d45878a962f3208ac115003514be26e84e109d60fc21e1c3c321c5089626285990ada089489d44d98dd626e400786e900fe28ac5068541092e03a44fd8a490dce290430b82938b860ee48ec8297192e2334149818481632efc0954015819a0be402280150dd602c2158c5cb116a35f2112c0c7145503fe29d8c4481d3142400782b10602337c07489d10dce1ba40958a41141a01fc19f8a2b044a061451b88c70e862b9452b91170ad615ec6dc8a1c81d31b9c09580e9001e292452085c301fe28ac15881e3128a247419f827d05922efc87a8253119a234c04681a5033a1fa43b48aa91b8a0584264c7e304b503fe00781fa81d3003c07480fe851f0b4414744b98b0e2e7a123c2d1048d0ac64cf800f149225944a2891d0dce290430c86eb13720cfc16e81a325361ba4506807f056228aa1ecc36d061b1d0c7aa42b1892e06142a088cd04a61fc478a8e1b050609367a482a481ff07ec515403d8a3e147409283911505003e07f88570dd21bac50688cd007a295c4dc8a77067e19dc0c28a2b001e1b9c4f3877b1a6503fe0958e971dd60a44158803d14ae093450e85f301b225944a2891d09520c341d483b913f614243a583d91456003c19883011ec63eac01f89d10b6a03fc73b43d9867e12542bd8929030a0d7c1b088cd118e2df459688fa861b093450e8495095e12cc04684a905220ac401e8a5712ca251448e85410e9628ac283800f13ce0cc41808f6313a20c340b88b72856300f452b824d05620be437486e71c7a28348ac8a4113f60ee43758f6307b212bc2a08a2b001e0cc21ecc2b1123a25941268a1d007a295c3748a0d05f238f44fd86e714820ee437589b9083a28dc7b1899f0a0e1c543099159128a214c42c885710be2a6c46683d91bbe1a0c34282dd250d10762a58f4d0623215c7c842b1807a295c4b28945123a274485f86e714820ac4163830105fe267c4dc824784fa091a158c24d13a21b9c52086e9141a38f44fd83b9007a295c50e82b10a0e28dc5c48a8d1e990ac64e886e7148200f485f8a5712ca251448e86eb0e2a26e431d827d0592091c4cf427984fa068c3f3910081d31504775403d818e28ac01e824d143a127407485071cde1bac3738a4f1a6626e452085c514ee23344448f2705f23d8c38a899f0c2649ba074c6e7146e09e44e880c7145614ec52080e9058e0c0417f899f051e26e2074ca3704f200f406386e9141a38f45158a370a7612a48958d0501d109e60638a2b0a761ba450682790a121b9c89586eb10ae3e444dc4279807a1ba450682f9018e28ac29d86eb0dce1c544dc8639177e2d74895403d818e1d0c01e82b105f209e2158c3090dd203a2147c33f04fa312a074c9d1049a28ac51b853b143a15b424e80d912ca2474506828f10c221f47dd8cf915e616842cf80b501760f4c0b0847d056230341d480e919ae42da158c85310ae206c466851d0a3e06142208109068238c2147ca0d145628dc29d8965128a2474575800911cd09e61b68c2e807b3a5c0638a2b0e8628dc29d89e702562efc46687f110ae09fc148824d143a127446b899f0dd2283454b8c0d007a1764631424d84f21c0413c863b133e18b45208613049a08244e886eb1ce226e452782cb034649bc44787f7158632a44f342799aca09344fd84f504f21c543738e710dd20c045208b9d149e34cc82d8a0d0b7a28da13cc6eb1372359412680c714561d0c51b853b177e233442b86e70dd244ac506424d8dd60932129cb650539) (q (ReplayFast.packedGroup 6 0xa442cc80c70099291e51e8679148d2fce61b8d3d188a2cdc5f980dd197d30de0638cbf1a661d04324833504fe0c245f98c47166d2fce61b8bf305be2772623c0c7197e2b84463881b119a14ec6998677093a15b43f4851d227219643588ead0daa1d9c0df826b1a963b2445f4c458b322e24854854b0ca92fce5f98c379a6613d45a08e9d1a961d0472c8d3c97e71ba44ee8f7115f514063a0837116390bfe613916c83571bd44af8911127e34cc89c850105fe352c0d58e9d0dd21d0403f916d1a7a2c2664483c78dd6279a17fc5010dea1ba457d807f197e15041e382ff157b0cfc86643c785f2140469987411d3a0f1a17fcd3d19e22ff42b58db91de506ae8a29115147a44e46a581ab03920bfc4f386b7157a34f406386e9197e2bec8b687e7118e217255ecd4b12be244449f900b097119563748afa8a0328f489c8a3f0cfe1a044af893f0a0e13d42808509170644b459b8afb00fe2be4604849507ba32fc55e8b0916f62184432807b15d6208444b8f4d0a3a00f432a81830c010f1e6998741078e184c6719066878f1ba457d807f197e15048b68a3d227245144f58a3f078e06fc0e18bf30a0e13d42848d89157a2cdc57c88611fa22084612c6550a392fce81c82071a661d04374807f22da28f489c8afb147e19fc340895f122224fc375871513ce191c160827f060a2be405a80cd116a1fb459b88611e0a07921e3cd330e821ba403f916d147a44e457d8a3f184a1bac38a89e70c8e0f1c57c82071a5e09fc51888b520b6224c5f98b36984b141c27a85091b122cdc63a8af883574454374807f22da28f489c914513d628fc6998d4b0392311469e87410356141c27a85091b122cdc57c906718e906ae37587150d6e184c45a81ab11260d5461b8c24988b45146a591150dd22bec03f8cbf0a82257c488893f23024332613c0c70dd63d6400b804d040d30262ba8d89018e34f2060d14513d62cdc24a8a3f0cfe1a044af8911127e3dc419a827f197e3a6c42d80c70fda1fc42aa8d3d0eaa2cb40608ee297a70bd40668b0e97a30b8437889e697072e0c5184bbd8d0219e484a4b89898a15d48978b838cf228d259bca1b0cf2285a584c69522a61fac1dc881d15792bee5058679140d2be64fc867913e92af66c48fda94c71bac88a49eba28a0bac16e89e293cf42144d949e3825644524eec9810cf225f239ec58f0e79276e03e8eaa915b2db435388ac937f343415e40e981d223be4df88ee93af18c487d49bf840e2be44f448ef934e081c4f48bd1137d03a610389e901d2275c37788ee92e33bdc2c18e1491df2f2c4f040e981d2278c10388ef13d1217619f818485b71a143ba40e990ba23e4074820713d21cbc16d897091f30fac55e485d91f221724c6c3d310d523e61038a6113d1217657d89da8b2b026c8bf420793ce00ae3738c09177a081c4b8859513c21ba44ec802b12a624cc148833f04fa0b241478bbf20ee094c4c688cd17a62a4c42b89df1e9a2e246b289da8b2b2ef44df82091889081e4f08207177a18cc01589dd0dd61d1c4d387150b2a26fc59b82f713b6464c6b288f9177d165637489d90dd6269c04d802b20ed081e10385030a1227aa103c9d7040e141c27a89db18f6277c37489d907723d3442b88cd00561bac91742078dd227640158bbd12e2010c4f586eb09da269c4ed9155179e21743fb86e722f248b44c582070b2927ae4b889dd9612277a47cc8cd11f2254c49989d7229e3bfa015c02b170506de0c681b6805712a490e86eb00551e8e05b809109661e8c071402b977a00ac31989e68057269c4ef88f912a624cc01589db09da416c4f5854113ba2d0c05a80d5137e33241648c47046d00ae5318495098a269c5de88f912a624cc2a085550aa6277406389eb18ee312c4df8cc92126309c1648237046606fc0bc87f10ffa2df430590d90d360e3401587291b423e9263bc9a712e23fcc59b4a63977a140c2a089dd189e276c53182ab166d313e1f58ce898970aac7b38c45966e276a531c54113ba031c4f589a7177a23e44a98933137e332484982c9097208cc70181bf032a25c4305869b0e523ebc4c6830114c5005627a801498830dc41864c2793d626fc47c89531266332425c4bbd8dce2ef25a6cccf11b62df444a84d3169a2ce260ec53b17c12ef63748bbc98171d0c2c5c58b210e2c125f0c56d189e220a541c6190b86221c5f78f4115052f061ee883510c22b347294a83910e1fbc45e8f7b1e022a0a3b9c575119a236c67f8f5d1fc61dca5decbbd00fe27744ec89710dd6150491789a7119a026c8084bbd80fe2ef44f589d913ba125c4f08be11781302637589a697c3278c2e188f912a624cc3758c89134d2f065e084f5137e2c9c0744bc1977a27ac4f1807f13b2277424b89e10b862f044ed4bcd8e8e1c525e0c8f912a624cc0958c89166d2ef64ec807f13ba125c4f189e10b8604ac2a08bbd20b6276c5d48b36977b04ac0748ba984fa2e763f48f909713275c4668bcb13d21ff42ea8b9d171227725cec63b134e031c06e89eb20e63bdc4df9093037e0b247b54b89919a2f2c4f488570a762a5c5c1c6e913b12dce4468af518192d9623d825d0ef92d8e1df8ce709052bee59b8afb13d12cde26286e922aa2cdc4f389bf0dd227642a089dd00fe3d8c29b80e90e8e18cc5b182f90a0e1c525b1c7470256) (ReplayFast.packedGroup 6 0x3744ee8043197e1ba416f8c0715f636ac7b883d8880b13f41ee84c5003a28fc0d589dd05be22443748e63170601fc34a809b197e3c2c52983d9840e07b61ec8d3c838f13f41fa801d227245144f5906703da00cc0e381c308da277401b8405147e257c3b988911706291c69e80c7197e12745e0882304fe3d941034a4787ba2fec44c8897107623747ae8f86912313f400e913902d2307465f80c71a7a33c46f7477389fa007489c8d330e821d1c69e8cf11bde2e0a202c037067e13f41ee801d22722b9c0158d330cee19e434281a312c63bfc54187cb106a224c0f78405164209ac23e869b0db21d043a38d3d0ee62e0a236c01d098a06ac374801d07ea419c8a2913915f601fc34a8cb30a8232fa0f6c01d07ea419c14884fd07ba44e42ff8893110e291c0f689dd0dd206ac57d83b9229907b600e83f520ce27ac8a284fd07ba44e42ff889b0fa23b541488487113220ec4498b19005600dc44881eb03da11b451f826f177a33fc7c34a4789fa0f7400e83f520ce44e42ff8899103a3d0c32a47058ac6353a302c54719f913f600e8a46818309f45919032803b298c06091150e0a03748a28d3309fa1ac469e801d1a9618147d789e6968b1ba488a4a638e0a00746a58d3309fa1ac469e869b0182445453c88bf8dfe081a382ccbf003a352c69984fd0d6234f434d80c1222a0d7c39488d9163218144f3833f030a1952302c0c114c513f606091150dd2030488a8d330c0a1d1c5c1801d1a9613f469e8afb0dd6309c8308cbf0caf360c46346058182445469986330cee1b5413580c1222a34cc37589e7003a352c27e8d3d0c66402c305833f037e22fa27ecd33018244541f7c7411c7d0c8e2c78736818300745308d4a803b0c8c5e1914513d6007432b402b8d0619fc51f401d978627ac8a284fd1a7a181459b80c1064634cc33b86eb0c66279c19f83ef00560d6c026827f0e8e1ba436a8afb04d612547d48b45003a20540d187e90ca628fa1f7cd3301820c8c1fa860517860fbc00c86770e0927962a08b7a8e0b0dac319910f1a4e1b540a98b6e87df18cc1f786088dff1ba47ac44fd86e234cc2808323222a2e3c4f390eb09f918164f286ff01aa0b1430281d9057e030419183f51a662e5c59987051bd52e5e37f80d5058a07648a282bf058e195c19146ff8dfe0dc41b580c106460fd46998bf303b227ac61b8b831bd62e5c3a44c3781aa2ccc61b4bf38182182a37fcd330c6e1bfc3199114972f1bac01581e513cd279669980c113ca404c88a49e59a66030437f860d8c6e076430646ff89fa0c8a32bcb9722290306060865689fb45144f58b968183030459b80d504121bac4ee89e716662e0c0f2820706d60b1430384df20ea139c57d40c1818234cc32b86eb13ce1ac469e869b17062e245fc88db11b2237c42b8b7d1102482c3748b83098a2bec61384950a96161c5958efd001232fa060cd330cae1bac4f386b11a7a131434d83230dd22bec24a833f1ec600761fa8045003a032428382f902e203f200ecafb228a0fd44ee801d018245e47ac8cbf1de615045fe432395f2311c6228b37178634cc31a832307d2182434d86b11a7a195c37586ff17062e240268bf9040e236446f836b1632220415f82f913ba41840b48afb0b4a13f423e90da8dff384c64680408caf2fcc88a432395f20c8c5e18657008227744f289e70dfe312c58f9114989734cc709802b03ca2e0a37fc6ff1a652f1619f8bfc93cb2f0c4f586eb186d195e69986351806311c32b80a505e246f415f46579a66311c37f8bc313d6195c15f82f9186d195e6228b3717860d5432b922d17060dc469e8b55009a236458c89e48dff18d4601836b11cd0c8e57c8c47188a2cdc5e189eb228a34cc31a8677178a312c2468c8d222a32d417889e70cae331416280750c0e1b4c36b874504d609dc69e824104961bfc08c83228dff370c19f8a3f127e24444af89e123de3de433f823704fe3ea43f88b4510260ccc7088e508caf34cc64691150a0a12345e1836b06aa279c19f89eb228a05c40ae83710b7234f429b922f0dfe405c4638623100a28fc4f08657238932d66998c4b191a4454282848d188e2f0c4f591450c6a19dc15f82c10c0e0dc436b815d02e20dac69e826b0b7214dc6e08f78991b1d1c17c8e3c9897311c5e189eb170630dc37582f913ce0afc0f2836b040d2f1657c8bc313d627746258c37188a2cdc5c186eb13ce1ba45e24c7b893a14ec67584ca978b2bec24a854b1789312e5e180411a6612346258bf3222a140c3a386e91e6a054488883ce989734cc5e1804113d630dc24685030e8e1ba463d4c47988a2f0c4f58d33188e0f4c1f480c90082054c37d91150dd6279c6258503091a1d1c374815b18f73cd463bcab90b6d312e05a8b371706056c8268cbf0ada127429d8ceb0999311e6228bc313d634cc31a80c90082182434d86b1016a2cdc6998c471c2630da623cd3d1b4a1bec65f91150dd2309a622c0d517860fac4f584df09e230de37d91149787202c17b8bc322292fce37d89eb17e6032487482e113cd2fce17689dc897b17b425e42ff8d761b520f2cbf313d6451419a827f0b3234cc61b8cbf0a762b8412988cd118e008c11d81a3032e1fc440d8a3f127e257c33f8c450dd22bec17f81e5085614742b58227218131164f5827f03561ba46464c3797e6))) (q (ReplayFast.packedGroup 6 0x30324ced08109b9258e2b585a2912315b462b485b81b643da273c3d319e90ac64a08961122a27349268246811313b427384f511da1bac15888ed028a14dc91a86e7011220d62c986ad1d891f0e356866e8edf02a48dd4743868a3af478d47078c7a2ec2372c77d1cea3bd2043c08718091a66050800718e115e62bc87808c5b2abc36b45d98ada3eec06d85a0861b175486642b1809a3d6410340c184fa0d7c7498a768073151c3ba402b8dce1bac01c8e4700561d0c06086b1061a163c57440c18b1e1c8c82d86e910c600e401587430e762ba40158743171a44e40d5814f06e20dbc2dd9093245a14dc64a40398b1e17641b78e470bb200ac3a180c105621ac431c8715029e0dc416385bb0a6e34cc09582070dd21bac916827f0e46416c43180390e861c7c46687f10fd218b448d85c519be2672158c0c10256081c13f872320b61ba443186eb0bb200ac3a19139035648b43f388c70e3e14dc0a785ba818304ac103827f0e46416c37488630dd6391c2ec803900561d0c6208e6f0d5e053c91685bb0a6e0ac466f81b91492170c0608a0d10b61c02316c27f0e46416c43180390fe21ff43f4829f17da026c83545d98e861cea27ec49d1f6903064e28a0122c2030466f897686732a4c26c42b1933e3cac52441899432286c33c8fc28073310427e8a410dd61adc0638a25136600ac3a1905b1cc600e450b85410d3225f474e8189163a0574113418993323a9c103917b1366272c16486b7122224fc4af80c7144a28f420987c3227245c40c44039818e28948b6849d1816285a015c6eb061a0dc401c8e6f09fa081c18685030a0e13e427690930dce04ac38385d900560ac44be906b06710ac616682b0805700e4737802a8bb31c8c43180c7138627044e389cf13960ee42e28ed886731c8c27684f910c6140c28380c712f225d44be8fb91db10ac684983550e46218c05c8a990dca1fec71587ef0656452a01cc4fd040e1c8c27684f910c6140c2838599007227bc500897714321bac4d6809b05621b9c5d342b18b860ee457b916e80730c341b886e709da13f4103872309f2218c2818507007227d451e89cb12fa0f7460d8bde807313b427e8207061a0d5439184f910c6140c28380c70b32278c2ec85c300722bac15883391386271c1dc90a48673166427684f90a0e140c186835509fa081c4f185d90072170c3918863050a279c51f8c10856341044e040398e46218c06387fb106a2184449862d0ad62e344b1803912e6270468e812a80733b442e183dd0c2e13440f2833915a6328c3c08e530ede00e444889c280730f7414282b117be00e22ecc2070e46218c06389f7141227342ec83b9050a454c4fc913910c228fe5c6856b0c59278e27684fd040e1c8c27c88630a06141c4f149f994122bac2ec910a93cf218427e82070e4613b427c88632081278e52489d12426170c142901493bb26d45138a091ee225fa4c4c989132a26447b8896a91231504448496393f226047b989ce8baf15042eb46e58dca084c40183d319a522461dc867922162bc469a487792f2026c50147c383923552015c4fd040e13b427c8a01018e284c28189ef0b321504373802b174e0ee48858857119a1c7c19a86558dd626b227ec7430917163c75041c78c762d620d5c48b003b445437487c31a7a007424591150caa27740d5867912c6250c89c8ae715f601fc65f849716122bec2459115003a01fc65f84970a821f0c69e84fd0caa27740d5867912c6071c57c85091a66191c89c8d4b0dd60be44f3925f0e2a2334463874716fa1fa45728b8316822a9414190310ae23f8c53447c3891644540e38af90caa2774284801d035634cc3239139018e1d043748cbf1d3a1c5457d812b092e451417c833f04f2352a32ac65515f6122c5a247738c8e123428186dd0e2a19f643b8f7e8cab122c88a801d095201fc65f85411fda122c4f140098a82002225ec38b04d61b62245c48b1a7a2e3c4f38b1113ba29847e48d4a8917122c57d8b1113ba071c57c801d1a661bdc37d8a610c26434416382e11a96279c0d68b8306ea1f1c59b41ad807e06b424685050f8610841d080a5018a03ea245cbd10df511b614081a8880b163482941e58bfe099c2fd41c787ea00740159115097a1bda015c1c7197e079401586eb080a125c32a44059a96279c19f89dd003a44e40608654878f3f3c38e43378e8232a2015c3c7003a06ac01583b90ca900ae19f84fd003a06ac30b802b166e13d40f28d4b038e32fc89c8d33066e068c8a28a931d3a1ba45c1874115f63c3469e43d98916118486f41e580562cdc5a081e483db054407e41e58dd6279c0e38cbf13ba1ba457d809b0a823faa015c02b197e071e00e81fa805700ac6a584fd07ba007489c849d038e451485081e51125071e0e38b83093a00ac6a584fd07ba007489c8d33152627745ef886103cb1bac33e89e6838f13f41ee81c718f60f1a015c02b0255071e2ba856d1b3900ae27e83dd003a071c01586170356277416f81e51706037465f8e63013615047b88b7b040e15ec0f641e589fa00ac30b8a3f038e0bdc1ee84c50b3207946048b4d1a7900ae0e384fd07ba10140158b8303ca34f45c480dd18f632fa0f2c1e5040e13f41ee8d33018e1d041b68cbf1a0631ea015c67912c6250c34281c705ee34cc32484fd07ba0fd4573802b1526) (q (ReplayFast.packedGroup 6 0x11440078807066a09fc5468a8310451d0e58c902f066a1c7406389030e8641b445a8ad38dda06aa45ac6f906471d1435783228e872b4c58c83350e3a40bc22886f90e8a003c40387ef04fe0b845ea882315ae0a7c19987431a0205fc3ba8d09116a174432d831306320d5403c875712821ac439e4a8d8ba61a045464ad396320cd438e902f08a21be42cc80c71206003c40387ef04fe2b4c83682e117aa2b5c14f8333047612ac5a78775126e2a0a569c6f90e8a12a42c586f90b32031c4818ad316320cd438e902f08a2003c40387ef04fe0b845ea8ad7066608ec5a78775093a24e45414ad3945a127450f4aa58b86285a538c947124229c254cd01b03b92a56357866e8df31be40638b19066a1c7447686ed1a552a364038db70cb62a32541c5171b8a05ec1e546f9818e240c3f78b1915061be45164a8d820a0c62541c0c71206003c58c8335205e1c747888ae108a2354c2a3893d121a1dd4531c7ef066a09fc1708bd51a023df24b8c23b21de298a481c6e909af135c1678b19066a240c517818514211b3e32486cf0e29240e26b8b19005623b462944d78dce0b3c3f78335018e022c0fd863b0dd21c345088a57018e022c06e863b120644f43568dd713aa40cc4c38e831d8a142421c84d6923728dc7478a2a8fb31ab44b8866e8e9f0cd413f829f15860a4448d8dc723d50b3e4038b1904fe29dc1ad8bbf0cee47148af820b059e2a0c2ea81ab0e9e1f0c3748a0900fe170c3ec8a028e9f1fbc58c833504fe12a47d88bbb030a1d3c3e1807e8e9f1fbc58c83351fb2288c549874e95072c645df880706b6457c0948a7708a209fc717800f0fde2a0c56b877911521a1c32886e703552a2e58c8bbf100e0d6c8af812914ee114413f90491046166428b855695070b3c73187ef16320cd413f8fb1150639545498e3895070b7471a42cf84fe1fbc19a86e9141a2eec380400f801e255c16789fb8dd2259a167c04b008e018c0328049059e42543f78b190df340bc1708bd50bbe1be23ecc51710450b3e00786ed12ad003e58c8c5309521fbc2a5854112ba256c167896700fe1f6404d894b001e275e373895e801f1fbc00788d71299003e549800e8fb312a403f806500c6012c037804700920cd413f82a30dce42540d1894d1ec627ec4a847d79ec62542167c54112b6152c4ae87ef066a09fc58f894b0fae12542558959053e3d9c16789508faf1f644a6827f066a150458c902f0cee1bd44ad87ef15d6208c3eb8095054606542ed895f13ae37542f847d784fe208c58c902f00c6011c4038a830f521f5c0858e6107952a0e13f882300921fbc3de8bd514c7176c77047d996321504098902f00c6011c40387ef066a09fc172835b053e47148af80950956042c41187ab0fb23982415c0c712751136227844d0e3d110e02f805b0acd0e561ca851d1d12110c6bf8471077e20ac1f24a6183be40da481c0c714ae031c53189d50116298429b86490dd21bac7ac870d1506141c28484f52176215c4814a83818e26f47ac8fdf1422261c04d82cd0825298e063808b227a07ea530c6e70dde031c4de8b8f14b1291e04589a305ca296220cc4f3083210841f590fa9483319c2f84a3f8b920a2c3f349f989de10121d5c0190755279e284813a934b0d7c7df45eb8e4e17ac39449259c5a1aa41b08fc68ec71a0c3b19276914f2d9c79445eb8bd6326a3fbcd11140104ee60683a90b3e04ec74447f5952a2812232ccc11519022e37386e908ca022c52289a30dd626f451d807f21aa2844526861912d224944a4824d83460b7419f8bbf2052094c466868505060a043f8824d1c3511964d18a450dd626f40d1846507ea022c51d89250be60b7419f86e9142216d41478253177e46544ea86e305060a0446688c71eb23edc5be881b145e08245108d5713cd1fce316866e88cb1ba404584638b6a1bac4de833f08c6233438e4463937a27fc373850c8827081c19a8f9281171ba404543d587ba1fcc3f7889703ca2f021e7c61f167e367a045c3cf13fe268c508841308c61b9c3758a45174204ac0d1808b07aa2afc44787f716d2082481e89d487ab1b7c1ea82db8196163426e408b9346295c3a3841308c604ac3738a45034618cc38a82c7079e05945d086eb142227fc4b489251292218c04588a705f2025404e89d504fa0cfc81e8c210fe61fd42e385c915362bd43ab8ddf076e0b6a231ca11079e293403f8a2f0a821bac2318e0913fe268c30f8a110b86415a231c6eb137a01fc2038a4d08260f3c4d186e7148a05941ea81a30b86367c4428b2713f22752209c3cf0a0e13b437586e701150f660658b32879f03b452b43ab887619ca079c36b063d03b63238747091a0f64076805f08c64222076c3cf0e8e03b40b88e9081db0f6437485030c8e1d1c38a83cf05f22a2c246802b0dce475c4d283a100fe384c70780ed01e6137c1d585be87b31ba41e785030c8e1d1c38a848d1e6a03cc2e085bf0dce0f6420990f10d5a16242b3805b1e764222209c6470e8e12342818715079e3cd407985c107b21b9c2df86e905f22a2c015807f1c1e16341d5c56b0d2a159487891630d360eaa1ecc05f08ca42221d5ccc908260eaa1e7c48d0e8e191c28180411c2610841d083d90dce1ba41e749f984fa1f9a4f3ce891ae614724f1cb411e6e27524e7c0b714e12736744886115d6) (ReplayFast.packedGroup 6 0x192c4b241c3801e25340d6896480e32f2c4aa400f80e2259c175807112ce018c0248065008e012c0078b011b7d059619f8cee80e304ac031804900ca011c025800f1b7e078c14882dd067e33bc40a87cd0dce425430c8486801f01c44a7800f1ab2259a007c071129e0124032804b00c6011c007891902ca070a102c6b11c7d079e7ac895a83870cfc16e8de519dd059603280630096011c3738bbc80e32e4c038400f801e059437586f712cd05960e1816512cd070e0078623037b1bbc4af41658dd6003a038c6eb12cd003e4b281bd02ca078c356800f038601c44af41c3929e059477b81bf03ce0cfc3e7881705ba33ba038c6890be21bb46eb8a6b081218b2007c6ad129e059403280630096011c0248319212a070c007817b03cd003e194807100de1f2c3e7800f102e254c348835505ba0e020e1c0490096018c032804702ca0c6484a86ad129e070c0df81e70f96003c4a98325156a19bc483811708b1079e0d1807100da0b740f341c382ca3bda0dec1e3118208140de8251038508160f188c1063225920e1c7c312c905ee0df8ef682cb05944b3861317290596319896482533ad40e18b5b08f20f8a045c8510b41010e02186e90252140c10240438dce022c02186e902ca28440948a5715261bac0bd913d130e26f427689d504fa0b34510833f1e59010e374812900862884276820594ae05ee094808b0e8e1b3a021c6e900fe101c5178a45149a170c4ff861702ca2844094808b07ba295c54986490dd6261c02189bd0a8205ec5948c9710a606545608de1040905ee045830105ee261c78e89d4825304a452b41339aae04ea094c1331476022c32486e914221c342da8407025205ec37589bc82f71ba4099808b0c921c3420385b5177e23340bd86e7148a14344ff89e31aca3a8a0bdc8d11102233442b813301161924374870d145e284451d8a21226e37e41d4847d1f561b9c85d41338dd228ec508846309e2142443185b502533edc095408589d6313a01cc90305221d0c0948a59007201342cc87ef066a09fc523829f0462268c0cb8dcf201e2524011800f163240bc38e845102661d746848873116a1a642ab85d10f6900e63a189030252296414881e305ce021490a8038810b0b9c0f18743025208c4011800f100e2c6419a827f14762b84817871d047611443ae89710f56208c042800702f6378a199c3a909850b9e3a18129120629643f78b19066a0a4438e9215066504a632d812916320cd438e87ef05223a546ad904905ce12aa32dc12916320cd438e87ef03c6196c17083328cb72c6481783350e3a11441188023001e09fc4b8882306b62c6419a871d0462201c8e2915f02f6145c04241299632240c81783350e3a1144118823b0046003c403827f128e0d6c8e2915f02f604a43bc875d0ee222a4439865b1046145c6e5808503c62a2a32dc23b0bb6196c34346998462008c58c902f066a1c74228823b001e1dc43a1827f052222d4411804d1b962b0a042c231163240bc11d83350e3a114400780230ef21f6c3ba87bd0eba1eac403827f03522f9c042921089570ccc01cc27f001e08c40118b19066a1c74817845112e2208c11d87790fb6166440387ef053e12ac5a780390a2e000c49b8a8d24210b9e1188b19205e08ec19a871d08a2008c00788070fde09fc807835b05ca457c14f83331a122b9c25582e6807308c458c902f04760cd438e84510046003c455803886331ab46da40f581ea03e4282804485cf145c5a742318fde09fc19a82a3004232640078807163240bc38e845102661a642ea823115a61d7468487ab0f1e2b5c17388230cb60c6403c8a8302152b5e0078b19066a1c7481784510fde09fc15180210d3217540998ad31a1208c43a18903100e296457489d310460d8c56b4ae98e86240c52c800f16320cd438e902f08a21fbc13f82a300421a642ea813315a634241188c99058e0d6c16e91971342202c5254ae7963240bc403827f10460d6c56bc65b23892b4e13f8b190e86240c4038e2f15a60d6c52c4ad38fde2f52118c6990fde09fc19a82a316321c74099902f1932240c0078807095601f456b82310632145c08587a90f1a2b4a56bc07d095604cc22880210eba1e3c569c0a105ce3bea531c0d323751a663f7827f066a0a8c58c871d0266008464c8699095601f453182df0141298e58c83350e3a40bc228800f100e09fc3c4878f0f4a1d7411883190a2e042a34cc7ef04fe0cd41518b190e3a04cc817845100423264481800f10461a64173808f128e290c7b091668d3309fc4118b19205e06ac32887ef066a0a8c38e813308a22b4c0108c990e86240c007880705221a64521893f148a34248e982311c5e356c8398319147a01e42e785cd0eb21d6c3d5878f0fb6298c541c18501411a6658c83350e3a04cc81784510042003c403827f1e223c3c3ae87790f561e3c3ed8699242215045414ad38fde240c5ea8a54958716645a74a8396323fec7214a6386ca39846f148ab96320cd438e8547205e1144007880704fe2a0c573474396320cd40638743115628ac0c28a0c91571fbc13f8b190df21d0c56982e115ae0cd438e8333001e40bc2288ac30476014c45587750b3212a45a78945116a298c3434ae792e2208a569c7431206295245ac00f16320cd4817871d0a8e22d42564a8d963240bc3288ad2916b)))) (q (q (ReplayFast.packedGroup 6 0x49c006420183ae24ec24e8031006a15ec26a8865112e0b4c49e8033167221844108b1911c60802169c0350066075c49d849d006215ec26a8865112e0b4c128860085a7080c0b284c50be61a6c4a287470dce24fc30b8619126a24b4281848d15261c5433e86da84a3170c6c3420383ae24ec24e8033006200d437b894703e21354432889716b6361a100c00f0a76335438e851d0a3e08f422281271a1107c62bd856d008600ac49e41e7962224aa0ebc203038f251c37b86fb0c2a24fc37782e1125d059601980350c2605944a381c7127e2d6c44c881d038639720e3c165128e18fc4a241c3898a3bf20b2c165125e17cc37a90fb127612743098033006200d479c86fd0b860b9449f892d0c8625120b2c5f30dea43ec49d849d0c2600cc01880351e72170c098c6ef127d0456376893682230e444138841077e19e421740e79ea2280a059c1152375028e6b589b080e7087c10e8119022210d40304071858a0afc17a81de80db29e40c9872680c7211c217401b808e1ba47b186eb0c76006c6eb84928037011c3748f630dd604ac37380430c760f4c03181b90036124c77b81bf00da1bfc34a807104fa06e419f902d0ff62c643f788230e36340422b4071938a25bc4e189c7013615ec4f2406d840e3324656800f12061fec5f6903f1fee23d4701896e8037018c1f6801b1ec6011c036401b9ec61ba4023863b0d5a3bdc0eb8cc11666006c7ac8593106a47a41b986bd107a15a200dccc116661ab46b286eb03721ba409588ed00e2137438180730036243c4838e2680e732f413591bb016601740a0848f02be1b4c1aa867714ee234c3b48fa880e31ba4375812b02ba055c8dd808d19c232b4209406387a63d8c023863b0602018c30581bf03ae01b45498071230613d40f880cb09ba055c0a891bb01fa028c0fb890f215e427a038c0430dd204ac03787fb10c240b40c98e3a80df1ba40958b1912062efc10386ff11d901b637486eb0925018e37486eb0d5a124a025c5eb1eb22e62023c6b3008e03641f787008093203c884866e808f0124015863b0d66071c30483d30c1606fc02380c70096288c5098ca3138e018c032c6eb135d018e0b48ced059a15ac1aa8bae8097012401586b3038e011c063804b22ca064c4e4853b02d2168443e8b19104214742118cd50cee043a025c0490056011c169804b142a127431d86b30c16011c0158a15009202e430483d3037e13444348803204204aa025c0490056011c29d88910096324c2b582271439012e29d889110fa2c645df8654809300ac31d86b30c120f4c02380c712ee25ec4bc856d0dd631ec4b640478d66165c73887031339007e2a98d6c801f01c44b3806d001e07ec4ad400f81ce007c4ac807112ce01bc039800f12ba04c429d85a310fe215c37489571e6204aa007c0e700c601240328047009601b46df801f12b201c44b3802b12d215ec00784f90a06255c4aa854107ba305c5bd825112bd003e0b2807112ce003c0f3894c82cb01c44b3800f129a05944a882f706321c520b2c0e7003e25640388967005625a405c835f15a1039e0388967001e25344a5816501ce25720b2c01f12b201c44b3806d1296070c03f895b02ca25a42bd89570a82018c0248065008e012c6df800f129a01bc0398df917c221fc4aa885716fa1934284803f1e9a2a4474441659296070c4ab807112ce01b403f895b0a82003c4a6830100c601240328047009636fc00f895900de01cc015895d026237e45f0887f12aa3f4c5be86eb0e8205920e1c07113f50596745845a803f003c4a6807112ce007c17e894f05ee254413e830112960b1c19f8165102a1fc45dd8e64803f01c44b386e907022574036807112ce255c03f895b0386255400f89d68387255c038896700da01fc4ad838112ba14e4179806f00e604ac19f8bbf038623444b488810e82258c100438185e601c44b383198e8e2592179c07112ce018c0248065008e012c036800f129a334437386e912aa42544ab807f12b6007c4ae84ed0e2a079e3248964803f0ee4031804900ca011c025806d1b7e185c00780730a72007c54b406d80e2259c03686eb129d01b6007894d00e2259c3eb82f300da2564038896700de0d7c16490f7102620441678ae512a63efc37481e680db01c44b38e6505e601c44b3800f129a0c644ae84ed1ec62544375894f0e4601bc254806d0a82256c5a18f59016a3324166c2c914cd01b60388967001e253418c895d0dd6253c7b18951059a23e44a5806d12a90b360388967001e2534073ca9312c901b6036806f01360b34073807112ce0194031804b008e0124373812b23ca425218cc2f3001e2534038896700de3d8c3758951129e0d7c164833f078e152c73242f392d201c44b3896505cf1d04102425181360bca0dec745091501c603886fa826315b42ba813080e30b544a8800f129a25940388969037a2584118c1d91d5901c6170894f05aa2544038895d00ca018c025806f008e01cc024823112b215d42d2887b15ca09440de8dbe84a3003c4a68c1521d506f617081bd129d08c6170894f05aa2544176894b001e253403280630096011c024903703b236fc37b861b0f8e25520e1c06f00e615c429d8c3d0e3906f65fa81bc80e301c416a895080e301c4176894a80e30b1c03882e1129d01c60e180710379070e007894d0386) (q (ReplayFast.packedGroup 6 0xf52348c001001e273a343c001001e3e6a33ec001001e1b92126c00f00020932214c00f000210a21d8c00f00020ec232dc00f00022d9201ec001001e00f2123c00f0002091a25cc001001e12e2119c00f000208ca32ac001001e460231dc001001e451a316c00f000239422ebc001001e175a313c001001e2aaa2fec00f000217f2311c001001e23ea30ec001001e3d1a30dc001001e39da2fcc001001e2a7a2f5c001001e29722dec00f00021cc22dac00f00023c7a2d2c00f240d12b600784ac8b3b003c7194587801e29a22c0c001155915a6000800f0f69155e0008ce48a5700040078e028a4700047bb450d801e000464444f98002003c2fc44d38002003c36644cd800214aa255c001001e4a22249c00f00021602245c001001e49e2243c00f00022f92082c001001e041211bc00f000208da23cc0011ec1118e000800f1ce9116e0078b0688a300040078bb4888b00040078522886b00040078bb2882700046e24407801e0004789402d8002003c01644038002003c77f43ef801e3cca1dfc00f1e110ebe0008e188703003c6e84359801e00043bf4319801e00046cb42fd801e2d3a179c001001e0eba172c001001e35ea169c0010eb50b360008758859700043a942b180021d5a14dc0010ea10946000800f14dd080e000800f0f01080600780010ef907c6000800f0ebd07ae000800f0eed01ae000800f00d5079e007875c83af003c3bc4053801e014a0e3c00f0ee9070e00787548373003c3b841b5801e2a8a0b2cc231cf504c654980ec825f003c000880d0af61504479872b199e3f8c3af8847025e2dec74489cd10c20ecc555412f801e00042e1857b0a8217d41ef8763085e3b7c28e8685103e234493c4127801e000448289ad132646044e24115801e00044d488fd131e46044e040e3801e00044d989cb0d6e244435a899880df26d4158899a80ab16f438c4035a206189c4cc400d9486292c2e1800c806714141ac40319342290c528911514962fdc62f400d801a292a017c6af06e21cf2006c9e9134216744e94005a40227a2001ca5913d2292c52189d30b8635e2000c003128e079c002892d0006251c37d80011282000c4a382e105aa24bc49880c921d100160028003128e188c49f86fb0006251c172800c800b000c37b894680071ba4001800510be3bf449b4005800624e40198031005e24c4002893d0dd624bc13e82c9056a200440e8031006a134c7dd857501c500160178931000616640158949000a003c1af89391022231c019803111c640b45f58bbf14ee0b2416688010af604bc7ee8451103a3bf45a7402f800225040378935005e3d8c08a402f927a04ac37489370f92231c4298003127200044a08033005e1b9c49f8f63125a07ac2a58f4d0bba015208ac0ed128901be3748003127200bc01a893700de24ac373893f0772045449e81c310ca20e42018625125a2a4c4a24115926e1b9c49f83b9000624e424a8031006a3d34429885f099a387c0f880e390562522037c06f0dd60b7c497406f800624e449b8005092a00bc018809b01c61e6c42f8ed080071bac001892b022a24b417480011282359449a86e7127e1894019802f125e01bc0f54115800624ac0008941006600bc01886eb1ec624bc37489310372059449b406f8f96221c374893701363d5a001c0011282000c6b289350dce24fc019802f0062082427a86eb126224bc13e8115125a0b2c03741158c762a22037c62503462cf2001c7030dce00044a08031128a1d043758949125e045449d8003125a3d8c06e8931106a14dc64540038dce24fc0008941000618946a8893480071b9c49f86eb125e000c019802f03d601bc3e54115800624f4373893f00022504019802f006214ec2b88bbf17d6233446889310f9a22041048f63125601044968d4103d611f43128c2b12690016375892e8003071c0028001127217cc09386e9126e01fc49d84970262045449f86170c3224d4496903519be334417e812b126206e47fb827d1e49059613e87f8826309440e34127838e0944019802f24fa226c3e88115127e049c09881eb125904c6093927d022a24fc44d8803113220ec0e38005000224e4017803502621ba466889371c4a24d2098c2c705ee3fda093c12b038d045637381c680cf0bd45c54005800a251c5fa8067026224ba033c005171e251a002c9450256019c4a486e7127e170c00089390e8e24f43748703126e41d468f892b168224c2001c74712890006000894900060014033c741128900160eb893b093a00c401a800303e213544308aeb00022524015893d0406001449f86170c3224d449686eb0dd2337c49789370b0e24aa002c6e70007075c49d849d1da2080c4a38615127e25140eb893b0002252403380030d12250c2e586ef000a24ba033c0350e8a24f42b68c7b001b1bbc49740038406185449f861d125a075c49d816500060452002c1d7127600044a4849d006600d44308865104600e444b827d12661804498869b18a1000e2628efd0a8221845758b19181a0ea42f881b5177e24ba000c20303ae24ec24e8031006a15ec26a886115d62c6400089470c2a24fc37786ed125e24dc2a086fb00ae0a6c38e4001806a00cc0eb893b093a00c42bd84d510ca225c59c886110422c6403380050006000447182d3127a14ec28e851f0402335438e86850d06) (ReplayFast.packedGroup 6 0x1bac10386551361005648684a90dd626c400a897b154e05d402185db1eb2189a2edc4a922fe02220bac4a9018e165404440158dce12a437589b1146e176c00a80c711da1d044f98a3102ea081451940158e820b9c27a8e9d002a0cdc1038b1509ae1fea2edc0d900861bfc27a85db0e972d044e445db8dd626c4486835f04fa0b2468f82330182176c71c46ff8dd626c42548a1500da35c431f8f59040e195626b84a68c7f0cfc48684a9011223b48bf892900122ff404a835f06c2218471b85871861189e269820682eb28540368c16828305040ba45838f0e263a2bac86116fa2bac46d8c0d09620ecc313453f82320c82255c3bb0a7e3032243cfe304a111be33b87c285a73d8c03f416b85a605aa00bc01b002d0f3e23181b8875711bc3ac42d383d61eda112c053109d0216042807e83f71d7c750418994be1bea0a2c01b0099037e3ea825080db01b46ab808901be1d041d58a1c81bb025404e86b480db037c063874b00861bfc10381450326062432481fb0dd6028c48187fb11b240b403681bf0d363bdc6c880dc828b05140c4c0c700861bfc10386eb2092028a0a2c6e91ec6051206fc56b03120b4c1128b8d1aae22fc1698225031215ac5c68d5700860c241ad83cf0326037c142869b239236bc46c43cf8ad62e346ab86eb009a41cc0fd40df831215ac1698225171a010c6ab80df03261bac05182c903f60c2477b8583037e385481f87c30ff619dc85342d385a6194437486e7184d0b4e2b58d5705a63a8410342d38ad606246ab8caf0dd60c2484986510dd21b9c113869511da06ac89c908a83a70b4c0e94189946e062450e4225946a286c0c4c5750ada010c063808881bf037c11283cf01be15ac06380890ada121c10384ab0c66191c324863f171a28644f78a17166e06247e286f1140112ae11280de890f15ac75040df8ad6037c75086ff1aad037e2b584871aae037c319913a890f081c6e98a33146e031c197856b171a191c31f8a3513e6362452786e914e50f3e6ab863303f50eae2b68a3685fb14dc046833282db05b468b424d8c96122421041ed8296054c07e41ad82b607b209dc6ef144904ce32581ac81cf18d435890f0811328ac0998089132a1b9c51286eb135e039c65f902881cf039c3a086af1c7d04ce37380891456039c4ca8a250e8218641028a2681cf039c1038043011226543738a251212455c37589af034609fc16e823281cf010c37589af01ce0dac0998a230dce289402186eb135e02244ca8a2b027640a433b874701ce12ac567824d221e107417e8061043a3c8c1d5848685fb010c1268089132a1b9c512813314461bac4d78a2b0e8e04ec81486770956039c887841d144e2494341868501da27c40d18909024204f40e1924903be0af417c8979006e100c4668bbf04a20bf41ed83b9079d12ae37589af0086039c0998a23145604ec04489950dce289437589af049a40a433b836b0e8e333418f8321043a09dc20e848783be426a20ec6330d5a1b52126c12b0dce32fc5148133144602244ca8a25145604ec7e6926e827702244ca86e7144a189407689f08267019424340e78dce289404489951212271c64d824680cb166403284a911da010c4e38089132a242432a812a80cb12a42cc806511da2d043bb897880cb284c07389f10dce28941dc841d00c9039e50985991aae12a434a86eb025623b43738a250952166404489951212039c1268bbf0a12184c46688d110ae2df409d40899456022451386eb135e1ba409988ed152600ac0218f630ee2271a044c6e9026623b401580431406242451586490e8e2a4c3758979135e026c2558a1301121c5417b877c89571ba409988ed0056010c51587470c921bac4d78a930be6131425589f10a061dcc38a867705ee34a2255c6e91406125409988ed0056010c3738a2514562a4c4bc86eb135e026c2e1855312120ee430b892316522034342885705be12aa3bec61b138d04ce09984878dd2280a099c0650dce28943bb89790266337c4f883b90efa288c5158e9d09ea107450941338efa288c3bb8979145619243a08487144e1bac4d78bbf119a234442b8b7d11021dfc4f885090e5e04ca3bfca2b0e82010c2438a270dd626bc5df88cd10ae1ddc4bc86e7144a0ee488584af09ea082436f877e890f1b9c51289090b861e044f88bb90c2e1a14341806507722efc466888910ae2afc0ce84868f0328ac3a080430dce28942e186490efa288c3bb89790a1204ac5df88cd11a2215c5be88810f0204ce0998a128f031f1c3bfcd1f138d1df63bb8979152628aa3bbc77702551de685987288eef026c16f833f1f22215c3f884b10dc60a7a3bac169187d1dc6484861b0dd221da0cfc19f03711d7e1b6815b02ae3bb23aec2030f8a074207bc171018603da214c82110c10846643815b1591083e108820f08511d6e41782028eb308046ed4225844a28723abc0b51b351d5663789bc8ea728c4614897c8ea3434437b474383561c6239ecbe714851cc600287e68e1b1a0433f81b88dfb28e450f92190ada031c516413b910204ea031c05300c51b961ce82cd0f551b3e4d6849d135d1b365528a188d7b0b2411b87fd09f11ad614d81b884770ee455f85e30476169234cc201037101be0378a3c801f003c5384579801e3422000c001001e15e2004c001001e00221eac00f0002))) (q (ReplayFast.packedGroup 6 0x2efc19f88cd11a62c6442b87f10ed20124023845712de3c5404d898b218612d419d802d07660712091c747206a03b205fc4a9002a1bac7ac80890a82140c015804313722efc58c8049080a2742024c27d06be2b1a023c025004212d200ac6eb0dce011c0f08a49002a012406380890246011c09384c50256078405f85c3249e01240638089092e00542a58e070e0102fe24b854b147a24444e586b720fe0b2483b8f95119a231c04a87fd0fd2206c2e685cf05960ac43c987a903da147c05f8be9016107b63c9856f04a202fc78341e18256049c0238123009207b40f08337195907b689c85971719078602480c70112125c00a854b1739049e3738123008e01240638089092e00542a5812702560054023806d0092031c04484970a962efc2ed8c7b119a231c468885716fa206c4408f4d0a3a147c6fc8dbd0b2211c416984831a5e21243d280b0824f27144d686cd1751011e375804700da049c091804909520b9c22a404783c200540248d65008e1b9c0d580c70112152c17381ec83c301240938d6505ce031c04484970dce31740954127824e012426c81758e822c72093c04902ba089c26c4123809205d437580490246140406386c68247012400a854b03c201b40918741060207ec09187110092031c04480150a961bac0c2922f06520db46d18b568247048c38581fa8247012409180c70112125c00a854b024e0db410386eb0dce04ac916827f04f223341bb891a84f312a442b87f10fd241ec2e18b7e824f09e40244123824e07ec284812311fa07844f789f701b201b402480c70112125c00a854b09521364373810713ea081c2e1839b10c23a241ef871d119a231c88387e9103628fc735827f0a7a13343d7412383f614240f0806d009200542a584a9071a048c26c86e71fb621841cdcb1906ed048e02484d9020e048a1c6c049018e022400a854b0baa2a5c42b88cd09b2041c1038c9f06ef1d0438f81ab171a1abc28c41fb809207840fd80c70dd61b1a180c8d1110230a438042d38d9a3a245958df91c9e35fc1cd42798e121cea0fdc049020e081c3a086eb0dce078415580c70112125c254812b03f6191c38a82c705f20bdc4c48f7113ba3cac48541fb8092081c37c8861245a1b9c3a0806d018e022424b80150a9612a47ed8b47151e2a5c74e915a83db30b489841e1809205d60ba8703195505d602480d516a5041e3a081fa80b3152c46d88d911be215c4408acb00b1019624b88cd118e234442b881b110212c428f8c2915e601e404f4049802a010c254812b0092081c7ac80890ae2125c2a584a9177e0cfc4638bfd15ca206c7f1851d0a3e11d412887a7016245fa024c12b009200542a584a909ae3ec446c88c700ca206c095827f0dce1bac021804d0fce3d8c1699139011219442b8851d0a3e11447f1839d020e40c42e185cf0406244415840658dd612a424b804d05a601920a2c9a9013625ca024c6e7009102c603c81250211012600a84a9009202c40328f59040e01fc3758145184d02c605880430a9615c48128175152e2bac42b887d119a168438e83770e5505d680389c082471bac91640b18a96013e46c8b190161012600a80430a9612a4024807f011215c485486e7002a012402184a900fe02242b8849707ea152c0ba88cd118e2344572881b11021c9c3958fe3204a147428f924d08ea170c12887e90f4e020c084804f02460eac2d14175809212a403f813981120614093c33f02550316291820280b316840b4800880931b9c6b2863900920fd400a80430952152c0368059079a1bac7ac86c680b317cc02184a90a961bd4375812701c61ae424a8f59011215d46658fbb07a61d946eb81ab0e86439c8998fe9119a025478a8d728093005402184a90a961b9c095829102723d6404484970092031402c8509060200fc00d8743118e2b9440d81ed1c923e0c791816d99c205b41a940c5809204e409582910dce193402c8509060200fc25480c500320fcc82f40c583c2431c407911880930054095854b1d8e359400a8043095204e47ac80890ae204ac37388b91dd2010c2b888b90e4e1a6c148864d018a0c0401f804903c104e60958015008612a410384d711b204e40ba857100ca359403f41759a6e010a09cc0150256010c7d888cd10ae12a426b88d910fa2184148864d0a9601b469881391f12279c4e240c58522152c5df865720f901661488043002a152c5df907520fa231c02c8976802b28dc3758015018a12a42788d5100fe022424b8175154e25ec47686e7146204ac486833f05be2efc7c988cd11a60a0414188570fe21da425a898b06760ecc0d1802d038b0a6c7b6417589e2354451986e7146204ac3a5833f0b86243428682791476265c3a08e9c818b005432384a900da35c40ba807f146623b40628a3b0e821bac373812b1462170c0e2850919be1c544cb82f9067e09e44e441c59466170c3a08a15095235c44bd87f5179e272457a81fb22de081a062c175095201fc476806d02560714062869b1789071650a831112f503160ba8a330dce28c42e1812b0e462854254807f11da02246b8806d121a42a419f8929177e35dc5fe820706aa0d8446689c9038a1a9c78a87e905f2244c1018283057e03141c682b082eb05d41738a3a82eb05d404484a91ae201b450a86eb1362165431f4175895201b40638f590086) (q (ReplayFast.packedGroup 6 0x10ac0cb82ca85ef344c7df401785ee202c00b43699df2121a0b6c33f177e2ff461f88c70d4e059c572809506f21caa00bcf59002a0da41bb81070086432450288ed01120bdc375812b067e2efc00b8bfd119a231c5a0869b0d862df4572881b0d2a483447f872b1f0614241aa816c86ef1bac4d58f6300dd0da600a8a0c85471bac4d540a181420a8a19cc20713d10cc60218a58862310ac21386b48603070c7ea41e9a0e623fc336827701fa1b5431a82d8833f0d842d08dfd06f608040cf81e8805301ec014423d86e241520f7caeb110e12bc25b86df0936027c3c781e7047208f42f4403b9bfe022c01d837f03dd00b6016842c85270a0c158413b8b2e3d7a044c13b01120a4a169c1ab1fcd0aee17a880a81cf12343a280e685671b542d686d685430cfc25c827d234d0a7e24686410da50a5e039866c83db1a0c0e1413b811228b409d899503da358c51241ed8dde0a5a09dc29702760a5c1638089145a0a7c30a8a270542271c87581ed21d10a8604482d514590a7e04486f714590a5e14b89ae84cb09943ae42998bca0a6438d429781120b8451642938df628b213cc3a90bcd099e3a2858a844f29340638a2683f7174c16541ed857634320f0c6ad0dad07160ad8666829f01ac1b441458b862d6c0f2875c816f0a0c05b808f1cad04e63748015138502165df8b61067e094c00882a50dc60a0428f851d17fa049423a808482632c644108ff8824f1c6438e8ffd047a113c2bc412389d60fac31a8c03219e034c26f411592fe1f1c4fb41098a4a2a7204ac4870f162efc4688881119a1fc419f8085000e0a0414f8c29014102165df88c710363f8c19f848704061e9c209851f01623e4c1418108802f0cfc00a86e70dd2005c502897511da43243ba406f8dd2004a025c7f1046d004e3738012808f0d7c25c4013808e00ac0218015141201fc501833f1202281c50685c300962a4c4ba8013138614341af85131575004e0f187470b8600ac02182ab0026140c27689ed14021a543fb8617101a0f7453d8c791832099c0c1875c809700540158a0d140e01fc50180470a8a151c0218a09067e2404148899123d603b45cd82dd124a4a6c4f681e703721e3c02588db0fe2100c81d404b9df20802023c02b00860054504807f14060cfc4808291177e23344638b1911122df444a8ae51df2011c33b806f141a1d1c04289ed0c2e012c04a8013132247ac16e82531e8217f204ac02b00862efc4698769119a1ff400a890113863b9c27c8c8b20ee0d7c1648a9310b645a2042c7470056010c28181310ee6048c02489c280df005468d404b8056012c0214047977e00540238d1a809713b47ff8a00808f23343fe8889163200ac0218015141201fc4808c33141a26443a38a930c9225d402389ed0a061c5417b89c309f2012434a4047867e23343f890c305be222461985c311a61da430b85e308062fbc1d681a5033a0a6c3ef8f3f037100b61588842805301dc15940158dd600b400a80290a0e011c0428747012a01bc319871505f2045400a802b012a00a404287470a0e01bc319871505f212a4373812b00861a6c356804b0356236458c84d71e52081c7ac8088822b182c54c860880df12a400a802d0dce00a402380450a0e04ac015804300fe022403782f901c503f63378aaf0db1038e0b880c901f901be2a0849720ce01bc08a829301c5025600a83d90051021626c8028808f005419c802982561b9c2548029002e022424b8541008e25f404d84b110ae23348bd871c808f12a43738029002e022402380851fd212a437380170112150424b812b012a233442b87f1096a17844c540958dce12a400b8138810b011c25486e70052005c0448541092e04ac0168fb9096a215c042404789521b9c01480170112125c095802d028a026c1dc80471e52233422e85c50b86260400d897e808f00b40a283b90256025404d809d004212a43738029002e02242a0849703561a14341801b037225fc23c8617052e0212014c12b005a053c0e28089092e150401488cd024d00a644488570fe2011c2c181a303c2026c17184b500520a941508f7b068a18720f0c1a3008e12a44b98fb90c4a377c25a8abf1e8207b20e2c14f025600b42548f59040e09fc19a81e1119a22243f881c511d225cc4b58fb90c4a068c6ef8abf1e820a8c0f6c6850d06172406e41c583c2071446641e189523d64103807f02561b9c00a802b008640bc198867703561d1c31987d8838b04ac2548f59040e053c3f891750e9d053e09586e7095225f44cc809b029e215c3f8805701123d646c28206829f12a400a802b025623347fd88090dce2444021885d177e29dc044855303563d64328820723de09fc7178578824f217404440bf8772189469a4085919a2172016c6e7002a00ac02184a9017e081c093813102560cd4076835b005a005c0448929028625da00bc01700fd00b62548015024e02140168088824f1bac4dc80bf024e081a0a1c27f09a60b7c0128f2d1209049e00a802b0086247426c84d3130502fe2548015017e049c3758f590112150450e89b909b20c444c141279eb2140c24687470dd6049c2db85bf0886052c0a1814f1f31049e3a386eb1eb215940a88acf1c1e3a4205fc4a91eb2022405f802d802a1d1c01581230a06191c38a82c7025604c4375804301da078c2a084970952) (ReplayFast.packedGroup 6 0x1cfc1aa80c70dde013a0bac175002626142ea80c701121bb45078595219905d600989210d5e1a243368423029e1754063865102ea1bb45978a0f031e06b4437881f10ae2344093910a831f190406384f3031e114c84f88eb0c8a17c437788c0831f13cc36b824104ee00fc475842082eb1abc344866d02ea004c4fe8423018e022450f86fd093a063c5258bc7085206b600980c70112287c24e86fd1aa614720c7cedb193905d600980c7025a354c2cb86af0e7e05d41b7833882eb004c357873f065e274c1428355018e02244fe871d119a231c42b88050626082c0a78a43152e283c2749058829f1a2454a412d8d5e165c65d402f85ea00fc0d6401b802626ec357926b018e00bc6a9809510fa28e44c2801b0ad630a2017c745005d025600980c7163200e419c81bd1aa61c7200dc013018e022439f8f5f0e6e0d544f48745003500c6096836d0062063c04a8b80825b004c52a8031037a0db4096818e80630db415f82c70df600c2037c1ab00dd00c6009836d006205d488a8cc51a4e040452a8013018e02240de86b11472354c7af8cd50ad6165c4638a1f10363eb2018c01306da0afc16382c502ea031c0a7819119b607541938329054e085c0de8b0d1486354c4d089bb034600c20a7c01302ea0db415f82c7058a077c0a78a5b002645aa0c6c01314a2316c521414f86da0b140ea8245002606f41b682bf05ea0bbc16281d9058e05d418482ab1ebe1a6c37d926b0026031c044872314a2290c88a8a4b1472354c4c2871b18b605a446783c7114a098414a814e82ff443c36b41758026063478c836d02fe0b1400b8cdb1a0e2d5c08082bf058e1bb43778175037a090c0ec81f90be20ea410382090df649aa0c6c36d02fe0b140c68191063a349a0c6c18d02eb0db40bf8175057d06361b68327027a0ca40bf82c50d1e07cc10782430b2e0064662818d1f2e17c427084dd08160fc2107c36d058a090c0de836d064e0404162818d02ae3e5c2f883a9041d090e0ef86b1048a3d7a0f9c13d0d1e06f4080832906da0afc16281d903f207cc2f883a9040e083e3768209818e022439188ed10c61c7446688c710ae206c2578d690a3d081e2cb84dd09c2102c5b8417f82fe0db40c7c1531a4d05fe09681bd06da025481c8175858e05d2096c0d5025905d637d813980262952096c36d012a40e41638177016a1bec00980c7011224845288a1f1aa61bf451c849d1abe21845be88211fae147c28e86810cb2208c0968083062104ae377835281db0a5c33740e39d1a3d6a03fc15d02b214d458991ba80db00fc17a850501c5013e477808900361bec021c2e11ac1006e0098a39130a26ec16f8b16802b1bec198401381da01fc173801b0086005400982070dd6013c37489ab00720d6c40988d9065a39fc69f8b550ad601b472f84f50091036e01c84a680ff1ba400a804f00361bac4d5807f11da004c1038b25119a1fc437a80891b160cc4095897502d2036c3a0922d187e15ac657412b8026081c01c886100fe005409584f50a121a546b4920c82571d0400a8013040e1b9c74e9003140d041e063808881b7036c00a8f9c82071984107865e81b7005400d8013040e480c307404f80360054733402b8de226d200dc12b002a1ba45068013040e00ac02182cf10261fec00d80150dd224041bb8a9302723e744ba8d9b0c36036c5eb401b8026081c0158043002a1ba41ad890113221bac4d5827f05ba398c8f58232802f063c1214013802a006c08185d503561ba40278a0912023d640098695194a005c09c810700860d7c35e812a820f004c7ac8695002e04e401586eb11da3b4c4d540df81be0852081c0151cc503b600a8eea80271ba40278015002600547ac8089140a2834373801b002e04e419b804303564022027c6e9009d03060ce8310809f005400d8a0b12023d64044801702721bac4d582c91cc6171433c804f008614348048695140a13b4060404f85ce283200dc04f002a1ba4009801b009e00543748f59002e040c5048a0d0d5a1d1c319909d0c1203b43054103809e005437485f30027004c15140ed9892427c33a404f8dd200540278103002a1ba44808f59011223b400b813906121a5403686eb135609f45df833f059241dc46688c704a61fa440d817f0a3e147403c86e50161013e00a86e91eb223b400b8139008643240278b84802f1ba400b409583224472037ccd50e360cfc4d8401780de1bac00b80151cc647ac4c889011eb204ac3738309141a05d40838975012a35944f680d50c4a100c59988cd11da2efa04ac043002a3d644c88a0d05ba0cfc2f9890106121a543fb80950e8e03b44f68625080637b411b867703560d54887841c820f010c00a8a0d0c6617cc10482f90d2a1fdc04a850717990256480808911da28145df809508a2231a037c6eb002e005473191eb13223d64044812b14121864037833f11da28345df9029119a231c34186850fe2206c17182dd04a6041c70d8c1316821b8c14182811aae00f2171c0151eb20224095806f11da2efc463881b15ca005c4c88e63141a1bac8f5890112ea0b8c1bd833700864324042437b802a3d6409583090dea28341bd810706610dee00a8a090fee2404044806f11da05b4502417586da05d40834103866e283204acbbf067e0b744638bfd15ca206c35180950a3e147404284870206))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd448a41cb8c063e840ef8b8f1622002443e85a10b3e1bec1be871d119a231c032885710361e24885851d107e16441c88dcc80c7004c3918863018e23b404489211472290c5258a1f0dfa283c0968151182e27f432581b522160ecc0e5887f10fa2df458c8821159a3cf403181ac8397004c490859f185211f44c28009007e21844c6841a836b214c575885710be21f44668acd0b3e3cf4180413b8ea204ea0cdc7350a4100ae056809100360c8c02786af02762e3c0cd8bf50055066e5c786f1136504ee009866d0846031c0d6813b1aa6207c076836f11a231520c8c53b1361062e37d8bf505c226ca0bfc1b506ba0ada0a8c34302ce30fa096c6831fae439c43e84410b3d043e6af849d0102393c3f5881f0a3d024602780ad021e024404a87ba822b2f2c4e04095812a28f437b85ed16221f1c4be40958dee1bec5fa862105da0452048c013021e078c0568323009e031c0448a391486354c048926b13760254409812d002649ac38e88cd0fe226ec52585c31242274c20a827d18721fa40ce81a50412104c0b384c88123004c06383231aa6013c521810f015a022410789e9164a233442b81f90026354c378801307ea28e44f48b2511a222044668857118e292c2e18921141e125c39887c7130a007c257805702d230a41d980990122022c2d3856f10920c04100829b041a0a2c0cd81cb0315043e00980ad009e1abc2cb873f02b2043c207864e801b004c006410f8d5e043c00d80c702a2427c02f845322490546357801b0cd9043e3578597194e1cfa056c6af015a2a84009801b0d5e02b481580ed021e108c19180c702a203ac76d8637208e07745ab832902fe354c0f981ac82ff1abc00d810f02a2313407541518026006c05686af2056043c19180c7172218d46a183e906de23ac84f853f0e7e42bc567845302fe056c0a881f703ea1bc41268cdd0a1503ae76d8608815b006c08784230d5e19bc19180c7015a38540c8805f213e375c309863703ba03ac37b813a83ff2c640638089245a2b844ef86f9136104ee00980c713d2354c0d6901d164903ae2cb8f9f0e7d02b60098323009e031c0448b911d5a3bdc30986f7148627a46a989fd13422c9446688570fe22a5c46b81ff141d006e063868d0276006c45b86c908b23bdc70a8ab4803704ec191804f018e022400d80ad050a03ac29d8a7516220912075c01313d2354c4c286fd065e1dd2056c013018e022402783230cee04ec00d82770556241c06c80ad124228e452189e91496287c37e82070b8612747eb88cd118e1fa451f8861051a33cc6af80bd07be0b343cb40ad840e23344688b7d11021bdc37d86bf05c243440568615051e2782056c2c7146628f43dc853b17963eec0568b4913ee02d4075428f8c2a362451889b308921bc450342778f76004c5218a4b1aa6287c00285c3042f1274845401b802604ec48381210d1a1a2c33b8323009e1abc06380890036085c51c8a431496354c10385c3119a231c46987f10ed204b43988497235a082210bc7bb042e004c379826d8b2e36ea10bc0cd1956031c82a90370e66385433a909f09c1006e00980c70112013c191867702760a1413b8217120e0484103853b119a2344469885711021da41478921148627a4525898500360cbc0b483870de2283c2d085a7092e3f1400f856f01160c04424826d04010a3e588897f17ea25f2142c013147228c4519897b0c2a407a13bc3550cee1abc39f856b0646013c06380890a763f5c43e824316221d4c122cbf512fd090e0098c291309085e00980c70112085c69687bf1fae2c4440989e92106274a10bc0732292004c51c89e9162e2612103cfe719aa277a09dc6af154204ec02782070f7604ec3578f5f06da056c75d420782760c8c34586770d5e031c04482070c120f4c1b7873f02ae15ac10b8b5720e60d2c6ae4217842e23246798302842f004c47686f11f79081e35786c91c7d04ee0098309120e048433b8323009e1abc06380890ca228e45218cd51aa6233446388d111a61fc45be881b11021da409d82070b86171c525820f143e1bf40d6851f042e18d44fe8e4f1b663f8210bc0130d5e0c8c37e8cd9143d083e3578aa08277004c09080c70112125c24e8a0f143e04ec37882098026274c25184a5092e1b8c490926b13761054147903d0aae06740d2816908261322103c6af1542004c33b8323018e354c8458089147233544688881118e206c4668b7d0612241c090868b0d5e194450f86fd035a147c0808083040e31445ab86c906960824525859f099611041ef8fe08413004c4dd86fd143e28e406380890c120f4c63d4207802619dc19180c71aa6422c0448a3919aa231c40d86fd0a3e040434589d304fa26ec1a5836f064107e637889fd152e283a0efcd890ada35320c7c64b097505d6325803f029f14147bf40738026438434989d280e3004c50f89fd141e425c521404f86461abc344866d029e031c0ba818f205601cc02786ef03be1cfc190815b159e427c64e80710921077e1b68490809f1abc344818f009e05d43368423018e022439186ed10c623b40ef856b0aca147419481f3903e234438e41df9ebe45220c7c1750d5e1a24336814f018e23ac4728c4d0be1013e02786af0d12053c3368aa1031e031c2cb88e50e7e23ac2f881590c563722027c6af0b2e1cfc1b786af0b2e) (q (ReplayFast.packedGroup 6 0x67e02e819f05ba1d9c09643c38baa00721dcc3df076627321d8c855185102b6056838d0dde06aa056c3b1003602b445b43b18d6644121d7c46b093a0f944188799017a393c28f439d8b960964889439b8b961a7c56f438d80ba0e1e03686fa8263150424b813086ff125c7a2818485a3297c07182d102590df613f8ba486f7076c4df417382e60c542dc40078bfe07943ae80070b0d0c0e2bd83028253186409443778ada31ea0cdc6e3033505462a8815086df0bc4630436d8a22159a1aec51108750226299808886b314c4044433fa3d2022208fc11f01110cde2af8088865b158404441138226022208bc1170111047608e8088864f10cc04443238b26022218ec58901110c5e2c28088862b157404443118ab60222187c55901110c2e21c8088860f10dc0444303893a15d2180c35f0d7904a6005812882870cac0a142f9892e1e72173cd4507610b8e24d87a2859f127452941818cf206020eec1dd021503762238b628043008406e4111889e0442019c033082d0b263b0869082670bc40994023804618b2012c0250c390b0e01185a4857f18bc1e142a78a722a5a151c6b11ed10a5e2cd810a84f709ec09c428f8f72013a0ffcfe50211077e1d08408818f00fc31e80c683230574862418b8a5a0222036c18b0f720b8414282e105da25b403689b8831709dc17082ed12da03246ad82c7161d053e29a808881470754161406d8146006c90a82771ab61ee403689b10f8e062c4d686ed06ea26aa063c1d921ca1c1a051c06d018e0224176896d0f72356c13b80a316f226a43e3814f1359028e0638089032226c44db82ed12da1ee46ad827701464854647857111be2ff4440837d0b41028e0448191136e00c40ff8861051e48bc463881b134e26c404485cb11e226b436780a310d6318c21a851f07be0a2c33f86810209053e4d88ddd006207fc43086f70bea21aa036c7b905da25b46ad827700da0a12063c9b905da25b43dc8d5b04ee031c90a828f052e0a140ef803f091a053a14bc9ad13620dd44d586ed03150a3e3e3828596f226a2009c0131cd109de0098414849b004c37e424580261cf210cc0130e6100160098004841f004c287400f8026003a001c013000508360098e808413004c86b41fd802641a20fcc0130ae5046e009811a83ef004c72241f580260c3a0f9c013116107be0098de883bf004c87d41cb8026450a0dac01324d5067e009918882c3004c8e3413b8026410a097c013060d04b600989a0824f004c51c410b80262482084c01314a1038e00989d28167004c3a440af80261bca056c0130e9901fe00989fc80f3004c50f40638026283a02ec013137501660098984809f004c525403b8026290a015c013009e28e4507854b00360cc43a4802b0ad615c4044803b0d36435c642811d06aa14d42989017086e19ac438852924d500ee009801b0e9228e4507804f00560cc42b880890aee15ac2a589210076233446388d310ae1fc4402876900b227a486b835b065e017403f81010a6a14c4031843710e205dc030812100f20944354825d04c6292c1c18313058e001406a8b7680f31e9c1d7810b00f212c203fc01313d20c5418b86e3051a0a2c13184af0dde003c1d98a4280c714d457e8531086e21c403080a9198202ca02ec01313d20cbc00d833106b628e42b880890ad626ec026919f1f820d640808985082a14d457e806720e6034c3e38dc880b3018c03f8a9d00ba0164765407fa056245c10f88ff022e0c9469d830a80b32a7402e887100b1018e084852510e2017429a843700b24a0a02ec11701c6047a02ccafd00fd00ee0098a3900360cc42b880890ad6283c2a58bbf164a26ec19c81090a4a21c4642811d150a01fa015c013141e152c00d83310ca242a419c803b170a1c9c3958fe313a61a6c1aa802b00d6024412887db115e1aac02c8051087e086402e832924d6432c82a86ef0112428c24b812c80bb004c2a589210e3a30fc46688c711a205a442b8881130a16448629055095e26844dd888b075d01660098b8513a61cac1aa8fe302a224840dc83410e3a30fc46688d102d20de43e68881130a167c06690c520aa0eac16289a11376187c0df819e805737f443e8b190e321c7433b802a8077004c507854b00360cc4854833902a2248432888db11b2237c02c888910ae1f3458c888101122efc38c871d185216842cf89bb0cee0d044c2816106fa11f42258525038615e40f7876d109617542f083a90bba046c01d80af224213cc20c89a10dba02940fe8d16809f004c51c8a0f0a96006c19889210ca2287c37e849502a242a419c804f011201941a0806300ba10fc21b81b90ef6292c406809111b6236422d88571632049c7a640919fc60802032c4950a961c7461f88cd118e05a442b8b7d15ca2cb425884cf1cd62e147f1858680c7004c2a5892124d60d0494183550e562d2c46d88df10ae22047a685910b3e0fdc2358300809f12542a5801b0662194402c872b009e1144463887b186a1c72027c0130a96006c19890a906720164395835511e61a6c7f18495124220341b4812f1b1a1e2c52180650d121c74015c0ed1675006e00986510e46031c04486af009e0c8c00d80ad012200ac47688630276072c4908a391486292c50f86fd141e018c60b8151025a0ea40da8c0c83971c8c43180c711da02240e581dd9222) (ReplayFast.packedGroup 6 0x1820b0c5410881047e08f8358826f172c08585fb112e225446e8f5d07da107200bc3090dde0d32008c01d026e06dc0d9812d0dde017416e824900be19dc0338197002e0654127805b03be0cac0b086ed01e6062c03183390a8200420b0c62b02c20aca0efc01d026e065c00b824f02c232720dbc137032e007400b824f036e058635883310d36175486680f306a504de00e86770dda1bbc0da805d0c5617c40cb8067194205848828f69193a067c19881db03be04dc36b833904d60d6c01c88130705058600e86ef00ba093c0cb869b0d620f24303816106720dac84d832082c3058419843c98d620cc434d8677003a18ac2f88ca10dde01740cb8c03026e0d4e19c8161807216a209bc01d0dda018c127805b032e15941b58161031604dc03c424f803a18ac02d819700ce19dc3768063049e1bbc2f8834d159e00c4198836b06a60f2460181611a4e01e409b811c87930e840ef860707920b1420581c486a718ac3b38c9d221e077c36b41b78ece3da437781b6849f065c00e824f002e1bbc1a941378a8204da1a9c34d06a60dac8b944278af63d0a1fcc4c506621bbc0da81fd202e0d8424943ed919a236c21443a7892e172c42b88950fd2175c257818317e20fe459c405b884e019c02d858d00b6019c2c78067032e016c2b583a700f214dc19881378212018c09b8196874f14dc083843f074e0cc21b8c58f00cd016e0cb806700b60db4198405b884e016c00e85d500f2018c29b819700ce042409b843f0bde065c08481370e461254463837106720824329830506190e9e854833906e30dac08e8f22826f1254085857b21520ce41b5813706520d0c386837111b220847c0851e86e33f8c33e41378af6110438e8137118d016e02d801c82df0fb41d3405b80ce065c29b80d500b605bc1b6c745195d05be02781090662004c104836b058a06fc0b7871d119a225421d416f8baa2af202dc19701aa109c03386770a6e0424085805b024205bc09f870d02be0d541b5837106720cc41978463202d016e315805b087e175429b836d08c217c437790cd032a005c2938a8701e60164387833880b714dc02f805b06da035420284e10b6216bc27584430c560fb436e8ba3049217c2221c10706621aec009910d0db208241259118888315ec5fe443f86220c54030443b96d62ce21e1c11d063a0d620cbc01d01c60f0c13b8197020e072c0848331084e018c2ea805d04fa042c340867f036a08dc023861b0fe237cc56d809d0ad109061209118887302745774197832e0cc40d5842700c6125c0718109021610e432986ef0a1a017221cc1ab032e0cc421380630a821bbc0e581b5202d065e09c8197037a019a1d2c8d900724332195c3a50879065e09c83c304ee0174071833906ae109c0318109003a175401c881311b210e4083849700721fec34085d50656038c1ab810b173e06fc151804f03e6172c0e6830506fa1fb404e8197207910e6071810b066208dc7a587f105410f0e377801c835304041ac419783521ef4256410d9852049a033c06706620f0c084810d032e10e21f0c51d1d0a168206ec12700c614e424b804f00f209340f7915310f221fc60c8df907ba0f8406e4439809e172c083803b0dde10de3768063036a0dfa0cbc0670662041c08683c30076049c33b86ef0dda433403181390a76125c31586b1036a067c5df8253119a065442b8a4080cf0f0c084810d084e019c0cb4433829e42441ac441586462eaa0cbc12d00c6065c09343659ee20162033c067027105864738d2707da054c0ab84e080cf019c1e1803b0dde01743188427021605843b380e30c160bfe0df804682c300ec377805d0be6018c391810b0d36058407181cb04ee1ca446d88e10fe21da41504161824e076453283d302c20ce41b5871321fa0b1403c824d00b202d4493416186b639cc5a5805917a601e2033c427021a0f0c0848677086e058409c86810cfe049c03187230026042402784350076019c321854b01660bfc13a822306ca0ca480b83550396431402c86ef0865019e01d854b0e461bbc86681b520ea405c02c806703950d9655e8bc9202d058619c83c30076043421384150212013c2e5801300c6049c2a586ef00ba05846978335119e126c24c8bfd202e22942bb836503e2003c4238ac4882b0424027841500c510de2138063021204341e18127025a065e01d86ef219a06d4340867f0a961c7416e8253119a3e4c0cb8df3004110d603c824d24b1037e13080de886705a4085805d036a0b7c61f83c71f2615dc1b080970d310ec61d884ae8853122c7a542f3823e46ea086c3c30076107421983310dc60f0c0938109021604e4340867f0a9610a418490cd05020a0c5df88cd118e234442b8ae511023b040868dfd06c20bca219c3c3024e433437186e11a5e10b613e83390062038a214c33904fe4332213c3c30dda00ea20ec6ed00c5106610583818cca0cf6211818a826f206c612410d8522042c7a5872916621cac2048419009e1a941e6857103721e9c1c0840f013a0cf408681371025106639486a51662094220bc017223110560938571092e3662207c05d02161ca459884090d361a941e681b9033e49ca204c4630e51100e08e832087ef035487443f1892e14e47d98c2887cb153457143d980ba038c13b900082cb0424027801302ca32421e6c1670d31))) (q (ReplayFast.packedGroup 6 0x17920ecc3171c96062a0cbc7450409056e06583da829b07640a640ab832e1ab405d80ed20560cb41ac80ab02b646ea0a6c11d01aa0c8c1b5814d02bd06de18783c281e30c3c24690db014e06dc07842a186be0a82078c30f01e2029a0dbcef707fa13040ed8aa9120d03c608e81b6814f18d427b848d21b60ec4261804101e20dec053440195ca12742bd88f3165a3f8c14c433b8452069419d85631e36023419985e8876318d424683b087ff029c26143fd8d5a123431a87f287f708341f887e680cb0cc4093824d00ca01e21fcce6d0bd10fc613f842c868f154c3b1409d868e155404e8f92868b0d140d28dec87db0d1c2aa843887af1aa47ba405380a606e4427829b090a0eb41eb840082970c5c275848d0b72052c1ac424781c60cc408581cb048d0f860ec87671fea43f21edc31709b90f4618b8ecc87930f0c791843e84231864312804f042201fa1dfc4eb08090ec627b8420875f0c8c08b43a7892e342a1c8c19d053905be29c84af096215b44358fbb1bf2176448f8a81075d02c624b85710a7202c41ad8bff1b521bdc0b788d9088e0fec410851d072211a42178a7d090502c629c8571092e0e9c46d88d911be215c4108881076212c4257851d1de2167c1c8884501610e9e29c8571092e2c2c7f18727074e0de414c847507c10e062bb8380876315247c543a78a7215c458583690f4e0e0c43e85a106f21bea1c1c49715d60e0a0b7c497161614e460f410d8fbe08d2040c12700c614e424b816907e204341d883e1011a21f41d4811b084620840b7863507d63bc4601810114c500b6093810b00f2093421a8f8f1922203404088db11b2215c5be88a11ade3a24893865f07be061c016426b80ba0cc4093835b009a39cc13543a58e5e2f4c03f80bf02590e8e426808a8707208425880b11de10e0603583cd0fca08d214bc29711e10ac60e58728820b0ecc01282b1020a150c0008ef086e3285c30a8a1886db0fbc67a43678d361d9a1a9c76703b21a6c16280b51b4903f631b80fc869b282c2e28a0685ab0b544ea432b85aa270431089ca864f10ac007430d862e2a1a17ac2df13f2016216dc9f900850b3e2be84710a3908d61c482350709019e3fe800501c61fa482e85c90b8e019a166c2810eb90a4e14082928567235403f4167833a104c16687e30f1e096c0b389da83a709640e941978616065a14fc4450d46197a14cc06b1b1d09ae5e9805884bf0ffc1fe8d34849f2e144e44249860e04740444217935a15ec3aa40c785ea031a0efc8f30e4e15c450a41d18c2a29120dbcca1011106ce5858fbf142906be17589a28327093416a8192822b0b5408a89ca8353004c73d804e832f0f041e841958022042403f803b00c6046c5b980be83070c1c339413d8a82408a06ec6ed01b904de185866c82570d9c35481cf0ef1047e2338a6d17dd03ce01c8da681d713bc16d40bd99fe154461e40bb8cda23fc1838060812706a46634069842e01e2033c0bb001d017e0858201001e024c0dc405b910e2c6414c402381d6231421f818a804312744798fe31e2e38dc3ad4011802204e200bc3df053500460cb8067003a005c2c686ed00c60db400883310026019c0cb805b003a005c08486810b1a2a1c02c867f0baa013c2cc810b0042008c3f8889500d2017c59c915d07a6136c1fc84eb0e2e155403f84ad0c3e1ef4377805d131611b45dd405f821603cc452805f017903ce46788dd09161ca205ec18b0846172c05e86650fb6097c03540698212065c02d8011009e007433b8067002e1a042c68a8700b20cc40098021004622543f885cb021601a446c8b1911423ff438687d301e62ce402f80bc81e70f4c1ed84db09d601fa05ecf21070101a62ea81090b9622b4309818b194217c40ca898b2199008e33f86810b96042c45188cd11b60fb47fe8c650e4e01a4239870d06720efc33287d304163c8410a80f31672061c19488930fde2eec1864021866219fc340810b0042236c77c83ec80432a1c02c84050a82042c27583a700fd005e00e841d002e0084198401786e2005a010c079092a19dc03381970022007400b856b021219fc34085d5009e0aac08587230026366409b8ccf11b623645be8b1911423d0c7fe807f0e1a12b43e0883f004600842d5812a8047219c03c85cb021618a45f88c7f1d6e060c0e882b104be02046d28bd8804301e40278ccf11b62df47a1807f0c82123457681e3199e236c5be8f4300fe236458c8ffd0fe212546cc867f0d020aac085841f0082036405e83df0dde01740da82dd050200841418023054902f666788d916323ff4386879111b62df424a8d9909aa020405e40178022019c02d801d002e1d141988013023d04de44b889511ba3d741f6411f86621bb4031811f00be0ce208fc0790dde06d40b08117823a0d6202fc5d500bd005e00881090cee019c0cb805b003a19fc34080170672045c6578330822f1754009805f874a319200bc01700f2013c0188331002604ac03f805f0af623cc46d8b7d1e86107202fc1090dda0d6408b818b00fe0f748d0805f0c26187c2f8812d036606bc0308327023d017e2e585fb20320b3c44983551142106418f401780f2013c00b833900620cc4009805f07ba01fc095c6bb053d017e1948079021204dc30986ed00c605840c58359027a06dc095805f087906de19383a310ea) (q (ReplayFast.packedGroup 6 0xec02e806b067202ac0db804f0b8602dc03f80bd0cee241c53b8345024207e446640bd86d603240b88dfb180a055c07686c50b71014e37d807d00f202bc028810b0076017419881b500d60ce405581b7093a15ec02785c30b32052409681a320524a6c341803d0a6e02f427d84f700a500f638e8253119a231c14082830fe2386c40d803d054902f637d803b00ba02bc028810b066201ac19c804f0b8601f40558149025a06dc2cc80bd01fa014a05ec0bd091a05c42e0414980f206dc24e83310af60aac02781b500ba078c0a6814902db13dc0b3c80d00fe0f7463c8c7518321aa4166414d8a6e158c0fe868d1c9905260f18079036e12742bd82ab009e017407e807f07ba320463c8c7518320bdc13482cc81fb123486f40bd86d603240b88dfb0b76055c60240b7891a063a055c6fb009e06d4028859900ba00ec08580af095200440848013068a37b42de8ab1031a0674409889311b20e741e5407d8df6013c01d805d036a014405784e3080a01f2048c4e3080901f6198810b01c6072c123827d0256011c30d8301046e08cc0e6807d0ffa06945ed80b50122128c209829b0fc609cc7d4881316321c6c30286830371024627183da80d709fc01c835b102623643958fa90e5208cc32d825d034606947d1405380f201fc1ee849d0af6068c2e1810b00b200dc63c840718320f5405b86a7110a20cc1408f7b117a2fbc02940518df604e437d812700a2041c29d805d0076042c05784a90036004410683f10e86422c46984a509461da40da8f8d04a6068c0d2816680a31bec09c806b01661bec0da8331024e017401d80af00a202ac05786fb00760cc4059806b00a206d4093805d021612a4048824d00f22e1469f8fe30e4e038c19c869b03d229dc46688cf118e234c44487f116fa22943b480bd02120834351846304a2080c41287d50f2a03cc09681a30c4a17a414e83bd0dc60a0414182930cc608ac1c788c31cf103ce3098b58817b1cac1aa85f30ca23ba4079808881230cc409380b3036a017426283810672024453b88cd11a61fc43fe8769017a15ac2b88577190e01fc312812d029a038c0e583d9056209f40148d2305c902f617f8210812319dc0088dd901f901460da812700ba042c254804f0c32014446d88d911c21fc458c87691e22119c67f871b0762079c2ef87e10f1e0a74152825b05063aaa028c04f024e017408584a900a209345c28d3f0e561c9c071833906aa1a6c0098913011214ec0b64089847204746028f23064201840a4808906162aa2028c127009e40c430c86170b86184c0da805d095213141c080bd14ee233444480510212004c6478f4b1562316c1b08ab704a217a43ea81a5033a0852028c05d024e13141c08339025a01442b58571047204741ac832d120e0184791827506aa31a436a405180ba29dc469876911a222044668889024e13141c0833900fe139409681b5170a1cac7f1809101c60d543ef87c700b2021c0b4825b00a206941d585e904f2168a05ec4c507020ce408580110bbe02f42b58571047204741ac8537065a094c030827d1e460dac071406b81661bec0da8331024e017401d810b015e01ac126807904b2013c16280ab91b22c6401c82450e362efc19c81090cee14ec05580fc858b013c03c824d01660cc40938bf916aa34fc34d835503960ce40f4902914ee04b409d88cd0c1a0b145be83d318b107a633b81e9002109662e182d911b62364470889516321da463f83b104a20d84354825921690b662e19031170a3f8c05e8091040640a453b8ded0fbe233446981a5033a09cc44a8769028a0e2c1ef83ef079a0a4c250854f211501ae05986fb036a0cc4093805d00d60b6446c831a85b300ec58c824505b2042218dc6fb024e02cc03584c50662017401d80af07020ce416c8011021208348148a77063604b4469876905fe15ac2b88c8700fe053408f81cb081d0bfe5c2872706ce038a16cc10b1bb203f433b9029025a18dc8398ef705fe038a07ec6ad0cda352416c80fc8703042c13f803918ca0d6c69f87fb102611ec73e85f90cba00a4172406b8df606d4198805d007602bc254804f00d60c241c080110212004c53b8ded06362ac462d88cd118e067444a8ae507ae0f2e31d8cce870306d402e838111b22c645df85370a760eba1c0c33120620e048148a771bda04b446688d3034a22543b483d704021f7c139825b1f5205a41aa81cb218a01621c0c33102161a1434180bd0ad615c411c811d06b214dc1968bbf00c223344698f23112a1da41aa836b07ae091c1c040bd8d061a1433b90310e5a1c9c04883cd04a21a6c0dc83b1017a234c23e876909790ec6788846719fe070a079c53b093a1142035c05d067201ac33c869d01e50846108812c85cf118c68c820083f322245f785e50bc6071c0ce83ad08260a4c3f44125999e31cc46c8f21249503ce2e1827f00720cd407988bb112623646f688ad17e20f5c0ce875c80d7170c02e810b067209fc01c83351126236445683d7040601ac128878d0fb60b9c1d8871b03f237b446688c71dde1fa440283cb024a1b021d8c33504fe1a140f68cff0aa2231c7c98253100a049420842e780ba0ce419a810b076207b438d81f91bda233404781a511120b9a0f6c68503d90ec619a827f0aa2025c7c94337861e062a11cc33704910816342871b0472) (ReplayFast.packedGroup 6 0x22945729127052a197c6678f4b04c210ac28a82030526146a053c8a70e4d027606a906281230d940314065809a00a403286fb0216017419880ab013a029c03c80590b6a0242055c04d0df60ce4198805d0156016405b803d0286018a05bc05d067200e43fd810b016e138c2698062816f10141ed875701c502ae37d8029009a017419c803911b2204c13f83310b32036403e86ed00f2018c24a83ed06b63ea469f8c6521ee196c3d940a7813a18ac376831d023a029c1e1814f062a3b6c8d0868f0be2149c6eb8416814f05c408e831d0c56123428282bf02e616e43478311087e029c0f0843d029d029e1258240813b18ac18b809d082a04741e18433062a1ab434480ba813b18ac376831707a204741e1814f062a10fc8d0868f1fe101f6277815a80cb013401e80650df6042c02e8331009e018c03e8079092a0c04048c0e3010b04741b583c880fb1bec027833100ba01940268599098a0c5c04281090022004c2e58a77011a233c46c88a50e521c9c32f836100f9023658c88a10e32197c29b833c810f12340ba4085823a0c5c1ac814f087e0c2c10e911f0a5d019600a803d009a166437d805d009e018c032833880fb11cc249406b8a6e0142032c03911b2204c19a827f02160274269835b18ca0e1459886a902d5014618b818b200a2eb2026c029009a18ac37d805d0662049c028853b0ae200f40da80b3177e014c0fe88c70d362b9467b82ff1bd5014637d812706620174085804d0be600a42ea803d00c6152c0da8bbf119a234c3f887690542038c029826b00a20ce2029c06500c5013601e8053009a1bec02e8331024e013c03183390a9606d40158bbf0212004400988cf0b962c0c07f8bfd114a0d542b591270cbe082c211831f1a42062a02fcb8f1379014608e805080a700f437d805d0662049c031854b036a00ac83a8011002601645818bfd06aa072c862824c80a30ebc690836b0641012e01c89d880932bac2a08bcf0011011e1968060807b1bb4014c6fb0076017402880290036083400e803d037a0ce401c87fb008e04b407382b2808f06f419c823101c632dc65c403d8df606d4014801b003a0834084805d07e201443a281070076042c057804f007a04b402486130c2e01fc24684f70b1e16dc2df87050a6e08a413a86db0d36011c0b8805880931bec0148051009206f419c40498df606d4014801b003a083402e83f1020e00ec02880af00721fec02480e317d20d5c05a8b0500f213f424e805907f63b5c1be84fb118e0ea404682b90985012637d805d0072224c01d802900a2006c106801d009e06d408483f1020e02bc024807f0736099c03c849d07ba0fec76b837d1c1a0794463844d075a06940ce805e8093006c00e8745020e123427b904b0b1e01e42db849d0a6e0fec767403d80360fc408381a3117618647068335093a0ce46548078805300f401486130df60cc4028805d0076042c05781b500d60ce40248091009601e409681a30c4a01fc27b80f10af6014c008820d14ee233446388890fe22b9440d85e918260bf40424053891a13dc86d86ad1dee23fc1fe81db0ac6241c05384c115510126085833101c6072c13e807d046e004410687e914ee320c8918b19098e01e4271804880971bec085803b00ba01ac19c8051015e41cc0488053002201e453b857b118e2b94393869b01e5011e38f8e99119a233c04780970fe2229414e80c1156500f637d804f00520cc402e803b021600f4071827d0396011c11985f70bbe44a4394403d80a202bc37d80290076013c30b807f09ee1864198805d007a06d402580110212004c0c68a771562233446388890fe22b9419d87271e9611cc06f82810721012e0da805d066204b427b803d0672013c2e1810b012206dc03c849d0af603f405b8059023229dc89188cd06c21fc45be8f1521860db201ec10b00d500a637d81390df606d419880510b32017401d810b015e12a401e85f30096038c0e5824704fa011c30d8237025a08cc44487fd0c6e0674014807d0022042410685e30b7a1434409839303a501f6085817b008d012e01e85f30df6042c01d805d066206d4035833900a202bc048807900fa04b40d190290cee004433c86ad036e19b447f80ed07fa3b6c759856300fe18440df804b098613ec20080590f9231aa025c08d180a304c1aa804a80fb1bec0578051021600ec02e8331036a01ac19c803d012201e42cc84a920e60044084820d14ee37b42de88cd119e231c0ce88d90fe2229440d83e100b2430c029857b093a23cc7f186a3064e0a7a029c1b7015d00f637d833100ba00ec085804f0b8601f403c803d01c6072c13e8301046e127c3fe889518fe167201ec6fb0662042c01d805d036a01ac055807d00f2013c2e1833900a202bc0db857b093a014c07e8087025a068c814892525361a0c01e854703da0da446d8895024331fc12840878df601e40578051021600ec02e806b067206dc24e857b0556013c2e181e302da021a07ec339066214dc2b1871d03fa1a3410e88cd118e1a6c35386a90ce21fa440d842305061112043c1e30df601e40578051021600ec02e81b500d60ce405581b7093a15ec155804f0b8603f4043811902cd021e53b9123119a0d5444480870666178a08cc48d036e19dc1b581c5010e130c1e083c506ba3d3c08c91ba81fb02bc02886fb0216)))) (q (q (ReplayFast.packedGroup 6 0x1bc4377803f032642c40d88d370442236458c805508de3ac205ec015014a030c07c40958ede005201ac0150dde1bec16380191016025491181af006a00541638635091a14141bd8c2f02e203240ae835501f216e4052853707d218246eb869b13d62c0a04ac015017a1bec16380191016434c0d786f1012902f600c86fb058e02a491180899b6205740668b1b011102a61fb80148033005400c86ef0f75006600c80a8816f15ac0b94007912e001a00cc0150df6006402686f70c2a1bbc0574019802a0064099805701c102be176897c809b0bb44bf40198df601340d7801921a600f404ac2eb132e0dd44c84019802a1bec9118a6120aa00640ae8e5a809b005404a803d0099025600a86ef0129013637b86ef009a23344638b7d15ca01248e480ab146628241ba8a18815718542fa80d0809b30ec30a804c8153015c3a840a1829e062c09f890e813700dc75f8686812f06e418c840881232c647614035806a1bda047c015120e1ab431b8c6d230602a4232404b8a82012a030c1370226018410d833e8113005482a903703b602948de40238d5a18dc01140858c6e1ab48c18c6d0646330419f84dd02be46ec1ac80ef0b66050203bc0150c6a141417d803f1e5e42c41f480a501ed01d60f082750d5a4264337406f8c6a3bdc0ed8dd707d2033c036831d067e0ff41ac91bb028e241a036caff0029019600a82fb0e8a123432585051e5e00fc21083a10362163c3828c7680bf1d142c78cae80bb08f400a405b96be240202bc6ef0029013689691b880930744526404388f60974249403d8de2005201cc291002b00541c38138805f335438c8541140900a61e1821d087d005600a8277005e17cc014805d033e0b7416f869b0d5a1ac4096813b00b2004419890fd06d642e419c402f802a09dc017810700360e3401880390e8a0b84147810900220ce42e590ff00f2127418288c714ed00e600a8277005e006c018838d020e00f4036828f05ba06d41f8812702120ce409682df0b9600e402c8861008601fc441807904da0dfc03140438baa1f1c06e403d805e0e3400d8107002a09dc057913900da01bc1f882df119a01641368079093a1fa2017c01500860174026803d008601e4027833100ba00bc00a827705560b1c06c82dd025a015c043807f07ba1bb40318495101a012408480110b9629dc46688c7112a07bc5728b39050209947a5404980c6125403f880d07ba0aac344804910c2236421384d1010a02d419c8c650d361aa416081370b0e075403a4049821600e402480850671015e021805d002a0b74096803d00f2013c198810b005e1664057803b0952021c03f861700ae04240d485bd1125015e021804f007a01e400a8277005e017416e812d015e021c03f83dd0076185c2e184fb036a0cc41558057067205240db849d0af603f464080bd0cee29dc02d9123119a224c1b08f150eba2d6a02bc5c309f60d6c13f803901b63e14449856b0afe0c3c19b81451d660c2c0bb83fe808700540218057007a26d401780151ab6021c142405785c20052017c01500520174026803d005200bc0da86ed00a500be06c803d0052093403c8127009e0cc402e810b015e00ec25485c3005e01fc30b83dd023e05940da837701b6054419c805711b6236444487f116fa225458c8205178e2d6c0f381b90dc612842c081790f1e028202bc01504ee1cac7748355011100be01d80af049a01e4093833100ba042c00a827707ea13fc16e81b5025a00bc06d833900ae04247728c9080af015c46c8b19177e14dc29d811680af170c00a82770e5a1cac5b68ee904a2080c1aa837901120ec429d849d119a231c46887e910362204149851d0b4610941d5403d802a09dc01e805705ea017202bc03d002a0b6c13b403d802a00a402e804d0052017400a8277024e0cc4163803d00c6152c015801100262c0c1aa8db0809b0b7c02c403d9b760b740c8812c805301b400ac015071a041c01486fb009a1ac464e83d3007a065c03c8377024d00f6014804d002a1ac400d86fb002204241c683f1020e411401e8057037a409c04881591609015e02c807f036a042c093843714ee3e3429d81690ba617444698097011e094c757829b0ed212045ee81b8807b0364014804d002a131415181bf0df606d400d801102120e341f8810b020e29dc7c688cd0ffa43cc071803d056a018c03b8ea5027a37cc0fd8792809b005400d86fb0212013c2e581b5071a0fc4083802906fe1072025c53b1409005600a804b22ee0cc2025c015007a013403286fb00ba018c03c81cb1251005601e804d00ae0194025809b00be0dac1a9801481371bec03c405f8136017c198409b8052357402e81b500c601e442e8161119a1a6c5be84e71939012e026803d002a0194025821701d21bec031807906b624a2025c8d91632012c2a0922e8097012c4d5404d8052013437680eb013602ac097809d016d02ae04d8029009a015c37680eb015602de37d829701c6072c02e833100b2018c13e852a81570dac389409b8052013403286ed01d61bec048c05d01220ce202bc065009a00a437d805d066206d4055868900ae01e42bd849d0dda018c2a0816110ba1a6c463866d1036108c28e4057809e042c3768063092e217418088cd01c6215c20284ef00ae026c02c40ab809e042c08480110026172c53b88cf118e) (q (ReplayFast.packedGroup 6 0x14ec006c571019a02b2003c019024e00ec198804f000e04b430c803d00c600ac2a58109002602b40c0900d0ad607dc75c80e2800f0064093803b0662013c00381cb007a018c015854b0022004c58140078032049c01e87c700c600ac03f80111f89000e00c805b009e00ec2e1833106720d6c001812d0c324a6c492800d00f2001c2bd8fbf215642a446d86830a8e22540e18120800f00640068003025a00ec003803d00c5003600c8003025a00ec198804f124a035c2cc833906b60cbc262801501c607cc00687fb0ffa2c6440388db164a331c28b8686801f48dc7f3400780b6006403c8495009e18642e18331068e249419c80c70ca2001c1048b250d4e233446788c703e207bc51f8847051a0fbc007843107660e7a003c01900b6013c30c85c306620d1c03c8925253615540e180170afe0942001c0190672013c01d85c3066200f4031800300b20144071800715ba01e2003c01900a2038c19c80c7009e00ec01e800701ae166419884c5062e024c035807f0c2e04ac0798317019e09541ac406b803212340a5864b00d5014600c804f007600f4003806301ae0ce4063801500f2005c2b580910236014429b8ad51649024600c848d0c960144035c537087e08243468275181d01460c583590616054c055815501460cfa00bc01900b601e402785c3066234fc85590a911b61a14341855516fa07bc0dc8e89051a0a2c00b4015803200f4027803b000e035c2cc8331098a0054028853704121a9c354849280a30efc02840158032035c027803b007a001c19c83bf066201ac85440078032018c1988339065e170c1bf8541092e0614146828b0412233435386a910ae070400740038032016c01e806301ae0cc419c835b065e013c01d85c301de01e424a8007000a086400181ef118e15fc40488db1fce3ff41898b9903da098c12840078032125406c81e30076170c155801500fe185c1ee8347101a001c145814501be02444494007803200ec2e187dd000e084a06fc01900b600ec30b85c301be2dd40a240ef803200f403180d70b320ce4197804f0076170c19884c513f213bc071800506fe0c5c077807f0c2e04ac04980f101e714dc10486a7092503c627781d8812700640718339065e34dc85488d90a6e201c04940ef891a192c797803f08420e84076c34f1572062a074c163078d035e00c8339018e033601e802a818f00641988011002642e2057c019015e018a058c01900c6476403f40af976e01fa056c019066204240098c4280b70064085404d8d36103200cc04d0032488c37d404d803201340369148809b015c37d86f7003202bc30a804c8053016c0588028812b351c32f4047847204740668325075e0874023401980320e6400c80d7015a006402b80c7012903867a780a4815b015c00c81f4807300e405640df807208ea00ac13300290296052801481bb0dbc00a40db80720b0a06ac039113d03463658014819b0d2c00a40c380721e12060c0390f5902ee01c81a6813f00e404f40b186920052055c2ef0029012e178801480430bec00a4019802a1bbc0108019037a0064010801b0062041c39181ab015602c401e804b10c600bc37d88c714be064c40d8e170a3e040476e40b18156008400d801900621cbc06640ab8042006c00c80310f75016e21f83c28043015c01040558cee0ff40d54029823a00a4192404980920052010c0210312005400c804986d611fa010c0210dee016c06040218042005403b81330f75008602480210199012604a802180aa01248bb83f501b21bdc0618497166a18543dd872f016215c405581ab0df63f5c87381ff10c2236421580211b0102c64868a15139200242bd88d9170902ae32880b10df5012600a80550de20fd406c82ab05761f1c30181dd0dee00241b8886111b201241d381b303be15ec71b82690156188a02ac0bb019a005402a86f105f600fc32580770a0a123479781b108420e8421f834f07e6033e18b818a8177005402a81330129015602a80bb019b1bdc060c32b0df502ee02a80958dee016e00a82fb101612fa02ac05b22ee005402d864b05f600fc0d886f10166006406180550f761cbc858822322320ca483c86fb118e064c5728d8106ea093a02ac015003204740608019023a0154192832102ba053c0ac866b061619a404a80ba8187005437886d08183087c876834b0d16060a02dc0150de21f1c03686030dee0dc402d81d1044d016e1ba8fa080ab005400c83290696122400c811d0d160c1c12486d3029e14dc34d856b17f900d600a9183019602941794019802a1bbc00a8019006a1bec057807324460abc5fa804c806b005437786fb006a006452f82c720a100d637d8035022a1bec01a827b002a0fd437d80350032041c00d806503561bc4103804b119a231c468885716fa206c44087bb0be61cbc0c983a700b6147c02a87e7069a37dc2578e4f0729015600c8107074e1bec0c990651abe0ab44e4816f138500d637d82c720a2006637d8019006a0bac4cf40358df600d400c876a806b006437d827b003200d406380570032300201ac0150dde07d400cc0150dde1bec01a801900aa297c03980770229015600a86fb006a0b5400c80550dde0452047c0150c6e460c63680a5011e0d4422f8d0f0551023e31b848f0db61b4c13a808f0d2d015600a86fb14be18dc03982c70e5e) (ReplayFast.packedGroup 6 0x152c1988079049a2d44029400d803200f4015810700c6049c2a58743118e2b9446688890022042405983310076000439783a500fe046c15880bf03021a6c096861318da008401a808e800f006402d803d00c6038c16b803705c6189424a8339000a0d8c9138fb50ff61ffc23c888715d620e442483b7004d000e036800180ae006402d8003020e003403c849d000e013c00d81090b96004401d803d00c61504038801300ca016400a80e300e602e400b8289005a233442b87fd16fa148c25791ff159a00041d9817e805b00647948062802f006409e8062802b000c02f80068027006402d810700c6150424e804f0212172c008812d0c32004c19c803101c6072438c88cd112a1fa466185ff05120a1c1f7401380b618642a0849d0b960cbc38f88cd119e231c44488950fd208fc40d8a3f1a6a19ec700828d0209003602b80190006001c3a28ca906720cbc027801b0212172c0088107007600f4031871b092e15044638219077e02ba005c019049a090c093400780ae006402d8003020e049c29d804f003604242e5801100761c6446688cf11a2215c4528881052a00f403184971f8a001c071800b00f212ac6fc85230f61002e005801900b6001c071800300360044027803b024e00f40318fc5020e125c29d871911a2220446688570212172c02c8169003e148c1d1400b8032000c00d8011009e00ec093803d00c63f1403f81070212001c07184c5001615ac63e400b80b6172c09e8289050e125c29d8719119e229414a88cd112a439c21582cb105a09441f186a1039e1802003c0190006006c0278127007a018c08485cb00620ce4003805d00f2093406a40078032016c001801b0022013c01d8127007a018c7e28107092e042429d8719119e229414a88d11102233442b85cb00b205a41f2801f0116040c42486a10401000e02b801900b60cc4027803b0b86000c184800700f2003424e857b007a018c2a080ad0ca2004c0968619253624941a380470016236458c8f291ffa07b4128400b80b600642a080790af612740278b851f7e0da4101848b1082233446381ef10363bc428e8083085e002c061401380b6006401e803b000e01e4198800d0af6018c2a0804f00060c242e1801302c223cc05383410686236c46c868303ce07bc41087ab0e6a3bc2009c0190076001c03c8331001a15ec01e80630a8202b4328849d00060c2402785c30d4e1aa4009805906060ee40f581f119ea1eac42385f507060d1c46c842f1f7e3b7c342803e802700640038079066200342bd804f007600f40318541182e01fc05680870055003600c804f066200ec003803d0006003408480110026005403c8063092a170c406802d002e0942016c01900c612544068011021200ec2e18841005a01ac3a188cd119e215c4528095181901ae02d85530aaa070a016c0190022042401d85c3113a0d0446788c7031a2294572822d0cbe333c6ba83f8802f0d8418e8016802b006403c8063092a170c016400d803200a401540078032016c0018309009e00ec2e18331098a001c02c8015001a04b430c929b124a0ba401e8063092e15041a3804700d60d7c046406b80b6170c30c84970a82011c1a382e9124a4a6c035808d80a21a62035c05b2536170c24582510406233446981c3105e215c44a87e90686058c04c87831bea020c09480c2808f3be435388db11b2225441082cf0bf500fe02d8541092e122c12888cd118e07b442b881b013212d428e8df50221003600c8015001a001c027803d0032016c0f180590076170c1988063092e150401f83bf01c601cc0e580470afa014403586a916061ca4342868311b6148c0e3406b80b615040288497040609440f680931e5101461a180e8808f150424b8b850e72236c46c868510ae1fa458c88f7050e3ff40128ea8807f00640318541092e00ec2e1807f023602bc05886171d5232c4342868310ae05f44668ffd01b5005600c800d0b321314001804f0076170c198831700520144084801100260d540e58361011a224c46c8ccf092611dc4568b390c3206fc09680ab0579003600c803b024e005429d800d0661005600c8015025a00ec198804f124a4a6c30c812700060c2402380190662004c0088109009e00ec2e1803f0e8602b446688cf0aee222445282511a72197c4208d46807f016c2a8854f03ae070c3ed82510aee049200ac019024e00ec19880150032078c0038059024e05a4001804f0076170c01f8073039601ac023c047005501ae00c805b0662013c0848011002620647a58b03026a0d0446c88e10a9e075c45087690fca19841c48257046900fe00180ab0139001e00c804f00760cc4003803f025a186494d8925007a018c03589f901c64034353805b0a82125c2e18347040609440e18ffd0127148c4664091970a04c446c406b8032001c001804f0076170c198830d0396014201fc05b0032001c06c8003009e00ec2e1833103c600f44fc806301c6072c028806b0afa024401f8009021223647a540918032018c01d85c300fe046c30b812b040609443de8091246e3ca2048c05b0d0a07b47fe8343119a0dfc444828701762afa01fc021007a13bc246864b1e5e00fc068842101960f9c483834f01c203ea035c05b0032018c4fc80e301b22e1400488d880a300640278317005204240088013002f3d2c04688d8802b))) (q (ReplayFast.packedGroup 6 0x49c8048331001a01fc8228000800b006401e806300061504002800b023630b4754400d8032018c093802f16ba0a9a005c0050006003400c8079000201b431a803d00c6150438c88cd118e234442b8b7d15ca220460683a900161234073803309ce0cc2005c03d0016004c0259050801b0064000806d0c6a000c01e8e0b02460fac02c8c03010215ac1078bab01a5001600c803d00c6000c2a0803b000217cc00e8679007241cc0158331025a015403f811b001e0034002400f8032016c01d8625007a007401585990d06018c001854100b20ba401b8ea905f221640f68839116500360258088800f046c754400580f2303420088528007006401d803d00c6041c198800d000a016400a8079092a000c07181cb00e602e4007807f0236001c0848011041a011c7da85530aaa0a241438017025a00d405f4017803200f403184950002078c31b8021003d001e00c807f00f2166408383310052008c003812c801f006402d801500f2001402c800301c602e4039810703960cc401e800100c61254006803b0c6a003c00b8339005204241068fb505120a1c0108043007e118c14d88db0e420e5c56c40218032072c0718331119a231c3fe8b7d15ca0adc268804d0561007e00c8063113a010c06d8025170e00fa00bce9f244d003e00c800d091a000431a8677003a015401480748007006400a8079007a001402c800d0b3200ec0318003025a003c0848011002e01fc08d8195006e189405f8553111a2a6c41d88cf10da2274035884a802f006402d800f0212001402c8015000604b41748107066200f403180790076007c1dd8027002e233446388d310ae2b943b48f6f0e5209c41e74017803200f40838331000a005403c8059000604b4174800f002e0ce41b58020804f00640068005002a000c24680010c6a007c1d4803307a600ec01e80630766003c1068011021201e424a810700b20cc41b08027119a233c4638b7d0fd2229459684cb09a21c9416481870cc1007e00c805b007a041c1988005002a01e402c8063092a000c09682e9001e005c106801102120aac01d80310082010c46688d310ae1da47b7801f04e206e2021c05b113a3ff47d381b88083006403184630e52236c44488570fd217a4259807b03320302018c019001e08340088015000604b40838331007a018c03c849500760d8401388cd118e222442b8b2d0bd2303412881a100d5009e00c8355007a041c1988005002a01e402c8003025a0ba4007801706720086008871b0652100a00bc01900b600440848063092a00ec169835b2172233446788c711a61a8c42b823f15ca1da47b7801f012d003e00c800500b2003401e8001007601bc08d801900fe0c740074015803200f4000800500b200342cc8107066200ec03184c507a201fc08d8017039601cc010812d0c4a00540848011017e22144478ae50fa2026c1584015803204b4071800107a201fc18b84c500b216640148339065e005401340218032001400b8073020e072c071800d098a16641988021021200440138339078614dc3a18b03118e1a945728686804f00640838331105242ac02190b88043041c000802906e6021200bc01900b600f4006800107a2046c03f8317000a01642cc803b00c6003c0848011041a005c09682e9006e189405f8347111a2a6c3d0883b119e38a4013889d0449005e0548000801f006402d8599020e0cc401e8063000241cc014812d06721894197835b002a3f9c00781bb119a231c46986df0342215c5728769076a2cc42f5401580b6189417480010d5a028418386770d0619bc03083590a6e1c7402888cd03da20dc4594005803200340838331007600f403180010be6036400a8079092a005c08d8021039600c432886ad0052008c19c812d05a20014105866f0cee42ac85c857f04c60a62002c01906720cbc00280e311960c4c1378809100e019c46c8b30806300640e580e300c61254198803b0212004410680470aa61554018889d119a231c42b87e915ca12cc144803f0f12027a018c01900b6038c0318495038e06e43c6803f11b6236442b88f7013e12ca011c001063a008a010c01900b6005403c803d00c6005c03f811b092a0364006803b00420424008820d000604b43128195017e3b5c1a389230aaa2a6c03d809f119e1e3c44e81e68043000402586ad20e60114064817101ba03d4160890703b604dc0524017803200f4031801500f21254083800d0662000403b8055002e038c0e5802100620104023c01900b608340848063092a00ec3a18b03119a1a9435180c4808314dc1e1403f80320cc423182b0806b00640e58331110a223c572876905622cc413886a500d60942018c019005b083419c80051e8a0b4a010c019000201dc282848d020e0cc401483fd0672241c05b90aa802f006400086350a0a012c024837b067205c405e90b907d22f8a00ac07d001b0064083803b007a018c00081270056152c08480110e86233446388d111121e7c57288810026003402c81691852169c2b5820f016a005403f80bf04be04b407282c7101601ca00ac019024e000401e81070056018c2a58743118e2b9446888810026003402c81690b4e11f41988c290aee15ac4698769021218d41f5801500822eac076841a802b0064198800103c601b407181cb056201cc17386a50219004e00c8063024e) (q (ReplayFast.packedGroup 3 0x400d81bd0059000600c805b000a038c001803d00c60cc40e5800100f2269456888d901720022000c019000a072c198803d00c6000c2a08001001a1c6458188cd0d36388c42b8006801b006402d8001000a072c198800b01c600f403180030a8200ec2f98677003a19e434286830d5a3764006811b0afa3aa4429885715ca29fc40d88cd0e522c947fe829903721e943368423033603ac0398cfa801b006404880628017006402d800501c600f403180030a8200ec00085f3024e00ac008820d0e32003480488cd118e0cc45be881b001601e41268069035a043c1178e8880170064001803d0056004401d800501c6) (ReplayFast.packedGroup 0 0x400c81388003015c00c803d00c6000c24b80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h56 h58 h59 h61 h62 h64 h79 h96 h122 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,Z4113,Z999,Z999⟩,(R Z1820 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z382 1),Z3762,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1225 57),Z2022,(R u62 Z2762 62)⟩,⟨⟨Z580,Z3917,Z580,Z580⟩,Z1421,Z2265,(R u122 Z3089 122)⟩,⟨⟨(R u1 Z804 1),Z4027,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1608 32),(R Z2404 u15 15),Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3625,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1051 u69 69) u87 87),Z4131,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1851,Z2661⟩,⟨⟨Z443,Z3803,Z443,Z443⟩,(R Z1293 u58 58),(R u57 Z2080 57),Z2819⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,(R (R Z1477 u89 89) u125 125),(R Z2301 u61 61),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z858,Z4045,Z858,Z858⟩,(R u65 Z1670 65),(R (R Z2458 u44 44) u64 64),Z3437⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3663,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u70 Z1086 70),(R Z4149 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1909 6),Z2685⟩,⟨⟨(R Z500 u15 15),Z3861,(R Z500 u15 15),(R Z500 u15 15)⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2163 122),Z2890⟩,⟨⟨(R u70 Z670 70),Z3967,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u62 (R u32 Z1496 32) 62),(R u62 Z2335 62),Z3295⟩,⟨⟨Z900,Z4065,Z900,Z900⟩,Z1721,Z2487,Z3498⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z3718,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,(R u7 Z1124 7),(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨(R Z550 u44 44),Z3886,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1388 32),(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,(R u32 Z1543 32),Z2362,Z3331⟩,⟨⟨(R (R Z950 u67 67) u87 87),Z4083,(R (R Z950 u67 67) u87 87),(R (R Z950 u67 67) u87 87)⟩,Z1763,Z2560,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z4117,Z1003,Z1003⟩,Z1826,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3778,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1232 57),Z2049,Z2780⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3921,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1428,Z2269,(R u122 Z3093 122)⟩,⟨⟨(R u1 Z811 1),Z4032,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1612 32) u64 64),(R u79 Z2412 79),Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1057,Z4135,Z1057,Z1057⟩,Z1866,(R Z2673 u56 56)⟩,⟨⟨Z453,Z3816,Z453,Z453⟩,(R Z1316 u89 89),Z2117,Z2824⟩,⟨⟨(R u6 Z642 6),Z3939,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2311,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z868,Z4051,Z868,Z868⟩,Z1693,Z2466,Z3445⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3689,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),(R Z4154 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨(R u79 Z506 79),Z3874,(R u79 Z506 79),(R u79 Z506 79)⟩,(R u32 Z1376 32),Z2188,Z2896⟩,⟨⟨(R u70 Z679 70),Z3977,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,Z2340,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z907,Z4069,Z907,Z907⟩,Z1741,(R u57 Z2497 57),Z3508⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3724,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),(R u7 Z1962 7),Z2736⟩,⟨⟨Z556,Z3903,Z556,Z556⟩,(R u32 Z1392 32),Z2253,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u32 Z758 32),Z4013,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1560 u15 15),(R Z2381 u126 126),Z3339⟩,⟨⟨Z973,Z4087,Z973,Z973⟩,Z1775,(R Z2566 u58 58),Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z4122,Z1019,Z1019⟩,Z1837,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z425,Z3784,Z425,Z425⟩,Z1269,(R (R Z2060 u72 72) u103 103),Z2792⟩,⟨⟨(R u79 Z609 79),Z3925,(R u79 Z609 79),(R u79 Z609 79)⟩,Z1440,Z2276,Z3097⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),Z2420,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1067 6),Z4140,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1876 u5 5),Z2677⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,(R Z1344 u59 59),(R (R Z2140 u44 44) u58 58),Z2837⟩,⟨⟨(R u6 Z650 6),Z3949,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1486,(R (R Z2325 u105 105) u125 125),Z3246⟩,⟨⟨Z882,Z4055,Z882,Z882⟩,Z1699,Z2473,Z3458⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3701,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1102 70),Z4159,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨(R u79 Z513 79),Z3878,(R u79 Z513 79),(R u79 Z513 79)⟩,(R u32 Z1380 32),(R (R Z2194 u44 44) u59 59),Z2905⟩,⟨⟨(R u79 (R u71 Z721 71) 79),Z3985,(R u79 (R u71 Z721 71) 79),(R u79 (R u71 Z721 71) 79)⟩,(R (R Z1531 u96 96) u126 126),(R u62 Z2345 62),Z3318⟩,⟨⟨Z919,(R Z4073 u56 56),Z919,Z919⟩,Z1745,(R u57 Z2505 57),Z3515⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3739,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1174 32),(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨Z567,Z3907,Z567,Z567⟩,Z1404,Z2257,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u79 Z772 79),Z4018,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u79 Z1579 79),Z2385,Z3372⟩,⟨⟨Z978,Z4104,Z978,Z978⟩,(R (R Z1795 u67 67) u103 103),(R Z2590 u113 113),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1028 u5 5),Z4126,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1847,Z2651⟩,⟨⟨Z434,Z3791,Z434,Z434⟩,Z1280,(R u57 Z2072 57),(R Z2805 u126 126)⟩,⟨⟨(R u79 Z618 79),Z3929,(R u79 Z618 79),(R u79 Z618 79)⟩,(R Z1453 u61 61),Z2285,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z849,Z4041,Z849,Z849⟩,(R u1 Z1655 1),Z2435,Z3430⟩⟩,⟨⟨⟨Z162,Z3656,Z162,Z162⟩,⟨(R u6 Z1074 6),Z4144,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1895,Z2681⟩,⟨⟨Z484,Z3839,Z484,Z484⟩,(R Z1348 u59 59),(R u122 Z2155 122),(R (R Z2857 u87 87) u103 103)⟩,⟨⟨(R u70 Z661 70),Z3959,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u62 Z1491 62),Z2330,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z895,(R Z4059 u56 56),Z895,Z895⟩,Z1707,Z2483,Z3477⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3712,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1116 7),Z4166,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1941 70),Z2706⟩,⟨⟨Z527,Z3882,Z527,Z527⟩,Z1384,Z2214,Z2909⟩,⟨⟨(R u79 (R u71 Z729 71) 79),Z3995,(R u79 (R u71 Z729 71) 79),(R u79 (R u71 Z729 71) 79)⟩,(R u32 Z1536 32),Z2356,Z3323⟩,⟨⟨Z933,Z4079,Z933,Z933⟩,Z1751,Z2547,Z3522⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3757,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1213 u72 72) u87 87) u96 96),(R u7 Z1977 7),(R u62 Z2758 62)⟩,⟨⟨Z576,Z3911,Z576,Z576⟩,Z1411,Z2261,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1593 32),Z2393,Z3378⟩,⟨⟨Z986,Z4108,Z986,Z986⟩,Z1802,Z2607,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1000,Z4114,Z1000,Z1000⟩,(R Z1823 u44 44),Z2627⟩,⟨⟨(R u1 Z385 1),Z3763,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1226 57),(R Z2034 u56 56),(R u62 Z2770 62)⟩,⟨⟨Z587,Z3918,Z587,Z587⟩,(R Z1423 u96 96),Z2266,(R u122 Z3090 122)⟩,⟨⟨(R u1 Z806 1),(R Z4028 u56 56),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1609 32) u64 64),(R Z2406 u15 15),Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3627,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1053 u69 69) u87 87),Z4132,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1852,Z2662⟩,⟨⟨Z448,Z3805,Z448,Z448⟩,(R Z1294 u58 58),(R u57 Z2081 57),Z2820⟩,⟨⟨(R u6 Z635 6),Z3934,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),(R Z2302 u61 61),Z3211⟩,⟨⟨Z860,Z4047,Z860,Z860⟩,(R u65 Z1673 65),(R Z2459 u64 64),Z3439⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3665,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u70 Z1089 70),Z4150,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨(R u79 Z501 79),Z3866,(R u79 Z501 79),(R u79 Z501 79)⟩,(R Z1373 u123 123),(R Z2165 u105 105),Z2891⟩,⟨⟨(R u70 Z674 70),Z3969,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u62 (R u32 Z1497 32) 62),Z2336,Z3296⟩,⟨⟨Z902,Z4066,Z902,Z902⟩,Z1722,(R u57 Z2490 57),Z3500⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3719,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R Z2725 u61 61)⟩,⟨⟨(R Z551 u44 44),Z3895,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1389,Z2250,(R u57 Z2928 57)⟩,⟨⟨(R u32 Z751 32),Z4005,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1547,Z2366,Z3333⟩,⟨⟨Z951,Z4084,Z951,Z951⟩,Z1768,(R Z2562 u58 58),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z4118,Z1004,Z1004⟩,Z1827,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3780,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1234 57),Z2051,Z2782⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3922,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1429,Z2272,(R u122 Z3094 122)⟩,⟨⟨Z814,Z4033,Z814,Z814⟩,(R (R u32 Z1613 32) u64 64),Z2414,Z3413⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3642,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1060 6),(R Z4136 u56 56),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1869,Z2674⟩,⟨⟨Z454,Z3817,Z454,Z454⟩,Z1322,Z2124,(R Z2829 u56 56)⟩,⟨⟨(R u6 Z644 6),Z3943,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1482 32),Z2317,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z872,Z4052,Z872,Z872⟩,Z1695,Z2467,Z3446⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3690,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),Z4155,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1921 6),Z2692⟩,⟨⟨(R u79 Z507 79),Z3875,(R u79 Z507 79),(R u79 Z507 79)⟩,Z1377,(R (R Z2191 u44 44) u59 59),Z2897⟩,⟨⟨(R u79 (R u71 Z714 71) 79),Z3979,(R u79 (R u71 Z714 71) 79),(R u79 (R u71 Z714 71) 79)⟩,Z1513,(R u62 Z2341 62),(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z911,Z4070,Z911,Z911⟩,Z1742,(R u57 Z2499 57),Z3509⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),Z3733,(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,Z1163,(R u7 Z1965 7),Z2742⟩,⟨⟨Z560,Z3904,Z560,Z560⟩,(R u32 Z1393 32),Z2254,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z761 u15 15),Z4015,(R Z761 u15 15),(R Z761 u15 15)⟩,(R u79 Z1572 79),Z2382,Z3341⟩,⟨⟨Z975,Z4089,Z975,Z975⟩,Z1780,(R Z2567 u58 58),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z4123,Z1022,Z1022⟩,Z1838,Z2647⟩,⟨⟨Z427,Z3786,Z427,Z427⟩,Z1274,(R (R Z2061 u72 72) u103 103),(R Z2800 u126 126)⟩,⟨⟨(R u79 Z610 79),Z3926,(R u79 Z610 79),(R u79 Z610 79)⟩,(R Z1450 u61 61),Z2277,Z3098⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4038,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1649 1),(R u79 Z2421 79),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3652,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1883,Z2678⟩,⟨⟨Z473,Z3833,Z473,Z473⟩,(R Z1345 u59 59),(R (R Z2141 u44 44) u58 58),Z2843⟩,⟨⟨(R u6 Z651 6),Z3951,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z3247⟩,⟨⟨Z884,Z4056,Z884,Z884⟩,Z1701,Z2474,Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3707,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1103 70),Z4161,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1935 70),Z2701⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,(R u32 Z1381 32),(R (R Z2195 u44 44) u59 59),Z2906⟩,⟨⟨(R u79 (R u71 Z723 71) 79),Z3987,(R u79 (R u71 Z723 71) 79),(R u79 (R u71 Z723 71) 79)⟩,(R (R Z1533 u96 96) u126 126),(R u62 Z2346 62),Z3319⟩,⟨⟨Z921,Z4074,Z921,Z921⟩,Z1746,(R u57 Z2506 57),Z3517⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3746,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1186 u56 56),(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z570,Z3908,Z570,Z570⟩,Z1405,Z2258,(R (R u122 Z2998 122) u126 126)⟩,⟨⟨Z778,Z4020,Z778,Z778⟩,(R (R Z1582 u87 87) u96 96),Z2387,Z3373⟩,⟨⟨Z979,Z4105,Z979,Z979⟩,(R (R Z1798 u67 67) u103 103),Z2594,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3620,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1037,Z4127,Z1037,Z1037⟩,Z1848,Z2655⟩,⟨⟨Z437,Z3792,Z437,Z437⟩,Z1281,(R u57 Z2074 57),Z2806⟩,⟨⟨(R u79 Z619 79),Z3930,(R u79 Z619 79),(R u79 Z619 79)⟩,(R Z1454 u61 61),Z2287,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z852,Z4042,Z852,Z852⟩,(R u1 Z1656 1),Z2439,Z3432⟩⟩,⟨⟨⟨Z163,Z3658,Z163,Z163⟩,⟨(R u6 Z1076 6),Z4146,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1900 u69 69) u103 103),Z2682⟩,⟨⟨Z490,Z3840,Z490,Z490⟩,Z1365,(R u122 Z2160 122),(R (R Z2858 u87 87) u103 103)⟩,⟨⟨(R u70 Z664 70),Z3961,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1492 32),(R u62 Z2332 62),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z896,Z4060,Z896,Z896⟩,Z1710,Z2484,Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3713,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2707⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,Z1385,(R (R Z2217 u105 105) u123 123),Z2910⟩,⟨⟨(R u79 (R u71 Z730 71) 79),Z3997,(R u79 (R u71 Z730 71) 79),(R u79 (R u71 Z730 71) 79)⟩,(R u32 Z1538 32),Z2357,Z3325⟩,⟨⟨Z939,Z4080,Z939,Z939⟩,Z1752,Z2548,Z3524⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3758,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1214 u72 72) u87 87) u96 96),(R u7 Z1978 7),Z2759⟩,⟨⟨Z577,Z3912,Z577,Z577⟩,Z1415,Z2262,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u1 Z798 1),Z4024,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1595 32),Z2394,Z3380⟩,⟨⟨Z988,(R Z4109 u56 56),Z988,Z988⟩,Z1811,(R Z2615 u59 59),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1001,Z4115,Z1001,Z1001⟩,(R Z1824 u44 44),Z2630⟩,⟨⟨(R u1 Z386 1),Z3775,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1229 57),(R Z2035 u56 56),(R u62 Z2771 62)⟩,⟨⟨Z590,Z3919,Z590,Z590⟩,(R Z1424 u96 96),Z2267,(R u122 Z3091 122)⟩,⟨⟨(R u1 Z808 1),Z4029,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1610 32) u64 64),Z2409,Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3632,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1054 u69 69) u87 87),Z4133,(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,Z1857,Z2663⟩,⟨⟨Z450,Z3806,Z450,Z450⟩,(R Z1295 u58 58),(R u57 Z2083 57),Z2821⟩,⟨⟨(R u6 Z638 6),Z3937,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),Z2304,Z3231⟩,⟨⟨Z863,Z4048,Z863,Z863⟩,(R u65 Z1679 65),(R (R Z2460 u44 44) u64 64),Z3441⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3666,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨(R u70 Z1091 70),Z4152,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1915 6),Z2689⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R (R Z1374 u89 89) u123 123),Z2170,Z2893⟩,⟨⟨(R u70 Z676 70),(R Z3971 u56 56),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u62 Z1499 62),(R u62 Z2337 62),Z3298⟩,⟨⟨Z903,Z4067,Z903,Z903⟩,Z1730,(R u57 Z2493 57),Z3501⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3721,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R Z2726 u61 61)⟩,⟨⟨(R Z552 u44 44),Z3897,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1390,Z2251,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z752,(R Z4007 u56 56),Z752,Z752⟩,Z1549,Z2368,Z3335⟩,⟨⟨Z952,Z4085,Z952,Z952⟩,Z1769,(R Z2563 u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3611,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1006,(R Z4119 u56 56),Z1006,Z1006⟩,Z1828,(R Z2643 u113 113)⟩,⟨⟨Z421,Z3782,Z421,Z421⟩,(R u57 Z1235 57),Z2054,Z2783⟩,⟨⟨(R (R Z606 u5 5) u15 15),Z3923,(R (R Z606 u5 5) u15 15),(R (R Z606 u5 5) u15 15)⟩,Z1433,Z2274,Z3095⟩,⟨⟨(R u65 Z821 65),Z4034,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1640,(R u79 Z2415 79),Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3644,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1063 6),Z4137,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1874 u5 5),Z2675⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,Z1325,Z2126,Z2833⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1483 32),(R (R Z2323 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z873,Z4053,Z873,Z873⟩,Z1696,Z2469,Z3452⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3691,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1099 70),Z4157,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1923 6),Z2693⟩,⟨⟨Z510,Z3876,Z510,Z510⟩,Z1378,(R Z2192 u44 44),Z2899⟩,⟨⟨(R u79 (R u71 Z717 71) 79),Z3981,(R u79 (R u71 Z717 71) 79),(R u79 (R u71 Z717 71) 79)⟩,(R (R Z1529 u96 96) u126 126),Z2342,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z913,Z4071,Z913,Z913⟩,Z1743,(R u57 Z2502 57),Z3510⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3735,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1165 32),(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z561,Z3905,Z561,Z561⟩,(R u32 Z1394 32),Z2255,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u79 Z766 79),Z4016,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1573,Z2383,Z3352⟩,⟨⟨Z976,Z4102,Z976,Z976⟩,Z1786,(R u122 Z2578 122),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1025 u5 5),Z4124,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1839,Z2649⟩,⟨⟨Z431,Z3787,Z431,Z431⟩,Z1275,(R u57 Z2067 57),(R Z2801 u126 126)⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,(R Z1451 u61 61),Z2278,(R Z3103 u123 123)⟩,⟨⟨Z845,Z4039,Z845,Z845⟩,(R u1 Z1650 1),(R u79 Z2424 79),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3653,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1071 6),Z4142,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1884,Z2679⟩,⟨⟨Z474,Z3835,Z474,Z474⟩,(R Z1346 u59 59),(R Z2142 u58 58),(R (R Z2855 u87 87) u103 103)⟩,⟨⟨(R u6 Z653 6),Z3955,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u62 Z1488 62),(R (R Z2328 u105 105) u125 125),Z3257⟩,⟨⟨Z886,Z4057,Z886,Z886⟩,Z1704,Z2481,Z3470⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3708,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,(R Z4162 u56 56),Z1105,Z1105⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨(R u79 Z519 79),Z3880,(R u79 Z519 79),(R u79 Z519 79)⟩,(R u32 Z1382 32),(R Z2196 u59 59),Z2907⟩,⟨⟨(R u79 (R u71 Z726 71) 79),Z3991,(R u79 (R u71 Z726 71) 79),(R u79 (R u71 Z726 71) 79)⟩,Z1534,(R u62 Z2348 62),Z3320⟩,⟨⟨Z926,Z4076,Z926,Z926⟩,Z1748,Z2541,Z3519⟩⟩,⟨⟨⟨Z368,Z3752,Z368,Z368⟩,Z1202,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z574,Z3909,Z574,Z574⟩,Z1409,Z2259,Z3052⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4021,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R u32 Z1588 32),Z2388,Z3375⟩,⟨⟨Z982,Z4106,Z982,Z982⟩,Z1799,Z2600,Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3621,Z35,Z35⟩,⟨Z1039,(R Z4128 u56 56),Z1039,Z1039⟩,Z1849,Z2656⟩,⟨⟨Z440,Z3795,Z440,Z440⟩,(R Z1291 u58 58),(R u57 Z2076 57),Z2817⟩,⟨⟨(R u79 Z622 79),(R Z3931 u56 56),(R u79 Z622 79),(R u79 Z622 79)⟩,Z1462,(R Z2297 u61 61),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z854,Z4043,Z854,Z854⟩,(R u1 Z1659 1),Z2450,Z3433⟩⟩,⟨⟨⟨Z164,Z3660,Z164,Z164⟩,⟨(R u6 Z1077 6),Z4147,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1901 u69 69) u103 103),Z2683⟩,⟨⟨(R Z495 u15 15),Z3841,(R Z495 u15 15),(R Z495 u15 15)⟩,(R (R Z1370 u89 89) u123 123),Z2161,Z2886⟩,⟨⟨(R u70 Z667 70),Z3963,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1493 32),Z2333,(R Z3261 u125 125)⟩,⟨⟨Z897,Z4062,Z897,Z897⟩,Z1715,Z2485,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3715,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u70 Z1946 70),Z2713⟩,⟨⟨Z529,Z3884,Z529,Z529⟩,(R u32 Z1386 32),(R (R Z2219 u105 105) u123 123),Z2911⟩,⟨⟨(R u79 (R u71 Z732 71) 79),Z3999,(R u79 (R u71 Z732 71) 79),(R u79 (R u71 Z732 71) 79)⟩,(R u32 Z1539 32),Z2359,Z3327⟩,⟨⟨(R (R Z945 u67 67) u87 87),Z4081,(R (R Z945 u67 67) u87 87),(R (R Z945 u67 67) u87 87)⟩,Z1754,Z2553,Z3531⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3759,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1220 57),Z2011,Z2760⟩,⟨⟨Z578,Z3915,Z578,Z578⟩,Z1416,Z2263,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R u1 Z800 1),Z4025,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1599 32),Z2396,Z3382⟩,⟨⟨Z994,Z4110,Z994,Z994⟩,Z1812,(R Z2616 u59 59),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z4116,Z1002,Z1002⟩,(R Z1825 u44 44),Z2639⟩,⟨⟨(R u65 Z399 65),Z3776,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),Z2048,(R Z2776 u56 56)⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,(R Z1427 u96 96),Z2268,(R u122 Z3092 122)⟩,⟨⟨(R u1 Z809 1),Z4031,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1611 32) u64 64),Z2411,Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1056 u69 69) u87 87),Z4134,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,Z1860,Z2667⟩,⟨⟨Z451,Z3811,Z451,Z451⟩,(R u122 Z1308 122),Z2086,Z2823⟩,⟨⟨(R u6 Z641 6),Z3938,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1480 u89 89) u125 125),Z2306,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z866,Z4049,Z866,Z866⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2461 u44 44) u64 64),Z3443⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3670,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4153,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1918 6),Z2690⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,Z1375,Z2183,Z2894⟩,⟨⟨(R u70 Z677 70),Z3973,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u62 Z1500 62),(R u62 Z2339 62),Z3307⟩,⟨⟨Z905,Z4068,Z905,Z905⟩,Z1733,(R u57 Z2496 57),Z3505⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3722,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1129 7),Z1952,Z2729⟩,⟨⟨(R Z553 u44 44),Z3901,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1391,Z2252,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u32 Z755 32),Z4009,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1552,(R Z2380 u126 126),Z3337⟩,⟨⟨Z972,(R Z4086 u56 56),Z972,Z972⟩,Z1774,(R Z2565 u58 58),Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,Z4120,Z1013,Z1013⟩,Z1833,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z424,Z3783,Z424,Z424⟩,Z1237,(R (R Z2059 u72 72) u103 103),Z2791⟩,⟨⟨(R u79 Z607 79),Z3924,(R u79 Z607 79),(R u79 Z607 79)⟩,Z1439,Z2275,Z3096⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1644 1),(R u79 Z2418 79),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1065 6),Z4139,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1875 u5 5),Z2676⟩,⟨⟨Z468,Z3824,Z468,Z468⟩,Z1343,(R (R Z2138 u44 44) u58 58),Z2834⟩,⟨⟨(R u6 Z648 6),Z3947,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u62 (R u32 Z1485 32) 62),(R Z2324 u105 105),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z875,Z4054,Z875,Z875⟩,Z1698,Z2472,Z3456⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3696,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1100 70),(R Z4158 u56 56),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1924 6),Z2697⟩,⟨⟨(R u79 Z512 79),Z3877,(R u79 Z512 79),(R u79 Z512 79)⟩,Z1379,(R (R Z2193 u44 44) u59 59),Z2902⟩,⟨⟨(R u79 (R u71 Z720 71) 79),Z3983,(R u79 (R u71 Z720 71) 79),(R u79 (R u71 Z720 71) 79)⟩,(R (R Z1530 u96 96) u126 126),(R u62 Z2343 62),Z3317⟩,⟨⟨Z916,Z4072,Z916,Z916⟩,Z1744,(R u57 Z2503 57),Z3512⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3737,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1168 32),(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z566,Z3906,Z566,Z566⟩,Z1403,Z2256,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u79 Z769 79),Z4017,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u79 Z1576 79),Z2384,Z3353⟩,⟨⟨Z977,Z4103,Z977,Z977⟩,(R (R Z1794 u67 67) u103 103),(R u122 Z2581 122),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1027 u5 5),Z4125,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1846,Z2650⟩,⟨⟨Z433,Z3789,Z433,Z433⟩,Z1277,(R u57 Z2070 57),(R Z2804 u126 126)⟩,⟨⟨Z616,Z3928,Z616,Z616⟩,(R Z1452 u61 61),Z2283,(R u62 Z3178 62)⟩,⟨⟨Z847,Z4040,Z847,Z847⟩,(R u1 Z1653 1),(R u79 Z2427 79),Z3427⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨(R u6 Z1073 6),(R Z4143 u56 56),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1886,Z2680⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,(R Z1347 u59 59),(R (R Z2143 u44 44) u58 58),(R (R Z2856 u87 87) u103 103)⟩,⟨⟨Z656,Z3957,Z656,Z656⟩,(R u62 Z1490 62),Z2329,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z892,Z4058,Z892,Z892⟩,Z1705,Z2482,Z3472⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3710,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1113 7),(R Z4164 u56 56),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨(R Z524 u67 67),Z3881,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1383,Z2201,Z2908⟩,⟨⟨(R u79 (R u71 Z727 71) 79),Z3993,(R u79 (R u71 Z727 71) 79),(R u79 (R u71 Z727 71) 79)⟩,(R u32 Z1535 32),Z2351,Z3321⟩,⟨⟨Z928,Z4078,Z928,Z928⟩,Z1749,Z2545,Z3521⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1210 u72 72) u87 87) u96 96),(R u7 Z1976 7),Z2753⟩,⟨⟨Z575,Z3910,Z575,Z575⟩,Z1410,Z2260,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,(R u32 Z1590 32),Z2390,Z3376⟩,⟨⟨Z983,Z4107,Z983,Z983⟩,Z1800,Z2601,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3623,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1048,Z4129,Z1048,Z1048⟩,Z1850,Z2657⟩,⟨⟨Z442,Z3801,Z442,Z442⟩,(R Z1292 u58 58),(R u57 Z2078 57),Z2818⟩,⟨⟨Z625,(R Z3932 u56 56),Z625,Z625⟩,(R (R Z1476 u89 89) u125 125),(R Z2299 u61 61),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z856,(R Z4044 u56 56),Z856,Z856⟩,Z1661,(R (R Z2456 u44 44) u64 64),Z3434⟩⟩,⟨⟨⟨Z187,Z3661,Z187,Z187⟩,⟨Z1079,Z4148,Z1079,Z1079⟩,Z1905,Z2684⟩,⟨⟨(R Z496 u15 15),Z3854,(R Z496 u15 15),(R Z496 u15 15)⟩,(R (R Z1371 u89 89) u123 123),(R u122 Z2162 122),Z2887⟩,⟨⟨(R u70 Z668 70),Z3965,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u62 (R u32 Z1494 32) 62),Z2334,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,Z1716,Z2486,Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3716,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨Z532,Z3885,Z532,Z532⟩,(R u32 Z1387 32),(R (R Z2220 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z735 79),Z4001,(R u79 Z735 79),(R u79 Z735 79)⟩,(R u32 Z1541 32),Z2360,Z3328⟩,⟨⟨(R (R Z947 u67 67) u87 87),Z4082,(R (R Z947 u67 67) u87 87),(R (R Z947 u67 67) u87 87)⟩,Z1760,Z2554,Z3545⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3760,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),Z2016,(R u62 Z2761 62)⟩,⟨⟨Z579,Z3916,Z579,Z579⟩,Z1417,Z2264,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z802 1),Z4026,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1601 32),Z2399,Z3384⟩,⟨⟨Z998,Z4112,Z998,Z998⟩,Z1818,(R Z2618 u59 59),Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
