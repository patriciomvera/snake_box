import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2022970 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 16643981319) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 68725987057741)) (node (node (lf 253959) (lf 3408169) (lf 253959) (lf 253959)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 9371954918371161129118)) (node (node (lf 10256524826167014998022) (lf 3359067) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101167217803412) (lf 136353669906516) (lf 101167217803412) (lf 101167217803412)) (lf 5436465223) (lf 7584129097)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 1540282755446358038) (lf 7583965233))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 13422362641) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728441) (lf 123709890928797)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 15704948788) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 141302345490649)) (node (node (lf 10330320810210796666888) (lf 3375461) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339638497305) (lf 14630649946) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 16040943819)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 106115557187765) (lf 119311441764505) (lf 8389615707))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 3825606697) (lf 917521) (lf 3825606697) (lf 3825606697)) (lf 1614019) (lf 53332690001999)) (node (node (lf 3422773267) (lf 3506497) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 1925351)) (node (node (lf 6789122479188201341064) (lf 3539315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 139653278580836) (lf 16711622825) (lf 16711622825)) (lf 1008921229322190992) (lf 139104127590573)) (node (node (lf 53328528793625) (lf 17046683653) (lf 53328528793625) (lf 53328528793625)) (lf 7084401006900703232156) (lf 136903761928345) (lf 140754468700348))) (node (node (node (lf 368645) (lf 3162395) (lf 368645) (lf 368645)) (node (lf 102816082649251) (lf 123155503644696) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 123710025195679)) (node (node (lf 99516071190675) (lf 3260747) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 119860189937736) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 16040911047)) (node (node (lf 120409073901723) (lf 3506557) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 1531274456545771540) (lf 140203773485231)) (node (node (lf 1335331) (lf 14227767303) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 122060556427418) (lf 1153061708313116862)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (lf 35738356162593) (lf 105180088500219139439820828)) (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 118211393151171) (lf 53332690051153)) (node (node (lf 10671562903) (lf 3178845) (lf 10671562903) (lf 10671562903)) (node (lf 12819308695) (lf 123159664394326) (lf 12819308695) (lf 12819308695)) (lf 6375989323) (lf 6778593321)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 122610110881991) (lf 679987))) (node (node (node (lf 73733) (lf 3326217) (lf 73733) (lf 73733)) (node (lf 11745435815) (lf 14362001425) (lf 11745435815) (lf 11745435815)) (lf 9445602264933595545776) (lf 139103053717661)) (node (node (lf 401425) (lf 3391803) (lf 401425) (lf 401425)) (node (lf 91277957943850287122169894) (lf 139650057355316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 119310502109321) (lf 141302345474265)) (node (node (lf 10330428900450345582600) (lf 3424615) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023593) (lf 125359358771296) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 1941613)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 136903762043081) (lf 8255135803))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 16912449553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 69825498701855)) (node (node (lf 10403111059) (lf 3227973) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 117660629778496) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 1925283)) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184565) (lf 138553901154406) (lf 136902151184565) (lf 136902151184565)) (lf 5704933443) (lf 1135037413527748780)) (node (node (lf 53330676293661) (lf 10200743943) (lf 53330676293661) (lf 53330676293661)) (lf 9298010295745849426076) (lf 9150593986187708924056) (lf 1720444884832075870))) (node (node (node (lf 9887797121271134814212) (lf 3178785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 10201464856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 140202833862863)) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 15705112648) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 130857387475110)) (node (node (lf 981886983818403986) (lf 3408255) (lf 981886983818403986) (lf 981886983818403986)) (lf 94905178124558541550665770) (lf 121510599237781) (lf 1144045712696983726)) (node (node (lf 10699336765825203077155) (lf 14630469639) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 12953575583) (lf 1810525) (lf 141304359002305)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779568160) (lf 123709890977949)) (node (node (lf 1433745) (lf 3457327) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 105565196386356) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 1585320401457348688)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (node (lf 12752191638) (lf 14362214486) (lf 12752191638) (lf 12752191638)) (lf 7449862223) (lf 8120770601)) (node (node (lf 14832345237) (lf 12885426181) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 122060287959238) (lf 141303956054201))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 15033171985) (lf 15503515811) (lf 15503515811)) (lf 9445602263833815416992) (lf 9298167940976811278492)) (node (node (lf 1450129) (lf 3178813) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 936859236700815496) (lf 9445746397716005191840)) (node (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526453) (lf 136354475212896) (lf 12953526453) (lf 12953526453)) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 12819095707) (lf 1916933) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 136904298930389) (lf 1711436586065559612))) (node (node (node (lf 110512261243017) (lf 3227927) (lf 110512261243017) (lf 110512261243017)) (node (lf 828759099802157192) (lf 92369177608216) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (node (lf 91882494649641645491191824) (lf 126456722931776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053955576194228418) (lf 7315693605)) (node (node (lf 50031738707987) (lf 3539321) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184553) (lf 16913350780) (lf 136902151184553) (lf 136902151184553)) (lf 5839151123) (lf 62129856897071)) (node (node (lf 87046201075363972919820304) (lf 12080021511) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244511) (lf 104576584825608357357961290) (lf 1720444884026638398))) (node (node (node (lf 1417349) (lf 3178789) (lf 1417349) (lf 1417349)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608782356) (lf 139651399532616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832771277) (lf 6913040425)) (node (node (lf 4093878299) (lf 3539327) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 118761551593620) (lf 7584211053)) (node (node (lf 11476983971) (lf 15301640199) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 53332555816989) (lf 141304224751841)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 12482723857) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744829) (lf 139103053766861)) (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 1585320401323032608)) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 131407546245291)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 68723570810925) (lf 122060220711062) (lf 16711876792))) (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 3288670247) (lf 15435874321) (lf 3288670247) (lf 3288670247)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 1892581)) (node (node (lf 119307817394325) (lf 3359091) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953526441) (lf 15705342052) (lf 12953526441) (lf 12953526441)) (lf 114912858317001) (lf 139104127639781)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 136903762026649) (lf 141304224522429))) (node (node (node (lf 237585) (lf 3424537) (lf 237585) (lf 237585)) (node (lf 1342104577746755618) (lf 109961363914776) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 46732801155093) (lf 3539273) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 138551351017536) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 17046683760) (lf 1531963) (lf 1531963)) (lf 51132995625029) (lf 69826438291503)) (node (node (lf 7084274890716363292816) (lf 12885426183) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705583) (lf 122610379350171) (lf 141304358756543))) (node (node (node (lf 918828892453732484) (lf 3211559) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 7822230220957885309060) (lf 3424599) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 8121016393)) (node (node (lf 6241394717) (lf 139269) (lf 6241394717) (lf 6241394717)) (lf 104466222637210) (lf 52232641470535) (lf 7584210993)) (node (node (lf 29139809902627) (lf 1916935) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 68725718605853) (lf 1157564759124410592))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260913) (lf 68725987057693)) (node (node (lf 385031) (lf 3457321) (lf 385031) (lf 385031)) (node (lf 12684992683) (lf 126455112319016) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 9371954918370892693662)) (node (node (lf 10256777031044682629126) (lf 3391835) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103366241058964) (lf 138552693194836) (lf 103366241058964) (lf 103366241058964)) (lf 6376005711) (lf 7584129065)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 1540278906820018198) (lf 13577312605488510795824))) (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 13422960712) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 141300197728433) (lf 139103322218701)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 12080513076) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 123710025179297)) (node (node (lf 10330428900450345598996) (lf 3391845) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279119913) (lf 136354072559706) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 16040943787)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 106115557187757) (lf 123709622509769) (lf 8389615675))) (node (node (node (lf 1237127) (lf 3178773) (lf 1237127) (lf 1237127)) (node (lf 89462576903014139050622984) (lf 1187952) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 5570256915) (lf 3522881) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622121) (lf 139650460008506) (lf 35737416622121) (lf 35737416622121)) (lf 129206509478091) (lf 1892547)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 15705358438) (lf 16711622809) (lf 16711622809)) (lf 1008921229187940496) (lf 1135037413930598604)) (node (node (lf 53330676293663) (lf 17046741118) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697964) (lf 8265118743802991411352) (lf 139104060407996))) (node (node (node (lf 630789) (lf 3195163) (lf 630789) (lf 630789)) (node (lf 129205167055019) (lf 125354526933016) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 123710025162959)) (node (node (lf 117108257235091) (lf 3391821) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 123158724870216) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 16040911015)) (node (node (lf 120409073868947) (lf 3539325) (lf 120409073868947) (lf 120409073868947)) (lf 67624059232283) (lf 1531270608053633044) (lf 140203773452495)) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 999920078253801626) (lf 140203706269886)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (lf 35738222010417) (lf 123709890978005)) (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 15906250925) (lf 138549740404776) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 118208171548823) (lf 3277149) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416508055) (lf 125358687682646) (lf 12416508055) (lf 12416508055)) (lf 7449731147) (lf 8121098313)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 122610110881943) (lf 203417839091762))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 14362484822) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545760) (lf 9298167940976811344076)) (node (node (lf 663569) (lf 3440955) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 119311039013001) (lf 141302345474257)) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023577) (lf 126458870415456) (lf 66524816023577) (lf 66524816023577)) (lf 53331750412361) (lf 68727060930661)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 119311441666201) (lf 2072701))) (node (node (node (lf 40134926082057) (lf 3293461) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173604) (lf 16912621692) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 84672462880915) (lf 3293509) (lf 84672462880915) (lf 84672462880915)) (node (lf 62126769446957) (lf 119859653066816) (lf 62126769446957) (lf 62126769446957)) (lf 120410416439491) (lf 1053968771944300706)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 139653412798566) (lf 101716973658265) (lf 101716973658265)) (lf 5704933395) (lf 1957999)) (node (node (lf 53330676293657) (lf 10201653272) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808193998979228) (lf 1794139) (lf 1720444884832075838))) (node (node (node (lf 1286289) (lf 3211553) (lf 1286289) (lf 1286289)) (node (lf 1053944579064422562) (lf 136349643374616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 140202833862815)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 13422690376) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 7584145509)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 121510330671253) (lf 1076488969238724782)) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (lf 17114341567) (lf 53332555817045) (lf 141304358969569)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 11275477032) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779502624) (lf 121510733455565)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 1585320401457348640)) (node (node (lf 14429642899) (lf 3342687) (lf 14429642899) (lf 14429642899)) (node (lf 12349390998) (lf 136353804124246) (lf 12349390998) (lf 12349390998)) (lf 14027448523) (lf 13282196226605524254760)) (node (node (lf 14832607389) (lf 12885991488) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 122060287959190) (lf 17181909208))) (node (node (node (lf 1220741) (lf 3293453) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 15033573472) (lf 15503581351) (lf 15503581351)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 1712273) (lf 3277117) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 972888033719779464) (lf 9445746397716005126304)) (node (node (lf 101715094462601) (lf 3309935) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622761) (lf 138553498501216) (lf 12416622761) (lf 12416622761)) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 14966579355) (lf 1917061) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 123709622493337) (lf 1711436585126035516))) (node (node (node (lf 6198790635083801870468) (lf 3277079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 69825364451359)) (node (node (lf 46732801122323) (lf 3408201) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 15705047104) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136902151184537) (lf 17047568510) (lf 136902151184537) (lf 136902151184537)) (lf 6107586627) (lf 69826572574799)) (node (node (lf 106113677910169) (lf 12080701492) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 104576584825608357357961242) (lf 14093884496544365527102))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 102265856147496) (lf 7315234859) (lf 7315234859)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363446580124630417428) (lf 117661971955796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906513101) (lf 8121098343)) (node (node (lf 6241361947) (lf 57349) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 120960574849172) (lf 62129856946257)) (node (node (lf 1368227) (lf 15301927012) (lf 1368227) (lf 1368227)) (lf 12819325087) (lf 68725718605909) (lf 141304224751809)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 12483436602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 139103053766813)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (lf 4899528773) (lf 123710025212121)) (node (node (lf 18143619768341) (lf 3490145) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953542185) (lf 125358956118106) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 15906726091)) (node (node (lf 4228128799) (lf 14228168788) (lf 4228128799) (lf 4228128799)) (lf 68723570810909) (lf 123709622509781) (lf 140754200232120))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 15436226662) (lf 3288670245) (lf 3288670245)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 5570207763) (lf 3375425) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 15704997946) (lf 16040452263) (lf 16040452263)) (lf 43435877294147) (lf 1925349)) (node (node (lf 101715094446217) (lf 3391859) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 15301738596) (lf 12953526425) (lf 12953526425)) (lf 123709085573321) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 136904298930377) (lf 139104127525053))) (node (node (node (lf 368657) (lf 3473689) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 116558433779736) (lf 102816082665643) (lf 102816082665643)) (lf 125908377182403) (lf 123710025195735)) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 139650862661696) (lf 864788446912544912) (lf 864788446912544912)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638710399027) (lf 138555109113976) (lf 34638710399027) (lf 34638710399027)) (lf 51132995624981) (lf 13503521126143398363182)) (node (node (lf 8264866511433774596240) (lf 12886007872) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705567) (lf 121510733373595) (lf 140754603065566))) (node (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 98530627489893313900199942) (lf 9371954918371161194702)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 8121016361)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 52232641470487) (lf 62129856716849)) (node (node (lf 55528894275619) (lf 1917063) (lf 55528894275619) (lf 55528894275619)) (lf 17114325167) (lf 53332555767885) (lf 1157564759124213952))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 16912449543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356260897) (lf 68725718556749)) (node (node (lf 647175) (lf 3162411) (lf 647175) (lf 647175)) (node (lf 15906218155) (lf 15704850472) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 9371950412022486253726)) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (node (lf 846777897163456660) (lf 139652204838996) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 8121000009)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 1540282755446259734) (lf 1007699))) (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 14227767313) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 141300197728417) (lf 139103322218653)) (node (node (lf 139273) (lf 3178809) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 141302345490641)) (node (node (lf 10330428896601853558792) (lf 3424613) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 15772246187)) (node (node (lf 4228112407) (lf 15033171973) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 136904298930391) (lf 8523833435))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 16643981329) (lf 97318121824421) (lf 97318121824421)) (lf 1630403) (lf 53332690001951)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 109964048269376) (lf 62126769446959) (lf 62126769446959)) (lf 120410282221763) (lf 1892515)) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703145) (lf 15435956326) (lf 106115288703145) (lf 106115288703145)) (lf 5839167571) (lf 1135037413930598572)) (node (node (lf 35736342732825) (lf 1187847) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401697948) (lf 9150562459341049888920) (lf 2089087))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 126454038577176) (lf 129205167022243) (lf 129205167022243)) (lf 7822338331541218279556) (lf 140202833862871)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 125357748158536) (lf 3557187603) (lf 3557187603)) (lf 100344827939109294114947140) (lf 15503777959)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 1531274456545656852) (lf 140203773452463)) (node (node (lf 2885984291) (lf 14362001415) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 120960977551514) (lf 141304359002361)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 35738221944865) (lf 123709890977997)) (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 14429659287) (lf 3342685) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 126458199326806) (lf 12819161239) (lf 12819161239)) (lf 6375989319) (lf 8121098281)) (node (node (lf 14832378013) (lf 12482723845) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 119311441649815) (lf 2039929))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 15503532199) (lf 14630469649) (lf 15503532199) (lf 15503532199)) (lf 9445602264933595480224) (lf 8265136760400524181660)) (node (node (lf 1187977) (lf 3506491) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 972891882211819716) (lf 9445746397716005191888)) (node (node (lf 84122774184073) (lf 3309929) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279021593) (lf 15705309280) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192783) (lf 62129722662989)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 136903762043033) (lf 1711436586065690716))) (node (node (node (lf 79791760533807327459983364) (lf 3162391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828755251310133384) (lf 17046683665) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042021443) (lf 69825364451415)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 123158187999296) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 1876069)) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280873) (lf 1917040) (lf 136901614280873) (lf 136901614280873)) (lf 6107619411) (lf 69826572574823)) (node (node (lf 87045020344130017658339344) (lf 11274616839) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 52233044189211) (lf 1720444884831944766))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 43435608825923) (lf 122610245099727)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661834773) (lf 136352864600136) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 8121016421)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 94905178115550791936065562) (lf 120960776315076) (lf 1144045712696787118)) (node (node (lf 11476967587) (lf 15033171975) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 53332555817037) (lf 141304358969537)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 12080021521) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238511067168) (lf 139103053766869)) (node (node (lf 1302663) (lf 3260721) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 12986944728738600452128)) (node (node (lf 14429708439) (lf 3375457) (lf 14429708439) (lf 14429708439)) (node (lf 104465954029718) (lf 138552827412566) (lf 104465954029718) (lf 104465954029718)) (lf 14027448519) (lf 16040960235)) (node (node (lf 8117414157133615939732) (lf 13422362629) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 118761685827734) (lf 17181909176))) (node (node (node (lf 1351813) (lf 3326221) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 15301640209) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033730115) (lf 9298167940976408625308)) (node (node (lf 1204243) (lf 3162431) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 123157785346106) (lf 12819226795) (lf 12819226795)) (lf 972891882211819656) (lf 9445746397715736690848)) (node (node (lf 119307280507017) (lf 3457393) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 139653010145376) (lf 12416622745) (lf 12416622745)) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 12819095703) (lf 917509) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 136903762026697) (lf 141304224653533))) (node (node (node (lf 7379382255801213173892) (lf 3375385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438613270563) (lf 102264782405656) (lf 32438613270563) (lf 32438613270563)) (lf 97926681115943859833552900) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3424585) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 12885819456) (lf 106114751783081) (lf 106114751783081)) (lf 5436448843) (lf 15906676933)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136901614182553) (lf 16643981424) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 69826572574767)) (node (node (lf 123708011454621) (lf 12482723847) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 104576584825608357357895706) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 105564391079976) (lf 3288703013) (lf 3288703013)) (lf 47834057990211) (lf 140202699612319)) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363464594523139899412) (lf 119860995244116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 7584145481)) (node (node (lf 2214830101) (lf 1105925) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 990910679573102740) (lf 62129856946225)) (node (node (lf 1400995) (lf 15435874311) (lf 1400995) (lf 1400995)) (lf 17114325179) (lf 51133398294557) (lf 141304224555201)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 12885426193) (lf 1368103) (lf 1368103)) (lf 141300197744801) (lf 123709890928845)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 5436416071) (lf 141302345490653)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737953542169) (lf 126458467762266) (lf 35737953542169) (lf 35737953542169)) (lf 14966972619) (lf 15906726059)) (node (node (lf 6375612447) (lf 14362001413) (lf 6375612447) (lf 6375612447)) (lf 95507501207548606221221916) (lf 119311441764553) (lf 140754200232120))) (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 1916945) (lf 3825541157) (lf 3825541157)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 1812127763) (lf 3408193) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 12483166266) (lf 16040583343) (lf 16040583343)) (lf 50032947060803) (lf 1876163)) (node (node (lf 119307280490633) (lf 3424627) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711688377) (lf 136354743648356) (lf 16711688377) (lf 16711688377)) (lf 123709085556937) (lf 139104127639725)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 123709622395033) (lf 140754468831452))) (node (node (node (lf 630801) (lf 3490073) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 83417800140907063963435012) (lf 3195211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912512144) (lf 116561655005256) (lf 864788446912512144) (lf 864788446912512144)) (lf 6241787981) (lf 1892455)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399019) (lf 139654620758136) (lf 34638710399019) (lf 34638710399019)) (lf 46734814781461) (lf 140203773485287)) (node (node (lf 8265006124671624773776) (lf 13422362631) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11732417495893935505438) (lf 122610245001371) (lf 140754603065534))) (node (node (node (lf 385041) (lf 3260711) (lf 385041) (lf 385041)) (node (lf 90673421238059478307651620) (lf 119858042454056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 98531217785703672605851654) (lf 8265145767599913156766)) (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (node (lf 103366442524836) (lf 15705210964) (lf 103366442524836) (lf 103366442524836)) (lf 1695823) (lf 6912811049)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 103366643761306) (lf 52232641372183) (lf 7584194641)) (node (node (lf 29140078370853) (lf 917511) (lf 29140078370853) (lf 29140078370853)) (lf 17114325151) (lf 68725987057749) (lf 1157563659344150720))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 35738356228129) (lf 68725718556701)) (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 11275206696) (lf 11879686309) (lf 11879686309)) (lf 127008023060679) (lf 1843297)) (node (node (lf 118207768879251) (lf 3490139) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308711) (lf 119861129461846) (lf 12819308711) (lf 12819308711)) (lf 5302214727) (lf 8120999977)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 12617996332616565440534) (lf 1007667))) (node (node (node (lf 1089541) (lf 3293449) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 14228267092) (lf 11342766243) (lf 11342766243)) (lf 7121298999747529801888) (lf 139103053717709)) (node (node (lf 270353) (lf 3359035) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 119310502125705) (lf 141302345490593)) (node (node (lf 10330428900450345598984) (lf 3457381) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953443865) (lf 139652607492186) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 15033475168) (lf 6375858207) (lf 6375858207)) (lf 139101174472891) (lf 123709622509721) (lf 8523833403))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 101716705222793) (lf 16644186232) (lf 101716705222793) (lf 101716705222793)) (lf 1663171) (lf 69825498701903)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 116561118134336) (lf 35737416605737) (lf 35737416605737)) (lf 129206375243971) (lf 1925315)) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288703129) (lf 136354877866086) (lf 106115288703129) (lf 106115288703129)) (lf 6107603027) (lf 1067481769849749676)) (node (node (lf 53328528777241) (lf 1187975) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 9150593986187843141784) (lf 69826438225983))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 15704719384) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412634141899923931268) (lf 123710025162911)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840803) (lf 126457259802696) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 32439015923739) (lf 121510599237829) (lf 1144045712696983758)) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 12953575599) (lf 122060489179290) (lf 141304359002337)))) (node (node (node (node (lf 548899) (lf 3293443) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568176) (lf 139103322218715)) (node (node (lf 1302673) (lf 3457325) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 102266661453876) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 53332555735073)) (node (node (lf 10671546515) (lf 3277151) (lf 10671546515) (lf 10671546515)) (node (lf 12752191654) (lf 15705227350) (lf 12752191654) (lf 12752191654)) (lf 7449731143) (lf 7583899689)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 122609976533143) (lf 25233924152))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 14630920282) (lf 11745419427) (lf 11745419427)) (lf 9445602264933327044768) (lf 9298167940976811344028)) (node (node (lf 1319057) (lf 3522875) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511308769138242289688) (lf 15033303136) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 123709622493385) (lf 1711436586065690684))) (node (node (node (lf 79791760605864921497911300) (lf 3211543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828759099802173576) (lf 17046839422) (lf 828759099802173576) (lf 828759099802173576)) (lf 55531042054213) (lf 52232909938719)) (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494582086001678942224) (lf 125357211287616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314768067) (lf 7315693637)) (node (node (lf 50031738740763) (lf 3506553) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 16644915320) (lf 136901614280857) (lf 136901614280857)) (lf 5839151171) (lf 62129856897103)) (node (node (lf 87046200935750735069642768) (lf 11275395112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244527) (lf 51133398278171) (lf 14093884496544365527102))) (node (node (node (lf 1679505) (lf 3359011) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 139648178307096) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464596172608782372) (lf 138551887888456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 6913040457)) (node (node (lf 1946378261) (lf 3506559) (lf 1946378261) (lf 1946378261)) (lf 94905178124557991190806554) (lf 120960776315028) (lf 1144045712428351662)) (node (node (lf 1351843) (lf 15033491552) (lf 1351843) (lf 1351843)) (lf 140200686117023) (lf 68725987057755) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208974138999439392) (lf 121510733455517)) (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 1585320401457250336)) (node (node (lf 7895918115861830975622) (lf 3408225) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12752044182) (lf 139652339056726) (lf 12752044182) (lf 12752044182)) (lf 14966989007) (lf 131407546245323)) (node (node (lf 2214846491) (lf 13422862408) (lf 2214846491) (lf 2214846491)) (lf 68723839311901) (lf 999917878962077846) (lf 140754200232120))) (node (node (node (lf 1613957) (lf 3162383) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15302008932) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 1826911)) (node (node (lf 1543675923) (lf 3277119) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (lf 972891882211803272) (lf 9445746396616225063072)) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622837) (lf 126459138850916) (lf 16711622837) (lf 16711622837)) (lf 101553901283135817486237712) (lf 13429734148748914294828)) (node (node (lf 14966579351) (lf 1089648) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 119311307448473) (lf 141304224653501))) (node (node (node (lf 7379454313395251101828) (lf 3408153) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342097980676988962) (lf 105563317338136) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 46731190542357) (lf 3457353) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 136352327729216) (lf 106114751766697) (lf 106114751766697)) (lf 5167996997) (lf 15369543845)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 16912449648) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1744981) (lf 69826438291535)) (node (node (lf 123708011454617) (lf 12483354682) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 104576584816600607743361050) (lf 141304358887615))) (node (node (node (lf 1679533) (lf 3162407) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 109962437656616) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464596172608667668) (lf 123159530176596) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 7584145449)) (node (node (lf 4093911069) (lf 1089543) (lf 4093911069) (lf 4093911069)) (lf 104466222637226) (lf 1761367) (lf 7584211025)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 68725718605901) (lf 141303956119745)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 12886089792) (lf 56627600613411) (lf 56627600613411)) (lf 106115557171361) (lf 139103322218709)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 126455917625396) (lf 4228243499) (lf 4228243499)) (lf 5436416069) (lf 123710025179345)) (node (node (lf 31338296188951) (lf 3539297) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524816023605) (lf 15705260122) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 130307900137643)) (node (node (lf 2080595991) (lf 14362386518) (lf 2080595991) (lf 2080595991)) (lf 95509714816837451367415836) (lf 136903762043093) (lf 8523849851))) (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 1917073) (lf 2751766537) (lf 2751766537)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 5570224147) (lf 3440961) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486230763086635074) (lf 1876131)) (node (node (lf 119309428007061) (lf 3506547) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416524441) (lf 138553766936676) (lf 12416524441) (lf 12416524441)) (lf 941365585509941392) (lf 139104127590605)) (node (node (lf 35736342749209) (lf 16912523388) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 136904298930329) (lf 140754468831420))) (node (node (node (lf 237573) (lf 3522841) (lf 237573) (lf 237573)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 140202833862875)) (node (node (lf 83418980732527781374738436) (lf 3244363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446778294416) (lf 117661166649416) (lf 864788446778294416) (lf 864788446778294416)) (lf 7315529805) (lf 1612349146650951718)) (node (node (lf 120407194820755) (lf 3473789) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 139654889193596) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545771588) (lf 140203773485263)) (node (node (lf 8265006124671624741008) (lf 13422878792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953575611) (lf 122060556427466) (lf 140754602934462))) (node (node (node (lf 647185) (lf 3375401) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366442524820) (lf 14227996756) (lf 103366442524820) (lf 103366442524820)) (lf 5436465227) (lf 8121098341)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 104466155389082) (lf 1540282755446358086) (lf 7584194609)) (node (node (lf 55528357437477) (lf 1106032) (lf 55528357437477) (lf 55528357437477)) (lf 9371810785588751483038) (lf 53332555767837) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p2022970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac40f881512ca22043e9829b04852f3e1ac802d005600a420081cb134a3154631898905c20bcc44d881511022f3c1214c638b4a2f4419b83110466318a5ffc985023201844bc802d005600a436e8c6d13822ffc4d281cb0c7a2644639898905c20bcc44c889b103e20544b288810fa6090c3a6875905a131ce19e8975004e2f4462582b9046a007c0f582fd06020ed420c80f518e3167c3cb4bff805a00ac2d28bff18df0cdc3cc4c6d98aa26940e5899118d70cf41f5831098bf0d0462f89ad18d308b41894c5f80be25e4016802b12e6317c4e08c691322074431e8c6b13120b841798899103e25943e98c3f8eae30fa635c97b12ea25e44b98bd1189608a41f480a109fa02343ac87d312ca207c4748bd913322f0c2cf85210b292f66017802b17b131a662f89c106b200b40158401039626946328bff93122ffc44c881f12ca319e3e5874d136931962d2834117a20c441148c6387fe3186333859298bf0d0462a89a50396264462ec7ed0f29316e31b87cc98b30d243ca4c578b521e4a62ac5a518a71fac3c94c47823e067c07d805f000225cc081884f100a218c0a98c37188e26b2627c63d0f99311e6238bdd97ba2612625c3310621311e1168c2713120b84016802b045a311a624c6fb130930a64bc89730f1e251440f89650f9a1f2c2888c3e90f300bc0158945128e207c40a896511d6158c4cc859b0b2618dc3328c288473047c0cf80fb043a08e44c288791896313c3c38985043a312243cc985043a017c001800112e60f34151822310f22014431815306ca0d7c18a8341137200b4613898918a330c41774c4b81f608e44c2821d1896313e4dc8c4d86820c4a625c0fb033e047c11c89851896087402f8979000225cc613831713120b844c6815317ee0fd443184fd1382201441c878f011a25141528c389897047c11c8985043a03ec624c02d0056311e6138c34988b1fcc3ca4c43839626943e686370c9a2684620c60b0bc130fe3ac808c914720744514c3d985e23aa61dc6c1136130e640f89650f9530de37989b4986b2624619c2f31863226c617c815128e1e3a616c3b900f130ae609878e98531f344e04c2786660c4a612c81b11e1308e3f98796981b1fb43f98c0c98430bcc60fc8f1183b24744504c1b92b623aa60cc34d0f31305e3d389c0982b166c2c986650cb627043d289a098272514608c96712c9302e10882fc980719bc2cc4bf597a605525f1c5ef0f610a76400888504ad08e610e811f033e03ec017802d00560a7411c8be317ba26e45e8898917ea300c3c2878705e6228440d88f10ac626646058991039626942d88793181f1fac3f88c0d93821e7c4de4c0b867a0c4a604c98d0f4626f2601c4fd043a2f444c4814b12f6017c4bc802d0056009c0008973180626340a9886306260c5c402833d079a0fd441c8991138202340e582a5134a1f2c4b2881f11320bdc1c08395137a1fc45dbc7c106fa1efc31284f9176d300e5e8898918060b8444c88a1103e206c45388f1181626440e58383134a30241b44c0b97a22624170833d062a0f343ca83690fe60e2c4de4bf597a226245fa8bf7132226340e583831806269444d88a1102a206c45e88f1081e3026017802b079a0f4c4e087eb0fbe1e4c32f85b1134226642a6856290f725e40018973011a089441d894310f52f8e14e821d023e067c07d805f12f200044b98bdd1372040c5e8884f10a2214c4c4880510122034431883b10fa054c0aa82e117e21ea444c881f114e2f8c04682a306d20e2c1c189bd1322301e3f98c05867a1e525f1c00312e6022c5f1822497bb1bec5ee89ac98072f44600cbf113112ffe17082f297fb054c3d4815497f70da45fcc81f114d2fde5f9831697eb25ec4ba833d062a0fa41f380a097e725ec4ba83f307e202825f8c2e117df00b401582f297db0cf43cb4beb932a2fa62438bd697cf118425b4be58e721efa14ec29d17c71bdc4da4be18b6a1e4a5efc8f9129625aa5eec7070d7226a2467c943119d2f6e0468bdb1071192e2a6864b08f215fa5eac33117a90a7614e8061000625cc112887917b72014443825697b3151c2b14bd78b3a16525d8cbb111352f561db843097a7219c406888b04ad2f4619b8312979f0b344da4bcd890e16a42ca4bcb9262222a5e4c2e107160bba5e3c7eb0b7e1e5a5e2c7310e6601a25dac4eb17692f0e2cf8592977f148c5df4bc18eca148c0504bbf857a02825dec44717771b140124bb989da2ede1428078973f2e7c5964bb589da1ef25d9c25b06f52ec64ad8946925724dc4954baf819a15825d6c3f90cf21f8a5d5c19306f12ea60b185e0974f0fd41bc4ba5889e157a5d1c5810ac22e865c888f4973f2cbc35d86c116522e763758b2a97370fd43f147198e321f543df4b998cea19cc0504b978e461f725cac0d30ac12e4e18c83109723207c4744b8f8bca2e3630c807897170ec45be4b8987ea0dda5c3c7610ebe02825c2c839170701a4402882c8fff1ffc0084b818d8e1b240124b7f802201a43ff895310552df639e873b00f12dee2668b798ce6177a5bbc3a106f12dd63958b73872a1eba5b8c4870b212dbe008808d1006255441c4b6d907202325b5c81712b92da6086859496cf03bc2b84b6596c62cf45a386eb16a92d8e5b18b370de62cea5b1c6ed0dfe2d125b0c033018e060c0b2808f00f1) (q (ReplayFast.packedGroup 6 0x2e621adc05f00022ff2122c991037a09144d2835b079a0fac4e08643182626e419e8c07137a1f344b2881f113223a43ca8caf867a0f7c4c68419136a00b45e48c9b131226645e882fd194e26143878995195b16d43cc4ca7845a08444d686eb1351327e65188989827190c609435b93220d6c64089b886b72644016802b00521e3c4a3894d102a206444d888306b6312c4c482f7070210ac2168339058232321adc991134a0d6c0a58c9f131a3296188842106f1327e65289bc98eb312c4c4435b82960d6c1f0898918660b8438c898c986700b40158c3286b7017c4bc802d005600044b987e90f1e27044da8945128e190c40f881512ca226c3e687c9054e1d4c0468839189620144c4886305e60bdc1ad8152848b26440de805f12f2000434381d110d22004430815302aa31d41f589c10c9a329c4dc87f7048a26f40168c9f18862f244c442458fee00b4015824513120b8464f82f2994f0fac4e083cd18271e3c60987cc848b1fd44bd83e7076e0cc421882fd06260a1c12282d898eb2644016802b18ea26e419e87f7191210ac4c48381193e0bda63acc75194e26f2655c57f0a1e1f22653c991194b00b4625898918622f22651c81f12ca1f3263ac991005a00ac3fa83e113120b8461943e1876e0cc421540638376047c0a580fb0396269403183e11372329c65143e198ea32ac1f08ca5138131d63c3802d005631d464489c113121e7c17989bd0fe2327a653cca7195726f4654c7a30f3e26341fa89c0994f25ec4ba8ca513820fec1fe8c9399260282652c7a70f4a26344d089b117e6183c32e84cd0bc5328e3c3802d005630d4129c31106662f72031c239023e03ec0318409080a094a650c341191b090c4c24c77875a0de2129c3cd005a00ac01482530f1e26e4644898905ee226c40a8881048626143bfc3410621094e1e6802d005600a463b406380c6072c4d281bb0472047c0cf814b005a00ac3bf89b9191a26f41298c431312327c1ca82f6993f228440d88f1193626642d8879284a726943f589b51382325c1298988992f00b4015839505ee226444d8c971139094e3f589c1136a052c02f8979000225cc19b8c9907020e14206898d02a62fcc1be886309fa094c4028839011a1d543e582a912da24dc4484c998fd627044da8c991936266464ec5b10f31326e017802b191d326647488eb11da325e40f8815102e259445e895d0f96103c3ba87ae991b00b401587f107c227046468c9513120bcc17b82e1070226345dbc97b004e2eda64ac7f118870cdc3ca43e18fe225ec4ba83fb07fa028433483e08eff018c0e589a5023e25ec4ba8c4313820fd41fd83fd131a028464989bd070a1e3c4a38949102a205c4ac88bf0f5e103c3bf89b4992719a43f383e18fb61d7c4d84063837603ec0a5811f039626941f089c1033e018c02f8979005e00b40158973188626e46448989192626f41ca82f71132226c44e88a1103e205440b881b12ca22f44ae88f10f961f3420787b10af61954326829b0ac60234304883712a62422649c0fb191226241f089c1005a00ac64682f707020e0c648c3791319323e2a28562991b228440d88f11132207c4b287f1005e00ac3e687930af616c4645c5631331322619b8310988706ec08f814b005e00ac3c78945128e207c40a896511d61f342bd85631886266263cc3850f6131d63f5897b12ea1f7c3ee86690cd602843b282bb135a0c544da83410dee26125c3c81911050f861f089b90fd625ec4ba87df0fba19ac5c389b08ef31e2c44c896712710f861f0897b12ea1f7c3ee86690cd602843b283e3986e26b21f0c02d00561f9c3c789b5137a251c4a48815102e226c45f83e1131a0c441bc838105ee103c4c482cd066626121f0c02d070a2f242078989059a31d20ddc779133a06f40a580fb12f625d463c89a5039626440dd8c8513821e9c3d2898d134226c41f183e10142321e33684cd0bcd32164bd897507ca0fb41f7898d01421e8c33b89bd13621fa45c387da837706ec4e087a70f3e26344de8719874e0de20ddc1bb13421ea43d0898d137a26c41d387e906f61f7c38c87dc98f326740cf814b01f6017c0008973190a270463c810307ea213c4c688050f52218c0aa4c858f3e1e944de89a10c1e196c2f04c79837619944d087df0f421f9c4de4c558e8201e23bcc779079a03ec63c8c5519072644640c33d062131fe2fe856498fb0d443ca4c55933a072c4d28c7d18aa270263ec19f00be00044b983d302a6040c4318955109d31e63bc83cd023e067c07d805f005a00ac0008973137231e44c881031896213c4c4880510c6054c1b28c3298f308e408f80fb18f106ee4bd89750cde17842f3859903761f8c22184eb0a362e1c2684c7b92b6256263cc3cd005a00ac0148409080a1e3c63bc947129a205440c889b11060bdc121898918eb2614199831098e71694631c7f70f25311e60888988ef3267462389b90472047c0cf80fb00be00044b98103109a213c4288801100a2024434889310c620ec0a9877902a9317e2cf879897ff0d04634477980c2017c4bc802d005600a462f898517fe26b45e7899103a231ac4e0863d18c6262417082f31132226c40f881512ca22043e982430ef20a6c1684c6398d627044bd897512f200b4014897317a2312c11983e9014213f4246808d0b2a167c4cc8bd911d2) (ReplayFast.packedGroup 6 0x26540e5812910b2216c40b88191232235c4da85330d2e128c1cfc637044b11ac2cc4003805600a400189c10fd61f944d289bd136a072c0948859102e22fc20a8411059a0e544c28c191311000e4ce80fb000626641cf89950b2e2694660822511d1165e0158029039604a442c8817123226d42c985330c6e1a5a1cfc39f134a3304474881f12ca165a1cfc02b0052072c0948855044b207c4b28c5b0b25000e4ce80fb12f625d40158029000600044b98bc30b2a18dc2908b99181204a40cc81cb134a1a74333856d014210f414a84910dba040c5ff839f10a626145fb880d131a21f41128bce9813328c42a4b998c6e00bc016802b00521f344b2881f10aa248409481cb134a1fc434e89bd136a15b423089a90e561b4a5c9c3ad0f8522c60b1837e90ff0edc3e048638d7626c2430c33d0f3120163ab87c8873f25ec4ba823318c202821b1c6370b250d6e016802b005221fc44c824308060bda154c2b907fd096617b824588161ec2031c0fb005600a40a5819f00c609144028b991322096415489b884b3052c5cc899106b6218440088b106c60c741938cd9131226145e88c89045a08744d6825913820fd43f28c0884b30f343d3879f04b226f43f889b5134a1d3432187d086c7052c5cc89910f0e018402f802d005600a4094885710b2205440b889b117e0bcc4c48c89079a10441c08363131a0e7c5d3879f138120160cf824506b6218c402884f000225cc081424580c603ec12289b919ce0f8e1968325130a2624613822d07c52dae1f58c4a85530cac65e424580c603ec12283cd191226241548c8288172dac44e42a9879a052c18e8cdd07020d7c64842459726018c0cf80fb048a0aa44e08cd9048a0c643f687e5132226d418e8327131226145e88c89045a0fd44d6840b183130fe2fe8cb719352f5e5b588ec88171bac37a89a9132a08446058301031e0f1c144829104a212a436d42a981f6067c0318b93048a33641228319055226443fb87f3134a26f44da86430f9a259440f89150d2e1a4c29985fd132a32b44cc42a9848a0c741938989130a2f4411689ad18ce08b44d689890632259440f88bb122a0aa4209840b137a1fc44d289b50c861e0434b440b92ca207c474822d135a08742058c19112316c4445cc9b1331102e4b588171252259440f891500be00044d286430d2630642fe85ef133205542da8863132a20142398839187d0aa61c082fd042226a437589b484b3259440f88bb00be25e40008973131a054c5f9886310ce13f4402880d1072222c046875904b2104c16289b484b325b440c889100c2000c20582590551091601580290252215442c881f102e259445f82451886262466e8bd7138233bc679cc0513212f5e014802b0252215440f896510b2205c45f82451886262466e8857102a226c0168bd713220cf4678898d06c20bca678c3df062133be0a58381174e26341c18c4313112f5e014802b0252215440f896510b2205c45f8bd699db33744c44bd797ae1052122c24513221fdc3f689a51382319632187cc848b052c208841517ae27043f289bd048a0e141fa898c97af017c4bc800112e61f343e586550c9a0a6c11c4b9380c6067c07d805f000225cc4ce8103109e2144402880910c620ec0aa8c65172625ec4ba897912e6339c1968325065626144c48991184e08b41148c4b135a0fac1f489c1014213f404687590f96259440f88e917b2266437c899509062f5a675c67719d31d8c3ed4b93879a2e4c000805f033e25cc081884f100a218c0a9835f079a018c07d8cdd04a62622673c02b005232f2672c70d130a338e1168c2698cb017c0cf800112e6040c427880510c605540a9806301f626e463283cd06be32244c48cdd06320c8418e898513222ffc4d687950fee1fcc3f689a5137a27044da863d0bde1d343498ce18f92337e608891499bb00b4015802902520bdc668ccc310ad31964dc805f033e00044b98103109e2014431815502a62144404883b133a018c07d8cd1063231943ca4cdb8572028266cc3190f29335e2b2853319ab23b434c8cd3902e2462632ccd112f225cc63287f70fe61fb44d289bd138226d431e85ef0d26245440f89650f9e1d4c3aa808c98cb0d64017802b13220c741938989130a322463289c10fca1fac3ec89bd134a2f0c1c285ef1332159465bc8f10f62206c4b04c65805e00ac3e28c65196e26944cc863d0bd61f342b28b9197222592668c02f005600a4094885710b2205440b889b11d622fc48c8bf113122f4464482b919a2333c2d2859f134a26642f5856499a333441f587f70fe627044d289bd0c7a17bc3494cd186b226442088385137a1f943f889c107fe26940dc863d17861a4c2f58998999f0cdc3cb4ccd998622f2665c64719931a5c663c5050f9133161a487969987256c44d4cc197b2268465fc65b0b2532f63c781291977253c65cc91d10b932de2cf8c18987f25e44b98c3f0dbd165e63387cd135a18dc2438596996b205c4a44cb392a62182658c7cd0a221f2a609c3810f8109161c08385192108e60468155107206ee4aa886280c7067c0a580fb023e08e40dd8063132209145cccb9907d60f7c4e08bfd8f4e26325ccc97b12ea2ff44de87a10f461e7c4d0898d13820dfc65287df062e0acc5cc4bfd92f625d438c898d0f4e1ea44e089b113421fa43ee87df0ec2))) (q (ReplayFast.packedGroup 6 0x218e3c78785005e00ac0148947129e205440d88eb10ba158c0948999039630544d2481381f600044dc899d10c621e44c88325185e00bc016802b113623ac5f882f3131a1e24678856306722664409898490f30c94016802b00521e3c4a3894f102a206c44d885d05ee0bcc09484050f12072c43c89a490f721344a9886890271bec388881290c700044dc898901f626d43798ce51359140e2818cc6908330a41e6831106663122409cbeb1359100e017802b18fd018e04688131081000607d800100c6100c66c88631312100c3c3802d005600a417987931136228440a881b10ae23c40948c9b133216c44d281cb19e5218e62184038f0e00b40158029181a26442018989063a0bcc44d881510ae04a40e58c0e880730344c8897b12ea009c6448337195226f43f289b513821e9c3d2898d134226c41d68bf3099a0bfc17e8403064e2e044c2816301ca08345c7440399120f340158029192a26940e586430252215442c881f102e259445f89190fa210543bd869680c703ec0008063023e100c66c485b879a31922cbc38b06d5100e18c802d005608942018989063a26443fb87f30fda33c44d289bd138226d44c6864305c20e2c61f82f51332226c2da8815132a245c206c5330d2d100e1128c8917a20f3420189910fee1fcc3f689a5137a27044da864318ca259440f89150d2e1a4c29985fd132a16d44cc4403879a0c9c4c2822d135a100c4d287eb0b6227044cc8c671722326a201c3cd080626f43f2840c8807165c4c68385187e100a2cbc3cd07ea10364e08c6512ca207c4748c9b080726642da859713290d6e43189a880c7000407d806301fe0d6c3c98cf3005a00ac20181cb134a16c44cc8c431312326c47788f11032206c49388a105ee0e041ca8383137a2634204c97b005e00b40138bb70f7e1f040c3872909f201e436987411351100e017802b005204a442a8857103e205448088eb1886262466e8403070226f43e085e90aca26642d88615134a26842a686390ba50d6e016802906b626943fb87f10fd626444de89b51382216c204898919122f4419b8c6f079a08742d889991932326c1c0840d11d60bf440a88810486329c4c24409805a00ac014839505ee325c44d83cd081220544408311062e0d0410e8c8c90b71fc44de87f7132200ac014812910ae20544758403131222446374403872a33721adc35b0f22100c0e589910fe61fb467889bd1382263442d898918960f346328965103e22644748cae880700ac014812910aa207c4b2840313221fcc3f68cf1137a27044c68c6510b6316a201c029005604a442c8817117e215440f896506220f342088c6513821f941fa89bd070a26321adc40303960d6a42dc02d05c20e2c5e48899103e229c1b1836a88070d6c014802b0252216c40c888310b2205c48c8855103e25940168c6f131233741ca89bd0fca26d44e086430f9a1a5c3e483cd07aa100c296874d062221ec650400181f62674000887d023e336443e8975004e303411289910b4a167c2d4831d134a26644ca898917ee32244e087a70f4a26344d089b117e62e0433684cd02c6179a43ecbcf10fa26942d2879290fb2f3c3c38785005e00b4015802918c2167c4cc856311d623c440a881b10ae228409482f3039626244c8834910fa32144e08cf117f931863c98bcf8f0e1e146068991179e303e60789a4979f25d4017802d005600a401381cb0252215c42c8815102e226c475891905e6158c4c489990b3e2f0c2ca86370d2617a42b6856f087a03a401286c50d7e26b44d48c190de22612000c99d01f6000408f8bcf19b1300618c8796979f08942d2859f0b5226944cc8995179e30044c84c5b931230261e68c88979f00bc01587f3179d300611285a9132a0c9c4c28bff0b2e26b25fbc02f00561f945e7c9bd136a17f466b4b9999aa1592404c8eb12b6245a2cbc6f51369089618c87988003267403180fb0002165c2d2859f134a266411283cd10fa20244c8487d90fa23c440d88a1067a33c46448c01131921f64bd802f005a00ac01385650bd217f44de87c10f7a0e041db83bb07721ca44c4807905ee1cfc44f89a91032249c3694809879a00bc016802b0052072c0948857191220544c4839f913623ac17987890ac508962cf89990b4a269411289c1073e26446368808844b16944d2859f133216a44ca839f132200bc0158029101221f42b288e911d6207c40a896511a61f3431b868d044a128a43ec02d005617a42fe89bd0f820e041db83a71312263417b82e1101b22741b5881711552026017802b005204a442b881511d615942f485fd137a1f041c083b719d9165e0008792873f00bc0158029039604a442b8859102a205c47588bf0aca10442f485fd07021f044de4003887a1242000c0fb000600043c88363879a0c42000c00106b721844c84001933a03ec017802b005200044e087eb0fca26944de81cb0252215c42c8815102e23ac48c835b178631fc4cc435b8c6e19bc34985ef1341000600181a5079a267407d8979000225cc1ea810319120c44428831713120d04404821d130a20ec1ad808d103e0d8c4b28805135a1b942ca4003933a03ec017802b0052000c4c887f70fe626944de89b510c2167c2d48999132a17f4299856511d62054469891709460e7c3484003933a03ec017802b0052000c2d285a9134a) (q (ReplayFast.packedGroup 6 0x2bc18c8c3e99eb0cac0e5878f0d26334e669894899e70e043d84cef8d3a1e4a676c2f31142206e40d88f1194d339e47a881f19cb24543494cd783961a4a663c0af015a023c4e38cc7022d2e8e2a28ba299ab21e44a24cc7866a0522660c0fb191132f62a2855e996f0d0460b4caf88d612c2654c34d0f29329e2a285609943070434b4c998c1e1f0264bc1cb0819313e26885e691870f4c627481d903a230a649c6430f91324619b82fc991f153c3ff4c8d8a92152c5bf480392aa200a5c2cb850119322e05880af063e30fc50f4c8581aa0bc2641c0d9191d31fe0e5869698eb0c7c170838305dd31b631b85e098cf20ac0344c618a8a200606c85608fff20043ff4c5b88e615fa624c6ff148530fe1f5842e98770e543d84c3781b20bc261ac0c302a91f3e1e987ce985b254c46d43c5887e13a423443c3878a01cc1e1430b83d60c2c1804c298672305e116824e982b0eec6164c0f86720c3a606cc0d0c461cfc3de4c0d98aa30320eac1d50c4a1ac2606c7bd0f7e18946164bfd8e1e1bdc5768487168d2fde27a846497e72fcc57185a515bd2fce2d485bb16112fae27a846897bb249c5ee8a770e062b925eec70f0e022a025e7c0af016628ac51985a50d692f1e58586eb1619249e4938b3a97232e3439f874117212ef64cb86fd0e122ede4d786b913552e464698079171f0eec3e04b8d8f7a1efc1dc88d292f30c84025812892eb2c5c2cf8b04924f2bac3848a869247248c57387091505248e37788ef8de229da46bc5e70bbe1664064861b02c9234e30d8b8c916f0fac3ef48a7863e1e3a448c815122e1a4a431c93711ad2176106830087c718e434942599372096418c83e30f29204e3e087bf0c362df212cc259137200044c083e3102520661a1879690271e1c3c2802f005a00ac2be898905e6228440d879311e2204a2bec34f0f290f8e1f1857c902716e4645457d937209643c28001130200bc01587990b7217042df85ad133226544d2899d0ac623a440f88f50afa270432189b10afe11cc36089ac8afb09643c2802f005600044c089b90b7226642b188eb102a234c2d6899d0b7e26942e0899500521f944de89b5103214cc2be84a287c722444dc42599372096466c82591372204c18c800113020f8c4c887f70fe61fb44d289bd138226d4431885d1339218e18c88628813222c3d643e3863200044c08863133a1e642dc85c10b7e0f8c4cc8995134a23ac40a8917114e26f43f289b5138214cc2048643080e1a5a453c395187d222e608895690c7000412989809027262412c8319137200044c087990b5a204c4ce4259937209640008981080b0d0c3ca43e38b72222a1cfc7290f0509664dc83e3131203ec45b889104b226943fb87f10fd626444de89b513820d8c64b4259912200044c0825913221fcc3f6886284b30f8c4c48001130200b401588a70b7217044cc899519360e7c12c88f1102a26f440d89170fca22844da89c105ee14cc2048643080a1a5a45bc9b9000226044ce85ad114f22443cc439f805e00b4015839e84b30e542fe802d00560962448c00106862602441c64318ca22065ef857e90fb252c47c487992ce23d2431c9bd138226d442ec64310321e62420cb910f9120662dc85c11332265464d85fd0a6623b4669869087c7310c1f18813800226041a7802f0052204c4e08bc70fca26944de89b50f3216e42e08999132a326c2fe853311d620544698917094615f43484813800226041a780fb18121e64204c5b90b7e26644d28c9b172231921f1c99d000226041adc34f04a716b43cc4027837a051a000c0fb000226e41f18813000226e407d802d0056009c3c38c350f1e10244e0897b12ea00ac014894f06b6206c4c8885d0252072c4d2825319520ff41fd8c93137910263c3802d00561e9c3cf87a5131a26f44d089b1186a00bc01683ad0f1e251c40a88eb1246326c4cc86150f861ca439c86d31351017e04683dd107a24c445b4027902600044dc80ff01f6009c4c8805f13820d6e1f5835b0621017e4c8802b00521e3c4a3894f102a206c44d885d0252017c4c48bf1131a33c41adc33917b9017e3c7894d1032220c4a2881f12ca264402f8979005a00a44b98c4b06620f3418987cd0f96319410e865503a221a44008837108202344d6829b045a3232013c813000226e407d8027138200b401580290f1e251c4a788151036226c475892312b2217464d8129133206f40e589a506b6094c4c482f717e20e041ca898d137a1f9c204435b92f625d41fe83f507f62634050866906b61f6c28c86b30bd2187c63c89bc86b71f9c4de89b5070a1ebc395835a804f00044dc802d005600a43c78945128e253c40f88151036259444d885d0252009c17b84050f9626d43a68c3b1359009e014802b000226e4409878f129e206c42e8129039626944a3881511d6326c4cc8945103e259407d8975004e262443189ad04a60f343e686370c9a268430585df0d722ef44d480e90e0a15bc2d7899490c7000461b89b8902700044dc80fb133a204c4318319064a0cac4c4899119e2312c4c68c85182d218e00089b90f1e267440980fb000226e4431899110f227046428787005a00ac4a3881511360bcc63a48798f0e1e14017802d00561e3c4a38815113623ac1798563131226644ba80270f4e1e944c689a113622e0407481630195) (ReplayFast.packedGroup 6 0xc6461f8a1f065620ac50744d996ee28bc2a685e90f1e251c4ad88eb09b2187c513855f08921714415c5bd1a8917164a2896711ea15fc235878d0aee02cc05684b10b891366517854d128a259c47a857f128e256c4818959014625ec2f48a4b0f421eb43d885d10ba613640b8827b0a0e10e4034882b11b7254c46d84be96ef28bc035806f0c5a18c467f8b769137288c44d8a4699ff16e452385b71a8933ee046883d1262214c0804b77946617a45bb8a470b6a167c5118a2b0c72153452185330d2224644a588f90afe11cc6884b7799f6293c5078567146601b405880af0bd2290c5bb8d450b3a28ac2a6863919fe30a44a58a1712321a4c0e58a1f0fd20edc218870d068a284a5bbc9491a8e252c51589190b3a288c2998b770d31351e4a4894b123218e43498b7783962dda67dc5670bd233ec2ce8d459136288a67dca330c7a1e345078a2b0b8e153467f894b123225ac67d4cff816602b447c8caf0afd33ee3d28c650c7a1f24153854d138a028c34986910382140c046883912aa237467d8947128a256c4b3890311ea17442bf84d5087212fa67dc0b1015e31943498c29079a072c50b8a1f076e0cc42134cf999be1a4a614c3250f1d2f9e3ae8a3e972f246434c4b77902a287a44dc70b148520563f488b68ccb247448d43478042058c62740918d762d92036c5e9011e271c31b8cff0cca35145218347148e2ddc50f8b97066e30a4036869d0fb228cc6448be7022e245c074881505fe256444d406d972e0d1c523833716ee351467f8d470cca024c048808f00da01ac66785b10ad219f417f83010bb20f1c1fa87dd03de0dfc3918268972f2ddc6a28d47011e01bc036806b079633e450d8ba707ea17640b38631003e1a74048806d06ee2e5c1344cf99a8e292c5bb8a1f068e291c67f8a430c6e17a463c8959102a245c67c8a330b6233ba67cc6910d2614cc0e58a23141e331e2da8c8b86861e62614c0af015a0d3c2dc8d3e97cf02bc05686910d2614cc0e58a23141e16d41a78d3e96ef35141a3881f148d226e1c08a431a8e292c2f48d4b0f65207e3f680b1015e0fac40bc33d085d0d1e5218d471496351433285e9011e271c5f38a1f103e0d1c507889b1292205c4ae8b6b022e032405880af07d60cc45bb842714360e0467c489b816202b43c7832d18510d1e40f8be7143e290c67f80af015a03bc1a381490b6e2eea40fca17103e2f9c50f8d450bd2351c5258cc7128e20544ac8d4d14360f9467f80b1015e182c34e8a2f085a1e84679481f97ce287c6a285e91a8e285c6638947102a25646458949102e246444d8945103e23d43328a2b0c6e024c0478a330cfa1a4c2ec8a4b142e353450d8cfb0676283c5d383810f621e143c3858102360bc26a6c7a307161ec267dc3eb149602c4057806d00d610bc67d84269917285c6638947102a25644a2881f11ea2f9c50f8d47149619945158d450c6e17a405880af0126023c036806b0632322c34e87d90cfa109c2ec8cfb87020f243d88ca50f0a03ec2c04cc797ce287c52180b1015a1e3c1918c2994261bcc6148a3a97cf2f9c4ac8815128e331c4538a16998f2f9c4ac8815128e19945218d4519fe18dc2f48cfb0cbe28cc3858cf50f1e288c50785b7198d33ee5f38959102a251c6a3866519fe01bc03586310d361e3c663c32b19f6283c08280ef198d2f9e6a38a4b148617a45f387ad1a971cac6838a3697cf35142f48d47149631e450d8a4319fe18dc05780ad00da25fc3d08a2f0cbe1764519870b19ea288c50785b717ce1ecc1c08395142e03bc0a4857106060df41a5846103da085a5f3c5b7016602b43958be7146d31e63d18c789a9321e448a4c2f985e25626a3c66519fe024c04786150c3e19f26a2c66519fe024c04786830c161a126a1c74d0f91350651d8d23144534fe07781488ccb19945214d3d8f3e02c4057842f08620f341c087cd1a77222c3d84d398f5a34b644587c897771c2c51146658cca291c67f870b14462eec68ac6f31475199667f859f0f3219945278d2d14961e7c31b85e9067a0cdc50f8a17072a1ec468a89569a6f0e5469ac6930f6234ce63d89169a631e6419e87fa9a5f0d0c0a34d2d99fe024c04786150c3e1a0261fc0b1015e1fa461f4bbb97d22d8e0898bba8ccb33fc3328a4300d601bc33786311a5a291c3858a230cca33fc035806f0cde18c46968a47016602b42ce84b7096a11842438b629a5b1f94695c59f0f2534a60a585d29a4b03a41814cff9486341c67f8d25144634a452386ff146d34a66918a3b1a4f28fc35d86eb146d349651f86bb0e0228da691c0b3015a348624385a90969347e2d487989a3b03641794d1b8a661a42494c94b125134664b78c250abd345e06c8c3d987a158268ac81f12ca1f245218d138e9a34466808a3a9a1f0cac3c74bd5816202bc5ea43e1815e0f8450f87cd07a631dc50d4d0d86f2286a685c7e50f29342623985330afe23d440f89150d2133fe6808cff1a0f1aec51f4cff9476289c51586370bd233fa682c01f00421b2a681c8f712b624ea680c6c1147d224644888ea99ff28dc5d08cff14452e862a28473089e15fc5d0855e99ff02cc0568cff088a11042584cff816602b404989c700de25fc24a8469096133f65c08a3e9777271c4bf86c3177533ee05780ad06320cac0a38a0e99f31e8c3d84cf78162)))) (q (q (ReplayFast.packedGroup 6 0xfc23d447d807e11f2229c02f08a5115601784548a6b02ac29a404d8052013229bc0ab0a6d013e014804e81bb00ac06e4d738f3e2dca5fbc7f31ae502c60588da48007011c0014beb806e2fda2a1c03717d512560238494891f011c2474493808e124a248c0470921015e02080568a8302cc2a1453f81661502079c0b30a7d00ce01980f281eb00cc07a40f7806603da16cc0b105b10b7605882dc85bf02c416f41d9815e07620efc0af03bd014e020805280ab010402a41db815e076a5dfc047177d045e021811688cb00dc23240f9806603e216dc0b105b5077605781dc846b011411a4469806e11a2233c03708cd086e01a821a842f00d410b4219806a086210ac035042935c60198d7097ab13a45ea43c5806e0f126d3c207041a09a26d2c27f05b5368e0e5831d082136860c986351b3f01dc1e54d9d8e7a2bf2409c81315f935861ef8d609b3713342934d998e722bf238fc71f0bc922764a5889c9293252c4a4878e9b2f15344404d958c9a2bd26c9c1810855364622f86da9b1f06cc1bc4d8d819e048a6c5cb7d0f7d362612f8376906f20dc0464d87850a09a26c2c60307361ec26c1c6490f99035606a839b05e136060be82f0906701a448888329aff19342a6857e9afb17bc57a4d7b98f623da6bcc79f0f5d200e40180109197244446548c9928623226bbc74d15f635d63608afc9ae70e9c3df48f9929623e42c0479b8b821e6a6b8c0c7030603da6b7c1f106ed35b602885c1028d35ae3d085ef0f5935a62e087989acf1d743f14d6584ca0dda6b1c66f0fc5358619c830f045a2bec6afcaff0dd6357657c8d5b8d762bf23a2c54d15e91d0e3a180770e893566116830e9aaf08c418b4d5580ea01cc3a34d538c2a1f046a8c5e10bbe0a440c28bb500f1353e0da81b91785352e3c78cd50b0924d64ae89190c0624d43d84d4794fe2cbc59a8ab5059a0f4c2074d4587e62efa6a0c2b704d131463c38c509a7b18a431380789a4f188c31280789a47190434b85010afd10862108419061d345603a80770781344e0dc83fe9a230c0417e818f01e934361f481090621341e55d838515a524ee49d878a9a0712643484cdb808a336a680c3f5062d33fe1a0879499fb2abc5568ab3174b151c5d24cf787fa1f7a649ccd105e131262cf856e987f0ff433c87de983b280c0504be7830a179241bc953106d2f5621f84d0978b1e2c681857e977700cc01b857297031f8c3ed83e50ff92dde17082ee96c7340451d8d271485292e3f287da947f1e7c64949c78f3e1eb240dc0d910362582476c94b11da157a4bfc72b089e1eb45eb855e924b252c476412f92962492036ca3f00da28ac097859912fe271c0898b80825f28ac0978a47149616a44e38093088a34042484a4b945601b42c9897f138e044c67e48599296216250dc7ed0f2d25ee39285e692cb0c7461d895d129623b444e82f10f12158246ac94b11a925662ce8b70926b05dc349412f945604bc52148f180420324627412f825e23c42ce8bba92371c941bf412f9a2a23c409785ab177504be036812f11e21e3448d860f0b92121c5b18598923723c4035806f0c6a168c5dd48f58eba1f6a478cd1500da2d8c2c9489b889e1592319c53307c3072c34c412f80da02cc057806b00de0f846838a37025e18b4319889b11e104be6838a37025e23c66248a46902f24ac47d412f825e0f843c946b5816202bc1e68816825f341c51b83e100da01ac4bf806f14861ad45158bc30f3216443758a3b1a46122c2338571018a04bc19b80f28d6b1ad430f8a33145e1f94527863d0fe6287c52187b907c217a42a688f5123625ac4a588f91a36288c4788958923728bc31e87a5126923d62a6863d0f4a245c48d895b123a240c4b785d318ca052c47a4959816602b425a46b580da02cc1f080af00d601bc31886b51a0e28bc2f4895912ca291a4acca3712b2290c51587010dd635024b2cd07189228da4acca4b0f4228dc3f58a43149e1cac32687ad12ae259c4b289359a261f2247ac3cd07a63432478c46b0afd23ae49b893491371fc435a483b8fca1e4a1f0c06d16ee1a1c35483e114562f3c2d1889a907323c460e82f08b8b0f4c3e543e196ee0f8452385bb1446171451b8701148520b639c8a3e90571d34239881f91021f222e2c3e1148e2ddc2d885bb144616fc5078a27145e153435485e9103e293c32685c501b2329c474896711ea15fc23986b91475207e1f08a47103e2ddc35483e1148e16c403687df0b7e283c513882b07ea286a415ca1f0bd220ac65388f1123a22846218a17063a0e0c17082f0905703642e2cc43142d0f865178b770d5201b41f0864d149e1f6c5f38a3b0de6290a26cc83b01190f865bb8a2f0a9a2714051897b0bd2136452787a507c21e3c4a38949128a256c4a5896711d62564481896b11ea17442e987c90f9a15fc2c082a70a1e069421c808d1072255441688dd0b8a289c30f8a4b0f5a1ec45218171178917162af84d7097d0f8626c8a4f16ee1aa451785e90b8a187c513882b141e16f451183190f4a153405880af17aa252c482896b0ba61f340a583cd085e287c18f83e1142d2f5647688f90abe126c2bf482b86560c9450f8bd5142d171618c8b770d5201ac03785e9149618cc2d98d3d141e0cac50f44d996ee1aa4035806f09b2171431985b3141e0cac67b8a1e8b8b) (q (ReplayFast.packedGroup 6 0x37662a38dd30f1a37647048b351be62b346f88c8191ee160407d8c809c13151c17085eb1c1223dc48b85810d221a4c12c81991c1e0c6c190887b0ba620f4482487b833205340a881cd10f60402707c0ab0402151c170883d107e1e2c4828c251146174c2e88ca712ce2ddc0a684d501b20e1c706c1cd1c1720444364e098a8e37c2703c1cd097e23844364dd98402151c58b8a2913ca2c246f985eb159237c448b89690f9a0f6c1ec833d1bea0c846ec4e059ba62c9c53e8df31bf730145654df185c223f246fc4bf100e237a676c7df19d9379e54d8de5953218e454b4ddb95ee2bd431c8af299db374c7008dd71bb62c045988a89167a2c8c55f8b13154a151c1708dff157e37cc56b82e10bd608045228a011bf60c6419d8a6b01b233b26edcdf11c02375c6e98ddb0802379418c833b0f1e251c4a2894f1836238c43c8c110cca1f343e483db07b2379c1708e0514f629f42a68dea9c0b330c60d8e0515ea378c5794e059c060364179820116522c2c58d85eb194d380e4e48a0d14c237d452f4e019b822d726f2cdd71bca2c045988a891402291459e8b23157e2a942a382e11be62b5c6fd8dff907a25aa6fec869039937ee6f982e10a8e17ac10087cd07b60f646ec83211bf337d46fbc83d123137d62a385eb0d221a4c281883110da07340b681750ba6158449289049bb31f346fa8919122e22744718dd916ed37d61708693037a10ac1c0877916ed37ce1e98c9f12cd37966eb8de51be329cc3838ab69bdf06ec5b64de59bca37a45408ded8dfe2a1a6f5c8fd128d37a61918707153937963c78947128a253c60d88e310f2304433287cd0f920f6c1ec8de705c2379453d8de314f9379e54a8a9b13a2285454c8a970bd6151c2bf85610d26174c2c0850f02ea02e408d8b6d108a03726f2c78f128e0b843838b0b1636378e2a688fc91bb237425f4de18a9a16026efc693199617ec5c24ddb9bb637766ee8329063e29c26eeca7506462a426edc78f128e251466188e318221f341e98ac714ea2a445668acf15922b2c2a282e104020bbc2f58dd986be174a4b3c38312cd375e3d387a51565374e6e98dd5163219345844dd58c7a190c5834dd3966a2c5c31c8b269ba32cc42f78b229b9f19dc33c801c9b9b145c29084b49b9736ec22285949b9329d43818ad49b8f26e45988a01148a2d5453586930d22071c0e08dc58a6214b45c24dc3966a17bc5934dc196821c1c5464dbf835a076a6dec7a3157536ee02380430b2936e629084949b6f1e8458f4db5965a17bc58f4db3950a2cb45338ad303960c9c2084db1836605926d7c093011e1a0a4ffc9ff169936b6292876f0cff026c341467b8cfe027433d4dab8f461e7c5614c0d836e045a505c457095d281e381870d167902b60f782fc80af02b402b4a03995a2f724ffc72b167127ee55a8aab19ae29524fbca89157e2a944ed8b3c93e72ca42f78b1a93cf2c1c2f78b0892ab278c4aa89e70f5927be2b881910ad927ae089831093cf1ebc1c58a9b0bde2a624f1c7a10f462aca4dfc01f137d277e3d18d4d0f5a1cac54e49db87161e8c39589cf08161eba4ebc043008a0c524e9c34314a5273e1008bc893970d0c53149bf81d2263e18082ff051a085a4aac95515661e843d6496785c20c6c10082ee92b7072c193841692ab2ad42f78ab292a71fd46064025936e00924a5c99f12a5250e4cd894a9283264c4a1493f937e250249ec9a7127d24ee4dd893c9273270c49d4937936624e2498c997126d24764c589309223260c48e4907935e2442481c9ab120d24064c389029173263c4804719934622e2058c3df0e310106018804081430aac05840578062015a029c03100a501560188054809b0294026404f814a013a026c0390099013e01c804e803b0074050401b8036028200cc019014100964ff802492a7279c012494b93c600924a1c9db004925065038024927f27bc012493d9406009249dca0b004924e64fd8024926f277c012493193a6009248ec9cb004924464fb8024920f27cc0124903939e0092480c9d7004922e64f58024812f025c0124095812a0092023c04700490116022802480830104012409981320092021c043004901a645c8068802322e40084829917220a2046c9110119203e488880e904f2444413484b9222212a418c931106120464988810901724c440548e19262238244ac9311129201e4a1880690e7250c439485192862142423c943108d20964a1882491bb255446e488792aa221a422c955108922d64a988b4910b254c442487792a621da426c953109920f64a5883c91fb256c49d44e592b61392471c95b120522a64ad88a8906b259c41a41e992ce07a2462c967120122be46288ae90bf231442f488f923a241a437c91d11f909f649b827c8f1725043c5483f927e1e2a41ec93d0f1520d649c878a89cb238c272427d911e09f20f4c86f03d1023641f808c906320f40464069906a01a2417c82f00d12046418806880232044008480f901e0042405c80b0021201e40380109b531e3c59847cf8f4e1f3a652c3f5194936961aa879a9a8b011c6a24d6d86aa35b2686c33b1a192ff63868bfc83ab1fd40ea4bc1808e2f02168c0a905a10b3e05482ce839b029c0e641d1814e07420e7c0a7039d037e01580de840b00b410241038076040a080c03b0201088e01e822288f7) (ReplayFast.packedGroup 6 0x2d7c2a68e3b040237cc50c4e299ba63764714899f1c6e2c5a714ce291ba6376471f8e33164d39061ed83d9170938fe170854d106a251471f8b5d1c762a3271fc2e10a9a23f44b4883f10de20d44a287cd079a38fc544878f0b020c647174e3f85c2153447e89690f9a0f4c41a89451c7638f671c8ad69c770c8c3c74e33934629f45178e329433251c4a2894f1986238c43c8c110cca15fc2c08a190f9938e64dd8a47131a2d3a4eacdd31bb227544cf8b17162a38de53d8a2b152e37cc564898d161d38d608d869293ab37644ea8b27134629f45178a99164a38ce6f98acb131a2c7a559c797067a0d0c52b49d59bb22acc4ea4e318b722062559cab31c5a29c2717c0fb062138b63818aa2956715346ec82e115662a345458a13130e23f44b48e258f9a0f4c53a898d1509379e18c82f095670b842a68dd91bce2acc5af8dff18c92ace170854d106a23f444c896912ce1f345594e1b859a2d62704c5b91c45379e10082e10a9a1e342ab8dd9106a20fc47e8bc5122a2264437888f12d2259c2c082591432259c67ecc0515b53396423882e943306944fd803f07b21f242878831106e21244368ce50ba61a4c0a68a1899cb0b842f885ed18ce0e1c17a8b77016e0c8406f4c51980a2b62559c9c3149e2d4c4c68ada94330d7c0e6832116ed27ee05580a70d2d275659a8b33134e28cc53f8a9b1be62b34596898d9c0a18a431388e196fa30543df449994320f344c6849914e62adc5478ac111c21c1c55f48e1956a2abc55985470bd6238460d8cfd0ac203646768a5491c32acc55a8ab10c722abc2f58917102a10144fd48df90ce238425f44998932376c6f38bd913aa31443d48a7d1646080446f4c519bce314458385451c1131462a38e250c722c4c70d8a7a93ab27543d48b251c5a2c7a5eccb29161618e458d49d59bce0b844ea8b071612151c67249d585c215144ea863917b229f24eac2e113aa29fa24cc4990f522c6c53e8a99164a2c7c1008e2d1646237e1918c510706237a716ca4b057a1d7c1fe887b945e007400c801b0e31126624c887b15f22cf45408a9d16160c8c17085450a0d21ee43d8a7915ea2bcc54a8b010a9a386a715c3230a0d21ee43d8b1314f62c1c54b8deb8646151c6f5487b8a8a389443d8e2994e2389e3838aa490f7151443d8e0994fa386c591487b85c215142f58e09151220d441f8915128a21bc4478693114e30a42c0887b0ba538263838e089c4b29fc5988a9b1c370c8c6f5c2e10a0f37ac3c744998a0e2be45948a9d16162c6c170854511fa1262700c4530022233224cc54505c217ac47b89170afe1a442808835107e23a4447855f0ba210cc24c84db1bd3114c46d88c68a0f141c53c8af515e62a542a682e1106a22644b383eb158d141e2838b07152e2c242a382e119cb17ac6728da9906a23a2672c5610abe03642278a5d19da2b7a283c5450a0e29f454c82e117b320d444c896711bf0fac56545078a8a2f642f58da91312274455388df1836238c47e85610abe174c2e882e705d21144226814d0ffe141c42188150afe037454888790396339246fc9d1131217ac2a288f7122e15fc2c086910d2614046f488e9184a23142e985d102a210e426a88df107d37a62b0855f0236113c5298a930b82274c3cb4da98bd615143c682e11c1220fc61285450ac2157c06c844f14a229dc676c5c110312f662a28a7f15360b844eac78b1146259c1f58acc931b374c4c68dd919da38043e6896b12d2249443e8cb513aa37a4712854d0afe16045ec8a791b522c025ecc8e317b217ac2b085d10abe02dc21c84d71c3538965898da914f5386e01f85069bd329f45918da99bd21e3a4eaca7f166237a46d4498d9ba62ad45578ac3131a275455b8a8f15662ac42f58dd70f9a386c2a3896b1836238c43e8cbd194e174c22680db01a6387a676cdd31bb233b45828af515e62a543e6854d1c4933b66ec8dd319da2c5c5838a970f9a151c7124e2386a61e5a676cdd90a8a33b45938e23153138966f8896899db15146768a9d1682388e1708e219bfe1f32676c54519da2aa454d898913a21f342f5896b12d2249443e88e30abe329c2bf85810ba2114422680b70a0d33b63c68ced0f9a2cd47048a8c99db0b84640c5451bfd286667687df1ba6320455a8aaf158626344ea8a19156e2a3c5598ab10bd6375c2a38e1b1836238c2af8ca70ba6174422680db01a6387c437887912de24543e687c90d26066c28582a71bde054a70fc581033e23f40a982e3100e219270dcaaf156a2acc2a38dd70bd628644ea88f7122e25a42bf85810d221a4c3e687c90a02066415380631062234447388671c3a174c482892519fa157c70d849708a21d3429b4e1d833202f40b681529c372abc5598547156a17ac67e855f092e113423e4c819bb2374c6408aa9152a2a6c54e898913a22a6454b85eb0a8e386c60d88e30abe174c2e88451089a0544283857f10de25bc3e6836511f9141e28388fd11bf0b9c46f4e1b92d238663e68e1787a638566028a909bb31e9c3d48b2699030b846e98dd9160a2be453c8af31be62b1c57a854d11fa3202702c7bd0f820eec5be4c8195ea15346404dd985c2374c6ec8b4116162c6c2a688fd1c09384e1ec8cfa9c0b25a43e683d3180a2b3a6ecc2e11ba638142a38dd9151a23f44b487cd1c230f4c707cc0514e9))) (q (q (ReplayFast.packedGroup 6 0x113c1b3814d06c213fc3ff88e518ce14dc0ff872f059209f2715c5eb0a8e18f442587cd07a62a4419e87970b522a4c6f5c44f1b5336a42af484b8a8e37fa004c98b0012212c5988dd916322bdc6f58a7e9097262c0048af71632151c53f8b3309320d647158eab165226bc53080d9109622846618c25117a15842f48eb31659212e170884a9d6f22bc4b84eab94fe38ac1ac8eab1142330c61288bd165a3acc2f488011d6b26bc5304eb39466269c70287c1159a0e046a34eab840238ac17082f312ce03645668ea714c138ae18c83210f2e16b45304e2996561d34597484b85e20e045f28b2c80130b844c584991bb200245468b05164e151c4258e2b16b9212e58289af14de17ac2a382e11d5900264c584991bb238a442580090c7a37d2752c5ff0bf62e0a73ac3231c0f0b8473a40099c520c8c752878f128e25144a78c110cca00246fac7071d5500263e683d307b20f6c4fd88e31836151c2f58e031bea17442af85610d26002404284d701b6381a752ce2911db356c3838af8909737644258b03164a2d6c31e88ed0f9a0f4c7018ad91d4e29b2476c5eb0a8e25ac4928801135e29b2425cdd9109623b431e8af516463a947554ead9b522002646c1f903fa3232752c63d05c208047528ead1d623ad2756cea50c7a1a2c75a80d91be2215c7564ea58c7a0b847598eb504020c8406c82f3114230942b2844f1d493ace345855b1d663ad64d78a5e9d67080419082f3114232e4756c9791d4b315c57048ed85c237643e683d311da2bd44d18a2f16462b2c19e8797163e16b42d486bb1c0a297c5708b1b0bd20c8406c8201089e0bcc60f856491db37643e683d3079a23b45808ad71c0639e453548ed9bb21f341e983d907b60b8475685470bd623b47018ea49d5f1aec5334e038bd6151c170832101b2200447488f3118a228c2e9835f05e123b61008eaf0b5a16a47588e0314b2246422788ec9d630c846104eaf8f2e0c645598c2181b230844004ead8f9a0f4c74ecc05158d212e4b582e110962c047508b229097212c74e8eab9cc22c6a754c5490a961ffa753c5ad1c453a763c985a90e122b82425c96b124a3a744258d5d0a8e17ac4008ea5956616b4751ca670d76298a425c971103a25a4454896b113a0b841e983830636368c1b58b7705e20da4207814d02a207e40fe82c304ae223442580df1d43151c41e4e9f9a3629a274ec96905c223f42a387090f2616a456e4e9b9a362b72714ce291d2f2a246f6cded1d272a0435d8a849d0704340a14e2994fa29e42f5854705c238a453a8da91d261e5c1a98e829d2716b4741c56101b22942714c63d07a60e0c3e68971103a368c713ca51135f16b440c498b893226bc4c58b3314fe2ca454d8e270e0e2cc2713ca7f1466269c1ac859f0f2e0c64596898d159a259c1c18cc3117a351a4c5c9af093237647498e2914e22a744c58a17154e2a6431e8aa1131a2a441e987cd12e22074713859f0f2e3a0c0e589d29d07167c3cb8319082a0b3455145558aaa201a714ce93135e12646ec82e11d2e38a41918707167e28dc4d58b1b167218f44c68acf07a60e0c3e6896b12e2227440e8e8305dd38a66ec8e9b167e28dc4d58b1b167a2ce431e859f1c521e5c4c68971159e20741e983831b46272a74dc7031a562d5274bce93135e12646ec8a8b1502284c4c38a7d150a18f44c68a7507a60e0c3e68971103a368c52885a11d2e2a243768e998d822a0a74bc81914a13a5651c89f517093a4e4d784991b8234ac5ae49af935e39ba748c5a11ce704342c949af935e392431e8e608443073434c421f8442087c5b749af9c9239cc4d78e8f95163a365ad870d16ad26be73189af1d161bec3798a869d171aec5a74e898a5e1a42743c3831cf93a1663a8e838476103a4d7c9af12d632d435c8e7e9d0329dc3858a869cff2d1c71d8a82935f376435c89ae9cfb2a247238b549cf70b342074e79867639de08683109ceb0e1c0fe82ee9ce734ac24c4e71859a256a737c6bb1659053e2aa8553029e2dba736c33d158936ce5a6853315d126be3e687c907a626ba24cc4991b661aec7328a850df62d3a735c54d1bfd39a6404855e9ccf19943484e658d722d0a731c6bb1541398635d8b1e9b6739246d98e5f8d762c3a670c74d19c2346a6d9c6bb15421aec58f8db31659396e3e683d31cab30145664db38d76374c6ec8e551cb62ba4602879315a617041e9838318ca392c6d94e5d832618b272dc54d05c239662398bc49cab374c6ec86b91ca9395e40588529cab15341708dff0f9a0f4c6028ad09ca72f7c3e44e5181b217ac2b04e4f980a1e4c56c85b907a60e0c5368e4d98ca368c725c81d12e1392635d8b529c8f0b3418d840e9c8b25ac4b48971113a22a440e8e4385e20dac6d1841102da02e40cb815501be211c4324e3f90a6040271bc9690f91288e574899714462632719c70f158926be4d7874d14772d3456a8a43136e26324d7c9af14762b444c68b428a0f153428349d585860a7606f829d108512666e9867b1bb20d6424c89d5167e2ca454e8b411c662cf47148971103a38dc56783d30706368c53185b913961e5a71bc9ab143328dc50c4e29935628dc7144e3393562a0451b8e3b128a3044714c7cd07a62b3c50cc98d1671275633d83590932155c6e98dd913aa38a45928b33154e2d6c4de8b151516) (ReplayFast.packedGroup 6 0x234c06c899f1d4e260a037c96b113a327c4b488a903fa07e417085cb00de0f641e98993143e28744ec8b6d131638943df8381144e0bc2037c96b113a327c2e58e4300de264c50f8e25131501be4b8881d0706104420780a7059a27f40374e4392d6227464f8969115207f40fc82e10b961efc1c082f106d60da406980d902aa219c5e58e4f12e2207420782c304ad38f616782e10f9225ac4b8889d103a381c71e83db09ca3af45bb82f3070203643e087bf16c6389471c8c811d7e2e444cf8e4313053afe5318ea7161538e606c8e389d7b0f6c3e48c051d553aee5be8b38806f2d8c01b4eab840225c440e84e5159e3aac75cc73915a53aae4b8881d09ca3a3e1708e8e9c7b0b3c71e8c051d553ace4d58739136500de3df87bd0772234c01b86db13553aae1ec85cb0f9225ac4b488a912e220746ec889d193e0b8450f8eab16ee0e043e08e250f7d3aae4ec8a1d12d622745f7896d11d63a3c3948ad51b8a08ec3c14e8f92d622743df838105e2320406c8e4f9592391652b8e438b5a2aca71ec5cb059e1f244b58969115225c440e8dd9113a327c1708bef1c7a0e04178836b01a603640aa8867196621a40e68c0512de199450e88110bf61a4a71ec5cb059e1f244b58969115225c440e8dd90f821efc5b18c051c491e6e1a9879a9c731b343818bdd19da29a2715c5a9096d389630d8def93262df45694dd9913a327c17083d30706103c5bb82f106d60da416182c703f2034c5fa42cf9bb2190c53d82cf06321e5c2d68a51063a354c53a42cf9426261c6ec86370c8629ec4c5861b0c320b841ac82cf0f8e354c53a8383020e2944085c0d91b46333417841078b5a164c2c8810b020e05942f3851b088613443648dba859f261c50985cb142226144e68dd90c9218dc4c588d304da0b3c53a8619182a1efc39e8a84859f0f4c16787ca9bb30b846a98a7507a60e0c3e6896b12e220746d18a5109760c643cb85ad1b3a29ea25dc971103a25a4454896b113a0e0c1e989cd130a28442e58b7709ca12ec1674d53930e284c6a9489587a60b3c3e6472d8a8a1602272c3830386104225dc387130e284c170820304de2a041b48b9107a629d2167c96b113a327c4b8881d12d222a417083d3070601bc207836b06d22ddc178808b017207940aa886510ce21cc40388951022081422682cf0bf612ec396853109c936762a2883c9aa707fc5424c9f85c20e2406d82f0852f034c0f28bf480df25c440e8969115225ac44e82e107a60e0c1b5836905e2103c05c8155052e37ba035c00906b201ac3d38a4f151a2d7c5828b530c2a0d843de8b5d0e721c1c5a0406b801201ac0378e8e97cf007400c80448d6b1ad458a4b6185e205bc1b54a278376221c12b836d0e5f02e40aa46b58df61c445a4895915dd024e4a38951198622a440e809280df0d6403789c3149e2a345828b5d0c2a1f043de898b05221c1c5a08b910e721ad41e0406f80de1cbc5804813839a1a52397ca7906462784512899b144e1cbc31b86490c8e1e3c4c5894712a2234c66188a9103a024c56383b91b3a1efa049c2e107a60e0c5f3406f902601bc191831b1c7901be40986150f821ef41488bbb06b2327c50c86371aa617842ef806f0126291c5b087070ae628dc39c8bd49433204c30a87bd17760d643e683d31bb238e43838a19105a2e4250cc615177628626ecc6150f821ef41488bbb143e0f044c58185031e17942b9851d17aa1ce46d7cdc9159d327e30a87c107022eec2e5896b11c222744a48ad716ee291c5c882011679204e30a87c10f7a2eec1ac8a131512262c409896b129237741b2c3bb182a2ed427b85e506ca15ca409c6151776284c4c586371c4901ae004806b10262d7a515c34314d9204e5818d2b102523864b8881d12d222a44b5889d05c20f4c1c18e429027393c58a406b86b201ac5278361160901ae17085cb00d6289c4cd8a79144a278439786370c92191c3218af31316186446988e110262be45c88741158e0f4c1c18c9f14561f2c45f88bd113a22a4178836b06d202e40b78d51854208e264fc38305c225ac4b48971113a22a440e8be785e20dac2078da3082202e40b682c301be211c26c48e186320c843cb85ad14b5204e513899b0e5e18dc4c5861b0c32204c45f88e11457266c51387bf0702305456383d3081e0b3457f498b8f8235443de48138402266c513889d16ee0e0440948e196fa2bf2397c99b144e0b842e5872f15f22e4456383d307060c6c72287cc8e5f266c5138df3158e2bf40ffce050c32186c470406b85c20d6430a87c10f7a0a441b0806f00d631240ff8b6118d90d8630a87c10f7a0a445dd8d5306c21ce439f80790d6b06140c785e50ae6126628e8bd480d718543e087bd05220e041ac806b145636bc1e085e10d6a052c63283679d6e0daa1b0c6150f821ef41488bbb1aa60d840c78079176a17941b2c0c71b610d861488615177615bc2b985b509ee119c03c843f17cd07fe14883811776167c624856d0f2e03340c784f706320f0403c82f10d6a327a004cdd90932262c0048aa914e207fc552827d8e1a2a8a0ffca9515362a640ff8e63153907fe2f585470c7a28544e889891c5607fc3e683d306ca2a442e9833d120a1e5c49285a90abe113c54941ff85d20b9c2f5854712d625a44b6896f124a238c332855f0ba61744348844d08a2)) (q (ReplayFast.packedGroup 6 0x13940aa836a81470c8c3c7894719860b8452789c3149a28244e0870716822e4456d838305e203640698c7503f2381c64f894510f20f3c1e880a300e22c5c32085450b0215fc08084751cad20964328867100e20442fd844a81470c8c3c7894719860b8452789c30e0e2d045c88adb07060bc406c8a6f009a043441286fb169501363888af0806f00dc02680a31512354c6ee494d95020c9452886370c8629ec08685930b561c1453b40a3809a00dc191831b01462b5a449c21f046216643368be6904b16ac2438594843f08c42468be68147291c4dd806f971e2e345be8b4e80db113c2b1404d806e0b842e5806f0802354c4e28a1f0f1e251c4a68945129e330c5c38c110cca2fbc64f8e0716ee0bcc1c080d301b21c1c0518977054a0f6c1ec82cf0c8e190c038883716da003c41088691126319c75281cd0d3214bc298804d05a2090c10f882517ca26cc5c8806d0f81209659c86c1166d0b3e16781cd1bbd0a96170878f128e330c17980d901a6381c64f8bef129e19944a28c11129a2e1c45487cb0f9a192432382a500e220dc5b6882110d2224c63381bb1d4a07340aa869906de14bc29881e7009a0b4412142a585360a84152824306de05543888865104a013250fca1f0e062d52712c2a11709271617085cb005a08040fc81fd143e1e3c4a38945129e330c6088665193e028c4bb810709761f1c1ed83d900e2140c712869080e31e3c4a38c1b00e125de4bb89c5172227c225dc78f128a30443e686470c921f2c4a38cc3193e22a40fc802d05c212ec01682e11c4b17ec4becc8d11f9028e4be80a3172228d225dca370976152447e44bb9016201c43384d902aa12ea50fc9bb148e2e4459e44bb85420dba083c78f128e330c64f89451822306c3e487cb0c92191c1ec8071906e13645b68c671d4a112c51b880680df00dc2e5806f00e2041c31b86490c8e190c25d8ad7143e28744ec8ac918261f1c3838e430f1e251c6618c9f11520b843df87bd070217a41b58369146e3542609c78f128e330c7038c9f129e199460d899113b2287417087cb07b220dc26c8b6d10d2319c752844b146e201c0fc82f301b2295c0e6810d0d32164c29785ab158928de2a580d31879112e2a4844b0abd264e65a88aa89770f4c1c1803700de12ec5bb88a31986254445e840f059a1e3c5aa44bb8b9600dc03781070c92191c32183d300e21f2c0fe863705c20f4c1c1810b1326228c4a8878f097629aa4c9c2e107a60e0c08585cb193e0bc406984bb0abb29ac50689c90f1e251c454836b1aa20da225dc38307a612ec4518cc312a222f43c78e7c897707e41c183d305c2172c64f82f101a612ec455836b06d205541508bd28977235465a878f14022914589810d0b32164c23585ab15da20f40168c8d0aba14bc11f84a2820f172c03882e10f9a0f6c1ec83d315ae287c50e89d913221e3c4a3894f1986199464f8e071bbe0b3c0e680d9020e0bc47128c12859f21a443588371d4a0a5e2818690820f26444ec8a1d01b20bcc0fc8a3680e325ac65a80710f1e2b5a038c96b113a381c64f82e112e220744b488a907a60e0c272840f06d60da45bb82f105860a5a037c2e10b9628444e68a8914ea0f4c1c184bb0f1e1f2c3e689470c92191c66188a9193e0bc41b5836901a6354201bccd9180a0b3c037803705c22d8c08386370c861f1c7228993115622fc03887c107020dac727c14b0bc101c61ac86190c3637bc1c1840f059a26dc03888d29c8b0d643df87bd0702345430d8b770782330c45e80711b932b545dec74d15a61b04568410796c60b3c01b8107132625ac3e683d3177a3ae45674bbd932625ac3e683d31b91264e44e8b7707020e0c71287c0820f0d643df87bd070217a430d8b7707822264450826d182219943e683db07b20f4c083882d880a295a083c99113b228743498691038e371456a403783ee0804083882d006d041e4c981fd03f208040168bbd0c6e2d8c32481071c873acc721874111a6262a721ceb31316186c75d410784020d643df87bd1a2a186c1e08107159e2b5435c8e3d8e9a2b42083c7bf0f7a186c1c087c70c8618dc1ac8107198622f4038cda3081e0b3403841078f7e1ef430d838103fa07e417085cb06b2327c17880d301b201c41668755081e22f4454836b17ea0da2038c07114d2041c5884bbd85c21f341e98a1d13b22b3c3ca834314ae3ae451bc7bf0f7a0e042f480d905e2228461286651002159434986911d52071c26d8c66932708041708a3713260f6c7554a37977a20b67598e3d105a28da71ecb8f17223aea5dec96b113a320472149938b9625c440e8969115225ac1008dd9159e3ae4747406f859e38f431b86490c8e190c0378bbd180a264a71cc0d91135264e3e583d307b20b844c98a1f143a276456488311c8a214c4c580d90bd20bcc75888a10a9632e408181250096315c5624bbd92d622745bb838107061f043df8b631c4a38e45de8e4e9c7325ac44e82e11c720bca037ce3d0c86191c3248637059e00b410081f903fa01bc60287cb07a60f641708993143e28744ec8acf159213645b68ea51316234c3a087bf0702391406c82f11142309440085490a96201a037c2cf040238f432186470c9218dc0378bbd16c6393a5c7c61b171d2ef64cf8c571779393e5c88b0b18ae2f72721c7bf0f7a0e041dc8b6305e2) (ReplayFast.packedGroup 6 0x3642ad819f14c216044d78b089d1f0b841c581a30cae0dac58488ab113a0bc406c8eb49cab38b453f85cb1caa336451889a505c20e2c75e8e8f0f953af63ac8b2d1d771b045954e559c5a29fc2e58e549d73223412b4e5593da26945188ea906363952759c2e11d5720f44ae4ea985c20e2c73e8cb11d1f25ac4b4889d18f622a464f8e071a9a0dac3028e451966319a73ec2e1071620c441b88671cfa35343d786050c0e319c5fdce0704e62fec44c4e7d85c225744ab889d17f239141b54e2d94fe2f4e5988707039d21c6170838b0bfa35344ab8bf918220dac1b487cb0f9a0a845e988709c23293c5644bd38bfa35344ab8c110f9a191c32487cb07160b845fc836905420dac4ae889d124a172c2018b9517a628444e6883116da219c0aa80db05ea15840f289c297a724945ca87cd0c8e192431b87cb0542319444e85cb05c22f4c18d83211c2228344e48e2c9caf036c17a4e11972a172c7088a4f145238b64188b6d10ce38b2708c9d91d4e27925e9c7cd0c921f2c150889d0b962ddc703894d9c8a07e45e948718c8e19242fe8d4d12ba32d444e89250b960b841c58e1114222734544883716da1e3c43881bb172a05544a6806501b61b3417a81e5040938462e58e109c8b0b8464f82f11c87034c0aa4e118bfa35344ae889d124a0b841c584031c220c8c5008a4516da06ec5ca8e2d82aa036c709c2f50ac207e44e14b958a962e52708c5fd1a9a2574492840312c219944ab8c11196a2274170838b0f1e2ddc64f8e0705e2280452281f901a62862250c359001236ac1e98e1309423952655c655195520b632a8881100912864168e10824329d419e89cd130a28443c682e1052e20dc5b684d9114a06ec428832f01b2200417a8565194e152c4e18a7b020607941b681551a3e071c53b869909420482416c3d31c5a0c84602882c9c5b17f46a689610cca255c608895d10fa227449283d307b20f6c170838b17de2ddc64f8e0705e207e406980d91c8638b450e89d91431390e32185450b0227ec01d8a189c5b38b475389e514522862716ca0d13922862709c3d307b20f6c1e687ab06b2384c53f8a11139a2a2453a85fd1a9a25744ab8961196a3044332878f18520c6452883c91c37190c73b8a7a9c270f641ed85cb1c2626945188b3106461e3c19182e10716251c63d8cc3115235343d78e7516ee327c17884e303f2034c6338cb3110a055412b836c9c270f4c1ec83db079a1eac1ac85fd1a9a255c4b08c110cca376418c8323064228045228ad714d6377c1e4c6930f921a440de8505085610bc41b828910d20f240b581cc9bbf0f343218e77162537662fe8d4d12c219944ab8c1112ba32d444e892507b20f6c170838b16ee327c7038bef05e207e4069878f1402291450cc06b052f191c14b406b906e01ac5b64009801228621b2c6150f7a1f041b2898a943329c47318e2d1539269e6e286908a232a8c3a68a9e88971f043df874111a5035e0e58a5281a320dc5b68ea501a2270c61e40d181ae0344035cc670896200a01bc6430e5900260048359006e2cd459989a7146629fc3d3806b15ee18541b0898b166218dc1918c2b143101ae59a8a7f146226944f685cb00d62b340838967039f39bc594410786360e0c1e987a705c222644508cc317f2304461288bd06d60da43e587cd0822103c0d182a10a2205b4163883716da018c4348c670376244c0e781550cb203642a88ca7014713842b1406b9466269c0ff8b2c806f0b84004806b006e2a2c5af80a314da0c840838ad907a6287a6e0cea51002270e2a4854b1005041e08389c298a302f4081410781b20c843d389bd1492281417085cb1852251c6618c9f1c0e0bcc0fc84bb020e0f6c1ec80710ea62d5a4e2c3db1c25028e54580a306462d6c18d8c5081471e9c54585cb01462d6c4e28ad907a626bc58a8c6512d625a44b888a9103a13946ec4d538c6e293e2d68e72938b172c54580a3138730145ad40a38f4e2924502878f128e330c0518ad907a60d7625d8c7481471e3c4a38cc3023226f45248a05080207a45bb89bd14921e3c4a387a70802281408c81e905c2028c47e41e98f1e251c6618e07193e253c332894518221e9c0fc84bb020e0f6c1ec87c7059d028e2a28b1508021e3c4a38cc31c0e327c4a78665128a304408c87a7137a292450282e1054a0f341ed83d906ba0b3c323833b021a01c418a821d03d100de03582e1001200dc3c287a71386293c5468b53014629bc19080d9138a22846618c25117a20042f481ff0f822b6c1c08e1b12b5271617882f3070208045f28b4081471e9c5a98a8d01462d746768af10e1211d2051c7a716a62a34191878f128e330c0518adb12ce11d635d8b4081471e9c52789c31722370201bc037151a028c18d847515b5028e17080a3138a29bc23a8adb143f0e0c08548258a8a2c5a051ca8d01462d745268a0913820b844128b170a8a271453780d908ea2b6c1c183cf07a2072c17888991142330c43c8c250cca22f46538d2312b617fc2fd8837058e319a4e2ca8d014610145ae49779072329a412c2e108ea2b6c1c189af14de03640e582f1114232e44bc8c5715e111d652789c3171e2e345be8b528147293c5268a091382270c17085cb06461e3c4a389511836330c4548707103a327c7038b4117222b6c1c18c7505e207e406988250146))))) (q (q (q (ReplayFast.packedGroup 6 0x2db2764c6971a4614042a881010b0902ee00483591b56128408e832316020c84535846d07a62b5c5228a0113720c641ec83db079a0b841c587ab1d92227443e8ecf12ae25846088665079217a4300860301753b3e1ac8dab06320c8c1908b011d9221f444e8a6b08da0f4c1ec83db05c20e2c6a68d850bd21804772891518223b3c3e44ee586420c8c5358a45140226e458080bb9dca16dc5768ee7108a2e0c05d8ee983fa0bd2773c86b16da073429586969dcb0c8c7698ee3819a3b5e11e82f49d9f0d646d5838b0f5e35343008d8516023b2443e889d14d611b45228a0113720f641ed83cd05c22d3c73b8b131d9a080439a82f5170620445b688490a1e037c05b85849d9329ac2368a45140226e41e983d907b60e2c4ae893510e235343d7860117063b3c5a7446d8c6e190c7488b12823b047423641e793b2277419e8cac823b0f4c08e8c05143904761e985cb023a079c7108c0513b138861c582e1113a0bc406a8b7703f2381c5f783d907b638844ab896117f230443328c3507b20f6c170838b0c023b5a710c38b05c2227406a89cf1c0e2ddc5f783d907b635343d786011d7e319c4198837125e191c710836d115e25c43e487530e6d388644e8bef01aa18046338885199307e412b4243867a347a0f3c89d07160b8417883d30b96079c4b086651d8a090c30181750d2618dc3218edf170f2acc44bc59f0b722972121c1e712c219944ab8c1117f2227470382e117de0f4c1ec83db04860b4632382970a061804706869684870e2c44e8b7703f20b841788e071da9079e1c5889d16ee07e417082f11c0e2fbc1e983d907b635346c286011d7e319c5c18811110a21ac42481cd01be001441b864704ae0db445688af0cca25c4664411d8b9622ac48c895d12d635342f48c33113e22644508b8710f232e4710811d007e00ec01c89e1024a049c066868b189216144f2411d80023534300838b0f5e36142e58c510239000601580290002049208ec7c910f20e2c3d78d4d0c0236142e58ec90a06143c3a986971b1a0f4c1ec83db079a0e2c0f381fd04ee34ac771858501f60474121821d062d079e1708c67106620bc6598897125e0b4439b82011a563b8c2c2857f01fa04742a781550486201c0f3836c9dc730145644ec987b20f6c4188b6d10ce3b8a6c6c75315fd31461ec83db05c2191c321868b10622db466e886710a62e0c139836d02aa31446c64e2187a63884762c9d913c238244e44e218b9630cc44c895d1a9a18042f4838b0f5e361445583d307b20f6c7108ec910e23b1477189811c122642771cd4d0c020e2c3d78d8507b60b845c182731dc30db40aa80c310693b161e985cb13322b1c52d8ec51d4e2bca764c3d307b20f6c170838b0c6e191c3218b6d1d9226044c88ea713393b7e52d8a4f15e530ce4ae82e117de3ae2236cc3312ba32d4236878f148911b6619895d113a2584332895718222fe465a887d11aa11b276ec4610db53b6e1ec83db05c20e2c3238ed488db0e2c17082f107a61e3c56b846d0c0603540ba8a6b0d263b6619d8dde88db1e3c1c58b7703f20b841788e070b963b642f4860108d93b6650083d907b60b841c58ed7852e3b565138b6c986735346c285e90c023b44619889d11aa21f465a846c9da715bc580446d9da20b845f78e07102221241c582f1019a2e0c4e783d907b61e3c5808a01167a2db4323856f0ae611242308aed0a5602ec067804b16fe11b425140bb9602037c53580bb016e16842c08b129da30b841c58a45144a1c1c51a878f128e330c17880cd0ae6118473fc711144130ce1708c331cfe00ac014800117de3b2e4508cb9024939fe4558d4d0c020e2c6c283d907b6172c1708e7f000e28043c789471986381c61acebf186939fe2e58eb911462544455838b0f5e353430085e91b0a1e3c7658b4f1cfe3b3e39a8ecd8d762cf273fc96b07b20f6c5c18b6d100a1b0473f4ecb87b20f6c170838b0c6e191c5b68ec9970609cc727836c9d7322ac6a686011b0a0f641ed82e107162ddc7038ebf03f230d64198eb906d930ce6a686011b0a30cc61a8a6b13922604760c3d307b20f6c7604c3385c2190c6a58ec9186626e26a5c03f0076352c5004ec99a9a18041c587af1b0a172c7624ec788c215b25bfcb771c0e07e45bf4ec58c8622ac1e983d907b60b8471088711706381c139889906da21e40aa8ec38aa202f42c04c359a9a18046c283d307b20f6c61a8b13133a2794760c78f128e330c7038b8316da191c4384c3587a60f347608c351cf22762760ce7913213a3e22d856c986b172c61a8e8e9d7f0b8470382f1102202e443381549d1f0f6c1ec83d31b0a353430082e11d1e21c45c187791c0d30d66a6860107161ebc6c288ab07a60f641ed82e11c423a3c4388b8304e630d41b6487192d62464435887116d93a3e1ec83db0c6e191c7488b6d16022e0c73acc311ce938864b5891910ce32cc41888690c8e21c628181cd0d2d1286170800906b236ac2508b35151a17f46a6895d1c420c8c18d832116ba2b6c5378ea710e139560cd86929c4317f46a6895d196a2274170838b06b236ac3c782f116ba036453789af10e3367458b44a185c200241ac8dab094221c453f8e2d1caa3a3c18d8321159a29847538b090a8a195c7104e8f85c20e2c74787cd12d625a444e887d18f622a41788d4d06d6) (q (ReplayFast.packedGroup 6 0x2cd42e582e100120e2c1ac8dab009a2d740d3895d12ae25845fc86651c6229bc21b8e8908e910de300843688eb0b8444e8a8d16ee07e47038a4d13822424419836d111a08e221bcb050f2616d4578852f0d32072c67e41a7960a2a340268b5d0b960e2c1ac8dab1a9a36143d786011c1e227c44c88a110c621e465c81a70e6a11d45a941a7960a293450489c1170620bc4648e3114de1e4c4ba85b515e2012c76781a7079e33f20d3c1a716da11c475e857f0d9e10dc22a4ecf834a066c0934ebd8a5611c425141a7834e19045b64e0f8bd2293450489c105c22ddc70382f103f220cc066888d189215bc2b98b170b7216d42248a6f15e2033c0258b7f0a9e11bc11c890906da235645588d510fa128c344857e9213068475f404d985e35342f48c3107162c143838b4105c20bc4066857308c20132368c0b906da08e614f8256817712842e58359001236ac05d8a7f15ee1b4411c832306360c845988909159908e651889a513da0b841c58c7112ba255c44e8bf918220bc41b587cb0f9a32c40b780b91d7a068c11c4c7185c20e2c6a687af09c62fec438817302fa0dac486c2f1113a22aa368caf707a62b34368832306422cc4484ce0914c11b461e98acd07b61b446028b3090e31824408890a8da330bc1c58a31134a0b846a687af129222ac368817d109b30c417846d189c60b841c586091212243465980691c0e09cc7708898817712842e582e100120e2c1ac8dab0176213453c8a11130a21c418c8c710f9a25ac4b4889d18f622a46a68d850f5e0dac1b4860104e620bc42388730da22a247678a51063a383a767c5b90f2d1b4619286d09c4b006c48046d184e6389406f82f503ca1b42712c00b01720bd4368c6d1040931c618c864314f638946388a889c4b0c946a8cecf14a121c64c28a1105c20e2c5b088710f9a25ac4b4889d18f622a45bb82f11a9a0dac1b4826f03ca02e43008833102222344338eed02a921c65b089cd14220b841c586490c8e21c44ae8957113a2fe460882f106d60da43e580b91aa121c63218a7b0c8e19245b089cd130a28441c58d4d0f5e1804438878f1a562a22438c2e1128e251466188a918222ddc1b487cb04f23892426c2e107160d646d5884d10e20c64191831b064211b43e6896b12d225bc44e887d115219941b5836918f6172c170838b06b236ac6a68d850f5e18041398ed11d8a2acc772c5b9112e27ec4c08ee69da3172c4dc8a01148a2b5c535882f1022211c4338ed11dca2c4a768ca471d2239dc338866d07ce30725c3c01b127511b63218b8708da29aa438c84d0b960b841c58b6110e23b44777cb6105c20e2c6a687af0c022fec64987cd12d625a44b7889d115219945f78b7706d60da40fc89fb1dd720cc7774c939a9a1a2c32186370bd20b841c58eeb1de202945148e9118922f0c50680cd01f6324c0934ef19a9a1a2c32186490c6e0e2c3d78bfb0c022d841708ccb1022001401d803913ca219c748815513920dac093885911552d86170838b16c13bbe75f888d1dd921c62e582e1071621c4768c95d12ae22745fc8c1116ee381c178836b06d21f2c3e681f901720a843248bf490e3172c170838b1a9a1ebc2f4860117f63b4443887cd12d625a444e88a917de2ddc1b5836918ce07e475f88851ddb021c12b48719a9a0e2c31b86430d1621c4775ccdd133a3a444c04871817e332c3c78a00909b2134438831b1d393b9e6338811105e32cc4248ee59d86037c0aa82f5033e07e42c285810876201a5b0cd8512ba255c44e8bf916c121c64f08a251332172c17088711d1233943e688e11d393a266c2840b01a93396323864905c20e2c665895d12ae22745fc8c1105e20dac1b487cb019e3542665c6470c920b841c58d4d0f5e18045fd8b8310662db44978ccb0f9625ac4b4889d11523afc1b54ccb85c20e2c150875506d21cdc455889d139d2fee1708bfa90e328944cc82e1071621c43218c6512d625a444e887d18f6381c1788d4d1b0a02dc3008ce501bd21c652d85cb1dbe2bcc31b8ea70f9a2384563484d944a26642e58b0106461e3c05fc2e10716251c4a28c7b198622a46088d4d1b0a0dac3e686010c923afa05dc4a106b200246d583d3017629d405f8c051511143e4b086650d2512763008e88823b07941378256817f172c08e8319064a29e45288ecf07a629d44e68a1107b20f6c1e687ab06b221c44ae895712c221f460886650f920f2430086031cee29ec05f8ccb0a1e07342c2857f10d215444268100817f0f4c1ec83db1062018c43688e7039a1a5c3bb8537093a16142bf80bf138921c653c8a511d9e27344c28a1105c20e2c6a68d850f5e180443887c912d625bc44e887d0cca39dc53d8ec9108a2e0c13c8ee49d93213c4358b6d039a3b22438cd8514a23b3c4e6898514222a1473b8a7b10e22e0c39a86bb150121c6427887116da21f428785850afe02fc0804ecf8c6e190c7488a7a823b27344c28a1107a60f641ed82e1071604743c78947128a253c63d8cc31152304465c8d4d1b0a1ebc5bb82f10c0209e40678c511706204463388330f922db44338885125e1d4c0aa873706da07ec12b411d939a2614508838b0f1e251c4a2894f18f6330c60886651a9a36143d78b770c0209e476740bb89420d640048dab023a336405d4ee585ea037c05bc0b70aa21602767cb8305a2) (ReplayFast.packedGroup 6 0x4342c9833b0b56137a367c3231ce9137e48c83d307b2191c324883710d2073434c84df06462bb42998b5489bf019c03087a71d82377a026c3d307b2190c3238649009a26744f2883709be2c42110cdc504410136026802f005626e42b28323183e2fc226fcdc5079321a411040bb8f8e0f4c32386490c6e1e9c6098ad6809b0134500870d13f901361e983d90c8e192431b875b106e2e0c43481cd0d3237142978a69021a164c2d58aea8013013400483591b562aa405d8a9b07921b3c26f897084e70e343d7827306d1137e40e8a951c62294c26f87948eb70f6c1ec8b6c8d9f013400483591b562aa405d8a9507922a6c70c86431a562a5a26fc319097a0cf454844bd87a611b21e4c04d023d09f63e683d907b61ec43d68691052e0e3426f8b84823f09f455240bb84fa2a9453880bb023e0c9c70a411f84fa2a6c5298aa50bfa385c1e4896918f6047a1e4cc650f9a354c54b427d84fa29c205dca9b14e202ec5528e170792255c4b18c11103a31943e68a970c6e293c5298e1508db0e140e58410886f285c00c801d003624721e4ca7101762a9454d85fd023f31e470a40bb953617f450a89d113121e3c4a38945129e31ec60886650f621eb414b838d071e02ec3e587cd0c92047c3aa8aa2823f2db40468b8312661cc437d875a817728544e8898907b60f645b68b830e622a8a026c009009a02ec08f4197897a174208fca8d023e2c140cb811f160a370c6a689610cca257465a8b350f1e2d744a48e3114de301466b8ada823f370c6a6895d164e0b841ac8dab1d4102ee0268359001236ac3d580bb063210dc53f8a11139a29f42f7863d08ea35341e683db07b20f4c4ae895712c229d4492887d182219942368a7907922a247188a510f2e167c3498a7b023e37821e4ca7514fe29f431e89cd14220c6419283c888db18f418c854710020f2221bc0bb009a0d640048dab06460c84236843716322cc45308e3112ea2bdc3e685f3143110de1ac8dab08ea2c8c52f86cf12ea235421b4a1991163532236c0bb06420c8c0268359001236ac2368b1916622984718897515ee17cc6a689571822396a236c0bb06321e5423646cf9c62297a236c0bb06320c6c191832100120134367846d07b20f6c1e683591b561eac6e88a01148a2b5c6a6895712c2304433283c88d9f0f641ed83cd06b236ac3d586cf11aa35344ae895712c230443328a190c7a2d8451289e107922b1a5b0c2e11d4128664f48a2d1596297c1e48975935e374a46ac5fd1af91b3e1708b01164637442a384a19d56353205dc04d05c200241c583591b5602ec53f8a7d0bde18f423a8d4d07a625744b08a75113a21f465a866505e21e3c544833d1d4229e4718879714a2167c3498a7b0236378205dc04d05c200241c583591b5602ec58c84a10d9e22644518bf91822258c1b587cd0b9a3532367c4a117a61b3c57b82e107160d646d582f1019a23544ab8c110f9a25266958dd291ab2c6417083591b5635342f48c491ba62c2473587cc8d9f2c64170838b06b236ac2f98d4d12ba255c44e8c1105e21f3406c8eb51ba512861e98acd180a2f4a05fc8a90da102ee0268359001236ac2508b6108ea26844f48a2d017e1e3c59180bb1132228c608896319961f3205dc475145a27a44d08b6101760b841c5835916ee381c0fc86cf14be33943e6896918f622a44aa8d4d06d60da42718eea8d9f11d43678957182231944d78b068d9f11d477744a187a6128436788a312c635342f78dfa8d9f02ec25083d307b20f6c170838b17de2ddc70382f103f21b3c2f7863d1a9a25744ab896110fa2314608866511aa3a24067863d13f61a4c397811b007e161469589e491ab35344b0866512ae30442ab8ec510c727ec14b8693106e05d46fe46cf93d228b46198e311c42297a250c3d307b20f6c1e682e107161eac1ac84a10bde35344ae895712c2227465a88c5182219945f78b771c0e0bc40fc878f140229143678e89019e1cbe31e82970d222db45c1880309aa154c2e846cf95ae2914500863d14d60cec1e444a1964630bc51689a11862252475c40bb85c20e2c05d8475134227a45168af50bfa35344ab8bf918220da43e587cd19620a843248e7c88eb17bc31e84379a9a069e44587cc81770f4c05d8e9d05c20e2c2fe8d4d12ba22745f78b77193e381c17881f91d42034c2fe8d4d12c219944ab8c1112ba24941ec83db13d228b450c40bb9bb22bd458085ef034d013625080bb151a2c14026819786460c843678b5c809b128405d8b05151a29344e08b350b960b84004838b06b236ac0268b61032e2d7421b88991142228c5fc8cb912c60dac1b48d4d0f5e09cc300881110ce02f47188a6f0f2616d4578804b024e04940e0872e817b067c05e8154886f2c140cb8b5d06b236ac5b08a4d13820b841c58b771c0e07e423a895712c22fe4332836b06d2218c21b8eea90c72c14367ce3114dd11d61c582e105e203341ac8dab16c2293450489c11a9a17a43008c490ade15cc58b85b90b6a11245378af1019e012c5bf854f08de23547038833111a2ddc0fc82e106d60da47768ebe832f30c40cb81a7985e35320cbc38b05c20bc40668e07160a1c1c5a083591b562d8452689c10bd218044a48573105e22ac230884706d61e3c5788ebf0172253c0cf819701be32e40258126809b128405d8b05151a))) (q (q (ReplayFast.packedGroup 6 0xb841c18da306d622a445e435d8c6e190c5898b55054b1c3c5fe8aed0b3a16420fec6430c6e00140fe86b5151507f60fe83250f1e251c66186430c7a18dc00282e106b20a9453e8a7b011e167474042a583fa0014192878f128e330c31e8df5064a18dc1708359011e190c152870d16210a962ce870d04e31c44575408f8c2a2eec2b6856f0bc2177c0668183018e059421f84e905e20274047838109a22df43e141fd800a354432186370e1a01320f4c2e103d103466e98e9114bd024e52b8e9115910186664836c809b29a47488b10800b38b43d382e1000a01343e683db07b20f4c0308a11139a29f45448a790a8e17ac03383251a2d01863d387cd07b20f6c3e480610642024c4cc8a2513c22c0457a8c290d9e251c4a78aff198619943a988ed0eb62e0c6e285ed0d21024e3d387cd1c0607f459185ff0bf60342030c86b0f4e1f3403085eb0bfe17ec4d089e9145a2c8c1918e3b196a3b02030c7a70f9a0f4c1ec83db05c201845918a01148a019e2a38df880c338ec152894f0cca27ea026c63d0c92191c4d089e9145a29f457a8b2306ba1b3c71d806700c2253c1ec83d30eb619944188ea510da07345908dc50d310016004804d000a024c5438a850f4e1f243a68e988127024c138886a859f1ce43e142718f4e1f242ff85fb0aba034606c83210f4e1f341ec83db05c230a44a3894f198619945f882f313f60344042897c8127024c43541e98712360205dc1cd1b8a1a5a049c7a70f9217fc2ae87a70f9a0f4c1ec83db079a0c8c3678e3b128e253c661866517e227ec1678d4b097500162f487a705c218dc3248647000a28444c289cd151229e42f0814b1ae202ec5288325185203644a38cc311520bc41c38ea50eb6024c3e540bb8c8629ec4e689851422191c32486370f4e02ec3e58093115632d43c781e91bb9024e1b7836b04e20a847528b6c800b0014049886a883b138c5c1409386421a2c06c8093014a29140948cbb1c75024e19086470c9218dc2f485cb0f4e0b841ae89b9140217840a580930f962d543aa8b6d1d4a0e1c4068e0681270d7450089b90bf617fc19086890c8e1e9c3e3875b1d4a0e1c7038b55113e226445082c911d62fe465c8c510f05001632186470c9218dc2f487a7000a28944f08b0114b62bcc1918e3b012617845638d7103d304342c985ab00ae1072002c68b0c8618dc2f481e9000a2834514810d0b2616ac73f41e98f4e0b845358b13021a17842c9814b1ae216ac02b81e9083a2b5c1c1836b17f222ec18d8410883b043419d8141083a39da0f4c3cd07a639dc19d8ad6800b17ec2ff86430c8e192431b85cb0f4e0b8419186cf1c76251c66188a917e23a946338cb309be018400289c913ca0554086836b0b260e0c2d581e889bf0f341e9875b097727644e48e7913c90d76323864901a20f6425d4061864638ec4a38cc317e21e9c1ae8060809b172c3d382e1009a137c3e683db07b2269c5088985139a2a2453c8325185203644a3894f150e330c3328c9f05e21a441c38dc4934f1e9c3e683d907b60c840fe8999144a27845808c290d9e251c4a78aff1986199447689a683fb0c843d387cd07b20f6c3e482e101b2285c51b89b914022d543a9875b03762d841c381fd1c0e3ac444c854b13862fe412a836d00ca05525b0ca0113720c8406c8a170232371c48c8925113a37040fc82f2946f0c8406c8a170f4e30a4068894f0cca0a5a26fce9709be21aa476c2e10712321226fc3210b961e9c06c8a1711da1f2c25d84df16a9287e1708a1e89bf172c19080d9142e12ec26f4a198d822d3a25dc0d90642191c32487a705c230a406889470106330c25d82f2942f02ac05380a50d3204a442c891891db0f64323864901a22d54324864707b2034450386f70d722d1a068c0d906420b8461486cf128e253c60d8cc319722fc417981f901a200ec01c8124809b1e9c0268a8911da25d63e48949950e24ce3a68e99150923b652886370c8629ec08685930b563a0205dc3cd07a629d419d8e1a809b013405d886b91da2c0205dc86b148a02ec4fd486b8f4e1f24152855d96aa137e3a683c9969e1b045a342a58f4e1f341e983d907b60c8c36780671c76251c4a78cc30cca2fc416786930d22073443589fd0a622e0a026c6370c8601345808a5b15e604342c985ab0e222b72026c7a7009a1f2c15280ab014e291434c80bb99a638ea026c3d3009a02ec05580a7172d0b1e7398a6a854b0a9465a8e3b0c862c4c5358637021a16645fe8b54854b190c31b87a705c222ac152838900ce0dac5ad8a6b1626052c08685e10bce164c2cc86190886146c2d584910d821342152c6470c92172c3d382e1054a29ac4c089c9064628dc03083830ab90a9648c88bf1156191c32485cb0f4e0b8415283830636103c1b4836b05860b1c1e48a0116da06ec0aa8e45183e2e521e4c5cb146e05544338bcb1062001e0038256854b190c2e582a5162626744f28060854b191c32486370b9604342c985ab03d228045768b550eaa14cc41b83c883d30c8c71d894719862fc4030871113b9018619187a703d20a92026c3d30176018402640bb996a38ec56b8ed914d50186321806714d60184589406786461e3c5d88c9e80c30f3473b8319067602ea026c9190c861e9c026806100ce137c58989e506463b0226fc3d30c6e1b3c5008ad714d6) (ReplayFast.packedGroup 6 0xd6401386370c7a190c53e8a7b0c2a167c5e185e10ade06bc06485ab01da0592013c0670012001454587f314ea0f4c54387a70f9a25ac4b7897110fa199440e886b14a216e40688a7d0686331c02b8a770a66009c53d8e911cee04342ca8d4f101903464b8881d10d629442dc82e10f4e0e0c1e9896911520dac0a586150bca17842b7856d087e14740718bd50d922402033c005001203440338b03059e2b641e9831b143e29b44d3831b07a6287c53687a705c21f346408b150ab30d0c12942cf96ae0b3c2ac864310962c522acc55914da0dbc4bec3531ad1253607d872c918715142bf455992de19944b5889d124a26f45248a050f4e0b8419080d911da0bcc4be855910790b3e1678643162a2d5c425c33d1a3e0dba2eac6eb16910b3e5ab87a718261f220a6c10f0621019e3d382e10fe60534167806707a60e0c18d82cd081e22fc45e88bb113a22a460882f116ee381c1b587cd0f9632c40b781f9034618f43aa89e9145a3b52033c7a705c22b1c56585471bfe18f44ec8a1d0f4e0b843e683db07b2380c03342cf8f4e0b8457f8b211096230a0a6c5cb029a0b3c4b5896912e222a440e85d5186225325b0c10d0b5a34ba4a6ca570686295c6b48e328bdb0d0c6b445d5913a1e9c1708aff15aa0f4c1c1831b09ca103c5bb836b06d2381c161894c859f172c3d382e1059e175431b86490c8617b41e9838306360b343e5840f0eaa22fc45e889d1152381c1788b7706d60da405c816f03f22fd22f6ce1114ad17563d382e10f9a1f241e683db07b20f4c2f68753158e28744ec8a57158a20dc1a18e7710d22b242a28df7039b14cc34b85d503990b3e3d38ad514d20f4c3e68c650c6e05465278b10829b0b84190814d16c225ac4b78971113a199440e88ed10d62b1c16786370c86054471942cf81b20c8444e8bef13b2287449282f312fa080456782f10702156440085e9059e2b4a5b0c3210f4e2d845b887cb0e9a2e5c44e8e33143e259c57d8bf18d722be25cbc8bf10d638ca5b8c3d31c652d8619087a70bda1f3463287cb0c6e1d345b08a1f1aed2d865648ad113ab16a45b845ed8f4e0f4c5b086370c86054656485a90b22121c37b8ad0829b2bfc56a83d3143d03463d382e10aae17b40688b250c7a2e5c56c83d307060c6c3e6896b12d225c444e88a9103a2ddc1788e0706d20dac435840f03f205340a889d4804f15342c0869701f6009a5cbc0050bda03445f8436f8e1e2bba14ec32111da381c5c140d18aae001400487f306de03444b5896912e2227440e829d172e30c61e98bd38706391a5cbc7f317a50a7645487a705c22b541e983830636104420782f116ee0dac1b48e0703920b0c05c829c81a30dbc3d38b9707a61f3431b863d01a12e5e00480050fe6230c3d38b971595230e3d38b2111862b525fec3d30f990dbe00480050fe60dbc4b8881d10d62b5437b870315a22ef635c8ace86df0c843f98bbd0f4e0b843e687cb196218f432489e9145a2b2c590838310d60dbc3aa88bf1062227443388ed05e2033c0aa4bbd8fe61e9c1e98acb15aa2e5e31e8b61977a1f222f6c0050aae172c5cb8b61186217b45fe4c318f4e1f2c5ab8c138e9a2d443608b4896c32e5c2e580050aae1e9c00487f30c2a304c3e585ed16c1304e00480050fe6304c2e585570f4e0d6461885ed1b9130c630a87cd18ca18dc44b85e10ade16ac07680e3068630be0b281b1035e0c42609c009000a1fcc6e486150b96155c3d385ed06de1f340a58c6c934f18dc32189a696c32d8456a438785c20e1c7744b97801200141e98b9717fb2b645f8c33d16ae1c3c6568aee972f0f4c3f98b9715a92f4e52b8bbb8b72322a5cbc61516c31c3c3818ac5159e28de2da8ec6934f293c58a47f9989216ac2f044df89be177a002c009000a1eac3fc4559991a1564298869092fb15942b185fb191923863878aec800b0014470429d83f20a720fec5f103f925263498691033207342988e0a91c32a244708b470dee2d52470cb5515121ae4503486b87a6204e1c18da2800b00146f6480d8a421a02002c55d00091c461c18e848bdb1e9c18d88e08bab14cc68d81790d2d15764b58cb51c7500160028e2c8097012c4bc8103824e033c08141fd829a174a002c7a703fa1f242ae80090ff21e9c0fe87c9000a252226fc1b30bc900163868004811f3714409404d9cf22722002c00503fa013404784de8a0f0734418886c89bf1e9c3e683d313fa0c8c1ec83db1c76251c4a78cb5198619945f8835d13f63b0426f883110da073426ec69709ba1a4a047c3230f4e1f341ec8c290d9e251c4a78cc311c619945f888ed13f61c344fe808f1642141c3ad8b830bda1a4426a85d10baa0d7c0a781f916ed141e33d84fd100a1a040db871115d62fa45a244df900a12ee5a686c11689023e1388615064630a44a38cc305c21ad42308573019a0bc41c082cf1699013619187a7000a0b8404784bb0e1a01342838b2089771c34590827109762c444ac84de8b8f08bc18744df8df62d1225dcc29128e1e9c1708de2811f0c8c17083590c2a178425d8c29128e330c047870d023216ac2b984df0b8e118435ac707167516ae0c180c70065137e2ce827089771c3419182e106b229a43c789471986023c2db827086bb1e9c3e683d307b20f6c170838903d2218c17841fd800a07f41ae8a8886df)) (q (ReplayFast.packedGroup 6 0x35341b5836903f21804775406587161e9c17083db07b20f4c0328ac7132228744ec85fd1a9a25744ab8961124a22746088665011e295c14b875b1c26218c31b86431c21023e1908c3680cb019431b8643011e0a7476f825504420b464e48a4f13c909565068a4f1451088631b863d0c860544170838b1a9a257444e81e712ae2fe4492864707b61e9c3ad81bb05a2034c06d815506da088412a89c3107908861708d4d07160f6c06d864707b220c4436895d113a079c4b0866507a608820a8c15114d10b460f38e12853b17f476f408f87160b8419080bb011e27842fe80d91a9a09be20582f0817728942fe80d9142d023e3d382e106423a2431e838b011e35344ae8957113a2fe45e482f11c0e09ba047c7a705c20c8474487c70c8e18042fe868913320a7457f40658e5e0cf41ae80bb12c219944aa80bb12c2199448487a712ae30443e4895d10fa22741e983d907b6023c032838710c60f342fe8aff14b61d4c3ad88451cee037c05b8af2811f02ec4b0866512121e9c4ab8c110f920b841c5895d113a079c5fc889f011e0b4406d8ed685a31e9c170838b113a079c1e983d907b60b442838692811f1e9c3e482e103ce0f4c1ec83db15fe1d4c3ad8831110e21b40478c510eee1a5244fc603113d0d7605d89610cca24244ab8c1112ba2274703835d12ab27844e489fd0bfa346c6b489dc921328942fe89a0915b289c3ad435d87160b8444e82f103ce0d743d387c907a60f641ed8863113f18042fe8d8d1c8102ee1e983d907b60e2c3d38d4d1b0a1ebc30085fd133228944f08aff0e663904408875310da1f244b7866501751cbe1ec83db07161e9c17083211d12227c4ae895712c222745fc88c5182219940f38bc905e2381c3e481f901b2033c51289e115fe1d4c3ad8e41144e17dc397489f8f4e0b841908e8907b20e2c6a687af0c0217f42f78999144a278457f87331c8220cc3a9888d0f9225ac4b4889d115201865e4890900c1013601387ab001201343fd489788c215c20e6c54f0afd01360028027009a07345cb8dd2839b0734321889710c11a2e58786bb1615079e015802d05e90736324863d07161e9c17083211d1207340f38c9312ba255c44e8bf905e22f24703836b06d2033c0fc815510ce2f2c60887cb0eaa095a0f3c3210f4e0b84744840107160cf43458d4d12ba255c44e8bf905e22f2470381f9113e1c3c0f3489f8c8618f43d38c131db51a2e3e387a705c20c8474481190c86191c31b838b0bd21804345868919ba22b414e87f913c90a763ad8e41053a0b24399889f11d61e0a456c7f9145109be0fc8eda839b190c5fa404d804e001413788ad067a01344b48c7b1a9a17bc6198a5e809b0014013826f115a1e9c3e683cd039a00fc01d89e9009a17bc4f28d4d0a9a257443e8586839b2dc43d387c90ea61f341ec83db000a009c13788ad067a10041c5895512ba255c4b0889d17f219940e689a10eb6221c3498c510a0d268605580a70d2907364aa89610cca0f641ed85ef145a32b44188ae110da07324aac7a706b235346c289550c0217bc39989a1145a39025b8c005004e09bc4568a6913cf16e41a98798915b10041c587a705c20c847448b71115a25ac4b4889d18f60bc45f78d4d019a033c2f486010bde31244f48a2d13ce2dfc2a7883c915b1e9c3e687c90ea622b44f481e70bde287e68d8d331a9922b61ec83db0f4e0b841908e89143e216444e80011c0e32ec4568cc78bde32366a68c859a661a42456ca2d1159287e4ae8a1f186b17bc6a64b718f4e0b841908e89071627f44da8a41164217bc23a8d4d07b60f644ae895712c222744628c110cca0bc45e48e07019e07e4397426f800a1004013838b0f4e09bc61a896b12d225bc44e887d18f622a43328d4d1b0a1ebc2f48601190a1cac64689c913e216e47638b70991b1e9c1c587af0e66353430085e91b0a172c2ab82e1191a3bbc1b58ee51dc615ba646c7a707161ebc3998d4d0bd218046c282e1191a225c6634c8d87b20f6c1c582e1191a331e2b780cd1dae0bc265dc0ab1b8932362dc89fb1d9226045c14c8585c226d45208a690b7215bc066838705ea20cc1008c6d925e1cda628c06505c205d40b6806105e930d63d3833d186a1f243a687990b72299c3608a64986b29a4619c5b90f3109be2e58005004e0e2c3d382e106423a24137896b12d225bc44e8c7b115219945e48bef1c0e353477781f90c020f6c1ec89fb186909be00280270b9609ba609cc5f14512fd65888b97867a317a137c33d195a09bc4fe8b718e1e2772137c3210f4e1f343e48cad04de1d4c50f8859113a0004456870f144122b61908bc903f2381c1c582e105e20f641ed87a71d121d6c6e2829d144e180473388ac943f0f641ed87a705c20c84744838b123225744fd8d4d0f5e20dc61986010e6622846338cb90001269e35c8b3a84df280c033c6bb1699009e002800900ce2a2c3f98a7507a6009c53c826f0c6e190c53d8895149e294244ac31d143d09be3f98a7507a61e9c17087cd12d609bc7508a7c84df29d43d383d30f9a25c440e886b14a225ac4e689851422172c0688a7b04de16b418c8a4f021a17b43388057028a051c0c481dc84df0b841c187a707a61f344b488a906d225c440e896b113a2ddc272826f1129212e54182cf8dd62a02068c2e11b39009e00280671516) (ReplayFast.packedGroup 6 0x41e170868713fa26d45208ad5070628ec2df85b10b4a29a457f8b11011e193408349838c1e1ac43de87c1031602be14883c080db01b45ab80af18c50dbe21e84668167182c2b740af8b760dba036c7f70c6e1a1c63185a500da2f3c4cf83bb161d01b60598c630b7616c42df87f70c6e1934057806d0642260a036ca2f13462284612806d1307299c4c183ba80db291c1dd899b00da265a523cafd15d201b62a280d900d902ce35d8c630b4a2c3c3fb80b2934728bc4d1820107022dda4d1c9a319322c7a4d1c3bb0f82183c4d14a2f93560eec59c48ed80de00244768a2f16ae290c56c4a2f945e290c51d85bb1c65290e18d8c9294771fc43c94a2f8f4e2b546f9895380ce2cea476c06f079200223fac5a5161d0f263fb8c0485a31fdc2dd8bec80df1e9c0378a89150e0f2453a8ddd07a630ac16843c980de2a2c0048a850fea261c50983bb9c0a1894476427198a2304a037c06f04e107563d383d90eaa1f2a0e7c73f18a902ce31b864d039e02be05780b3145e183c35941cf8d762c7c4d98b90823f187c2b7406f80de0f22051c9a101462d546498ad681471c344d087a715aa0f4c3e6896b12e222740e7406f823e0024051863707761c344dd8a4716b601bc58985a303aa23b45a7406f948e26ec326806f164523b67028d8b0772349a35ac03f0076160a1ddc63716aa2d5c52189b707762c442d181d50e0e254c59d455d8de22d121ddc9b7148619345908b910d69028e08f800901463a34004870d148e26ec50383bb169d12ee03488e687130b841c48e5687772f941dd895281471e9c5aa8b57014615743e640a3936e290c1e680a314d2075c2de833b08560ee460a8d270a7a1ada051c4bb1986028a25dc9471c75028e3d38c1b014615743e440a3864623b47038a41136a27f420082e109761d6c7208a3b15fe036417981f91386028c61e44bb8eae12ea664c6c1169909c6138870d11c1324e3d383d31826392c3e6427184e22d525e5c5b30c16177c35784cd099203ca08fc009023e0f224d0c32306362b5a1e4c9a117961e9c1e487cb12e220743868710879326843a6870d0791314645f88bd117622744548c111c0e2ddc026c36b009a0da2609c3831cf52fd63608afa97970f4c3868ad693432d5456a83d31c762d54191894712a2330c0e7c81d039d24362d788c98c163b1a388ce8715ad073e5aa871115a9047e3fa8e8c8013047c48687ab039e2aa454d8a7100121fec55188c90c862a5c12189a092ab180c1c787b09193002448687ab0ff6073c551811f15522a6c538870f12a9115622a88c9105d2dfe48c8935093a319a1c6c38d16e31ccc3d7495592aa2a4a08dc87d124a1cb408d8ca692ab1e9c19e8cad1ad2347c54a8a53152e17f44aa87c9142f25ac4b789d3924a21f43328ca71c6a1cb24aac7770ee21a4469987ac921b073c55487a7153629c40048aa7023e1fcc5488aa307a6255431b8643152e24344d0c70f1525243616685a90b22121c54f874d0f9625c440e8909121925565488955153525d6080858092ab29c438783d30f4e1f344b8881d14e20b3448489339526243652989d31ad1242619381cb0829227e21f84e908cd047e0e7811e90c71784428c5ab0ae51cbe3878b588d13143c6a6423b88de15fa0e7c00500cb2a345ac8e490e062d02025c23b12b5009e30a856e800b009c004800500ca2ccc3d38b2f0096073c3e58b2d0e9a3aea0e7c38b039d11d617085e90b9a31241b580cd1219095644e82f0839f25a463d87af02431cac0e7404b8012001401380650ff610045978b3314fe0cf412a8af708ea012c09042c987b60f6441b88e50c0a181c720873305921c3c29a878280970f6c1c58a31134a27b43d382e10642023c45088a31972258c6a687af0c0a181c399882f10223904428886d0caa07445848d1f00962b8a23ac027000a00240328b3305c20e2c53f8af713da2694518840b011e04865308d6902410186419888d07160b84030440b87161e9c44c88a31822258c3e48d4d0f5e1d4c30286070e6639021aec3d907b61e9c4564255800a002401380650ff60cf45978a7f195a04863878ae280cb29fc51889ed0f4e0b841ac87f3159a0f4c1c1831b1a8e22fc45e88bb113a22a46088e0716ee0dac1b487cd009b32c43e581f903460a845ed4027800a1e9c17080270f560e2c0268a11139a095453c85fd1a9a25744ab8961124a216444e8bf918221994032847506d60da43e68cb10f96068c150863716da06ec53e814b14f217842f384eb0c6a05ac5ca815480cb1e9c17083db07b20f4c54380650c6e18f43218a7b149e294406c812105e10956026802704aa2a1c05dc7a701760b4649987ca81770e2c05d4255809a00141e98a75067a009c12a864318be29ea12ac38b150e1e9c4ba80bb92d231ec3d7872b1d25019649987c8809b009c002804d00ca1e9c23a838b01760d7431b86490c8e190c20585fd1a9a255c60887cb05a20954300c2e112ae2fe41b482a106d6257444e81e710622db44338eb30a96270c0aa81f91cad102e05d835d0c8618dc76f435d87161e9c3e6896918f635343d785fd15fe08863958d5c81771e9c23a838b05c208843e680bb0bfa023c14ec40b1a9902ee19080bb0f4e0b847448475133227846724221864202ec1708e89071625ac4b4889d18f622a40f38bc91c0e)))) (q (q (ReplayFast.packedGroup 6 0x1e9c17089b51482041c3e6896b12d231ec4548d4d0f5e09cc1b5823d01470c6c051423d82e6138c419892f113a273c39b410787a6028e6318ad480df01b41c587a7001201bc367870d1372280452280a3047a09c4083832114d6169c2d98b131602195c32a835d86ba255c3008c3886bb15143d382e11a9a0e34303860517062db46ff81d484e31c3411e8a45140226e41c582e10c9a0d9c589895d0b4e166c44e8a6b011e2c02083c70d047a291450089b904e2255c152810684e31c3411e8a45140226e41c587a705c21a1c6a68c710c0e18141528899011e0b1c53586570b4e2c4a11ec271047a0c8453585bd11c109c63268b130b46238211eca4514020e2c170823d12ba255c44e8bf917920bc470381f913462c040478c9f14d6169c589865506b908f61e983db148a28044dc838b0f4e0b843438d4d0f5e0e343988107132e181c32a8811162621b42d185a703a22bb4535811f81b2023c6688978820f268c58040a38d9e1c3431b80a3020e0c84535811f0c9a09c208fc6cf0e1a0c845358a45140218dc1c587a705c22c8c7398b130cae195408f895717f230441b587cb029618046208b00823f2c8c4d08a45140226e41c587a705c235343d7838d0bd21cc43958b3d169e047c30388111706219c5b681d5047a25ac4b4889d11520bd4721836a820f028c367870d148a28044dc838b0f4e0b8408386510ca60d9c4ae8957113a2fe46088bc91c0e0da40ea81f917b50d9e329865107161e9c1708d4d071a17342fb85f906d62e0c4578b6d12e20752083c6cf0e1a291450089b907160b84591810712ba255c44e82a505e22c0406680b2820f1b3c3868a45140226e41c587a705c21a1c6a687af18e21cc430382a51176226438882f1011e033453581d7058e195c0838b12858f0e2c3d382e11d523afc1b381d4854b0e2c3d382e117f230441b581d51962068c73e40a38d9e1c3431b80a3064229ac7398b130c9a1b3c386832114d60a944ab83d315ae18dc3d382e1164639cc58982c70a8a20d21c4ce41047a0e22120c2410f050b1e580860b140e047c5a742a5948a28044dc838b0f4e35343d7838d0e562d3c1528b3d0bd20f4c56b8a45140226e431b811f11da1954138ce731625028e367870d148a28044dc838b0f4e0b841ac89f7014622644518bf912c635343d7838d0e6209c4152cb230ca2260a138cb4f0bd20f4c56b83d9148a28044dd89b90c6e1e9c08f860711da319c32a8885162632fc2c885df0bc2044c221814b00860db40f08256823f2c0476985e1119216ac0eb8bca81471c341e98ad70c6e0e2c170868717920bc40fc80cd0146255c138864d16260a94580808f023d09c65fc82e105e2033470383d315ae0f641ed8a4514021e9c59180b31602023c64f8a6b03ae041c58986551159028e7038a45140226e431b838b0f4e0b846a687af03d21cc44088e411216194432a86091626023c163406f80da0e2c3d382e10012028c03786cf0e1a26e452289c50f9a25ac4b4887d18f622a46a687af071a0dac398817318ce32cc138832114d6169c2d98b131602284c05ec0bd0e5927163868a45140226e4138832114d616f42d385b315da2c4c58088f98a8a0e1c4b5896910fa31ec2bf8471132d0e1e20585450f4e1f243a98387132e034c4ae89c511f1268e2d788e08d9f0e2c3d38b55136a290419187071c761b3c4a38c7b198635343d781e909c61b464198c6c823f047c535406f80da0e2c3d3806f0da2268c3e6896918f61ebc39582710646187a4d1c3cd04e20c641918321162639dc53546d1801201b4037838b0f4e09c4191832114d6075c36887cd12d231ec4d14a138a9a20f2368c27106460e2c3d386d11146258c4d1c7af12eb2d3c3958ecc8da30f6c13883230642291450089b907161e9c17086d11602268c4b5896910fa31ec6a6838d0c0e181440888531dae15140698974934715143d382e10f921d4c4cdceab132f1e9c6a6838d11d90e1e3d382e1070e1284476c6070c0a3902368c27106460c845358a45140226e418c838b0f4e0b842ab88ed1646265c4b48c7b115235341c685f70bf2319c4088885109208f417a80df00161b424cbc54d0f4e1f243a98997019a050c07d858111ee31ec6a6838d1305265e3d382e1070e12844c1c5f70bf23902476c3230166033417a82010c3f3a2c59e427186b21c345a786bb13ed04ae41e88aa80df01bc5aa411f83ae041e19d8e8280df1c1c59d86fb0d722d12036c00906b201bc0368a8b1426261c3f8861f0c6e041c2d285bb14f6193453e860f0256381454241078c6e1fc43d382e106b2041c53a8983180229f43268a7b023e29e42a3877914f60e0c170827105e1187e3d382e1020e29d41e983830f9a25ac44e8a3b0b7e16c45288a7907770c7461b427181b2389a083c7f1130e284c1dd8a8480db01bc3d382e1001223b40368107140a29245ab8ad907a60e0c18d8270820f18dc17083590fe2041c51d85bf0b6216942dd812b132e2b245798a5d07060c6c4cf8ccd011d04ae30787bd0f82345414883c1030a062c2f186b30a2603ca08fc7f10c3e047c5e1899b02561ac24cfc3d31825266e3f8861f023e2f0c35880c5031200ca4cbc7a705c2195c32a864d159627a451683d307060c6c60988bf117a22ec44e88a918222ddc1788e0706d607540fc816f1da9) (q (ReplayFast.packedGroup 6 0x1e427b87bc854b0d8430a87c10f7a0ebc1d884f700f10a862a38e5084e3151406c88390ac5095e21e849484830de4141837e84770de41be82b51b0d07161cb81c5082d07e60d681d883cf0cdc5e8830f018a0fcc08b41e19466006c00c893c83a30b8c41e41a387fa045a0b5c337061d053e1c585f302570bc460f8560824b19dc3b187e2823f1fb475341078d861b1449b4103845a0d0412640cf819e0b9417840bd80a212ca05dc01b003a010a001c5950a42000a046c5b117d9022e3268b0a8107151c2e9406d818a00ca035c00900da001c543806b017501be06c8c2917620bc2035ca87139a2614508838b05c20f4c53a8e9718c616fc2d885a50b76294453c8a7b14ee03642a2806b0f8e19544cb895d12be249444e88eb18c2158c17a88ed0e6609d424f878280d715143d382e113361d4c238881e80c31bfc540404d8a8a160466a878e800f01b417080090d0e01bc3c68061009a01ac04185bf0b6216942dd800713020c84014400785c20e2c08f87a7000e0c844e48a5b14ba02f432b864d06b9001e170838b023e1e9c0cb80bd000e25744ab889d17f23044047836b0f96272452e81a30c9a1802003c38b05c2353400385f30c0a181c44c808f1392297432b82c681070894041408582e621c2041c1030106041c1c587a705c202140468083020e001c44c808a800f353430387a7071a1814419888d071617cc1708bf918220a941b481d5000d022e0418d4d0c0e1e9c1c681070c0a2044487838b0be60214170868705e2156c0458ebf058e19641b5803f007622ac43e858281171e9c0d1812b06d502163d38089010a022c3288ea88107041c0818082820f0b845f78cc30b7a22f44cf410393b628d437b80bf8d7228e2041c38b0f4e0b843438083017e02364ae895712c622745fc8c11103a2f24703836906d607544cf81f90346095c44685a3011902fe1c587a71a9a31c4326836713c211d44f240838f4e1944658888b18e101ae02680610d0e020c2df85b10b7601ac190870f14b101ae170838b023e1e340148197017a01ac45088a31972258c4cb803b0072272406c812480d70f641ed838b05c2023c64f8bc905e2381c4e481f901a623b44cb8bd700d502f632a870f17e5020e030804d01061a1c08180bd12ba257c475895718220f4c2d180bf020e1ccc39882e1071622740f383210c6e053c32a8388829f0f4c11d814f1ce62b22083c2e1071622740f389250f8e0f641ed87a70482140c164883711ca05ac2a3810709b6157a0b5c3db07b2018c48982e10f4e367432c41078e1e14d205ec38b0f4e1ebc39580bc8207276c05ecc6307a6028e56780938d762b4a041c22500c20f4c1ec83db009a18dc1c582e10d0e276c2d180bf017a020c4ae889d17920bc406680b3014619443268837106221a4429809301aa074411f81028127053c049410390b2040a051cc631595020e1e980bd017e168c2de83d90c6e0e2c3d382e10d0e35343d7838d0bd21cc4041816b03d205f40bc8173113222845fc8cb906da028c32a875b110e095c0f088350af615bc2b681230476038c0838acf08b6250211dca57029f1fdc55940bd98c62b1a051c68b18922f0c0628e910065020e43886511c81013603089fd136a290404180a30b7e16c45348aff06420132051ca41136a27f405e80a3009b0e2c3d382e1009a0e2c3d382e11a9a1ebc302860717f620cc5c1892f0e6e273c44c8bf918220da41b587cb1962068c1508b6c817b2bfc05e831b06422b5453481078fee38c205eca4113fa0e2c3d382e10d0e02f4026c95d12ae22745fc8c111792381c02640bd95fe29044da838b0f4e3534638864d08ea2c42041ca4113fa01841c587a705c21a1c1ed83d907a6041c2df85b10b4a16ec5348aff16222bac04780d90caa0344450883712ba32e44348d4d12f2181c0e8406187161e9c17080610b7e16c42d285bb029e047c13887cd12d625a444e887d18f622a40f38d4d0f5e0e341b4836b0e6205cc408886701060c8452d8a5d0be602f2041c2e10716079c0b98833111a20bc5e482f103f202e412b808701063afc40385f30b9e2bcc11d8adc84e30b841c5811f04e20c844e4898114b6297447c8a5884e30b841c5811f14861e34343802904e225744ab889d1822102c04789c9070e2972205c3c9158d047e0538a0d144a047c510427184e2065a014c02b005209645f78ecb130109c66a685f307161e9c3d7838d04e21cc41ed8a431022102c436803b007227244f281d10e5a049c11ec85f11fd065e3878adc829f0e2c1708a6915fe2c44575808f01b2151444c88a110f230942bf849b0ac501861c587a705c208f452180610f9a25ac4b48c7b115235343d7838d06d20dac39880bf044a2274170838b179207e40b981e70f4e20cc4468257010e3afc2e7883c80c308f411283d907b6290c1c587a705c2168c2de80bf00c225744ab889d17f223146088bc905e2381c3e481f90ea62db4443825706da05bc05c8b83144e200c2fb814f032d02fe6318a1c80c31e9c1c587af0e6235341c68a430b7a168c1ec82e104e2390441788330ea622343e4896b12d222744548bc905e201840fc80bf100e154c41e45bd98c626422d1cc6313b1102e1c58d4d0f4e1ebc1c682710e620f64476840b0ea6018475b87c884e31e9c0f4889918221dc43e4423d8716) (ReplayFast.packedGroup 6 0x27ec4a4439987360e62003c7c5000d0d7601f835c829f0b840a7406b85d601aa139c7a304e500163e280048e230b843884507814e141a71ac9ad1d292ff63d38bfc91670c7445949558f4625521c6c7a3071907f63d481fc9bc71e8c71a460986721822693c51b1bc51b5636a8d26976307b45d841078d82041a741c4b30a2a12da740cb630036006400e89069cff2d8c00d8019003a250200bc0c9002d336e5b18cda97cf006c5f34e7d96062d7c01b8b149cf7217c4794e79874e1f0273ac0cd05fd39ae00f820b1829396e66f89869caf18f42f786909cab0fd41874e47821a0cd41894e45803e00ca4e9cc151b02007c67248af92ba274c4b048058f460e2c45746478c8e2012721c34b060138ee19982fc9c6b0e2c3d74e33868a0bf2716c5b91c41389e3f687929c131fb47044e2186aa1e6270dc34f0f3138661aa87949c2f03ec4dd4e1583da085a709c5b70add3846113830e9c1f0f943ee4e0b8fca310a703c01f03d63052702c3eb181d380e01080329bfb1fcc5f64dfb8bfa271a6fcc791062135ee32185450bfa15fc6bd89c69bef09dc13d8416939f0c744e74df583d6085a6f9c96b10fa1cb26f6c251049e07ac10d4de3888612426efc5b11bb30d043cc4dd18a9a193462d4dcb8f9a06942c04397872e372630387b09b8f16fc64542a5858a0a926e2c3f5062136ee06c82f69b3b03fc32b8580995721e46088caa9b1b2f5c4874d8b8f460e143d74d87899e177a6c1c2cd082d360618080c5182935f60e086929ae3111424844138eea104a6a9c0c90bc1354622284949a9f058c1be4d4b86720c4225dc4bb0a6d351e0e58cf89a7b058c2f24d2f8882119a693c44117f5345e2a68dff13893446077856e9a1312d412b84b699fb0eb41bb4ce58626260c1884cd586020bf40c78cd499bb0bf41d5c3a9075601e266ac29100f10e3e3d687b10e620e3c63348b5869a0d3c02948318b86014c25845558b3e15b22a9c4f9032601e2295c5530aa912760c0816687bb238c3d285d101061f3428581a1017205bc153883109b2219c403815305ce23f21dfcb7d077e1f021ccc38b07320f7445a8c6682ef127434886930a5605dc5c24cd38cf2332e1f787de997f1d941f687dc99631fb463e429b8f9632c40cd829b16d9324e07480f102cd0f661ec85e098e3036c62a8c6d9012329a507ca0f0036007400c89108a6314c42fd898698ab07242ff86928867063c01942a585962e120e6c4330399004e00982a4858f004c16342c980260b2205dc0130175073e00981ce98a3004c6c5498d802626324c5c0131315112e009844a83ff004c0ff4b8d80262e3210fc013043d2f9e0098be69127004c449436580260d9261ec0131c09025e0098096812b004c04a40438026010a4ebc01313ad02660098098808b004c0224c39802636ea023c013008d30de0098dca9857004c69e4c1f8026349a60ac0131a212e460098b909773004c60a48d38026234a5c5c013177101e6009807896fb004c5be4b5b80262e2a179c0d903960bcc5ad81291b82208c0274c018326061c1bd4bfb89ee119a5edc7a50c9a1f225e7c5b700652f2e14482da976f06140b24bb18502099a5b8c18d03b52dbe0c38166936f004c022804317a126ae17f8303069a085a4c3c6430d2124f61ca87b2833b03fc2c0819d0245166e19c83df1ab10bce0fd82e305e50a8e1a0879c811b1fdc046429d853a2f22018c75d0fb9005e0d781168027004c4db893d0e0626aa00ac7f10b35004e0188017002a004c4c3834105452d6e1c8820305ed2ace2398a478a9a18e42bf4a4389221662519c0fb062d28be2f48c3a944f1aa42f04a13822a0c5a01ac2bb0fb900c601880348b4721f401b4035802e00540098901127a26ac3818024806324f44d58031002e00540098035049a009411685a29277153450942a3854624ea509c64d0b0127de0e58122939f17f4459878910010d8e07d8362938b1e9432687cc9377153431c8580937317f465e49b38dd600924d1c5450b0526863af86730fc5066e0cd819d0f99267e15782da93370cec0868cf08b4f04342d38cbe932f20744794983857208d24bcc2bb0469257e20787af0e6f31ec45e42a38e6e009214cc2a30532103a49ec6bb136524be1d68302922717cc3d087b0921f151c2f9856092170fdc1bb427587220bbc13a840e91ff17f46a645a18b4215c247cc39105e123b6131837e91cb21cc10248e184c60fdc1bf46b18bd21ac2464c395081d1956134837c88e31954238857e91670e5406c85fd05e2228444e8c2512ba15843c28c3a9073036441c8c60915f09bc3d748ad8bd21ec2455c2b304d1221e1cc8b7090db18542b948698c7a1e943e685d3103f0f34401c14b06f11f1e30287ac8e23151c38847838c8a39521cec81111660e7239bc6ff0de62eda388c0d9029d13961e884e48d9f0fac3ee417f8f4e0f6c6c1406f864a01ba0bac17f082205e40ba8ca682ff05fc0bd8ca68cb3197c3ef46518c72346a304c22907ce0c522e2c7a70b8918063cf8c3a8bef1fdc66245bd8b7e1e622d1c6eb120d166e2dd87928af71fc43ca45358a8a3422281c1cb1122318224dc3950d3234cc3d9447587ca1fb43ef440b8e5600921ecc51d0bc90e262cd856e870f0d3c1b3c0ef05fd0d7623b847916dd0b261de83bf00f10b1e1d783b11a7a))) (q (q (ReplayFast.packedGroup 6 0x186c30780b107be0584214842d0676076a7e6c3d917aa1792426c573019a21327e5c61508961ef439c81cf030a063c7e4c3d90bca2f542b94fc7997a157c2a38b069f8b0f142584fc18cf23f025f4c95917d219e433b8ed29f873e146014fc18cee2f9a1abc10506ad3efe1fe866b0fc50a0e0d9837f1b1e0a0c1344fa784663e9a7dec045062d3eee15983169f7303341788cd102453c362ce8f0c9f6f0fec1fe801c93df15c44f780329b9f373c11483149f6b15cc098856c9f5f0cfc7d74fa99f3219e47d44f79803a12247bc4fb38bd63b2a7d8c3fd021e0c5a7a5c7631e953ebe1fe81090629053e06c8aab029e2b627d6c48b008d3df608a8f7c9f57007449b4fa99f3219dc00c4fa7862e3c5c7c24a1387fa284a7d2c39508213e8e19c8c689f430f7c1bc4f9f82263e127cec8910ac13e6e00c801d12713e6608985988dcf19e408a86e70b313e5e1998d589f2b122c2468019008d3e4e00e80190036252a7c8c233043e16627c7c7fd0fbd393e2f48e4e9f1b3b4c1fd8e930fc53e2e127824d050e0b6a7c4c75f0fc53e1e1998ec89f0b1b143618042982b305407a8073042d3e0e63d8d6a9f031b045874f7f84660fec1874f7d8ec61d947694f7b8ffa1f6a7bccdcf0b313dde2a28bc498030ab416c45d789f21fcc2eb842d031a01e414283768baf13e4145807918020aac16c441d86a210a421582d7031a01e21dac33b19e10ece2f985d685370ed41d9807884ef17842ef815b099201e20bcc3950f3e22fc4ae896b119210446b98c3b04ee0a6c0bc841c8d630e5445f895d082230ec0de86b09eeb103c66682ee9ee70d0c1a080529ee3167c2c84d89875e36227b7c5b51bb13db6533832b15a507e635b81f90d593dae3df87bd0c4e0b22734c5eb089e39a47764e05845a38127b4c3fb1e2526363f9898c9ecf0b344844f65840e0bf27b1c77912cd3d863b08b0e9ebf0fec00d4f519ea22c2a7aec7650fb93d6e1be81b102cd3d661f8801a9eaf0e941d180789eab1f0c7a9c3b1075e01e27a8c6ff16213d3e1ef830e9e9b059c03c81b1075e09741bb4be38fba1f7c15b852500312d8e2e589e317c5154e5b18552916b2d8c45a4cd596c6335266ecb6319b920c65b1883080272d8c00942c796c60b1a164cb63059102ee5b180ba839f2d8c0e74c5196c631424c6cb631319262e5b1898a88972d8c2254def96c637ba1b0cb6306c12e365b18b8c843f2d8c10f489396c6224a1b2cb6306c930f65b18c3c80372d8c00d401996c6006200ecb630039373e5b18dce98572d8c6154d4596c6351260fcb63183d2e465b18b9097732d8c5dc48d396c6234a5e0cb6317812e2e5b18b8a80a72d8c029405596c601525dfcb63177d01e65b1807896fb2d8c5be4b5b96c62d6a1cec27b07392dbe1be837703622dba7a5c4850dd13d265b18be70032007400d80470dd13d1e5b186170c2601e27a2c18b06cd3d0e5b182c90f7e3d061478302970f2d8c00e8b86983b2d8c339867518393cfe3ee8e93062d3cf627b84f90ae50eae5b183aa9e77064c1e3430585220a3c18244bd897a1cdc6c54f398d861b144804f3796c612c425685c100a538965b1801d1c493cd6379878d16ca3cce35d8b429e63147c797c5e71806177c796c1871db13cae1fb8377056e1f8a6c7c1b91b1d3ca65b1861d0c4201e2793c6130bc93c967928b5f0f422c9a792c79f0f4a2c92791cb570f3e2d62790c75f07fa3c7e5b1801b0032007445c4f1d96c6186430d82c918a10efe5b183bf0f793c6e0c882fe83ff2d8c3f981fe9e33190c4154f1782260c5a78ac021022d3c4e3b287e29db306bc76c4f0b83723c2a788c5f3138d3c3e0ad837c9e1b120c2c84f0b83621782784c3fd07f610da783c3ef07da10da39ac63701f6162c3968a96897725744928cbc88a306d4065417b8bfa190c5d085450f3e25ac4b4896f124a21f463d8665197a329c2bf89c70f62261c228817b08f21cd425d424796c6091c0294f058a8a25fa781c6eb15453c060dc83109dff046c3494efd8b52349a77dc5c51116362a088c11102be032a77cc5a50b213bde6c58ef591162ff2779c33d061d3bc63b08aa09ddf13ac2684eed8c721a42775c5451d561eb2774cab7040229ca773c5e70bbe061c0b24ee580e618d2771cabd0e562ada770c7ad0f462a3c49e8aaa9db703644024ed98192059274ecb630fbe3a743ed4ed78dde1bac5754ed595462a7c37a8a929da72d8c00c80ba9da32a7c5958ad1139e299246ac8d515ee17cc58c451389ce179c2ef818709e218d2273c51309ce14fa767c3c50bce177c0c384f50c693b360de8d6c9d97072c44888009d9308a418749f781b20c744fb4ec583ba077c0c4805102893b060c783ca9d7f0d041bf81f104693af60db8e929827259c6668c129d770fec75b4eb98cee1d7c3ed4eb78ec21f7275ac2bd0ed53ace3af8b509d631d845a84ea996c6006c00e8019127d11a625984b509de11a2753c81d1b453a86573870116893a760da8bbe9d331d7c5874e97889212ca74acb0b0de229ea749c2bb17cd3a3608a85929d1322cc52e4be796c62f9a743c8d50f593a163b08b429c3f1c0c54147698d6a387a1ccc3950731001e11b8006829f151c0a7406b8f8a01aa002c2eb00091d9e5b1818300f118be3b3809f0ed118ae31580750c5d387e7618e1e9293) (ReplayFast.packedGroup 6 0x40ee81d8ba89eb30fcc7ac42bf86fe0afc8a8c161003541265c9821311a53fae8248fea881310243e5514f9e8e15ca8a6c5e10bbe056c2628078a297058c5d4824106f2179c7a39061032613ac31a4fbda2723ef28a4cf47179f15cc5e7856c970f00645c350618c1a41828a3cd270b31290e00e8ed314854516305856ca27b007c0b18ba901d244f43098213207944fe7cc913ea287132c00e4ee580ee3b928a0c6bd0d7e24da89fd1390b3144f62f384eb0756195632a8378a277349c2f3816322731af435f8042a26f00740b085e6a227444c11a513595ee14cc56e5133a06e2d4a898c3ab21c544be63d912d96a62a843008ad2a22340f414091109d373a6c57b512b950e2d5c59d8abd154629a41008321053944a67ab837aa24f2ab455a8aaf0a6a2ae25c6c7f31719449633986751eba0072889c2b322252ece1d78bb2a24717641208f46a2431c0c54550a3a026428a719c20d1c6541ae2cf906aa23f14943b6511d8cba198400e511b95de2a2c3848b3ea06740cc59651199672445e57487091509445640e8b5115a62cb45338aa11a0e41d46d15113855a0a4a888c3ab06ed246e2a28c5a8bbb177448d510fa06e1f22886c3af0f85442e81b8d2ca2132ba45a68f191659441e8728afea20b2d345698d831509440e132837ea203058433085e28cff027c33f426784ce1c9a87fd07d0add43f604b8099012a26ca87dc6eb156d43e6119830ea1ef227c83e50f58de22a32879cfdd162143c683e8fcd17aa02747fe50ef966e2a0c5688967153d43b619b830103de263a875cd1b15d143a63788a78a1cf427c57d50a5a14a2c52872cb570bfa2cba84fd09f1691438e18182fd069e03d232cc7eb0cb13bd677a8c78a1c336ac3d850df98f2222c2e250dd8e9a171286dcdab0f62414c5618a8f0c022aaa86cc7b120a62a3c61d8aaaa1af41a46b18523092142ae82990ab151d43560848ed2a1a71e9c5fe8e3d0f9143462e28a90a19f2ab41e98ac4a19b2f9c7698314a19714842484e33853638ca864cabd00d62a8a863c0c9008543160048ab4a1872b0455a85fd155d430655c83d315a142fe0db81af0bc520964128b049c7b38f456a50bd899a19742ef50bb9d260c5285cc5e10bca19cc5ea50b786d206840aa50b594b629e47388ac6a1672bdc5848a9b19062982858cad11b062a0a11cc36d04720daa857ca7b1622360c564508b8f46422a856cab1214a3532855c3951555275e19c89d69b2706146c950a995f62bcc62d8adca14f27ec51850a5961217f457950a3a06a2cb2804d009150142860628042a13f17f4595509da1222be24d9c0191d02006c4d9509b8e4e027c133476f81361dba84cc7b30f621e8c771501d957a3534551433f8e56378a05dc0bb04520c3c18b833f2039425e3f1908d0bbd425610682fca1271bac56a509195fe423e3758afaa11b147c5ea508b87160db2844c595018a30e21abc317061e0d5c02150878b2a421608986c9008541f62ef907d0bc9420e58a8b4918b62bba840cb0f165a41d4632507f86220c3c021822f1da541f60d98ffca0f708cc18b40bb803202ec5f38316a0f341d43e65077913e119c27a85dea0eb2aec1e98ad2a0e700640b250719a362b12837c65d0a4d41ae7b8906b0b2941b615a82af05253fce7f98b108cab0fc432a506b8cda3b4a821c1b92085414636490509b3719cc3af8d9aa0d319bc2c84b918fe62e42833ca8d1552023c5375065956a346c5565063966a2c145548adb1d9629ba830c61100f1417e0c88193060541761998300a0b72a846a68abaa0b32abc582806b1529415e3f48b90a0ab0cd4180505387160e14548505181960252827cab718f22b3a826c29b05fd412e3fd8ccea0932cb43218b0ea08f0074822c01b202d410e04e81b117aa179a820cd070f6140fe4a38c7b0f5a2d4281ec3ab060540965d490250bbd40ee00c851d1a7940e669e8936a06f2d0c3a68b4ca06b1ec4819c5fd15f940c68148b52887f13a421f8464a05f2ae43a68abca05b03a407383c3052601e24c0cd81062500060008980a0570b841c1836aa0532a840358abaa04f0024561502597aa10fc04c4ee99dd22a3a811c331131d4086336901f803a006461c501d8192045a1a5c34b05fd406e10c82929fd7304443c87cd0f0a2ba47f58b42a033007480bc019126d40565a987a715753ff60638ffca02736f45a8501193fe1eba807cac1154e2b644b38a8aa01b01d403b83c6a0172b3c1ca8a9ca0130b34567500787ee0fe400d4fe993fe2d427edcfdb1fd140166d587a71581400e3e687cb1fbe1d347f04fe99fd22d7a7afc3fd1ebd40060048fff956e2ae43758abc9ffb060c0b24ffb85c2165a07bc145028e062407b4ff996562ae45688a9f102629927fbcabd15aa2a8c597889514d13fd657f854516213fce57f8aa3190629a27bdc3eb1ef53fc60048aba9fdf15145874fed956215145574feb98b62c3a7ebcfd715f13fa63cf8b509fcf0bf4181833501e93d961a68f649fcb0d3417e4fe396be2c543218b329fb33f645854fe19656190c5864fdf96b22c443218b2e9fbb2d142398aea9fb71e7c5a94fd98c862ca27ebc5fd16513f565338b0f19062bf27e9c3b100f13f463a68107120d26ce4d989029e1f0eac7874fcf836a06bc1bf4f9b969217cc58e43b980363e6a19dc8d30772)) (q (ReplayFast.packedGroup 6 0x49045a247178fca292c3de87170bc5493e5438abd15462b54904831b05c2493a7fbca9d0e0629c2784cff715fd07863ef83fd057a0f34790875f1e123edc7af81e1003239fc50788951285483e9078542a4eb008490e85e6a4e7186446982c9051e1efa938c1850bc149be40e90b4a4db044c672526b889646cc16452699932183c5dc8bb50bbd3dde55e8b5915fe1e9c7bb51f7959e2adc54e8b4115f22ca453183d3112946f657d8a9f1656299456890c111293b7e5548af1160a2b6c59a8a6f089e2e6629980d903962e6216bcaaf152a2bdc5638edf0b8a392c43541db91a6186c30c8341171a2ee416b91bd08620fa40ed518b955a2b7c8c591c69eef2c447ef8fdd1eed21fe3f8860f19321ef416484ed23ed0ede5c687f306920edc43f88d3051e0bf2933cafd161e00dc596526595f62d248738f04a4c72d2457d8ab90f4647ec4ae895710fa3044930cb2b16962c348018037079a3302790c7df0fb63aec790525f8c86449a92ec01912053a6674c8f9289772af43d184baa4b71bbc57852598e022bc20a8caff16762bac88381511546407422780d912ba24942b252559b0e177c69386c90b323e6402150f5a4ae48d492a90f51681495e8648b58a483490459d52558dd601ac54e52539dae2ce2928cb570e9a2d7a84dcb3b0e9a2d023b7c09d0edd148e3648f2d0b3235c4291909a8e9313e43a4524f96222bfc41c8a68a49b084c180524b812a026404b8c4e94370d2450d51af808e02648d75249a41e111c7db8f2d1911491e30585b10ad921768b780e910ba3d1a922c88b1bf5490e850898ea4831bbc575523f889e2bc291ec6f515e148ee3758b56a3d300648f44ee38dde2b7a25dcaeb220e113c25d8ee2a46f48dc5a052398fda22da91bc6eb16b148d687d8abca46748cc5728b3b15f22ca47eb8fd90a6a2c2a919c7c52342468c37590e515d63f7c5d052318b3e48a2917c70914f548b62df8818910711cc4415229a452164a915c3370d9243b467286c7214148a62c88d271e59405e3ef83fd1ebe3edc80b522787de411a912c6151315488e3ed92230fbd46ce39f91b28fc348143f052239e623ad2796c5df1e5a179a8a2c2e722893bae2fe8eea98eb31d45505221958e2a4468e8a5681af0b3406b521f94f229fc5388a7513ee294290ec51f09a1486e59681cb14cd4866108905ca42f18548e947e78c1e1f9c4c55215965e2bfc56a8aa313ee29a2909cd550f8548461fd87e2a41f027401084cb02ca179a06bd18f082a035c54d520d851a061403c5173a2e615b2905c8d30f72460a038c2c500e1482656a83831545481e3868a849c9f0cd408b459785c231ec454905b1c9e165a63acc7515a5481604e809b0ed5480e3f78ccaa4031fbc45b4f318a463cc2478c0c911e2179c27585e0a3b742b454b4eb38fb63acc3ef82bd23b547fe0d581b5028d47f68278ee38f5a1ec4771872b070a2b52826d1e30f59102e00c801b0816240a1a2c345209947ee5a28b371572439c39587a30f5947e61f683ef1d5147de27c85de9ef73dec3f151f587f2452c04a51f395f6427c8bf51f1928e476663d91d8a3df06141e351ed89d6179a8b2c7a322c947ae2f0857303623ff28f4c01b003a240a8f3d1e115c9479601084d0a3c740cc5a851e1966e2be448d8b0aa3bf0ff4627d073003a313a8eed14309a1476e1fe8ea8a3b3404c8199040a3af0e0c18f82e1109947563648096a3a717847fe857292f7058c4bd8d4ea29f01cc8a751d195de454c8be47e187de19d43f051cf962a42945648c79156125264a4872ca39b18543e087bd075a0b2427b84ed20fa15ca8e5cb7d0c3647265ad87c0a38f15148dd51c38ade470c2b64829905223328e2c5ab0add470e2d58fcca383097c6a751bf8c323d4c3df51bd91a61ed416b8428a3771e9c71b91b98f4e37c28dbc5b70ad946d61ea8cbaa36718643de4f0f96fa1f0a38fc15b0e3e3c3a8d8c4c1098a12521a5c7c3069603ac5be51af8a7e12ba78ecf1d077d46b68c28f46a3571bac59751a98b2211fc19c89eb1c2243f286ecb5715b2437456051a78312062c17f51a594aa295c63c8a6ca3471bac57f51a18dd62c428cfcfcd22dd34462db8d10a33b0ad41bc519b85c220e28ccc25b06ed465e00e81e0a32b34f44a15193829640aa8c8c9eb13ad463e1c1831f081d463655a82e11535462e56f864315c546265478bfd152115e67ab8578a30f08a45f35185875242528c1c20d1c75460604c84d0a2ff2ae463c8ad0a2fb2ab463c8ac488a3452c22880189e1f3c3c03c517b82c245e612091589943058c8a58c8706fe239e3388263003114de0348b8311ce2db429b8ca0a2ef3d5c1ef8578a28b0ba41ae40a9814e02a420a4e25803238927e9c5791b123f4a70ac2c90f8537260ad915c8af30de41bb815b04be01e21cdc39b1b9114362d7914488f70a0470a443b8a1a15e421d847aa2eb06040ec51738ae616dc2d55171822611fc023516f81d215ca868d0d1151d45b633085e0a2d7181c3028c66a2d303f41ae4b678b6e2d9a8b3c105008521468ac8f4710a1453e078914ea2cb0e2c1708368865b0c8c1968a52a2c72aec1c58aa0a2c32d4c8afd0370f9545767ab8fa0a2b73d1c1ec51599e8e17827f3c07304820ea40b18fe6a2a7454c577515789a234f28aac15b0795454e56e85fd15c5) (ReplayFast.packedGroup 6 0x1aec8298afd15420b845a9806b206e0d042e2879912d616fc711c89d0776299a4e5c5bf1c4125de06887eb02a21e543c986590fb60af41fe85bf0632272c4bb8e9893973c8455d497787fa1f6c35d90531d6a146428f8afd14ce25dc2f4919b154125de35991750bc503460688151120f1aec5a847af8dea2bba165c38305c215140e580d9063a22541dd897707a20f3c44c88a1198621e433288bd1a46105c5b682cb1d4903460a880d115f6439c5958ad1161a45fc4ae8961124a199465380cd0f5e2b9c5a285330d32072c5328907069e493417f83c7030a388a483cb2b15a22c348bf89610cca1a640e58a6512ba249465380cd12ae2fe455c87a3153e0d0c35e86bf120e041418880cb079a464a068c0d1139643a63fd8c4293971ebc0a880d1066e1e642e186bb1396388c7fe905505fe084c8f740d18f5e034455686f5157903460a88e6f0f46054487485fd21b2257435d8b0f01a22a8291dc6f515d143d637a8adca1d31ebc7ebcadd0dea2bfa78dc7fb19fd269628185ed14a912ee8c69053134a27b45188acd153612ec59a4eeb95ee2bcc5638b05152a296c1e9886b90d6392c63247af9dd61eba781c34f1ad11ebe3d78aaf1556430c55a8a8f0bda29544e788b3124a1e1c4ae90d88f5f05447758ea10bda1aec82990a312ba249444e91e31542414c17087af14cd3bae19b8d691dc748347114ea19ab6054271cc1e10fb5388e71c85e09397027490287e3036217842f384eb0d7a13423d7cc6107762b2212ac3551ad1054676a815107920952358c7f70b7e388a12ac151213a095459b8b3b0d6216ec94d46b1966e05447718ab7159e0e143d18b3702a21e7418c8c43068243d44e58a9d15021964170808f079a227435842559ffe09547508ed704ab09540a885bb191509560a885bb0f46427477589ad13ea28e45a28ad114ca1cac1c287af12ba255c44e8c111e061fac5a590c10b8a40dc12a8a9f183248aa12ac38505c20952781c79d199e0d048774eeb82a216ec3c98ee38fd643d43cc4edb88d614a425644bb87a60952042c273010a0daa0a8c151247212ea6c1caf9152a2bfc4ed8a7894572d5c56c8b33158228ac1c182e10632072c06c82f119860d0445e8d83151512ee25d8ed5967e290e91d8b488977290c19b8a430f3212ec59b8b3b1daa170494d4ed59fae413c4b0866512ba24945948acf15f22cec53181cb0d3214cc572920d1a3e2c2c76d8ca689773bac3cc8ed50b5a170484885fd09762ae45a28b0d15ce1e8c78244bb9dc61bac25d4edb8bc203347728f3b05fd3b565219289241a38e62f38ee509d63cec78d86349487290c8748ed51e063b3c2898a4f1c72298c55b8acf16524a0454e4e39a1d23c0c76a83191c722ad4597918d153629843958eda9c7338e493dc5a922fb3dcc25b50e986322ae45a28b37153e45f44ed835515053c0e5cf8ed5063217f47818ab716162a7482982e11072272a781ced5068617f418c8f0315562a445648a5720a6466a781cf030bfa0e5484c895d124a273c52a87a305c23a2276acaf9068243a2521ca431a3e48a42d68ed522fb2ae457d8b2b15a22a7c9408a649dab290c68f92290b5a4a445cf8e399c722adc5678a9d2502298a71cc5fd1c722574377917c9c7317f44928ed51c72273c53486f514b1290e5cf8a4315722d1457d8b3715a22a7c58687a305c222cc9328a651ad22b9a521ca430f0e1e8c5578ab715562a3c37788b3155a35a452a4a43a522290c91a82e1228f2a8c6e0c6eb1539290e2fe90d912ba20f42a28b0b152e3b8c6b48e8888db16a452181b1036a451c2f3415182a2370487a846d24f543d619b834121e905468fd815124c31fec3ca51fb96523bae8d58b2a9b830d241a8900082a305445a48afb166e439c6d58b450e5647ec4ae892510fa255c60889610cca498454f8ab905c23bac1c5889d169628e44fa89ad02fe07541298a6501b20a5c17a8b6d040607ec6e04eeb9dd62c32930cdab168a49843cc85a925271c04573415182a24a52291cb5f162a3f8c8e341518a46054494951a98dd62d020a8c577200246a40a8929d8dd64a6e37a8ae4a35316a42c9859123520454241847f07ce26ca949d2351b564a4c5828b5916822c5c554872b05c23baa949d2331ad24a442fe9235253246843758643154629a480e868902362572291c52325264a5691d8b3e8a471e642d4925324aa1e642d48ee50e92148c275863505363c6a949cdab246e4a44949929923421bac94a8643136a29040bd9003221e0f346c386c90622178406490fca53317f484d8b0b14c63f6494bca17147d4a5691b92911b5646843758643136a29040bd9003221e0f3491586c90d8e0c448508f2d09d60d12949d2371ad248ca948d1a315f111b618c90e7149e11b212ac31d01b209540bc527ba1ce49ea947c545251b2ff4945d1b912d1483694382ff0602403490652898bc24a1c18082ff21da08348f7525ba4b62d02943c0c7030603d2942c5ad1c4114be2978b848f131e245d7cbaf05fd4a0e1ae857ea5030b84459527f97ae273a71ccac51c72295a744d0d912ba20f42a28e89159111b655c8b4916962cac56890c114ca45fc39b846ca4fb2ac45578ab5155629543218502a4f72ae45a48b4b1fc23bd456852798dfa2a024c5c7e5131549de5588af316122b2444a8a5ca483)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c5a58b5904e31aec8d4425383c2034425d87f104e220c41298a2786aa0d3c7f8483184e2034425d87f103c20d0c3cc85c116a62d0c587901515fa1514884427184e228ac41885e10bbe289c0649138944f164c77e8598906328ac13880d109761fc44188a27157520c619b87990bc2177c94384e706020bfc10886d7059246c44184a27944e034425d87f10fe6364456483d302a1364625d80d10fe61fc451381e1202a3bac80a9075200625a42a291b91541289e0f08a2b04e2034425d87f10fe6289c19b86bf0bc21af49438939060203241088ce4985f1edc6c882c8945728ac13883370bc2177c94384470d9607bc1804a2b83c2034425d87f10fe609c47f883410bc2177c68287e700e630ba3f3c4650f8606141e0446589da1d1a138c0d1097609c42328717869e1ee4469920b0f320bf417f820902623392232c271097603443da87b911a618643f8871704261b6c35e8fe505fa0c0c23280530f224a1c2f384e717aa146c25a471784e212ec06887b90c360cdc17f8d0501e909c625d80d10f6a234c30c87f103c209c438b85ed0fce00246478ab88e2f09c425d80d10f6a234c2f487f10fe607845158717041e002455c8abd1c471bdc5394da98b52164c8b88590945740545139037145649f45138a2b1dd60b84004820f0db6112450f8da90a8a2b22513cb0513162b0a138c5e901a212ec3f881e1202a09c452783430f321704550846d206e148c57e918b178e151451390fb1571289e17091bb1b52113c7ec4523957a0b847bb446d88da2d62138c0d109761fc40f08ff103c2034425d87f10fe647dc2f483410f3209c42bb85a90a462aec81b82d715a62a8417083830b8a388c4b5427184e24054775898b206e289c515ca971536294c54890d10c86351a513c2e115a6287e1e985c5190205424e0cad5132f0f4c784498b962e27045048a4d14de2aa456d8b3505962d623f3c355041e1b6c35e8d6908c91c5e36d86bd17d616a42c985910906287a25dc1e101a212ec621879506823fc2291cedf16b112ee307887f19321ef4148926924e20f02236cb410dd62d2a138caaf156a2ac47f68aab15862a3c52a86431d95078606887e50f2a0cdc0688a4b0fca1f7c15e8815080a0ff40f08e390ebe183c64c8019176e1c5a0f0c0d10fca1f7c52583fd177e1e547b98405102a1e4c23683cd0fce3ad42e18519096211240f0844b13160e042f4815104e22abc55a8fed15562a3c52a8801132e368a138c7e50f2a0c6457e8aa105c209c20f0ca4b0a3e177c30d920e82a349dc54b40d181a205440f085a50b26044c89c41e18a460cf4291833703c111b63ed92230fbe3ae43b0846c83c3148c0688a27097607843c8922889772c0c5158aa683c3078406881510f2616b435d84ba83c303443c985ad0fb6078491144bb89762bf2513c0d102a216a42c9859109061aec50fc8f122711d6e50f8b048a471d6c5a180d102a21e5451385230f3216b468f8055191e108e1088e3b08460942647cc8f193f1bf437a8a86991f2bac37b8a76944f03443cc85ad1dc6148e3ad8b5101a205442918c5d1a3e1d6c3cc85ad1d422cb455d85fd1b5601545a98aa1206e416c1c582e112ba255c44e8c1114ce036417a81f700d61f2c12683cd044e1af48c844bb944e2ad425d8a60944f287c2fe90db222a258a50fcadb15522d7c5618b35250229ba291c0d11a3e148c4e1cb490f5f1ebc5ab452381a23a843cc85ad0eb62aec550905321460b844ae8523113a07523adc6bb02a1148e55082e114ce22cc56941d5959a0eec53040d181a2075429187f718b1148e0a881d501a20d2435f8c5d0eb62d245998b5f1fc6494480287c912d621f473e80fb180a148c644475b82a2397c0a880d103aa25243ad495596562cbc37a8ae292930d246ad8c5d0d7640dc59685451b5617f451f896b12d2249441e8c7b0f120e0487048a5965e441c7ef929714d11d6e0a880d103aa0d2462e8e488a47339421dc419042238ea197c551191d0a5e1c685fd0c86100c4aa894883ab034460287ed0fee07545608b4916062a9c0f1d2510a4507560688c050fda0cf43cc87f708021e346d58a1f161a2bcc8528ab1162228a44f28b09152e42b458b82e107161d344ae895712c2001c492889d12523044332900302fe1f240ea82970eb620dc26c88a5119e078c08c85ed065e2b7c64f85330a0e1a620f1c9e5133a2bcc2e18a5d092e036440082f50876270c0f186de943f034460287ed1b561fdc75285ed143e2a7c54a8a9b15522a8c54985451e31287e0688151180a1fdc3f68ea50bda392450f8ab52186497c55e4a1f944e439c5958b451fc2287c5734a27944e1aec2a28dab2211289e5138aae9d4b034460287ed0fee3a9454a8a9b1552294c28885fd0c864a5a752c0d1180a1fb46d587f71d4a2ae45578ab521863fb45618abd14aa190c400874d10813a960688151180a1fb43fb8a270d76299c819881b90363532513c38b1b562bec57b8b0515fe190c3a687c912d231ec4bbc6bb206909c61388a6681a30344513897716922b645818ac101a22a9c17083831b8e29b41dd889918223a9486e8b5e9d4b1fac759497781a225dc513c3371886371c3cc920d144d25de0a889771d331aec55d497792ee034474c8ad115aa2a4456d806b06821e642dd86f515893a664bb815101a2) (q (ReplayFast.packedGroup 6 0xb8413881e316961e9c8dc883d107e245c4b4895d184a036c216909f04fa2d22216c1ff16850d8e1f68e850fb909c65868afb0a8a2ae431b8ad103c64a345a541e3961a19d43398afb16562ae42a284a116921f947408ebb168500a616b863705d600a421681e315622c5c58887a70e9a1f244b48c7b23b62c545c88bc683c710b431b878b03c609c41a98363157a430c6b4912684e32b0c52a827106c707fc55d4271956a1514861849d06c5078e3c5842d0c6e301c2a281e304e22cbc7bb8b348f1710b431b8aaf15fe2bdc58287a70e9a1f244b48c7b0f161e9c9488b03071625da3c5c1ff15f910b633a8673085a3c7c3f683ed0fba1d8455d442d8ce619d43d7842d06a63172367c3ed1d6d10b63f686750ce618dc3c581ff171e36fc216876b0d9d10b65c681ff17221fb41f687dd056210b45dc855309da228e2f28d05176d1e2e17087ed0f162c2458a90a51f2629741c583ed01b2353434487dd12ba06f4158889d1bce10ba3c5c7ed0f163aa48fc8eb10fb91e2e2a282e107161e8c47e878b11ee228c39680fb04e229848cb808f0c1229fa3d7c7ed03aa0fb43ee876115f90d8e40088e9182221e419e8c6506c61cb2138c5450941075600c801d20a100a616b863703aa00a45588fed157a1ebc1388ac3068648d46b486bb155a4054415427184e22b023d7cab5155e18dc5558abd03aa2b047f68a551d9617a41388e230cfe0d043d78f1f07fe14742f2898b802e0c423d7c1b9036e0c42138c6730cea1f9478f8ebb157500a616b8d990c6e0bac01480090f5e24c41388adf0dea2c42138c54511422d641388b52926317040288dcd0d0606dc0d68d6c91434a2c86947af85d6262c4e0874d143d00a616b81d5005217b43d788398fca10120a8c019003a006c498402985ae075433a86731b320b8431b8eeb0fca0544225838100522c245648a5d03960c741dd8cc319fe22f485740298fca436c2a281510fca0b8467f8f6121a20c741dd88390052226445085e910f219943de86b5214e1ce41658b2c9ec30bac92785e90f7a1ce45a641518fca0bac85181511f260f347b087dca1471f9485190db9cfe3aec56950a38fca33fc85186eb13e22ca44d48a350596298a868ca0f215b3aec53350a396763e363788a869dd72ccc56c89bd14922c545ab8a05059629b26ccc2eb15fe366458287a71f1a3baa845c5ed15b936660ea8b030c6e1f946cc8ced21e9414600d89429b331f94563838315ee296c0e58cff216a40844608af90cca1a4c2f48d990f7941062e18796a0432b1c1c18a79216a33344b3500595b22c549478b5ea0072c2c9178ade9f4f226443c891a934b1bc454241d583aa2ac455787ab21862ad431b8aab157a269489341d58f5618dc6af81d51f4e2c4485290ad161225843328d1b1ff717b456f4fa78f460b843d58545106a23f44ab88f7123617b48e84f8d8bda43d2744c4f30a7d07563d182e10f560bac0ea8545214a3a2458441d585d6414c3d182e1106a128444c81d48bff0a3436d40db81b617fc2b04f778e9a46ea7a6c6f516a90f762a383dc9e871f14800438f871a0e3a797c7c520053c8608a8f8c83b7183c0ed4169803e05a268bc7a51a2d3c6600f926c9e1319c48104efd87f63e9a141c1b90505175e2eb8bf68a6f1b1c82843b38a8e0eca13ec9fb04f90bce18e82f287bb00ac1ee452393f614da196c0a70a4505de4fd817681af0cb406b438f8f460e3a38fc71f00f111460b184509cd31514734410b863a042a211c3310845076e3f981da9ddb01048d74dbd9b7a41020b4cf4d02d13b8e2d88a3a905b11e441649b38c2a45ca3ddc01d13650a0e04d82828baf1eec2eb4edf80ee3d0a638c5ff18e1001e1758006881700742054eb580ee4442759c56b21e10ece3d083b29d5717ac7764ea58cde3cba402c2e11009224e11988929c7319ac9014a398dba44ca515c2e121151c5e3d18ffa843f08cc10f468d8c2a15b224ec7c5200906a60d4849c8aa70a442a944a185c217f43d184a085af034404882d68c8b384411383fb1f15148e0e1868d250512ee32281c30d250d2e1ea87590fa10b5e0688b4e84a702e411c41e19d564362068c0d104a612ec1a581e10d760b5c78e922b2416495216bc5a90b261e6479688b509ce0f1425b41e181a2094c25d834b03c207fc29192290d7616b48fb871710620b5c3808aac85af1c5c068825309760d2c29192290b5a07fc8de80d104a607fc25d81e10696148c91485ad0e2e20c435d91f70aee1d3416b870110ff433c5718ac51526225452c471783c2034412984bb0696148c35d81ff245216b48fb8b591dbe17a492a4523897616a42c987991e5a139c35d83c524f512ee0ff87f10c1e21fc64c87bd1a2a2df40c2818b0f26178c35985bb099a03ca1a5c0d104a6078425d8a2b0d76148c78e8a390e2e48ac1a582c90992177a51cc25303c212ec51586bb1472148e2918e3915ce3a863808b369c732f1c3a68ed715f23f6454e854523762ada291c523154536461a08bdc945728ac7818a2b1473034412986bb1e3a0cdc915920b0bc2177c94384c905920bfa515c2530d7607845158255200128ae25d81e101a2094c0ff883114562ae44d689f514722bec5958ad1161a2a7c1658a64945720c437591f6943f1e9c1708a1f159a2b2432191c69063270455e44bb83c2) (ReplayFast.packedGroup 6 0x1e7c196849d132228740bd8c650f0606942d189188a970c4475f8316893b15143cf832d105a26444ec8a1d02f6319451f82a700bd100e1a18d6915dd0cb632185fd0a8a1e7c61d895d12ae2584492887d03a230443328403172a0d2c348832d0d2511462f68af0885b026c0b085e10bce13ac6d08ee50c6a0df40c88451085a13440118268885b133c1328094810b0f24068865f0c6e02145588ab9151e2abc5618fff0a96127455e874d0f9225ac43e891b155a03ce19b83b6810b03cc042842d1e65152e3f8926a885b10b4068863721a625ac43e8337076e3f5c21d891b1cbd10ee35d8ae8885b034432f8e48876f16ec3cc408581e60214568842d076e2d22216cb3701a2197c5a586371dee1cac5a2408581e602141dbc7f10c1e1f041648bb5077e034433088a2810b02141b1d1a116150216068865f010a0a5e3d187a716bd021694880d10cba198431b8297252a434c4b48c7b12d621f40428345a1262b3a042c3370f760e148088085057225345e8429781a2197c91b40f381a2197c55486610cba10dc14a8a97153e18dc54a8545142a26248c4896b10fa246c54985ed14a61e9c43e883d0afe36748a24035806a3a2c01a8b64810b3e1c18885c70d8e490a01ac08501e6034401a8b0d153e0edc5a482971696252493142978ce619d43f683631d0100d614b83b7006a0d145588ac11586252491a4345876e00d40688637068a2ccc5af8b5724a21e9c3e4896b10fa39f407d8c890dd62cfc37b8c4308762a2a1a2c34523421a2a1a2c345129239221a2cd5f0f460edc068863723f648dc9198345126248ac8878fe924890d166af83b723f648dc3d180d11b5a19fc1a492990dd626d452088a502f640dc797922b0d920f3464486c7036e3b4c85080171b0214741a285e5176213e4393435d8dee2a2a01ac0d10ce619d43f6834907d605ac01a90cc852f10040688637151e2a5c54d8aa306ba2aa43d3874d0f9225ac4b4896f18f6199414b81ff0fe633fc818429790fa249454a8aa7052e17f477f435d81a219cc33a87ed1e0e10dc77887dc83c31f941df40f381a218dc04280f316562bec5868ab915a22a7c0f0867f1696344c5fe896b10fa330401b41e195f62cac5688ab901a218dc5868a9f06ba2d243f28f1d168503ce0688637010a03cc5588a8f1fda2abc55a8abd03c219fc5618d130e9a322407d803710fa25ac37587c9156e1aec80a41e181a218dc33986751e3e0fec7c3816b19120aec07d87dd0b021f9447b8ac1218631ec2a48dbc81e7034404280f303c219fc689842d152e2c4464486f50dee310c56f8a7b0c0a1fea216c0d103c219fc689842d00120cdc0b58c89046a007c1858c0d026304c43cc442d83c2034433f8d13085a18dc2a58c8901f6181c59a8acd1be62ff2303c0fb0a8a18dc2c0887d12d6434c56d835d16be48f4302c1b70cfe3b4c28e8ca91262482c00b85e48a9719fc68983410c6e2aa454d918912d621f47178036885b2a8c56a8b2f16b232243d383d318ca03ec2d1896a83c303440f08e0b0ce619d43f284371d762a820f0c0d10cea19cc0f08aa71d520fec7c3854916a1078606886370ce619d40f08a9716122b248528f931622473c1c283fb12c2258c7c38665103a29ec68d82cd15be256c2f68a5c83c3034433a86730c6e0784216919707f63e1c59685498d7648aa216c3370a8a1e8c2fe835d1cfe0fec64480fb0b0223dc20fcc1b18f623f4679878886bb17f42a287a318f225744b0892510fa20f43328c9b1372329c35a81cd05d20b9c62a86930ffe072c42180dc83c315143d18989142a2a6c548843720a617f414a87b103c225744b082e905ce21f4332857f09760d7216bcd331a3507560e5850e81e703440428a9501e619fc57f86f515ba344c8d18af9066e17b40b58c890d7e062e11a82111b0103ce6ae80d10cea19cc0ea86cd15fa0fec7c3922a810b00a47458b6500530b5c014865f0c6e021457d8b0d15722d2c2a291b912d203cc0c5842d1691062e3fb8afb161a151455c8b4b0f4e0b8441a889907161ac453280d919b20bc2079cbfd15a102160428e992469021616b80290cbe197431b82e1010a183c3f887bd0f8203cc0ff8bb9202a13cc57e854b0b761adc20f879681e71fc430787bd0f820a441c082e105d634541e0818b0c0a005407986b70b7e181c2a487a715e23e9c138460785c22c5c5648b1114ba1d341dd8c470f9d18165638b0515fe1e9c1e9874d0fa625c440e8c3119fe29e22a5cb0f0a8a20fc437836992362ba2042c2e105ae00a432f863705d6021413e8369162a2d7c2a287a7107e21bc48d82d115dd0da617586610cba197c31b808504fa1e8c3fb86370d620da41a8879d0d4616ec02a85491f260b542178cdb049d15261708545178a11cc7ee8f7715e10da63d1838b05c20bac03588250ef2419a13ec7f703c731f482c408585c21a1c2e5808503c628a458b899d13ca2b2458a87a71dea0f4c1c186050c0e2ff44b58969113a20f463d88a90a9615242ad827306d20bd441781e5100d09c656d83bb14dd078e2a282e1200a0e2c3d1883f106a23f4437889912d2246c0f188a115b60eec2f68a6e83c72b145fe8af0810b0b845638a2513322c1458183830f4e3bd41e98ef717fa138c4b48c7b11520212014c2d70c6e00a44fa8b2b15f626b45868ab90a8a))) (q (q (ReplayFast.packedGroup 6 0x2584492887d0cca2e5435a8037097627ec67d423f8f1a00d40bd800f00d2494205ec74d1c9101a622586bb1471003e0bd809302f6003c737404f86fe0904134400f801e013c53886f71545013e0078c9f0f1a00d40bd804f0896003c05e895d0f0208fc1ca85fd0f621e1c45980690dee168a11fc35d16ad01a63ff8a50809f05ec731800f193e1e0400780bd009e25ac4ae823f00d228fc1ae829880d32d7c0348a6e853328fc5ab423f88a228fc201423d872a39c2027c00f017a25ac3c68035009e246445f86f7151a1ffc4c289cd14a2190c1c9422395261bd4551400f801e398c0bd400f82f6003c37a8066833b127c348404f96b23f7c3e8834b1699003e3c080bd12ba246445f817b0f1a00d4027823f08963abc00788f310be2284034c5fd11661e1c61d400f9d5e112c11b86cd001e18dc63085e907ea0d0472a8ba91c221af4022400f801e29a453685fd127a1df4348404f817a246445f878102f61e3401a843b1d5e072c18e80d9046e1514366878d00d223a4479887910be1ad469189f7033a04a407d80a5009e20844138837125a1c4c162841501fb0f343bf406998c217a411b86cd001e18dc3218ba90d7e1af449c400f98c217ec641854501b6326c0e5831d01b208f44fd803b01fa01a40948829001e205c0e6406990ae21546618879039a114c70088cd05c623e4034400f809e20a44108823001e11dc43b8b830dbe0e4414c8222887705ec2f6843a88bf0954575423f84aa10ea05ec17b012621f43c0854502f61e3401a823f0e6a117c54d8aa90c8600dc62d857f01f62a4c23586f714e202f41a08cff189a0c443fd8229044e1af41f988a31239117e5cf823f0dea1bdc3c0873510fa2164492854502f61b3422f8a8d0c8615fc23b87ff107e036418e81cb18c2320c09485fb1051117e3c0854510fa08fc37a873502f6148c2288643006e15fc07d846b087602f61aa80510b8235b405e84b51d8a117c04e853e8a471e0411f86f50dee1cd4494887d10b224940bd86cd0f1a00d478d88a501b20c740e58c6113ee320c09485fb01f620a423b8522914b29bc01b834101f60c4435e86bf07e20fcc48888a3a076058c30d80f9019520fe37b8a509053013c41484528e6b08fc43e878102f61e3401a844b107e1bdc53883f506820c443cc91390e6a452a41fc78d006a05ec225823f10b21e0441f86f70dea2a2c577825511432ccc53689f701f60fd43bf483f847e05ec3c08e6f0f1a00d449289cf0dee20fc64785ed14a120fe225887d07ea0d0418880fb22721cb431b914a8fff17b453b478b820a44e211fcaa30f16228c597817b0f0220fc37e88a10a8a21f435a892519360c6c44e88590d9a29a47f992151fbe03640e58c6101fa07342fd84530252231c11f87ff05c63472451c78b0f0205ec11b883f965e21f42a2883f10fa24942a286cd0f1a29a47f98fdf18c2316c0e685fb0e26114c465892c8a47148c36f478b8f0205ec3c6803508962a8c3c58b57165e249455189cf14d222862f68c8e8f1721f42a2878b06aa09547ee8583113303ec6e2486f99ae294a41fcfdf18b6127241ec67507f21f7a3c5cb57165e24944e78a688f131bdc53c47819ab605ea1c9c31d03961a5c3c08417082a0e441c983d72369112e3f2844b05e746cc7a9417b88161e240bd878d006a42741798b41166e2b3c5948fd921362cec3c5882d8dee2a023c5c82d12d61f4459c83cd068236247e98e110d8e0c4418788d30992240c85f878a905b2c2c6388545146a27c44d48b3710fa479c01b857f01f611e41a08799062217041e68a630fa20c740e585031b3a25c42fd82a5103a1052179c2f3100f424c56847d3838e1a4a179c2f30f5f468458642f3a13a1e2417987d31c3e1c045958b4b0c861e3401a8ae71686095453287af0a051f4e37582f28f5f17a411e80fb0682313436383110572089c02283f3207508f64fb823d0e59148e10e8c4c85e72d141798f8c86970f346c48fd30d8e234c26486c91a7a0092179c789213a2cbc7ef8c71168a0bcc45f891912d62d3476b87891fbe2d145ac834b13fa26d4597817b0f1a00d424b87af0fa21d5c12a8a690396368c26e83910a451ebe1e683410f3236247e98311061e170446984c9217e045c3c5c22920750bce11b8a4113fa26d42a2887d18b62bac179825514d11e260bd878d006a1f9430391cb167205ec3c680350fca181c8e5878885e7249442c889d05e51e263a48b4c8f071f9467f47498dd62d0a303d1bf0f7905ee0bd840ba28e2a7a0bdc78d006a0d64205817b1da9102e3c6803508162d4419683751d520fe435b440b8f1a00d42058b39065a181c35b91e906eb0dd40b188e08d6f058488186048c0f0fdc80383f9003a4972205d09d0f1a00d42058b0d16562b448738b45072a1cac3d9895d124a26e4768844f0bda2b9a205c6eb0815181604d86750d6e47d2205cb11165e2b5487283950c0a25743d98b4d065a181c3a4840b04c622c41ba4749813619d40b0914b2206009435bc4cf226d181e1fb83f90815181649289b9139e113c2d1ca69093b17b457543758d8e4752196c673134213343af8b790bce3b943a483750e4d05ee8fd87fb08da1e7c84e85fd02f62cdc5678fd9213634b4300417b8bfa1e7c0bd8b0d1fc22b445a2850324ca29945738da51c3d05ee37591a10bfa) (ReplayFast.packedGroup 6 0x5ec00788210b52376406886bb245620a43be8823106247dc2698826905300245554827952a408455744d3801e20842d4817b01a21df46ec88230d7648ac41891f70dd6134a411c5a9021a0d0c2ca83131e3211fc1178044904305ec00786bb0b1a48ac2ac91f700122ab43848a728b1b003c0bd80d10ce219b41a08dd90b16461c18944d3a182299454f8895157105ee00784d30b1a16a40bd84768e6b25bc3328b2d0e6a2bf240bcc8f0fff2d14541870f15cd1cd65a68b510bfa43aa0bdc00f0b1a16b40bd87fb09a61af435f893702c6044c0658cff19ca0cdc39a819101f11f862f38eef0bc116360bd87fb0f250b7e4b786650f6505ee269817b001e341416f85a90c5e16345ee47b395a62cb490d8db30d2d186e596921b1b661a622c6c3410d6a163430d877f8cda19c42c58be7189916362d4858d1ae2111462682270131186e1a086b50b5a16a402a8599022a3b4c30d84470132089c7c5461b8bbe149c30c854085bf186c0bd84d30c5e003c6ec82df0efa0fc43bf858f00a611a488c4781934a2d0a3bfcc3703e60c5a234c4b3088211a216fc591088a30e40f981f50efe120c7ac82bf06ee0a2416f477f8b2618143c987990f720c241bb477d8cda19c400d8f088d6b0fc4764461b801e168c942800e89f71f0c27d8f5282f71ad435f86bd02f6134c00785ad0b5224dc39a86190c36234c5f58f53039e353c14086da8e6b058c5d48d3d0cda162c26880cb00ea03e238fc61b11a62fac0e7820f0db51ad635f86bd02f6134c0078c3902c61ad43368671003237640b185a302260fc40658379031e03e2389ccd113ed1ad62c8859311e2146c2f344d38d76003c26987ab0d8e1b2487e8ca102c6321c347c3f107e61eea302c5911a4e177a2fdc2b1049d134e35d800f09a63b522d1ca4f021a0d0c73b866d1eb23392269c5790b46058c2698c8706fa239c4bd45a38d921b1c61c804500861e441894579a396181a269c7b91ea6132469e446d86821b1c36482ed13d6058c08983f3190e100e66d831285db010c0228312801f003c176839d8f5e2c2a176c00f1cbd09be13787b083372d0484d8a3e801f003c3c6803503360bb43f683e50fbe1f843ee86731d26100a1ccc5c115d10cee20e85d685db0bb40cd833b1fd22d0c8fd909d0c0a3f6c2fe87ad12ae30442fd92368677003c3c680350fe639e45c688d305160cea0cdc2ed001e1e3401a81ff03361fb419683750b45066e176800f03fe4274302878d006a47ec200835907be0cf4678857901f6134c23685fd0f3e190c01b88f710fa306c63d891912d624d464d8dfb0f62429c3498a3f18ca0e740cd82a70731181676a82ed801e0bb41a48c5d0d762bf40078b910f1a00d4176834907420bfc35d8b511fb6033459685fd194e23a46088b530bf7190c88745a3907a0a62176c00f05da126e3f68c0488070cf472a42ed8d762bf40078b910d762cb47ed8b53206e190c3e4896b12d2249463d8b510bfa40d45508ca705da3202007c00f08062c3a229c2111fc90c2e58686bb06c5003e201800f15f90b163d9821792c62074098cad324364412007c49b0f1a00d40078217066e0fd472a8c89058a07ac185813113a50b16007878d006a085c1fa8c8901f60cdc72a849b08060b14229898f046a033415d8b9b0c6e478c5d1449b842e003c3c68035069a126c291c3f51c21126e0078403058a126c10b44e99752453449b449b8f1a00d41fa8f87093609a41408fe689371e3401a83f519120dfc00b825508ef490422ccb390e022ba2229c3ad0fca1efc3e08d5511a649cc1428d4f21c5085e20182c5001e085c8fd909d1fb610545a98fe9206e190c3e4896918f637ec59f912116ad085e10b800f0f1a00d41d683370159085e162800f0f1a00d410b87fb082a0cdc672898f0afa360400b847b08a30bec1be44158ff632a210bc2c5080611443c68035001e34141d6841502b6438c57e8217051e2e4c2f4833719ca43b407d80cd194e23a45a9887924cd114620182c50d961e3401a800f075a0d347f282ff041a234c32a914d250e18dc33f89311b4e2d4c67e9037079a1f444b5887d23ce2bf42a2857f1fba1bac94944158caa0df403b807308f644c2209c3f3021e3222201c2c50f1a00d4007840306ea104c19684150877181414c441586ea006c80386b688271f9478e4403858a1e3401a800f0d8e1b241cf87fb195248aa1cfc3ad073e47044db439f91a62e4c39d871e858b1e3401a800f058a1aec19b83f51caa322435e86bf227242840b18eb511560dfa1c9c3ab00f2056c32a43918756337417f8213250e19521aec4e908b213d48ca434b883e25a2162c78d006a003c0bd90e883870d3c1d58cdd05fe084c075807882f71aec1d683370d7e0bf482481cf02b608ea007c00f1cbe05ea007c17b001e3cca05ec2e31c0101a62f4840f082a0e04347839f0f85003e0bd8e6f02f6024c3c6803502f6003c034874b0f0202f448381c3173619cc33a829906ea2d3214ccbe71da634020e1c78d006a398c2fe8545053224944e78b95038602ac05387710935070e14c887d0d6a1d3c3a8874b038608fc2c041c3872a33ec0e184bb034a245c48f8c7b103a104c49e42998e9624644ae893d0ee61a4411fc637173502f63c0817b001e02f411f8b590eae1d6428886430bfa1514300850312ba)) (q (ReplayFast.packedGroup 6 0x184600e801b10ed18360f8816a8c0b027c04e91430bbd15e60148ba9020d11fe3cc84a7049d0bce1a08d5881a3401c80c4029801e00a432f82f301a10e461fc83f705310bce1fa8658857f147c2f381630d1d0aae04281ef9da61a9a042c3410d6900a600780290b4a318c00780290cb603442d28085183207ba042c00f0052196c068817b0b4a164c77c80850556120c23f83910c5e341402381f503e63f3c76983f1057e0ddc1bf828922a90aae00780290cb603440bd80850b4a18142f482ab1fb615e41e68b5105e618322bcc029001e196c0688ef91a4e179c0b188170682384422282ec8557003c014865b01a205ec1c880858cb61afc6d4865b1df2169489d85928053003c3c68085005103ce943837c810b003c07982d1010907e6155837681e707e400780f301090bce41f915e83f30bcc1e6800f010a16ec1f983f11bb218440fc86610f7619741c8857916a5198600780850c2207e42dd8dd905e60fc41f983cd0d763f6c5a9805322be25ac4928aa1208e14ec25b84491fa918466e3800e8af33fa481b832d0f3e1f2c4b48c7b1af2402c40383950a7b3fdc551432d96922cfc3788a8a85e70bcc00780850b7637641968dc700a6027c00785bb1aa211a20fcc5bb0fe2183c3e083b11ea614f40fc432d8b7637646e38579065a1eec32e914b022e0c5c0f982348af31fc40bd85790cba198488e801b0d950bce00780850b76184440c80530f260bcc04f86bb1a121aac3528ba922810bce00782f3065a181c8a5865d0031222e29d86ae9033003c04286b78b763762359c6bd0d7e025a351c8b1012d1a3e35e86bf013118462f6808485e7183c17945d99796094221fc92315ca49e459b43698f3e1f344458d7886bb0c5c121c01706fd070e5d4826104b6453404b40bb8c0e1af40b182431a790216007878d017600a601480848177003c0e1865d0cc202ec3fb8c6307be0cf4351842f061e0ab486640bb801e070c32e80bb0bb241841ae868f04810d7600780bb20c2070c34e86110bb21a6c40c8ccf0f2e1aec12080f90612032c8a040bb86ba070c31b843f16a602ec7ed839d221e25ac43e8368817710fc0e1835d001e1fc43e087bd1ea613b405d46a78682313466d83108177003c330865d0bca0dc405d9118887f0d7400781c30cba1b1c34785dd0d9234f487e436995fa0da45a1435d887e310c1ae443f801e070c3508c6f06bb003c0e182f30d763f6c31b8b53221e2d44569896918f61a9c5508a671ae61ca400782f31fb6070c31b86b316a6443c4b58aa1124a197435f86bd06ba134481c435d80ee085436d8449087e0d7469e8c831295090e268824104851ace1a08cff0d421e62353c00f038616fc71080570d4d0bce3f882f30f811a9e2df881906861a9c3c5814688131e7c20441c3801e0f240e1446d94ca29a4216c6eb14c5070e359800f02f6070c5a990371fd23f6c216846d0d6e0f341f888a50f960cdc4b48c7b20221eb41c085e9015a177c8a186ca8d6f1acc0e18d050c5e11b445990fd03ea07cc1bf83170d6e0c3a459c00f088a111c2f385df102e0d0405d831120de005c355922c8d67003c0bd81c30721183692d8b4a868b0d1456843918d8e1b2487e81632296179c266868e838722cc1e6800f0d6618342f4817b0d763f6c35f81c322c225a463d8ad316a230ec55041c3866e070c1c848b3801e05ec8a58606914b40dc3e5896918f62b4c5a88d7315411ade1a180168d672ea435d91408c0f1afc35e8fbc88db0cb4007442d96923b5c59f432d82c20fcc120906122d9090e03a83ca82f71fc43078c990c0e39e41d88f5309e62ed435986ad220216fc0ec400f801e05ec33780d1048616a48348593090611fc74e87e50a260cb476983f7229621dc35f8ecf0b52100c6ec80531c55090e007817b0cde034423a8242865b02745d683f90d6e4812121c00f02f619bc06888a5048611b40f7842d11660cb43c0c781167122ce33783f50fbe2e6c7498d711caa1e44834442d813a10b2236c00f02f619bc068824308da11da452c66f0e6b1f94225c3f50fbd090e007817b0cde034435f844b0cde0fd48a5913f0d7a011a0edc9df203905ee0bd800f0486229423b81db114a034431b817b17221cd2452c17b001e076c06886710cda0cf435d88a491570544712870923d122963dd83e713d6171c36390fc9147442c4e347359fb62d4c39a910e914326c44fc8a3d170921fe4d489f1146a2e1243bc047008616623bec6f50049076e0bd83df03b6175c19e800f1cee014c18789eb19e244e40f982ed046a1b1c220844505663f6c1bb838108ee47ec84e85a91b5212bc31b852916a240d42fe8c848baf1fcc2eb8e7883b7003c0bd833d19e204541ef89eb061e39dc3be86b51c222f9c4eb84cb0912179c2ef815b03b618d427885270d8e18ba201c10d0686100c73b45a3a3e62d22228d19d06f907be2d183371e32274c0f782ed0d7a43b423d928708a11dfe2fe877e907f44bc4b4477fa4fe18023bec3410d6a1df41a086b50efd20c625a84b309de14fa2c6cab515ee2b345308a9b07060eea269c87f155905ee0bd800f09a6163441885a918de3fc2413c82717a120c62c68816905316a46ec482799b63222411cbe71f15208616f910e89a7003c0bd88210b52376435d922b204e003c41085a91bb205ec35d922b218a) (ReplayFast.packedGroup 6 0x3da43ca87e50e86085c16e82c5229e26fc92482ec858b0f0c428825784d6406a0a6c14d1dcd085e1168f8a83eb0fd436283111efe005c02741a39a362a4a0a6d1430d8a460205dc475118e1fac3f280bb0cde293c2cf8bc3022a05347868da91ede3d7c7908ed30d7e1b246b1816b0b8e0adc7f489490ff20c645c4832d0bd20e04162414d817619bc7b8859f24620fd422290d68177231c3f287eb08ea02ec2da8f6f03ea053410b922b03460c641a18f730602095c5bd89a1099a17a41e6912b082219cc2f3814b06b9104656c8a8b167e2b046098aa686bb10441ae8aab159e10ee4ed8a748823370454f435d872a42644ab896317f2207438b8411156a072c52a425784ae20c2180c1a31ee6231c1a187eb017607d47b7814d24561b2410c85b513de0c0425980211b7107d62da879908c23dcc7418930829b02ec7b785b5118e1f9423a81a306860cdc0a6845703ea3acc2b785e922560cb459c905b12ba1bac44e892283eb0fd436581f503e60d721e3c017062d068e65680ba829b341405d85b5034627ba05dc8c70fca270c0a686bb0175053647c814c860324f423a88c70fca085c1e185710b56179c390871b0e4a1f8c14983fb05b9053605d8bbb0d92231c3f282170fd611d43cc814d0c6e1f644a5922b0602227c2b385e5002e3392180c3c304321b1c1e38ce5061e03ec06285730bd23d1c89591130e523b844ae89610cca419443e889d21de3a542c2847311de2b920a6c8c70fca02ec10b8bbb0f321b243f5847506020534915885100ee150436384931b360f1c6728f2d021e1c849088ed2878f009448089031222247445c8941064e276a0a6c79906021b240a6885d0d8e0bb2180d0770ace361a0a6c475118e1f9410b8bbb00aa19143f5885100ee150436384931b360c042fd814d01290c061fe83fb1045085e1fa83750d92268421d40bb918e1f9423a847701761afc10b83370d7a0bb4074830105fe084c36b914f078d085e46384771776165c23a87eb01761f9480982170f22252c33986750fb2433435f8ad30d66339400b80c50c36232a303c31b14a1165e23a88c70fd62b4c23b86bf0fca02ec8098bbb00aa085c3c885970c0e339400b85e10c3717a482d89610cca186a2cbc475118e1fac23b8bbb01761f94809821715422b4c2b39097079a25ec5978abd14d2165c45e881292f748ec5a1460790a2083c128828b0db5085e5698aa1072a1e6418c83410c0e3acc2b785e9042e416a303c56d0ae217a4066826f05c22aea05dc8c70fca11d41fa860702c6452c5d386732246467c05d460787ea181a4a5c6730cea1f6476490cc83470cdc68281a303e60114223894b045211048a78977249246b42ef49778ce619d400e494b846a0aec4c18ce5181a1f8a0d1c33717a2068c187418d80320074020418983ba06240c6856e929348146828ee7211a27ba49ed1591e8e47122fdc7e30bf6268428f8d051dcd17ee4118e930bf524e62dc8e1a926316d451b84610c26354429f84ac925b16d460c4929869a4612491d0ef1571241e009868c91f30d0440b437b88660dea478c615239a1f0400984330ae5232e85c8572918f33fc5f088168edb19cc67444758fda11d433988b688eb11d43b687ed00320fb43ee8e931de511d63b687ed118e19cc23a87db0a3e3b9a463ce090eda1fb491c83eb067a19bc3ee8c0d21751db63f68675199519764658b0e8cb330544c7460d808e011404b86e90d821db2068c029078a034433a83f902c220f423a8d670cb21f9432e837906fe1834463465d82c211a61fc88e681a30f1401488f101a20fd4355802102c6197445883790ce62f8c14c87e51efe0dd419b846891e30f1401487ed07ca11d47ae9125006219cc82248a594f22b743848af890ef1b0449b447f869a11fa40cc3f71eb91b8636180968d47469c0ee465d80520f1432d801f02c62ea400c85e70ec613342608a4b1149196e1fb8f128af32bdc85a8afe81a30f1401486c10fd6197c32c8ce907ee03421e2c0290af21b1436083c502c206e4473458984661ba2234c8b31b42455a099c6b9090e16a423485950f3204cc02943c580521b0436286c3078a0f7c19e90f905da058c0274517976a34f21e2c0290d8a1b0c2bc83c50a2e1b8429080471e921a0c0b1858f0b121144065879905f2063c20180f88a2f00a435c86c10d8a1b0c2bc86a3013e145c292809910ee40ea1e2c0290d821b1436185790cb619741e2848f0d471a8c66d88190dd11a8e3518f490dd2025c15988b08d47447c15b86a2878b00a42bc869f0d36197435c86c10d8a1b0c2dd87930f321fc41e286e1008e3d240b18d3d08a2126426884b7116a22ca1e2c4b5095a01041e28d3c91cf026c02748e18f3e34ec3e445d787be175a466cb5924b22d02352cb111fea15fa34fc69f0d4a1e4a34dc69b19dd15e601486c10af20d1c08345798af205ec01486c50d8602640b1914b1752179c28f851b0dd20c1c3ca86a90f31232e7828ae8868f058c1a38ba8918f36842f048b380ea367a452cee50c6a09a40c98d4e8af315e401486c50d8602640b185e70a36147c27386b9175221de2a186e9045a3cdc5ee483f84ba0df22bcc0290d821aac2bc8163068f47b41a34819857a1db23ddc44f15bd1ad62428f368d57041c01446a786a208ac16a824a8baf175c330c7f318f9)))) (q (q (ReplayFast.packedGroup 6 0x19cc35984748563162405d825b0c2a3d1c2f480450cea19cc31b884d0e421acc010801f0e420f0c3fe901307f62f8c3ee8e9305620c3c1ab8319041e1e3c14989470e5231ec3d68b2d234a33d456c4721a32e3aa421b8e7f1e3e1c84507484d84b6184c097804508c216dc2b880e3109a19d4339897700363bb2426c4610b6e15c407186b28b13096c1fa912284b704bc022846104b645bc8a0425b808a04bc2308ec70b6e162412d8aa116a22aec53382e107160c94426439396ae2a8c1c58abc84b7011409784610ae63b1c2db85ab0bca229c2c486750ce60fdc12d8393018a329479f439388c215cc76385b70b560e4c8ae425b81761ff412d48a78cea19cc097897700320e4c268425b825e11841fb825b056e1f722c4c045025e118482b8931008a3f2c3ec812f08c215cc76385b70b561afc027812f008a3f2c3ec846104b6415c2b980cd1d8e16dc1598aa115a63db453388a72436253c65c8a330245096e458825a808b02ec0228b4e89173854270874686f71a4434981c70603070465d40458cea19cc48e80bb008a1d945b2425b8ada15cc2db85ab06f5011602286150ce617a433a80bb04b600642458b6520263fa41fd823313220c3a12dc6750ce611d405d86e116c9011633a8673123a19d4339812f01760c04022916f01d211747e68159019201e412d84e19c2a0b247a04045825e0c0468886750ce619bc05d8c0d008a096e1fd89b6808b096c33a812f008a115c7e680970d8a24da022c12f060247343ec8d1104b619bc606857320fa0c5c117844700890d9627084db0d210c0612d812f017626a41808eb30ade12942c48b64860302ec010801f0ce615cc83e80c509a213b41b286cb06020fb483d43018ffa0c021b2c365136734543e149a9825e02ec4d48457012e1b145b249a98ce604bc1c9853f04b619bc05d856d0ae62f3c2db907d031e355460684d108861f0c21083fb0c1226ca210c05309610e4e03a845d179d096e33a8673123a19d433983f7084226a41d5826106ee096c1c949a9817619bc0978d1113520fdc33a867308ba45bc60689b796d61ff479f46e18d861b82210c9b708422704682812f0ce619d47ab8261012e115c6e48bce93831084097845d00ee01d46829148936f02ec4d483f713671ff43ee442193520fdc05d87dd0d861ff4362809702c622c422882b3084126a64d983f7025e2e4c3e18f53075e0ec422e9149135221b400f88b121423eea4d9c3f70cde04bc3a18d551366344467e8c77002e3eea4d9c3f70cea19cc09789a9136613447a98d3d04c2025a4d9c45d09da26cc2f249a98042115c8a489b3176526960d887e293431bbc594432f865e23f2385c6150e7a4432097c0bb025e1c2c5768f4d168d267619a831093271bcc5a643738c2a177c2f0815b06e62e6c1fa8cfd211a16ac4364991863240fc3c749859a4a492a2cbcad90b2e264c4534823a3a648144114941a11a3dea385c12f0e1625021b9c37317161f0a4c1c7e92449098600d8261200e0dda4a5cb4d12931bcc5a14941968a1be4575470b8de61c2c5734475803611d249ec0bb16c902be6aa80ae926f34145db92131b6124c655d8aa123ae2b4a1b2c7e906c90b1e16387c0923b25dc822414d8cde027c2468f99029924461fe8cda91f3057c45548ef8e162b92465c7e307f608b47a4851b0dd1231e3808b3c91571b0c362809490bb1d9478987db07da1ff2411d1eb0fc51c966618c7b1b7a403c59f432d8eca08ac19686e88b2f2b048158ad8825f1b0409744ad81d2165a245c3f7224511d64bb893683eb196c5cd83f50ec645ec14c412f81762d345a7870b15d102ee05d86c1017607d4656812f08ea1d8c7a58481860e1f8a23ac12f03ea02ec2da87930fd632b425684570fc211d40af8f69003111d62da86c5090104be0fa80bb0b6a1e4c3f2848b0fd611d4339812e8dc31b1404b412f8b6a32b435c84ad1d6615bc2f484490c6e0c647b78c6f068636bc8958fe916a2416c4ae8963025e207437083850e4a0b3420b870314c6072c594472594fe2944538872183961a22370cab71dd21b4a256c5b50ada184c29f917c891707d42da80bb0f261fac362872109160d1c3b18b9a868f0d1c240c48108ae01040238830890315b43098eed0a7e1204256448b8e4202ec36281f50b6a1e4c33986750fb21f547a486e102c6448c7e6856c83eb02ec0fa866f17863dc4246848b0e4a1b043fccf2d09a21f8403a8ed88e4b02ec3378f71091612342cf86c50e420d1c61c47218d8202ea30dc22b0dd117ee07481068b2f40f41d4828106f90d7636187e0865b1b0c247426b937e041a0fac0bb0d8202ec35c81f5017609ac44f832d06ba19cc33a8d2f00ea184c79390ff20e61e44180435d8d8641da196c89f01761b143618d2f20ee184c33986751a7a025c14c426b866e0d041a180bb065a09ac3c8876d06020d7433a88aa86bb02ec180876d10a21f7c03b807323bd09ae05d86c504321a342b6857113de184c2d580c504d619cc33a801907f641ea135c02108ea1f8404f826b05ba1d0c816432d866e0d0c05d83f5058a1e443b6883d06020a62162c68d0ada27bc891914a83eb02ec35c8c3303ea227c3cc85671f9a177c00b87950fb20c420fac0bb186607d402a82c50ce619d43ca87d921f24332180c3fb1eb90b1605d86c508ea) (q (ReplayFast.packedGroup 6 0x2942096cddd02ea294a038c04505320dcc3c78947128a330c43c8071208e0ff455d8afd025a2cb45878b39040e2a847cb9206849304244ce4207947a26c44b382cb150a299c0bac22d1f5d04b601f803b13462792038c04505320a541b987630fc60f3455d8afd00e20184054c76d008a338c905812d0c0a081c6a9809880e31e3c4a8881d015213f44a38cc318362cb44d889f9161e2ce45508c7502ea07ec17084e504ea01c48c7412d99c608b482e8e3b066636040968bcb0491122e32088c285330a541b98b9b07ea1d8c14c81610d8a013a23ac1cb14b1110e3b1904680c3281c0308a8887ef0dd45aa8b3b0e0a2baa1bac48b118e2bb21b9c04506ea0dcc0144375852a0fdc1ba83ed0fc61d845a7437587ee0dd455f829508ea2c4c0228b011662026c04f8ad724220fec3b08e931e2e3b9c25284e717aa110c601859101f6043453585c90962014c7c38aa505c20e0c38983ba86eb0fdc1ba44a5813e1fe40b2809689171bfc4774475808a15dc1b983f7006a0dd61ba8b4e87ef0a5409b83f688433ff42f043f786e6252a1d0c30f1c9e0c5a1bdc4e71f890dce7b48295808a19cc33a829512ee006400d837310ee00a21b9c2950ce619d400d89770032009414a86730cea30741b986f31d010dce14a89770cea19cc1a3c019003621da14ac295068e01141abc6c100510d1e14a80910d820a56022829504ba00a43f68cbe865b2c2c3818a7a852b0974196829516990cb602282d38d7200a214ac2b1008a097406880290cde2b4c59c832d052a2cb45878abb15a628f44fc89b115420b4c54282cb04aa299a196cb390cde01140688abb005219cc1968a8505a60a5455042d3859a0b841c182010636276c7ba8b51079a1f947ae42b1808a2bf214ac3371efd098635c8b3884bb2d3c5a68949169e1ae414a425b95d6340c3524247a26a2bfa057c7c1015e1ef2117cb2b15ee2b8c48d8b08838708b47a5418d84b6179a0c0c269171105961fd822f062d057e18e8804826f1d84908412f8e562a8a06bcb3b1652298c540900912b62b3a05dc6c116c9011602280bb0d7624f205dc6c1008b04bc022860b0cbe16bc62085df01762f5404e853b0a361ab435784b50fde06040ec8137016502ee022850d025d011605d812f02be1184022818d01ae2d94097846108ba059405d8f7b211a177c30b824682cb3acc30a848a82bf035c0c680450176453c0af81c31ef6091c0b28d05240a184c77384472439091e05d8f7b10ba1d8c36186e30fc21fe418b81b120e5070e35c914f0d7e208c7a3861304261b6c35e8553130905960c680451045057e06b818d008a18542f09217041218548b788ab242d035e05d8b4f025e070c230818d008a02ec06b815f1ef63414902908d1dcd057e0b2861701ae04bc0e1845d08ae063402280bb10ba3dec3b18c4f0fc21fe4821815f1aae492a0b2c0450bbe070c05d894101af04bc0e18461031a011430a85e11306177c5ea87e7013a01cc0b28d050386011430a85df211a04bc0c68eb3004e129470989830dd2425c1e6822d1bba1e3c55d8951103a2d3456980d71509070e05d8b4f008a04bc12381c30c26063435c86bf0c2e1af492580bb0c2a17a47bd921d24ea3cb40a58261062e09744bc4261a0260f341f5826120b6257465a8f350f1e2a8c18f8ad484c3165c553425d8fbe352c3fe425b8a36110c3f0424781762d94022825b0176091c30a86130d8a097493a8f7a84bb011412d85e7048e184c361918084b702ec1238615008a217412d815f00321d8c7bd425b848e176c022818d11563b9a123c12f008a070a104d205134907d603a84c5012a05920e1d1b710c50636022818d038644f40fa812f08c23d1c30982130752096c162868f207a098400e85691dd907d602281c3031a44f42ef85e102c207d403b83a9058a1a3c8ee41f58d7e13a20e1c0450176070c10481f5025e117422b80bb05a6177a104c18d025e011430a8d1106e5070e0c6812f16ce0ac43a181c31e8e184c12d8209068e058c256420987520b1412e820900360a4c66e903d048e15a47414347831a070c7a383a9058a096c05d82b1008a04bc5b38fab013211145c0851923061082162c3f72331070e15880bb008a06342ef85e102c20b1403b83a90386450c169d21d1701070e0e1890a858b17840b085df0ae602ec3b384c109d2401c13083a11f1d0ac6022818d025e2d9c1b9418d808a04bc0c684610562185435c80bb1ef60fd415f876b22961aca158c5e11752056c5e7425b87f20584120418d84b6185402280bb031a07d62b38b65025e02ec32d8b81211a1d8c2f39151068d063612d86150c263d1c022812f017606340fa8f7b07ea34143ef9205058a1ff42ce8f57022e3cac5c483171a96097411a41f5808a07d214acb4d03a71bfc59c418d825e16dc2b8804504b624f409785b70c2a184c7a380bb17021d8c29f818d07f2058441e85e70fc21ff42218a0b22523d5c0e9813b04fe109a0c6c65b1782006c0c684ae84b701142ef812f175217840ad8bcf211a2e6a022c0bb169e04bc022846104b63d1c14a8213228234942a986da852b096c7a3826d0c2a17a4097804508c219d433986370b120ac44268b7106ae006414a83ed05a60dec3c78319084e154c2ff437b928e253c63d866520b62d5c4de8a0516660dec53643578cea) (ReplayFast.packedGroup 6 0x18165628a930aae1a1c52c84d300221f945708aef22a60a843d08bd71875134e5788a93158a155c3438a5909a60f1457085470bd618f476542e99aaa0ba22ffc34902d6312c118856887bb1e941ee87c88be31b0458f45e7869e2d8473b81ab0d45176e7cf8ce28b93014c25b45af80222c82284ca2d002229321d9c7a1001a02e41d980830a1212fa2d1ce6712dd02ce2d880b28b3b01cc3184597a4362b4a0eacacf14c6075482745938d86164636288ab0dc202647a445899b862d7a2b4c98f018a196229dcc690bc217942c5851d06b9147e2948d208a27190c6328bdf1185143e4128011059513f62f98b1e859713f41658af28a1b243c2b18aef089e2cfa27ec2cb0e8913a652e8b0919ae2b22273cad90be62b1a272c6670b4a164a265ce7b025113065498805155912d61208ec106f112be2cf8dd8895b1e9458f40038b3e000c5e144a58ae227bc06280211786432c2ca448f892e2332244c5f10fa511e657c8b1b0bd62ca222fc8d5164a2ccc2f58b0288871f646e74421953a2c6c59485471f650f8e3df87bd075e307a1e1c5531ed50e3e1c78b44874311ac74b438f8bd618e45d0845e871b1e641168c69026a3e2a1b9c5cb0b8216e45758aff089e0db62f58fc686bb06dc194406380c623442a2872d0afe33ec006847c86632c0c58a8b250bd60f8a195c50f1ad50ca633e80110d050ba627c862c85870b2c16185608597151c2a28b06845708ac16a824e858723542f58b24857f0b0c1e789088027453c078807500260b243c882fe829303c41a785b91e8a0522158c7f10f7e1ef414cc623059109c66ec8f6f0b7616a40148b05166a2c5c7558b2682170a6407d8aa91586311456d838305c229bc0148b0504e2330c45e8adb063a072c5ac810b082e0f341668315045a2a3214cce49188a2aa45618adb070629bc18e81cb05c23ee456d8aa915860b841c18299160a0ac4013886d1a2a16d469742b195522b0c1708adb07060a645828615004e21b43e185b50da90a6656d8a6f0e2609c20a6c2ff19ba03c41478078812300445a94045960a48fc5a040118122004432f87eb008a00a43b682070d82053212ec6c11575024612e86c1012105360a69046852b1cc43e34275969a2ce43818a8484af0fec3ef42078eca1f6a0a6c67519ed0046008804500521b040a641f59b062aba0a6c011008a00a435c814c82b3417c871414d808a0a54008814d013a00a447c835c829b011400880d100520dcc14c81f50fae05640a68f4883eb0044022802906e60a54674904682b30a641038011008a00a41b982950fae05647a481c31d9e144c35a4159808a00441b982990fda1f5c1038029052a1b0c0fa85e90d8a05620fac04515fa0114008802906e6081c14a86c30a26034414c87ed0fae0ac4362815903ea149c04c84c10bb618d40c880cb061a1ba20fac0190fc207d477341598e86011406885e10bbe3ff40fa80990982056403c827521da0f0c12b4275808a09d4014425785ba095a0fac01903ea1342158c045002203441039013056200a414a86c30fda123c0c6851b1ffa3b9c2ef8f2d003e3b9479d89ab05960d0c1a082bf14c6446c585881b15390b2e008804500521b9418942bf8682445a158cfed157a2adc560897f15590a66008804500520dcc14a84430fc5081e14a80110fca1f7c1fe8045002200a414a8a4b0eba1f946748373208d04963738a12817705843f0401180220a5405d8207024a3cc47bd414d813a12340a684c11d49092657f86ff15f1049605d8011052a0fd4092824916c9081e10386bb052a004405d820704921afc04e83730532235c7d484c10996460214cc295002202ec103824905320114241851b0912177c38f881685330274246814d0982235a124c2bf1735081e5b280bb00220dcc2468fa91f8502ee05d86bb16ca1b0405dc29500220dcc05d8207036a06c40c68c02840f0a541b980110176358c3b58f7d0dce300c6ab8f171f5902ee00c8610815305540f2836c80e30e348b5838e8023004435d80bb00232d3c008807106e60a5405483eb0fc61dac28f8b0f040e09243c783191e5a0c42124c04520262bf44a38c1b18f62d4459691e3206a416c6538381066239d2103c01101520a541f587e300e2452c1b9876b0d1e2d92054cb4d00221c347028a8480232d3c5878299040e0a5416582b1008a01c41b984210f1e0c64054809d08f2004437686fb05d2343c567824914e90ba637d809d052a2d9435f868f049233940828a508493011419582111dca3cec71d418b81c24862008c47909fa1e3c2a29013008a26b44fa8b2b21ce2b442d18ab90742343c194895d12ae23dc48b8a83124a12ec6538cbd019a486459b88350e0a113417482e70022202c468885308fa04042c140a98f1e0c645b284790d7e12940548249061e062c18844a587fa3edc245c01905d911e63c78ad3063e2a82210c299040e01c402291f0874301148ec432b88424862165c07106e60a543fe8ce9202d0a660388b5084eb1f8c1fe88cb16f1081e038829507ea3e3a038cb4f00e22d320bac211185e38ea038c071129104b623c848a80e30dcc14a80710fd21f7c674922680e301c45a640a980322f9c1d04071969e2b4c35c8373052a01c4195831f065204b41fe8aa1150a338c0548ed2825b0c643f18763219a04b47cb83110212))) (q (q (ReplayFast.packedGroup 6 0x1f943f987f101d60eb405a82130d721aec5688a6516962bec5958b1d206e072c2f5863d0f4a1a4c48b891511c63044041881f0fa102d605a80a102b2007c02387e50fe203ac1d6801304e20a04066928701ca0df4142865516fa1b045c98a6516962bec5958b1d0bd2072c2a3863d1f390bb64048560850b01dc142862d17250a060ac80a1003e011c3f883ad135601dc039862d09c109c605080e9095e43b205ac0b51f022c32132cb17160e1e945848dd315e617ac27481e79946245205ac0b503ce084e0508047075a03a469282ff04261e44615856e83cf0eb407580a1016a007c19b82fd05fe084c94386bb0ca902d602387f10fca05646e980a101d60eb400980f3079a02d459a8b2714de15340e5814d160a17ac3498919066e24945d741598142008400f80470fca0f143088ba91a7a45bc1cf849881e7028400f83ad18ee031c75a89aa816b374c05a814d066e0bfc07981e6829b03a405640f3859603cc58c8b2f16522cac4e2896b10fa160407d8ce301eb1c0c53f40f385960d6407a8b1d066e0c3467182fd05fe11ec07940f58f4a27144b5896912de25c443e88e30cca20742bf858101f603d452d8aff15f63d9c6718a7881eb31542f58eab0976174c2e886930a02054c21c81cb10ca29a4467865108f9028607583ad02b22e4c050814d066e0bfc07a92871aaa1c741be41ed9ba60d8c0f68b05166a2c9c13885eb18d907b61328b21165e2bfc0f689c484cb1d3437587d115f22ca458d81ed92de199475541918f4a1d34590414d829a05645c987410e720eb405080eb250e195419b8e6a829b0eb4056c33705fd02860ac8b93008e0eb405081cf0e7e03c40a6892f0f221b642ba40a1832205645c983ad015a02840f6828100f21d1c078826513550a0607584f709e61a3430685c883db2e4c0f6874709ee1a343068bdc83db2df4078856e8143011c3f980a101d60eb43c885b505fa053402a81ed08f61cec13482b3049d02b6023801302b22e4c3f287f101d60eb467e837d079a06c419b82ff029a324c39d84ed09ee177c2aa868d0c6e16d405682ed0d862d4c7f5891524a6082e5328b451656325c573419182b22e4c1d68077066e05320acc0470fca03ac1d6861116de05646158281192105660ac81ed0502082c1b386bd03210d9e10580f50d7a26aa023c3ad0f82011c1b380110c2318541e24047875a1efc3e084f9008e007c0c88c5100f208ec0638ede832301cc0c889aa86cf0eb43df87c109f2011c5b78285185601e40ac819103da26aa105c099012e025402040eb875a0d3c17f80eb05fa0d9c06880e10c220a040f682ed041611ec04286c704d118461d6861084170eb41a782ff01c20bf410586bd05d918d657a8ca7160d122e6a18b0c87730d6c57940138fe62b543f28adb0fe22b341d683b900262b2c24585e91726183419b83ad05fa0bfc4df847b01e218467ad8cfc8c1b0eb41a68f65212a0bfc0a680e901e21cec11d8167013606c41348cfc80270eb43f987f1159a1f9456d8ad5077218545c9860d002637ba306c61517261fcc01380f11bdd122e1d687f30fe22b343f28adb15aa0ee431e848b068e346c56285c5866e32b2245c7f30fca2b6c3f88acd075a2b541dc854d159212bc6d744378b3e121c4ac8dcd10610ee656780d1158e2b2c2f5863d0a8e0a8c56283b90d2214a421b88e91822231443444378abe158422480cd05fe22d43c884b68773151c2f58347922e24544718c1110d10a8e2f581ef9a3620245d24047875a1efc3e08be5039e1d040c3905f04161952012c7ed0d9e3ae46698040803b1cac6b5401b8c7a2ff200cc01b003a0064023802482f70a2c16d41518bd6151c610404780822e1c37f86f323d21ae474040419da60d1c0f78047077201048cb81510fe23aa43068e7f0036006400e80251da62f9c71282cd06361e7c18b8fd1079a1f2c72588c882a318447c980470772183473f8041232e006c00c801d004a3b4c5f381ef1c4a122c7e88343141e05442e288b9062e0f344e287cb0fa21c643cf863702f624fa0a8c31b004a0b344b58971124a207418b83cd1192103c49f83810f823b8c2f48c611285011e0209197054616ec023801b003a00643be8150868f209c21b42a38082465c3f5801d003600641a382a312010d1e00d8019003a00941a386f71d01188e1708f628c1b18340208c63232d185e49d864d1ca509de2a682768c1b3b4c5f38617003a006c00c83b90c1a18447c9801b003a006402091970b62250c2a285bb02a20094740802910f609de3d2864d1055011e1a38e80808309dc31181510d0e006c00e8019008e010476988310c6a31ac73f463584ee004443d801b003a006431181510b6a250c2f585c1141e18447c986390a9a3b4c5f38ecb0c6909de00d8019003a00941dc860d1d021d34308868706520ee400c801b003a188c0a8860d04ee3e4c32187c912d624943204277803a006c00c879f0f4a1e9c49f8719208e22e401486150e1609da320ced317ce2f4421b86870036007400c8047008217b44188a0f0b6a250c01482a110f518d65e884368c47006c00c801d004a188c37a8e808c47006c00e8019004a1ae43808902868f00741a34617867a0fac18a46118036007400c82ed0c22006c00e8019004a16a40a883410e1e3892308c01b203d122e00e801b0915) (ReplayFast.packedGroup 6 0xaf483185eb164e0f1408542bd80260a667818ce31f2e08b46c081b5041a0ffc4cf82bd08fe1ba2107c3bf0532028207ecaeb15ca1bac573404981a217a43158013083a33fc3f287b900922a545518a9b15322a4455485470c7a0d1c68d8a9304aa21ba024c049071a03f42bb8bf31bb103f60248b2f01fa2ca435c86f5165503f63808b2e80930e3c1c680d10c5633fc3f2841d002617a4269851f009203f42a3820f15aa3b2c53440fd9596297c2c881cb0f0a1a4c48c891510b230444fb87cd01f603f2107c0d10bd218ac009841d19fe1ed41c6838f09a61f9428f80490f72151c3d28605100220a452c8d1b0842157c48b844911c61b6c2e986bb0d7e083c0a586548c0b306c48b8d1b1052181228fcadb164e2d6453782a11836245c1a086331a3e1812024c6370c7a2b2c5908a5f063a03643168b1d00922754302889b0d722c6a024c1cb11e6306c42f8917025218cc34c80490a3e2b82316c63d0dea20a457044d3a50a0e320f7cb4515ce07bc59b448b95d62e9459d438f95ee034457a862b19fe1f94582863d0f4a2bfc1c685e9071e24546088d770f910e3e57b863d10523a6a1c6c0d10c5633fc3dc87e5083a004c2f48dd305960e34831848b09a62b1c57b8af5071e296a269cdd30b22134c5cf46258d822cb2269c62509a62b22312c3590c5a25ac4928c6114d2189452b462d97b627141e6862d05e638f2316cecb14d20d046ac874d14c9122e1658a5315362a64548838f83960d1c349438d81a20b2c3158cff0fca374c00985e906aa0e345518a9b15322a5c554838f17b6271428883cd1ab10e3e4b5896f10fa19942c08d1b0d2603ec7668a92871b0344165862b19fe1f946e987b9083a17a404282550c5a0e341c7848b15922b34562853515a10e3e0688b21165e2c445a6838f0c1b1aec59d438d86aa0e32245cdd306b218d432c8b0716122c5c56f87a50c1a337c24546598cb22c6429a8ae08cb32e7c29a8af10c4a19063a68bda8c6b374c1ac8b2b163a2c345738b4b0ca2189448b88e310d118b657f8afd09ee2fd2312c7a518e225ac4b4896f124a21f44718665197a2e540e680830ba214c425d869102a613fc46f4565952e134e7658a5c884310842b284d28843298c2108ace8acb159455182a31531159622786250aca2b2c1518ad48c4b29a40f78a5e8acb03640e588910ac9183668d8b108b93200460d89171d9641c22c8ca9915962c647658a5e8aeb2c9c2a39062872333ac1c88ceb0fbe3d74280c679003113de56e8af515ee2bcc16586511a92316a279caa314a62a6c548863315251076068862b074e2fdc3f984f907be1072278ca9312362a5a19dcf570fe60cea275c0e7012913866c38ba9012912067ed910e88fb21f449282cb045e0b0c854447b960a2bdc57a82471cad10e66c68f1088270cdc672809b036a08d40b543e394de297c30b8a5c875b18f457b436795c618f4578432b96822ca431e8b1a850b10647cb40998fe6316204bc54d06cd025604a8099012e00620abc1570bc909262d6879c847b2c042f98b2283ab30ec39b823c81eb03d459441c3a2422cfa030cb2116222a8c5348b2f16ae18e40e585ef0f4234da026c04d0d821b0c2c886b9050a018412481c317ba07547a58b1106561e641ba84808657004459085c10b7616d45348b2f15fe18e42f5832b0f220c1c3ee432b80222c8462e879515aa1f940e58fe906562d5a0e1ccb1045a070c1a08799042e0c4c09a805483ab092402686c30b221ae403082850d8a1b040088bdd1e9612141d683eb07ea0c1c6568d690f321e5402985bb0fb21f941bd845f1fd2149c29481d50e0629fc53d8a8b14f229f46b58d331d5507565948b3f17b207521d6c0110fc61f7431b86690fca1fb41ba85c10f2216d4188845f01f6490c064804f0e4a215c90f87031652075459f43758f323dcc6e64249809a1b0c2c886b900c200647df8fb107fa043c11686e50fba0c445ee87911ee620c2030c24906ea018411681c31f620062124cb5516761c1c1248a87003208b47d842498e0e1c1454381c315d5013604f809b1ed23bf41fd8233065218dc37086b90fba3dfc18b86a10d3a1fac18c80fb018a15bc1d68249009a3d421d6ca1916c90cd619a8e7682ef09940bb439f938a2f7c49d43678c9a22044e2436395b6004456542a787f60ff40e18018850b044c362828514260c5c1fd8f951f510a1637282331f510a06462895684e319346cb42658f920a9c3e6421387c6073c31283b10f8107b61a08a84829b28345088a451b4a2882079c775082d03962d28a3a816b0ff400c40a18f821894628404785d62b3c56382010a8a1de49104013875a02840a683ad01d6011c3f887f30fca02840ac80b50426004c07983cd05020334062801f250e09c40728b7d172617a41be828500f213ac27886dd0e4607b42bb83372456306468f8363119a099431e8b2116361c04570436396521bbc5f94265832225ac4b789250cca099459786eb165109963488693048e072c2b28a63043b113c52c41918fa206443e641ed8dba374c33d82cb04ca104c5e8922b104e087460c85270b8611ac0f6857f11ee23ec43e8c1b11c624ac4b586df173e1ddc31a886916b1084e0ac80a1003e011c3f8821306c61aec1384363875a028406380ac84e30eb41be865500e60a1205ac159008e)) (q (ReplayFast.packedGroup 6 0x1fcc5dc828b18fa039c1a4903081cf10c421481ab16e1032605786190c1e234c0138011078a039c0648b8d0fe6308c5dc828b1c3210c409c83051fe10326057860f019217a40138011078a05442ac8b53165a36cc8408e5b161d039e057860f0022009c1e28a26815f02bc013802900220f141a18011020e041418883131e160ae462283fe8193009c00883c51e0609547f840af804e301c05787f1005203c40ac80e7003e00441e28337039e15a4064853b1831073e0088c8917a23c2c15440e7815e1fc460380f1004e00a400883c5039e179426f85df0192039c1478893189a3fc2147c5c31bb23fc2073c011179a039c1948d131bf20dd20e7cc07015e1fc40088027078a03c40108029039e4874268851b1fe208b437441cf89da26ca0acc02705a502be01380290d72009c0088c07078a02bc65487bd0f820a44232907d21d903c601386aa81cf004433f85de8067009c00883c51fe1009e00881510c2a05641b087f30fe2009c346855510da16e42da82bd0f8600cc0e7874101e2039c42886370cfe447c2c9882116a500ce30a8159004e21b483e82bd0f8613b434685b9051e16ac1648032851f009c346815906c2185415e87c310da41f42768747051e1e4466a42bd804e1a342dc861502b221b483e83610fe61edc15e86db05f645bc70a84c5012a1b145a18b390dd62d3217dc61520fa16ac0198d1505930f648f242bd831e0a3417d83c0804f05641b087f30c2a3acc7e68027189216e43c885b5002e015415e84630d720cec164818507820a3414486bf04a2339219dc6150daa1f0a15ec61502b23acc01385b5113e177c1b087f11892137c19487f300220af47e685b9002e37e20acc61502b216e42b6802701da13e459c8b4d0e9205642dc802701c6041a0acc33b0fe20564219859f0b6a0f940838610886718548e143e58c2a007c1f24033806610cc909415182a2004480a80d10a2e16e42da84ad0c2325ec5a6451782a200447ed90150c2203442b68fcd02b613e46ec827489f3118c0e78f54895b0544008901501a23f6c308801323860544008901501a23f6c362833b0fe218442cf83e50d8602521f2c01102c62ea41ec867f0d063c2c027433b8022184406889070f8216e47a9851711e1054658f84ad09f21f940a881f9846e07b43ca415183f213e40098aa1095a0cec56986af14ce0c743f283e5040e1ab47ae84d3173e1e1c54286b91672080488b81510f2616d457e46af895a13e43f28b4d19da386433e46ad83f20fd425642078fbe33a410383f9003113e66db8b5087cb12b40fc87e50d490cee3f28e7917ee0f9427c833a8d4b0fd422587dd0a4a48143b58f3f056e2e241bf83b10192059a256c4ad16a51a8e3f882128cfb2ba433ac70f150919ce3878a508cdf1c3c538466b91aa363461d42818502174a32fc8010abe0874531441188222d5a303c65f14ae181c529465f8cbe0c8418e8a748cbf2a441938a708cb7204c5e98a5085d30ba405745c793c64362157cb5715b229b4599863315dd053e5638a571522053c56542278ebe1d8400c40e58d7a1aec67f87e5095e1ae40148b53095a0d041578227012a27ac1e686bb0d7240dc3e5896f0cca1aec25786b900522c7c35d83411a3e171c330928501ca18f43d945c781ca39ba157c661250a0d0468f8055049e3e2c15785c71e2e0252315c8090c65154e492842b95fa2cb45338b1f05422a82213ca65163a2cac7288a9e87231f941c8440d8f7e345431543ad875a2bd21dacae10a8e2b721d3ca7d0a8e29e21d1cb170a9a2c9a16cc5eb0a05011e5488a7515922aac17080468197032c04a410f9d962992021c10f008507e655d87a9163d06f6586864d1639022e0458b1a83531fb470740b185b20c646ee8a71064a29440588011001229cc54386f315060ed40828f38816329c42a98e7714fe29f453d863914e2154c1d18919084e2a2c0d4800914e60e9c05841a98fd22054686851f0fb902c653e8639150e02c40fc81bd03521a4c20680c70bd217ac53b8e1314f1109e4ae89190bde1e8434987b11a9a06f41c081f914e50e8e43e8e2f13750b665388ddd06320c9421587ef151a01ac539855314a2075c0fc83a3074a34341da830f020a0b640b38a85084e1b1c83f4427a0c242f216cc37f03e209fe15982350d82013a0fcc42703f209fc1bb41f983f20b62215ca5103ae29c42a9842f08560a24600830f0aa70fac1ef8a8d00d629ca158c8b71c720ac210ec21d14b5006e1e9801b1c962422180c69306021a42158c669003102861df80a10aa60ac22d1c5a317f9196675c8ebb187e006232aca971bca190c0088aa88c6b1f9467645358c7214d223ac475158918b656a8d4717f918ae3de8e5d0f7d085635f821489a719a42694605869e16f22c8c7e50aeb1f7c3ee92050a3f149419444d38cd6006224ac7f1245911fe1a087950f3210862dd87fa883b0e546dd438d87560be42b784f50ae10d1e1f888ec857b027404f83fe82eb1bd45ac410b857a0d042ab8175002a2cd41a383c51ad2042a1a3c5571a3e143c0ba80151ba60d1c6228ada82eb33fc0ba82bd9ede2c120bac34d0aae1fcc5ac82bd169605d48d443478aae10041a38029002a09541c6438f8b82014407b8d6d00423b1404e849510610e365938b350bd6155c2ba43478aae1e546b487f1166a) (ReplayFast.packedGroup 6 0x8562308e890a7e1b6c03b821488ef3a647ff4471a4320f5635f86bd01290f0e18e8d731f4a37dc1ea8b84877f18e46738ab281d703ac1e183be88df18e42f988af0039119649c802888c7375c31e833a876716a46374089985a32cc2e884350a8e1e842e985d10766054c04484be886719246be443189a61f7a214c6c30d8a428220ec7e50fb9106e2658560808f181c02340f782be03da1fbc0110d490a667b782988587155c16143ef8f8a1202104c1b304110f968c6858c83ff0c7420e416782ba239a074c1ff004d0256074809482bb057404a411382260252071c0e301290386070809482c7058c04a40c7818e0252010c02102cd007e00f8166822f007c08b43c582be03262ed86b90191062e0c586790cee336c1e0418b831624441e0c31113d644e20c5c18b090644fa0c5c18b02261a3a1dec4e71595062e0c58055013e02747358b6b1f22339410885d905f9062e19a810d1c8e0ff41fd8f791f823e4435f82350316025209bc09f01360ca409b43759d760ac21b9cb25166618e458a436181a6018214bc29714dd0d4e31c85330ca21a5c2f782b886771f24869902e860b1bdc53842fb8f122bea177c0d314d10a5e52c8a61052e3a7a164c42715f50af63f686cf0fb61f7c3af83ef00810ae65998ad9039629b2030c06115a90aa63f587df0fba1d84269401b859a006a14dca7f0c7a29f214bca610c7a297a148cb2114fa1c3c570428f8bfa2002145c97d0ff50a2614b8dab15810a162bb86870c7216bc7ef4275862607cc672425b84f63832125c0d304921ae41fb424995d6034c5aa86f91689034e0698b450bda2bac5dd8aff00522c8464585ad0b7e2c4459785eb0c722e844a940f7821a0d0c02b8f190bce03da122cb570f4216bc79141a581de41520cfc0110fd62c842f78b2e820b0f34608819081db03ac1d78b5b18561ef2075c7c10c523142069c4050492041406980eb13ce1fea075c10501a638b42dc84050fe603b2069c15f049204147ef8b2f01a6306c48b88e9118a21e46088925080a2d645888119148227f457f8ff5006e03ac551819f16ae1fcc2f68ad515d62ff42388abd078a2c843d285eb0106099425d8ec319f5067e43c803712ba30443cf89350bfa31941328cab0c02067a075c105165e09245ac815f1622034c474887915fe00dc7fa8fdf1836245c6088925080a04644fe8f0315d611c40758b571e461fec883893518ca0994200819f8d26069428340eb82be09240828fdf01a623a4608840516b21fcc0758ad517fa2af2082c0d3124a101412487f70fe22d5c7918bbb0c0a2bfc56a895d15462dcc1ca8913164204140a3c6c113fd034e0698aa3069e16f44d3819f02be034c597814715fe2a8c7818aeb1622113c1b98cbd1642441c0e8c6c1004d067e0698244828f24e455140d381a60d4c619840501a61fcc5ab815f0fee2cbc5888aff13721ae459d844f12fa2baa069c0d3134d0416202824916b20f1486483550f3216fc10d87fa81a710140698aff0b7238b40cf8b570fe203b61a18d6900ae04141888147028a47fc07681dc833f101412487ab1b8e1fea069c0d3089e1272069c15f162215142ab8ad505d610141248b59023227f44da855f0ac6034c1258b570fe22cbc7ef85eb16420f1455e90c90f4e0b8490483d317fa0954289896b12d22bac237887d03a222a401b880b06d6067c71f424b8aae0bac202824916b21eac2f987fb164216fc1e28e2121910926202824906860fd41888105820a3e12124c01116421f945ab87eb165e17bc0af8b110c721fb456a8abd191617042dc8aff18f225744b0892510fa199412d8cbc848b386c551422b848a0bba10dc6bb004d057e1a185ad1ce62da4246815f0372100a0afc9eb1f5a163c6ab41599e8e15b42b78fcd08ba1d9a07cc341008a03e43cc85b508ed04e637a8ea08223009c5a840f9808a009c0088e2d1bb216d42d8805501f232a41a687fb020f305c20d8f9681f30114078ce2d1bb216d402a80c4815f0d040574045808a0d546b480f9008a0d542de8011004e05443fd824901e103e60229285008a25f401380450d620544078cb5116722d348f1865d15f903261a08d1f0d8a0154057c103015e305a062c3410206305c36280af850e086a022c011004e02bc23f80af004e3fa40228011078a2d445508b3915fa299c06280d915aa057c55e40c581b21c04562831d098102be355802906a202bc07380c9018a03c412886a700aa006433889d481e30d4400f80450052086c03980f91a3e015411581110031039e3fb8c7c819302bc1a886ab003e01140148027045a3e8c1258799002e086c772853a818b1aac014866d091a3e62057c351005231f420d8d58808b00a4083834d183232a400883c5004e011435086a90fee48342f040458052011400f80af1356031467140af804e00440148ca9050a1fea022c34d183232a4008802700ee08347f2829b05121fec12880338b760152013c0af11a6056401383bd006608347f2403382b209d2013c0e7019202bc30785e9004e00cc09c8011078a03c45828adb166a29bc0858af1155201145cc41398022009c1e28abb0272039c057860f0192004401383c520ea073e5968a6715fa2254550413981ce2b4a078cad516b2265c55e4033815e183c01940e7819202bc30c860f11a6009c00883c5171a))))) (q (q (q (ReplayFast.packedGroup 6 0x18f42f586931d96245448f8aa11822207400990752102176c7b38a848427299c0138b1f15fa301c569879505460e4c5968015042608dc0f64213866e40a4109911887272c3c32685eb0a060cdc55042a38f26009c58f85a518ae2cb4574863d05462ce40728674852b17ac245429195fa2c7c24e8b0e84cf17bc4e3863d05ad071e1038b52838316c42fb419d94722d2a025c04b066e2a8a0bcc5fb21d90256364809502e21b0436386151e8e184c0b18b5704be45dc1be81790752102a04ac01116b20bbc55e80950bd2182c30a8f470c262cbc13686c1168a06747ef862d038238cc91541c196ae2af45ac82ef01a629044da89fd154644ac1c98c8d0d123dbc47085050382071c57587590a5d067604a85e90c2a1b1c36086c901a6167c089908717861484338882709223dbc89540958d8e025438d90ff20fa16d42b98f3d08cd02560ce86c100222d6404a82671ede48ac86440958d9200445ac80d30aaa15cc83e809521421334864886306520d0478042678d821b24008889f08ce41dc24080771b5a19fc13341718d8e05c20ced247016616c4364801116b243fc267889f012a3dbc8644177a4a22d220b8c6c909c2058c1a385e507b2006478585dc805f1c3c574400d852210f4218859f0b4a16b42d4800d09ca00bc10e8ea2805f167c2d485ad0b4a10c421e800d09ca1eac792802f16b22bfc31e8171124a243c10f80cd015a0e0448989610cca06720b8c91912ba25ac3d887ad04f605da017c59f0b5216b42d28431087a003427287ab1e4a00bc3878a8c805f14cc31e8e571232245c4928c7b11c61ec43d6801d04f61cc4017870f074d00be1c0802f0ba617440b88435052a289422a42958542243c06680ad0cdd00363d58f2515d62bc453b83b515ba296400682951232245c4928c7b0542243c3d88a9308ff033417b4295852a2494150890f1526033405683811226255c462870308fd0a56482895d003a11fa006c7ab1e4a13944ee8aeb06ce26545108af1076a2b7452c855f11d2306c4928c11118a245c4ae89350106174434884330f621eb414a84ff0ee609ec63387d1196630b472084bf001a054a272c4e515fe145e3878a7889cb1eac79285470abe23a460d89251822245c4ae82970f621eb413d81770e5e2a320bbc4330c7a346c4fe89b502ed0a462d4829088ff18f42e88e571a360d9421a84ff1bd110f62d28b2f0aee2fcc3878a7e8863167c2d290330b4a167c46a86c1001d0bde1c080ac853b0d0436287950ff6041c35c80ae848b16cc588810d09da3a443048663003105e656a839501a205e444e82450b620a746ec8a86848b2cbc3d580110ff6091456a82ef01a610f417b8430887b0bbc59781cb01a2004417587ab048a034c2d5843d0bd230ec4b0866509ca11fc2b844e5965e167c7ef869288ff159c3c9443d85d6034c2d580d10ade15cc2da844102c61e5435f8d908863034421885e107b21794624857306ba0ca429b8bd488630e542f48f47187609044b183cd1d4d0bde1ca82eb0f5616ac25a83cd07e60fc46d18019117a0f6463d88ac853b0344177831d05d6034c923860b016603342d582f71f9a0804306417981a200445ac8ad505de0c741758a41136a27f406987ab117e25744b58179079a0f5c14e80b3078716ac25a429d95aa0e543d582450f622dcc2718b59148226d44fe8b2f0396180c1e18647168a1ae40a3404b85de097456a8431040e2cbc1ca831916422d8c2f7834112c60a74543881d009510c612e8b59068201aa1b1c6390c860d8a129c0df0016094a208c4610b6a11fa1b7c009056b034412e421f96420bbc1508aa280db1bdc54240039b8e16942188d2b00061a7430e862117863dc4036836f0ae1000e2d28dd90aaa145c21e83891b8e10c423380751c8a428400184e51f2a34ac5fd889f0a7a1fdc30384e5071203343fb87f1043e0c5c1e683f1177e0ad4208825d0e4e27fc40245179b8e10c41c485550b4a145c03a8d2e8a6b1bac70f45179c06391484444318b4a31ba0c1c18300410aa62fc882e84871cac6c5420798a6090c10387eb07f60ff42698ce90031090e3f58cff0b76205a103c5a50b7e1fac1548431040e1f743ef920509a619a415b82431e7d10c615485b10b7e1fac008825d0862145c67f851b963e2bf45338aa1150a0c8438845178fd6310a218c2a916a2145c21882a90b4a16c43f5841d0fbe134c33482bb0fbe18dc20e920504ba05443e2850f02d62a841708f3f01f6160447e88f688631fac218451785521fd2218cf5d0861081e3f582071032134a25dc33d097633c2289ca850de22ce2283cc43154114062a6864f01fe160227cc6631e1913b63338e8c89cf13d469744a58b3e31bc1a184a4899719dc28044c58702200a260c5210a36177a25dc6c302251096338866d0031106e06c841a87cf002412e43878cae372a0d7c3e707d20062010c021035e007a010d0c7035e0082146c65307ae1f3210ac3951225083e06c866a834b34c43c941498fe2083a0a2c3510f3104262da8461096612dc242821481df0cdc6568e2d0b7238c407781a5070e015c0a2828d029234fc0848079084a07743f8900c836b0cdc118830f17a206d408b44ad8d92025223bc5b91c05097612e847688c718f467c846281ef16b407b449d8bd614d2240c113000511fe25b84b30a2a) (q (ReplayFast.packedGroup 6 0x37d41bd8ee50bc50ea6032802f02a20ea44b48b5118f63fa40a8904c87531f2403243a7879a17fa1d1c06507223fa401781511ba6117c69c8b50873305440148dd31fd2117c4518ed4872f2c8431e8b2e8727087c59743918d761ae45a6806d16850e366ca8af2864f310c2108c6e864332f422486911db6230a05ec96f0cca25ac43e8925197a326c29881cd172a02f464043078fe60692181c46f164d0afe48c891f10fa2074523850113760afc8b442b59c0e15a20f5c34907d207ac78a82b483d70d241898ce51c0e07ac2da8c910832331215ac11724850a9e489847f121d0a7606680ac824f072c19381268517038c2b7423f8fee00220f6d09b166d071e5f0828b17c232b43fd834906a2014c208413b88c2317c09d85a0812300bc0e3808983da024411f808901e70a9c1794091805e024414e80f3047e00bc3a58b5315a606a43f6820d04ba2f84676851a81e7100414e87ab047e00bc07980110ff62f843c98c4301a217043ad40f3853a10043d5823f01e600bc15a83a31ba6370c3fd8be10f26310c2e09062856b02243a5804c853b02243a581ed053a2d42151cb330bda29b41b98b0308be0cc42818919123e2a9c492881d194e033405683811ce22a2c130c2a71f2d08fe0f680890e960a7404480f3047e00bc28781ed002209845a642919bb208b408185c3026a3132130c45f02a22ba457e8b5112fe098211fcae9047e0a4214eca4b083a1f941fd81b90f2a006418385210dd10a460448bbb00aa040c542870f1699040e081822d0682305c1878287133d08fe19e823e81e703cc19e80f3047f00bc62e8b5281e7022435c80f284272b4c5748b2d0c66299a079c0f30f3216a422c8b4c83db00bc5a941d59836249448b895d0f5a0aba0cec59f1892139c2b840f38112057c5a6802f16a6081c5968ad301121d2c0a88a67066e2a840ce8b51083a0e4407983cd102609720ceca67165a00446da829c81e700bc5a98207165a004458f8089169a22f44608c7b0cca03cc5a8801d04c103ce0178b53040e1d2c3f28a4b18ae18dc3d94089969a00bc0ce8b4301122d443f287950dee07b2044cb43005e2d340ce8011040e2cb404480f31776084c12a81d515d1084e0368b4c81132d34017819d040e2cb40088db50e9605440d48089053a299c5dd81510e9600bc5a6819d0352081c59680111b6a022414e8a6700da084c12a8ae884271d2c0178b4d033a06a4008808900da05441038b2d1b6a0a7453381d5a50a0a42044c02f169a06741038b2d00220224533834f06b630cc3cc8291073102263a5802f033a06a45698011040e2cb46da81190112072c3a5823f0d2503ce5a68a67005e067400882071b6a0224596821315a618cc5748597163e054468380f31542171481a89630d321a4c40e877b0c72256c58781ed1a3d03ce5a68a670426341c12e802f033a00441038db501122cb4569863315d21d443a7815103aa03cc5428f6f15f9084e017849b03390226017819d040e00446da874b122e31ec04481a9041a416a044cb4d005e06741038b2d00222c7c48b8c7b003a2ce448f881d14ce36d40a88ad305462a8415a87750112341c81a895b08e22a12044cb4d005e06741038b2d002236d43a8891910fa245c63d8b1f003a2ce4569815105462a8415a87330e62238c4928a3d13621d3c1ac8303161e084c57e8547072e243c2af88a118ce18fc044430380222c7c4dd833711310ad60a887ac854736d461d429d95422b4c61d831d12c2258c332881d0e960e540e58fa5082e0f343bd87e30c6e1a52109cc5f0b3e0e342cf83d50ae21b5c181420d86923172084caff0bd6493a017cb4d053a00bc81b85c115d21c04130402f841a2d4481b815102122cb41518afd042600bc5428c190b76169435c8b3901f213f432e402f82122cb41098c6f0b7600ba109c2a315fa04245968a67041a2d443a987551542084c2f98b1f01a209748b180f315a61fdc63e902881e70b8406c831d0776201466188bd01e5084e550903704260a8c57e8a6702122cb41068b5103da0ad456987f70f290ad606c8151072a2592151c109165a16c414ec79903da40dc109c70304c107e62e9854d161d071659681bf8b6231ba079c7750e621ccc07981c5037e2282084ca67041a2d4481b81f915a60a8c5508109122e31ec3b88de31af209741c086c5067a12ec67880171f4104261068b5114ce1a1c81b810915fa478c1098b0f078a40dc1068b5114ce042457e82a3154203645428321053a1ae44ff429d8872201415a8b1e82130a8c14e8a8500a60e4c5428687206e0424017429d8f8a299c0fc8ad30d0e083481b8351195a015414e42a394ce07e456990370546015462c8349005e041c54242a383f22b4c1a487990d0e08345a881510b5216d45878afd23c61514109841f122d084e32189870d261dcc08d895d1bf507e6343820d0f8a10043fd850703f22a143e2820d0d0e10043fd8b510efe2bf45f0802e83f31f14106868708021fec0fc420da06e301c10982a3074e0d047b7822d0d720154362824d049e0c3c057820d133d0e9e10990371dc60a8c54280530cfa16d4637810907271c0c59c42a39776084e0138b1f206e2bf41098495165a0a8c58785ed15d236cc7348260854740dc0af8213804e2c7c57e8547180e2b4c81b815114ce084c3f88b2d2436) (ReplayFast.packedGroup 6 0x495c63d8de30f460e2c3d884e300e209e4016841f11520b8457f887102e628ac12281e5016309e401688a90f4608e447e888d0aa2153c40740078056001c4fe80a316421eac1ac808f05d6495c63d8de30f460e2c3d884e30bd201c413c806f005a107c17086871b0a441c4178c6710e602c40fd832f021a06ba058c72903ee2cec76e86b9049101be015818f19860e2c1708b5513fa29a4051832500de033c63d8de30f460e2c3d884e300e209e4016802b083e22a466182e1064a0354408883310e21b44433888d185207ec11c894502aa30440bf40a380e231ec6f182790f460e2c3d884e3005a107c05182a880e300ac1c58cc316ee063c5aa832514d20b8417a8c7b0f461ec42f480cd00e22bfc2ad841680e315bc2db824a8057063c20f88a9198631ec3d1838b05c2378c3d8888709c61cac0388557016217e40be8b7705ea00ac40888331092223412983250c3d05f605888a918f60e2c3d188870f62378c271841f0bf200b4419888d053e173c6f840b180e2155c63d87a30716023c3d88de309c6221c20f8cc305d602c40be802d03ae08dc191800903d21a1c43841d7816205f463d8de30e561e8c1c587b1110e22a410240b198f6063c4ba8de280e331ec0c78071011e2c043d1839b16ba02c41c587b119860b8400381d708720bd2038c0b118f6023c6f1872b0f46221c1c587b1115205f40388b05000e08160eb817314560a7c0f288e51111075e0168c7b1bc61cac3d1838b0f62138c443841f11520b84408883310ce21d444688fd040a0a7c061823c80e305f40168c7b1bc61cac3d1838b0f62138c443841f1152330c170839b00e220cc659888510ea0a7c0eb82f106460814005823d83ca42da0ebcc7b0f460e2c3d882e1087105f663d87a307161ec46f184e3110e107c4548cc305c22ddc17a8325005605f440888331092223421c8252816331ec3d1838b031e1ec46f184e3110e107c4548cc305c2172c48985f9047a26644f08811106620bc424888d01462ddc17a832504a5028e63d87a307161ec445482e104e5023e20f88a9198631ec3d1838b0f560b8400880b11bc61ec427181d701462fbc5e482f103d209e4408883310ce223404783bd053e02e416a82b102a90b5604383d1023b04748b2408f98f61e8c1c580b10f62330c0eb80a303d2107c1708bef1bc6138c5e4827910662234454808f053f1e8c1c582e106d628ac14f811c811f1e8c63d80b11bc6330c04781d701462f2413c838b0f6207a41708bef09c6107c2ab868710e20ac62e788fc8147378c18f8ad50e56028a0ebcc7b031e378c4ba8b54816302c404787ef031e0dd45a740b1811e1fbc1588cc307160b843d18c7b011e02c45e48bef0022107c45481d7169a2c7c4fc8de30f62221c27181e9105e09ce13988fc83af023c3f78eba81631fbc175831906460c94058920109a60fb416a842f03ae42b2139c5cf0a560794515408f871631ec3d187b1002209cc04789f284e7004463d838b06b2378c3958420831f09cc0c78c7b1bc60cfc10383bb0e562ca461a8b1a87331474393433f802209ce0c78005168231ec19f8b58831f00141da8399000a31ec1c587ab04e62c9c0c789130b622c12139cc7b0f460e2c103827288631f74635875f06b910865978b6316410eee5978c3516410e660028dd900ca081c0088c7b0f460e2c139c7b1011f1aec6da4005811e00142d88dd900d500160478c7b0f460e2c1ac80050d9a0cfc8088b2f16c60254590400584e60014033808f1e661f143d581c70d7648ea002c08f166e2cec0028f6f0dea03f2139cc7b0f460e2c35c86c12021023e63d808f005209cc1cc83bb11fe1ae459443bb84e631ec19f87ab220e35321ccc08f18f60e6419f8afe87332fc401442738792023c1398c7b07320cfc56a4399977a00a2047c273198631ec1c582e107322bd456583bb0fee1ac452f808f19fe29f21ddc7ab08be35321ccc27318f61e8c1c582eb06b20e6456387c50f561ec482c80e708bd0e6663d838b122509ce63d860111520f4c38b81731ae6138c8b282e104e6107c66187a307160e6401580b9106620bc6338875111a211c659842107762dd42188b77063a037c21cc55b11f910c60f2843104090eee57f83bb05dd10c6300817307a60bac1ac823721922f4c08e88bb010e1d5460881550b9a1f3a210cc7b1ae6180427188a907a61c5c0b982e104e6107c1c587a3198645941cc802b105e211c419887518ce02e406685e90aae312406f831d17920794003832f840a1cac4fe832f16210e6617882f506360c7401681e505de20cc5ba8398883f017402c807d00fe016c03d841f10fe31ec6f1872b1481107e35d8a3c882f0b843d188fc817f02fc51a43e9802227a21eac4571c0615c21dac0111c910ea681284990bc90e8e296863b0d210b9e1738834873321d41024397a3921ef20c7cf250b121ec45af41578326063c0ab84cf01950ce687c90d5062106be19c8609062210940d784c10b3107ae0f58326837b20b459b408b81161bac0de41eb85a207aa1bdc6eb0e563e6c4e342fda3f60cac1cb863d056b1bac58e41eb87220d2468f87990b820bf40f5816b056a322217ec3491a3e1b0417e42899e4a034414442fd80ca0e4404c8349073225f462c805307460ea431b81b50bfe408c2b481af08324a1c5e8848505fa))) (q (q (ReplayFast.packedGroup 6 0xee2928684807300e4500803d13ea27f437f80a8807300fc4f6803910f2029401d89e4807f029c4ee85bb13fa023c03f89f08073029c4ee803913b20b4401c89d911d2029c4ee89ed007e004410687ed13d227445f089e105421e6c4e4403f93da00e44ec80a713ba282401f89d10692316465680b113c100fe4f6803913b202ac603805113c223a405289e50a8a036c5048643007224544ab808112e600fc50282890bfa26e46bd828f130e1ec434984db04b502c605289e50c8600fc461887d12d600e44ec89150fe627f450285fd1af628fc3b989868157029c4ee8be10b6a0c1a01dc03b007e16144dd8643015500e64ab80a713ba00e410385bb147628246378dd9140a27441c88d7313fa1cac4f840398802215401e89f5014e277401c803b13da02c44e88f03066e272409389cd01e610540098298816302c44f08855014e277401d89f70bda2722058c855014e277401c803b1ede16d45dd89cd18de27244e880b1024e27b2058c0a713ba27344ab8207002a28244fe8a050e0618044f885e9146d02ae1f48a08814f00f44fa80a701531ae44f840a78e0227f2052c9fd014a2734053882913b9029e047870113e10296047870313e101fe6ec8703139900f64fe807f011e27c401e89e50dde1bc44ee88291399028e29084430921023e35d89f880cb4a141a6821108e2062c4c0403d807600fc01e89e90a9a019450480a3011e081c2c389ed10fa246405287e50fda28144fe89d90bde346c37b89dd139a095466b89c8814b028c67f89cd0dee27f2051ca010de627f2032c03f007a27a42a6803b0c9a161c43e896b0aee01943a689fc811f193431c802b040e27b201ec9fd007a01fe3798a00807b1b74014803d0b62182c4fe86eb0dea27c476389dc807b0044504807f11f624ac4fe803d007e1d3436f407f802228244f68643007600fc2c2407d886a237203dcaf30bd62c2202ec33319c610a417f405b8caa2a6a02cc01d15c9014602d805900ba01ec03e807f017e29140478e35014628b401480a900a22884486811c80a3028c51680bf148a023c01480a9248e112405980cd0b6201440858a2900f601f402d807f00b2017471a80a5014e02ac23984a311b2217c11281288153023c05180a9149214240858a2900f601f402d807f00b2017471a8a3101aa429c48a8c11147e1d3452040a380a202a4524810b145201ec03e805b00fe016402e808f1c6a02fc52280a31422029c05585cb0f4202c451880d50bde1a5448c8917077e249463d8a211ede28943d882a105860e0414e8a14816301ec03e805b00fe016402e808f1c6a042c51480bf148a081c52680b10b76288413b8a40816302fc52280a31bb22842028c0bf148a028c5088a0d06aa01442de8a3080a3042c51480bf148a023c50680b1005228b40678a4d0c9a28940548a490be601ec03e805b00fe016402e8e350146284405380ab1d560efc48c8a21124a21f42e0805113720e8446140cf941a02c451280a9149202fc522808f005228b42f980a314220d5403d807d00b601fc02c805d1c6a042c51480a70156081c51880d51d560efc48c8a21029a21f42e08c190fda0552058c0bf148a028c7168a10815302fc52280a9148201ec03e805b00fe016402e808f1c6a028c5088f6f019d02a605f8a45015228743f980a319fe2842054c0bf148a01ec03e805b00fe016402e80b1142a05240548a308293289405f8a45016228540098401011e00a451680a31422029c2f584630f062932058c401017e29140478029145a2894520807b00fa016c03f805900ba38d40858a290146284405582eb01620364506814906aa28c406a8eab093a2464510887d02ab25341c740b1817e29140478029145a042c1658a25148228a405580b1029228c42f582ed1d55052650680bf092a2912058c0bf148a023c0148a2d021628a403d807d00b601fc02c805d1c6a0294053831d016204a45188855040e30443208a4c821702fc52280a314220d04085411d90fe1bac520410b948202fc522807b00fa016c03f805900ba023c71a8d1f019d040e02a810281ab18e43218508817f290437986ff017d033e37a8a20818716e47488b61035a0622058c0a5014e28942a385eb083502a60a488a0814701ec03e805b00fe016402e808f1c6a1bdc520408f80fe01f403d805d00b2016c36088a0810f115c2b640719b260082032c9e917b62792016cb211afe2c42015c02d005616ec032402d805a01966ec806480df015410b402d805a2d2c03785b502ea2bc2037c02b0b8216a47248b4100ca042c5af8a6f166a2d645a986c1162e2c140148302805b1b045a9402b95e239242474007811e00ac5ac80c318f61e8c1c580070f62378c03888a919860b84016817303d20dac5158319064a0c7c1e681e514ae276473b80b1159100b663d80071bc61e8c1c587b109c601c413c802d083e22a4170881110ce23f404383db07a62764051806f001602a2043cc7b0f460e2c3d880711152459438b81e5010d030e63d818f000e1e8c1c587b100e222a41708ad707a6459438b81e502e623f4043c5cf00df01c463d8de304f21e8c1c587b109c6107c0168833111a204443388a905c208e40618155010e068408e40078f4601bc01582e113fa028c5908007165e033c2ab88fd0b4e3fd2067c02b165e27f41ac808f05d6) (ReplayFast.packedGroup 6 0x1ec413d9285019200a40dc863d01022b9c5758a9314b21d3442082a081032e7c0158557005206e431e85470f560a242fe8279136a2d14177821f11d2306c4928c11122e029c32382650866020213ccd1b12322494670842684e74a144b0866512ba24940158557019200a40d1c1b9043e0a5c31e82a1034505be05c816f02a501662fe896b12d225bc4928c7b0cca0a5468d805884b70244696809c84af154c4ae41fb8bfa1eac35d83ef06962a820d2c5a9034906a60d487ed067a112c7a78cf10a4a3af2050ca9b1546294c5498a95153a17ac3158ba4802b041c00a81fb04ae1fc412d8a9301422ba212dcc950fe233fc337425783f6041c3f88aa301422d320fdc1fb020e081c015825d0fe233fc03541fb820e005435181fb17b9005600a8106817f23dc43e8c1b12d632f42b0844d017d094e3608090838725a4471896b124a17d42b0816f0ba5029614682650149048e01486c10089047621b89590d3e3482083c11d024502be1a88107015d048e5ab81230baa2cfa0bbc7fb0809048e09186b91385048e09182571a3d048e35c812316be2c542f68a6d04a60cf41688cad02ee2ccc7f1802916060a243e481c312d625bc08d86650661094e12983b704af0d041c8425395b217b4536812316663f8c12985b500522c0c16581c31d960c9c553425382463f8c5998ad90bda29b458a879918de3dcc553817f00522c0c28181c38bd228dc22f412384a6095c1038b33002206e42f6849b14da2b6415c8b570386347c18c83411ee60cdc5458aa70822117c58185471d960a8406c863711e636a442f881d02463d9c73880fb079a0e041c183171ade2b020e1c25704a617b40e1825b0b6a3dbc029817e84b7081c599825704a617b45368b15038600440dc854d06e6126c15c8ad908be2c0c1988ecb12322a9c492887d066e0b0c3968e6b019a03ec90c8ce484a72cfc52181c384ae17b412b81c30b8a081c12b825b03860ecc58a87ed05722b645ab80110545070e12d87ed14da2b6412b8aa7038609cc129813284e7121c1038f7117d210dc3ea861b00a5070e1038b150022096c3f682b915b22d5c12b80f30546014c20881c284b7095c1038b3300222f8462b845f16060dcc58a827314da310c553850304b509ce6768256835b06b415e4051922a0b9c028425796ae2bbc12b8701167d095e12b8a8b15de1c3c5ab425b89362b6212bc25b250a29b412b8b03040e004422f8cb1166606e40328aa70542306c48b82ae84b700440dc82571606151c57782071666117c1b9811d210621f448c8d1b16ad095e00881b9095e2c542a6820706e62bbc7168cb10d72420c43e8919040e2ccc00881b906a62d5a129c207166600440dc845f1606151c765882906e5094604f87e2849f31f40044245848a092431b82bd00561aec7ec86c10f8a3f843758fde849b06140104249807e09245ec86bb0489060e0c180ac84970e041c280ad04ba060e1fa8ba703063222124c249024200fc0dc824b0c7246aa125c7af04931b04122403f802200fc3d587fa82eb3c5485041558d7a058c8bc4121965608f4586403f8c6e0914124803f11ea374a01fc249048a05d411e815702aa0974090803f002200ac35c8fd907a60e143d18795063212f41068a5d1c3229ea124c24502ea08f4185417582aa18dc124802b0fbe1f6c47a876102e909260aa8121007e097477d86c11c5105560aa801100563f7c12286bb1fb21bac3608fe082ab18dc6e987df0fb60fe40aa875f048b2cb411e8b0e824309140908b2e848b055c395868b047b190c31c802b002206e211ccae313422caa11bc53315cd05a63138c2b0c2a3d4c0b4883e844b0934143824e80e31fdc19e8cf107be01c47d0420d8e560b344af4205801a412a0fdc3410af507a63f28ca88373398458d8b210be20ad209ec3491a3e4a1402a842281ef084460c81b900aa04f472140c38bda16b46ec8057018603da0f2cf7302fd075e02a81b984220d341268251055a2f2c64841af81ca0e420d6c025040e0fac218409f813e026c194417582ea1d7c05a418f86fe0acc027418d8b3e05cc6ec818b8d7a06260898ce482ff118425984b70a2a35420bec4af125a43ca0bac76f07fd04ee2578015082204ec029417382e6116c2524173894a1afc240407780ee16720b0c3f5078e2e9a0abc285162102ae836919880d302ac03441558652095c00c413f827e29d209dc13b0821053629a855d150d05267168351195a01542118c7c827f2b143878ad482532b8c53f870f165d049e5388a930e1e2a8a08ec6c116a102d61fd80b48217058c1d440db81222d3a05dc0bb003101d6212818d1ee1008e01186c700e9008e03a802302c2035604d80bb87e6013a04ec9ff0f5901d60b0807522b20fcc120407580ea06e40db912301aa137a03ac09d017606e489184df09a201d40b0837f02ce07c46c781611f9a15cc0db81b901b60be418a40db82c23f342b68573036e06e4722813f062903560b0837904821324881815700f102f635d8fcc81170e74326808b164100e601c80bc80a3014415f405f8072014402f40cf80720c0205fc03900a20f72031c03900a2018a058c0391c0102ae01c8051054902a601c852a814f01445bf40a5807201445b6408f8072014426c408180a200e441b407f80a2319a01fcacd06c62b2201ec6ef14c9)) (q (ReplayFast.packedGroup 6 0x1f424d808100be25744b086650d2613a405f811b085a299202fc08100be02b43c8800d00ca01f424d801103721e845cf85fd23fa244c05b83810305020602f80ad0f2201f4032800d002206e42ab80811cd602c4489838105fe114c672841302e902c6366800d00ca126c122801103722e7c2fe895d12c2249433280bf01620302040c05f015a1e44006806500fa126c00881b9173e17f404080b78022244c2e3838107ea262c5d340ad801a019403e8557093600440dc87a1173e17f43d5879506320cdc05686bb016e2a8461d814f07ea15d205bc55704ad02b61a08337001a01f424d80dc80fb0034056805f0b8201f405b8ac50fda06b457440b78022092c1ca8a9280fb019402f85c1015a2b7c5738119048a003400881b90f42151c5cf85fd0aae1eac4898d3512ba255c492887d08fa23142af872d025a02dc2e884d70332040403e884e815b0194122800d002206e45cf80ad0bfa244c16b80d2815b017c2e08065048a003400881b90f42151c5cf85fd0aae1eac1c0811f0fda034c68d8919122e11f447180cd0ba602b40a58ba72155047e02f85c119fe205a060c7a10a8e17f4489895d12ae258449288c50cca157c2e883a306ca346c21a8de880bf017c0328381001a389c122801103721e842a38b9f0bfa047c48b80b111d22314060411f870200440dc87a111c603062e9814b174e31bc85540b18702091400680110372151c5cf85fd017e346c05882a1072a295c2f68ac4816302c466b8561053a2a42058c12f194e0334056893280bf00340328e27048a00440dc87a10a8e2e7c2fe891312ba255c4b0892510fa231433285d3017e346c02f8835018202c4637811e81631b34122800d002206e45cf82a105c604bc64d89b9039a0d94058412f9ff6297208fca9706422a4a02fcb9f0bfa0194122800d1c4e00440dc891312c2199402f80bf85de335c56a405f801a00440dc8065048a2e7c71380bf0f42151c2fe891312ae23142e889610cca2574492855f07460d9421a834500be236c42140bf801a00440dc80650a8e2e7c3d58e2705d60d84250825d07ea02fc18880fb1226257443e89bb178d02fe1a1834101b9019600680bf1c4e15640328dd918de03761a2800d002206e42a38b9f0bfa03744ae8963124a207410f8427060a0e544e780d70e06294206ec7a11ad61ec461d812f201502fe03285a917ba003405f87910fda15642d480550c8a019400881b90f42151c5cf85fd0aae1eac06e83f507f60ff48fe8f8b12ba258418689250cca3de432f856109e6033490680ca81bb02fc3c8800d0fda16a42ac8065002206e43d08b9f0bfa1eac188830f022a162c11480191f1227fc0ea897b052902fe032800d0cb227fc2d485590a0e003400881b90f42151c5cf85fd0aae197c492895d1d0d01960068065023e030a032c6bb00ca003424d8ad280cb02fc006855700ca0cdc735818a817f003400881b90f42155c35d8aa1041e299a05cc3f506820f02040c95d124a155c35d842a80bf151c4ae895712c2249446286650ac2174c66b8c550172037202ccc11118a1f343e482650ba2174c0d0850b00bd00365cf87ab0aae0a242fe800d048a020405f802903720b2c0d2805903da25a409e8c7b11c61ec426285d283db2e7c0068245010202fc0d280590aae00ac3d5828900c71aec88740598aae00a416581b900561eac14485fd08160e7402c825b092e07b43e4826503f625744ab892510fa32ac10f82a1070e190403141fb8bfa1ec447f8c3b0702097471e83771aca0cf46788f4f04c60de411a8255002d07b62ab802900561eac14485fd12d625a44928c7b043e0dec01c41a58056003405f8557005202041228b9f0f560a242fe83cd1e5e25ac4b4896f124a31ec332821f06f6346c0d2840b00720e720d2c02b0f56155c144800d017e0f34797813d07220f7c78d41a392de199468d8adf00722a4a09ec96918f602045cf85fd0d76416a05fc557173e17f4015800d048a1eac14481a280bb3e5c20c805c810302040068b9f0f56155c14485fd017e25ac4b4892518f61ec41c080ad019a15843608fee817f00342ab87ab010209140158289014f1f24360802e81031eac2ab808103d6205a040c557001a00a4165802b066e0bac12287ab05122e7c0fd8557005206e40068245173e17f41ce805904aa11b450b8b9f0f560e742ab8029059606e4122802b051217f47978a3f079a322407d8037017e07b202cc5fd01fa01640f78ba1033500365cf802b0f56155c14485fd01020cdc0538029037218f40068d1f027a03f40f78ce10dde2cea09eccff027a03da006c029001a31ba053c0a70aae1eac5cf802b051217f40d1c6c10d72096a053c15f0aae02042ed8b9f005618f40dc80d10d82097435c89ff01222e7c01585fd0aae437c56983a7081102065cf85fd0aae1eac04080a712ba2584492866504e6057c0d2836f034509e654980d914b1068e0d1802a84e7029c4ab8c1112ba24940408b9f00561eac2ab8289005206e410f85470c7a09cc6a1842684e71eac13c40a781021eac13980a704f326bc3fd899b07cd09ce5cf87ab0aae0a242fe86b90d820272053cb9f005617f43d5855705121ec41c080290372151c31e8391081611b47a18c3b05420d144748fa1118a34a2040cb9f00561eac2ab82890bfa0d0468f8273138e) (ReplayFast.packedGroup 6 0x19c22f8af70f62257443e806f01be0fd405c83111c2e2bca037c085020e00346b0806f00cf019c083406f8f8a33fc083800d1ac21fea033cdd90682371c2dd806f00cd02ee0068381072a114c54a404d837200ac3d287ab0026175c00a862f027a1b346ec80e50d7e374c33d82cb221e053c57e896f0cca25a4471896b10fa249404281b90f4a17ac10f85d30ba2157c34881a3029612e4224852904aa02ec02684a70a4d053e3d58015165904f63d58015165a2bf401581b90c7a1eac04880150bae004c3d28b430bd61f244b5896f124a199410f8d1b023604ce3758ae4823700ac2f5863d0682095468f869309d2046c21640a1801a041c04885d7002600540dc85470aae1e9405085ed025a374c099834118d203ec30b83e316122b2454b807b1d9504ce0068091002a014c5968b0f025f17ac5ed896b12de249443e8665197a1124026412d878a04ca050c557001a041c35c85d7002600540dc8ad3025a0f140af80a114ce04bc19583670e120a6a097c00d0372151c49380150aae04bc88b8478825f003400a85c9165904b600681070122004c1ac80150f1a06e42a387a51ba62c3c30b8bdb04b225ac4b481c3124a21f44718b2d052a17ac0d18cbd174a174c2268769152504965a68b430dee25ec7b78a84824711042b684770ae5047e01387ab002a04146e981510f1a037c080910f12d2238c33d862f002617a43dc86290c4e031c3658445088e047c22880bb0a4e15042da8bbb07a9047e0dc814b03f104163f283f682031e543c983410b6a2f7207bc5eb15f9037e0158b5c80f330ac03c40dd8626381c67240c78c5205a2043c1b308d101e60438078818b09341bf40bd86ee0dfc1d88020816f0adc15d834706ee093418b40798ada15bc22e84eb00f102a67b3835f1ce1029654a833515e500be017801481273ccc1038b2b00222c7457d80930bd600340908b490c6a07ba049cafb001a2d243f289ae811f2eec014400b8f3e0294422860112c219944ae889d072a023c00582e305e2335c06f408f8c02255c462879f0f9a0f5c1328395014a023c0dd80a90ba605bc049408b878615bc0458570812709bc1728152811713d4318818717550206017806d81260d1201dc5b1010100be033803b166e00bc2d88dd90a6a2d1201dc02f00da081c01580bd00d6097436387ab00ce03141ce85b105d61b2404580c70c6e00ec06e80fd016e15bc23981b9096a0f341388190818f081c01785b100ce00ac05e806b04ba01b406286c70d92022c07b843e811700ac1ce81630116031a07bc2eb0f5631041a3808b01ba15bc07184eb096a0fcc00c81d9111500ee36486c7040e00ac1ca85b105d61eac31b80c7068e03742b7856d02e213ac25a845d079a0fcc03c8369003200ec12f8729073103762f48f290c161804120810512ad031e3cf814b02c6031c0dc856f0a9a17a41408600818b081c015806b04ba16c4175800309f21b242768da90032100c1a385ab0d360e2205ecddf005d02de3059247016605c487b406d80ce081c015802f0f5627fc6b98957182202dc07c820700560fbc036808a816f2d0c033851280db3dbc0014067805e16c46ec8f330d7601b403340718b62182c92380bd1d1e1afc0b1405f801a356a022c00d213900be00690911aba00360068207005602dc360802f01ba01c402f855717ba306402285a50372031459c40b781ba01c402f87ab0aae00341038289005600a407e81b90a8e17cc05b88f717ba30642d2808b073a47842bf8f051fb90376006805f00e20374073c6b9102d037607380f6818b17cc2ab82cb018a3c443958aeb1622113c68c8bda818b25744ab892518223f1c5ed87ba816f01c460d8c7b054d01c605b805f17ba017c06e8055016e0034103802b0aae1eac09180c5037211b420585470be60364286892512ba3534300891304ba0d141c0807081bb371c00640b7816e06e4731800d0792371c35d8a6701b22b4c6c6821481832b14564827715a102de2ab82d280bf00342dd805f010337641c8405f801a081c040825d0056017c03586b70019017e00685570f56081c2dd805f1bb214f2058c25d00d600aa040c00d05a200342dd8dd9001a081c3d58557010216ec02f80d1037217cc06080b101a602da060c00d040e1eac2ab80810b76017c06881b90be617b406080b7954602dc56a40c1801a081c015855701a206e42f987ab05120cb432686c104b502de0068207005618044ae8925113a02d463081ff1616080453d40b585de29443818a62810300342dd8dd90aae04cc3d58557001a020406881b90be6081c015840b18e60d14300895d113a02c40698a6916762a1c10081fe8163212c29a86f7166d02062dd820700bf30640f5404d8d2213a42948caf1185007666b8a66801b017c00e8343001a01343b180b506710136006804d00bd007602f800d003a0204056cefd09950206006805f003a019603e80650fc501f63b18765024a0062032c0b5091a3e7c2cc401d80be003400881b9173e17f424d806512260e0400e81830d8236f200ecb9f001a017c24d8065002206e448987ab06c2007435c900a80cb003424d8b9f0bfa09144b08665017e2e7c2fe89610cca091427486910a521a4c006895d00be14cc00881b90a8e24942af844910fa046c4618a5908d603cc79b405f801a2e7c2fe8065048a)))) (q (q (ReplayFast.packedGroup 6 0x19c35d86b90bae00540dc802b0f4a06346e980e7221e38b416f40678d8a1b24092800a80b305340de8b3a8007020400186bb067a33c47a783df00b21af4863818e80b307c46b7837f1f9e0e9400f400381020cf46788067000606e401587a505fa47ec2f78059011227fc45140898d8e421202cc33d19e20f7c200802b0f4a0d641ce825b0a9a1b1c02c89570f620e046b290c71f41020603380030f5606e401587a50016020417e834523f61fec2f78e3108da072c044839d0d26246448b891510fa31ec608893b18763cbc07d8c090815022600580030f561fec69540818d761eac00180670016071c01581b9165a18f42f787ab0ff638c41f7896f0cca084c5a6406f92d625bc43e8665137613a2033c6b90016019c2cd833d1405019e00587ab00061fec080404d83721e9430b90028007000c02686b90d822ce2026c04d0076002a026c00b011a020400185b118de2a72001c6cd001606e401587a50f1a0134001806700de022458881791546051c5b98957182201a45ed4089829a01be6ef800a80cf002c2d88dd90056000c026814d0e561b3400585b118de06e43c6832d00ce01a636080da80cf2f6c4b48c7b1ae63fda001c6cd001616c427680031ede13e4201806702990136005808d009a201a033c05302390136005808d00931b04569400b81a20d640338107001a01bc015804d01120284024800b15290126050809b00d21b24024833701ba1aec2b4400b820e003457d8401071a26640dc808108be002c57b40a18d8201a204dc067020e00340248a79068635a456e870f15fd022603486c900ce041c0068ac7067a33c404486c722cd02260338107001a2b1c19e8cf11e9e01a402686c90092005c1a386c1046901360348067020e00340248089158e0cf4360804c8113022403381070b4a00340348c6f08022a54360802e81131004033810700de00ac024800d01a2117c0448a950c02258c40e809b15fd0226033806f00920344102810680df019c083800d01a2012410381a907ea117c5638aff0112258c40e806f0aee026c54a80a5049615e204dc00d158e2bdc1ca80c3216901be0688067020e081c22f800d03522b1c0378089801a06e43d08c3b0f62092c54a406f80ce041c1038245001a2bcc06882cb15fe06a457b845f03721e84024895712c2258c4628665103a174c328814b15ba2e9c2f683810af101a60338107001a2bf2033c7ab002a019c596806715fa01a4033806f0f56005404481510026012406881b90bd6026c082802b1ba61f245a18ce1161e1bac01c83911539026e03380690f56005406886c501361f941fa87dd0e6a021c28f409b814200aa037c0d105961eac00a85d7002606e457f8ad505de2a8c59781571f65019e068806905961eac00a85d7002601240dc86bb0d8202dc03385ed013610740158dd300de2bfc56a82ef15462cbc16c8b1080df014c07a810f00de2bea087c5eb025e38f4288874d021d04be3d287c919be02f204dc04900261eac00a80d1059606e41e683f50056374c3d287cd12d62494164809b0dee0b3a05ec12f0bd613a205bc6bb00ce034405e83f1016d02f638a86c7009217b402980690f5600543a580d10d921b0435d85d7002606e411a80bd079a0fcc1fa8d45003200ac6e985190fa212c44b589710892150c492881d0f8642cc1c0836d0af102f618b80d10e4602f2053c7a5122a3044053409b87262bfa037ca790de22be2034c1af0092019c096878100ce16a409680d10d921b1c6d48113210e120c034809b07e605742a540698f56005402086810fca3aea033c04917b9013636486c7031101260688341010a019c3d580130bae0054024806f0172013403480e51a3e4a1402a80ff1e1e1f0c039817b1bd903fe1d78bcb1bd901a603387ab002a012403780d10172013435d806701fe095409e801701f61eac00a804900de034405c804d1bb201a42eb8013010a0d040dc814f079a38446c4837905b637b47a98b5b095212ac09a84fb0082131c021414f80561e94797839f12d625bc5888b09161a199408d413d80ce03fc12a87ab002a012403780b901a2374c0268dd9037201a42a3802b0f4a175c009808506820c441e683f31e5e0aac0ef896b12d2249447182c90d7604d45be8b5b027a15842e980cd0296065209ec1b90bd646ac23c41358f860ebc7a98bcb1bda14e426184a909f503fe03387ab002a012403780b901a2374c0268dd900d200ac2eb8013010a0d042e181350d7603fa09ac1351f160c346c482db0f1637b207fc1b90f4a0d0418883cd1e5e25ac492887d23ce08bc2f5821f01771bac0f740b98fca0e5c082406980de019c0098a950bae2b1c068802b0f5600541d68aff15f61d340dc87a50f9225bc3328af7068201a468f9285048e31fc52d40698f5600541d68aff15f61d340dc87a50f9225c440e896f0cca25b4475896b10fa2bdc4cc8341059642a457982550c96185c52d80fb01fe072c18e84890622137434983cd00d101be1a080d103721b041e2822d05e631a472a83cd01f600ac1cf80a115e5002e3d083951876238469a89570eae0724608800b080e1f32033c067020e00346b08085068201bc84e8dd9042e371c019406f820e003457f8d6106824984083800d00ce2be41fa82f3211d019e083800d1ac22b1c06881b90f4202141a0878d0176) (q (ReplayFast.packedGroup 6 0x1cac0348efa805f00540068207005600a457d81b9183216942dd8af300762b72002c03d002a00340118ac7005e00144e58a5a800b0054000825d040e00ac00288bd070a0f4c08c831d081e0b046ec8033196d00f6000825d040e00ac00a800d00462b1c53c803d152a001445e8c3115fd00f600a800d004629e410387ab15fe07ac0cb403b88e6025a011cddf040e00ac000825d004601ac0df8126804716c43cc833700760054103802b0002097485590c9195a0c6405887a314e22a4454e83d30419008647b8ab2803f16d40bf40198c7a3e0c71b4017922e004e34886930a6611d2005cac70bd62b32001c66f1525000600580010022008c01580030d8e05c436086c90d76185430586131e8e058c083917704be1fec1a291fb04820d1c3cf837d1c620f3400c8381075611b4643840b1c9a0e72001c0010016009c0098337067a0d0c01083c3000609047a38fc880070004013800b003e00fc009833d06860cdc01083c3033a000c00b831703e6058c361843e8043004c19b8001004e041c01f801f0686000c0a8800b002200ac01183cd07e20064010815b0b5602cc0ce8245007a048c0b186c5087d0086013810702a20044015807507b217a43058245004100fe00f8013067a0cdc0008027020e054400580110056008c03886bf0d721af40b98163007e0f341f88feb00322a844ab83d9145e01b201fc6bd0d7e058c027809f02a9007e0098f7306860cf419b8001004e002c2da815900e60f5400f86bf0d72225c0b183c302fe0fc403a401f803e1b140018780803f004c19b8343001616d4000815900e60f547b9802302c609041f883090082032c1ec856b1d05004e0058cad0016317c0058001193a000c00986bf0d721af413a879921421e5400f85670215007e000800b0d7e1af40b18027002215cc309915d0ff5004e0008027020e09140a8800b002200ac01180130d8a1b0c0b1801f079a0fc402083d9007b17a4010c1a70139007e87c804e802710fc001c001004e041c008802b0016008c7b783410556000c1e683df17761e6462f80550b62004c6348feb12ae007c2f48f47125244b200fc003079a002c7b783410002317c3cc85b1002200ac01182ab177601540098c691fd624544908c4d03e60f7c0138107007e0f640ad816306e21af409189ff1c7607dc5748b39007a1b4c377849f165631fc5684013861a005c112915a800702141a080010016008c1798e110622013c0b1844520d6023c00b400180020fd40018341010a148c1888013009e008403981850301004e0dc8013020e00040d483f500060d0418880fb0a460bcc10386c70d7602248639167008609245d3822707021f7400f85ef033e2e744f9401f8f421ec44ae896110fa19946f084e8802700041fa800305e6002c3f280ed0209000e00083f50016000c009801f0fca107439a8c2b01da149404383af058a010200fc013000600041fa81a9040e01dc00f8193009a05ac644802104fe0dfa00fc3f517122e9c0c38021062e0acc11a86c104d1004e00180010352081c00580c700ee1b243628013009a2e9c1048187003d01360c983ca802700041fa816b00263222001c04d0d92002c000804d0d8e000c1fa81a9040e01fc36086bb24560f0c0458c490ae616d409b8d2f046a22cc0b0404d80020fd4103800b009a019c03c81130882155203cc079218e005c2208fb480f30dfc120804f1a820942033c0010016000c1fa81a9040e322418883430786022c62485730f22110422587dd02ce147a026c00107ea1b14026831702ca35bc2a581850412007a026c00100060fd40d4800b002639540b58343078601346248116809b48140db8b9a802707c40628d6e80070fd4103800b0fca107439a80b901da34ac3b1851f06ba355c14140018372002c01587a50006041c00980670102013436086c3012201e40788b0f000201fc30b80fb013616ac050823b0f8502860408003020e004c005804d01e2000403386c303721b04048802b0bae01e4587807f0c0e2f6c4b8881d002a0e04098409b801615bc2b980cb0b6a0b1c36a87910f860dc4188407f8b720a2a000c003020e002c31485e9002a01e46e9804d0d82024403386c30bae06e401587a5161e15345ed896911c6174c0a580d503ba00041a1916701c616e40a140018006041c00985d700160134360809100f22c3c00a8b2d185609b42f4802b03720d64303800080f3000c0058067009a1b0c36080150b3e044c5e1859505062032000c63d0a9a1e945ed896f111e17442e9866512d6216430b80010d261a440b68e1d09aa32cc03f404d8102019c00181070bae00540dc802b0f4a002c04d859f0b72374c05080ed009a17a43dc8c2b04be36241be83cd02963cbc4b4896f11c619942e9854d09d101360058003020e019c040809b0b3e02843638079009a3c3c3e184eb0daa15ca026c00b0136167c0018107002a019c040807901421b1c24980ed0f2216e402a867b00563d4c0528ce501f6005c02190a1009a0d1c00c85730e96130c2778526814b175c009808501fd028600580130d96047c09183b12425026e6ec8003020e019c040881700f3002c2eb80131ede16d410c807900e6026c365812307aa156408f409b875e1cf412f829301560b72040c003020e002c00986b9010204ec65685b503c9020600181070016) (ReplayFast.packedGroup 6 0x6c716801b1ede0d0401680170f2900b600f801b1ede00ac37a800104ba1e9c0178a59158a2b7c867886a802f00bc002800104ba00440dc87e5020e09142f78007002d007e00d803f001e2d1454f801b1ede00bc002878d1c5a00fc0908ae7005a14cc06f8f33003e040201fc00f0d7203c2016c00104ba1e9c0178ad1161a2994860886a803f000412e801103721f94663810680372eec029801b102e007c02c40278c46298a00dc01b003b000412e8005001e002200dc00f005e0014000825d002206e43d480130bda2f8435c86070fca041c1b090ab048a17bc0ed832d12ae258c2a688c5103a07f406b801b08762a4200dc00104ba003c0ed8963103a42ac017801b14e239c4529401b800a003c00090ab04ba076c4b1881d01ae2584332895d113a181c01782e1045602d45f7865b04060f3c06740138d722f72007c00f1e06004c00d802f003a00a40dc80f70036007401481b90026003c069802f000a000412e835b0afa00fc00681070fca00ac6e980c11b66168a00ec939001f00b41a6800f18be004c57e802d00ae006c013834d001e002c00681e9020d002e62f800a801f004c00d801d00020544015802d009e41e44b7866512d621f4013800515a6003c0dc805701fa2c3c6e8820a80af00b401381d6801f003c23880f8809f00bc00282490222375200ec02d002600bc002801103722b4c0278107048a17bc01d84711fd23e0c48b801c809f07a4016c0270036205a013c0270722009c00d834d125a32a46058211005230bc02140278036004c5a1801b005a009c02c8337001a041c0dc802f0bd6004c0a8801b000a000467f8d1f0fca374c015833b12d625bc332811b017d00b600d80050b8a003a013c5c515fa004e02783370002097400d802d005206e43d48027005e001435d800b002601343f28107001a47f45638a5b15fe44d44b0866507c101363cb86590b85004e2f481e108bd002e01481b9005e0014000825d0056004c31e87a90bd6002c52d8aff07a6072c0f3804c802700bc01481b9005618f4002800104ba1ea402b833b12d625bc492866500260a5202bcac715fe44d42d1404f866e000412e801b005a00a40dc87a9004e00bc002804307660b2c35d922b19fe1f940158dd3067625ac492804f01f6309c644822907fe06c429b80cd00ae158484e4057837217ac8488478809f25ac43e893b00f601ba021c005020e117c68f803b800a0034000825d158e31e44b08665005e296c0e582450d2500b62e2801b005a12bc2a4402d8002097401d80eb0fca00ac3d38027003600bc002804308e21b1c027833b12de1994016820b15a100b6017801b0076010c07587e50002097401587a708e21b1c027833b12d621f494e847101d61f94015817d012a00b2027c6371baa41dc256886c807700ec6548042807700ec00287fa8087006c2a4403b866e1e642cf80110372009c00d86bb020e0014122802f0bde000412e87a3068a47f41c289611a6a19940e5801305dd009e1a78c33069e35a4013803b0fca15f201fcafb1bb613da01dc00104ba00440dc801b005e0014083845f001a2bec5638add18f2257443e8ab30771009e35d8027003611940dc825506b62eec165802f005618f4000825d0f4e034c19d896b10fa42a48f385eb0175009e915801b8d72006c0af8026806b145c56e402780360ecc5ee80c900371b04587802f000a000412e8027007e06e400d810708be00345638aff070a31e44b089630cca20743288add1e0600d401d857880371ae42bb8027008600fc0dc802f047a000400d8aff0bd602fc19b81b5123224946538295019a263c13082988037009c021803f037200bc000825d009e015c52d8ac7066e310c3f2802b0532006c53c4057809e010c0008057116a014c3ca87e50531015e01f81b900861e3402b8e0b01bd015e017823d0aee001405382530179013e2bb8027000a010c000825d007e06e43d4802f047a170c60c88a50bd6004c48c8917123e2494471881d194e3f1c04180cd009e08742278a7701522b12027c00505ee035a021c0430809013634b86930bd644d2021c7e50d8200ac781834f0002097401f81b90f52024430b80fb17a23224671823104660ffc02b81ab02821b0c070403f802200fc0e8800502ed00fe00881d1006b009c19b8577000a10540f587fb2081009e35c80350d82001400880f9004e1fec5f08bdc806b1b0400080ef006a03ec6718032806b06e4017823d000a26ec43e8919006624b43d940338d7205e2017c005165e001401980f5000a00bc01a83c523f500d6017800501ca041c00684af15ed00be0028b09007e2cac5668b2f068200bc00881b90a9a00d46858106806b2c24000825d001a091457b8f6f15c6316c47b8c7b000e090c54d8471165100be1a0800524c200fc00080050f1a00bc0dc8035004e1aec7b78238805f00fc000825d00561e9c0028acd07a63cbc4b5889d06822cbc5958b09005e046413b8ae31ede33fc1f286eb1652302c1088c2e807f0014312403b81e6040a017c0050c4a00ba019c0051cdd00be0028a61005e09544aa402f806600bc002803b007b00041f3403b800a29847818128806700145308107001a2eec57b402f800a20e45304023800a00042064005802a0034103802b000209743c68023158e0f4c01e8005152a00bc35c8aff15f2))) (q (q (ReplayFast.packedGroup 6 0x2a5401780030066001c012c02515f9001e0138021152a041c003802c80671a1c0178afb0012000c00287f315fe2bf40128c3d005617a467040078002097400389170d0e002424b847a805f000412e82e115f6002400282cb15e6376c72c40218f1a008400d80de8043000c0108661005a1f14343803c804300bc083802d0372002401986f50012000412e8aa31622001c0104033837200b42f780090002097454f8b0d168a001c48b8650805f2e5c001402d804e000c3c6802d005e2bdc2cf80311c4e037a018c59f0006000412e87c517da051411f402f804e004c10380030fee00040f1402d805a00c40178aa080632cb4016c027000600b4017808d152900be0138003005e023457d402f8372081c0158027005e000412e8015000e23dc6e88008805f000c0468af2805b009c0dc80090006000412e8af715362cac584898d0a9a041c122800711ee316a013c01b0006003408387f3002a0004127825c80470034005c099020d0026005800915ba0034083801d980e000a004c0090037126c001400980160024007c003180e017c0834009801600240018c07001d0026001833d188a00240f5805d18b10026001833d188a041c006801d15ee006c579802b000a000412e8a950012001c116896910b6303a00ec2d10005006e2d480031bfa04b4007c045020d002e007800b15be317c00184011cd9004e04680028017000c005800f011a2b8a007c5b510c2000a005c003067a32b4001800b0fe6288a005c00f001600ac009801780060cf471687950d8a015435c80ae8017000c3f683eb0015004e007800104ba01ac0198a92801f205c57381070006000412e8aeb01fa32c4238802b15261d340038969147d002e0188ae8800b000412e878d0f521e9c00d4003801e0014000825d002e000c2d48dd90012000c009800d020e005c3f28c568007000c40b8017002600bc2ab8003005206e42f5800104ba1ea4006810701ca002c2d680d31ce6009c31b802b03de3384099400b80260034083801701ca0d042ab80030052003c002800100161f94011401b8372004406f40038026005c1e28557025a2f7400b815f001e0f1430380130aae04b4017800d020e000412e821b0372151c2f5800305de2a8c90480d905c204aa001c00f000600bc2f58547001e181c000825d027e0b841c1812b01b219cc13c4013802e006c00e801315f60f1409680348027005c009802d015a0192016c01d0036005c007802f0002097454f8ad11e660e0c5dd8a6503960c7425790b1199a248a009c01b002e0004015801321822eec007800500023fe445f889d095e014c3ff84111245004e00b815f007e014c08e8012803b006c0078001168a2bfc01f801d219200aa00ec01700020044056807d1ee22f0c525848d022a041c020804b1efd006e00b801d003612bc57f401b8dea006a011c023009a0ba2013c341021a16b45b48e7301461e5a00ecc9f0037005c00d859f1bb2003c00e86dd004e000408390ab005e00148008011037217bc5b18963103a2eec06b86eb2255009e00b859f001e00146ec80c300a6104440b401d802e12bc2cf802c8037005c007800115ba16a46ec905900361f9432c8afc8037003c54a8ac714f20c6c000810715fa1aec0fa4017800a000412e801700360b8400e80290596009c01b8af31bb6422c57d800104ba00a40dc87a91cb100de00b801d005206e401785eb004e034c00780050002097401b8ad10242024c01580090b46095411b4037802e007401481b9005e17ac000825d0f520b2c00d82e1006e00e46f5868a80733fec0134037801a041c00b801d005206e4017802701a60d0c000825d00361e3411e80371a16037a01bc49d0bd61ea486986eb0071009e00b80050002097400e802903721ea4165801b05c2009c0158dd31bfe434a013c017003a00a400d8005004e0d046ec8cff0b861f9402140278002097401481b90f520b2c007802f0c0e00ec2f58037047a01240238ecb004e2942024c03b001a041c000825d000a003c35d8591079a073c569403b805e003c01481b900020bec084401d802e00746ba401f8e022be200ec017000a007c01d804905220072024c00d1072041a01dc01f002e00142e18dd9000a170c0068107005b20ec00e401f8036005c017800104ba17b400f81b9002200ac016800d03a2041a016cac715e6296c1c1802c803f005c017801f0bd635d200fc017000a17b42e5801b005e000412e878d003e2bfc5638af31bb6296c1c181cb005a1a4c06f891f01e649ba00fc5ed002e00ec08380050b960b2c000825d00360b84007802f003e1f940158dd3009215941e98d168093005c2e582cb000209743d4801b05c23ab452b401f8bda005c2e582cb0002097400d800f19fe181c00f803785c2297456480d9070604aa00fc5cb05960124017823d1d961b04533401b801e006c3608aa08037003c00b8a95001a041c00d87e5005e00440dc85eb19fe29c4000825d0f522a5c2a2800500b62a8c4c48a91153e12745498ced14a6014466b401b800a003c02d8a97002e2a54548802f000209740158bfd001225ac4b7887d0cca00dc07d8bff153e00a427881b904aa17ac4374017801e006c7b7801f0446006c1a0800f005e0014000825d0f1a005c0698ad505de4824588802d01be00446858060805b1e9c1e98e4c802f) (ReplayFast.packedGroup 4 0x2409c8b448017002437e8009193e002c36e80030002001c0a4800d073a12bc003400d8002000c0038149001215340dc80f90dea0252005c00b0dba000c00080070692317c0038001000629ec0a4839c8017000c000800703820d24004857708e6006c015800b079a0c4407d858310fa25ac00e8107048a000c0008007038200ac004800510562cbc377802b0dba001408380630335002e00485770006000400381c1000a002c5978277105606e412280e9020d002e00480051105001e00180010132041c0068009000e034c007801e800f000c000802300260004004849700061e3400380df143600942e140078002000c005801300122bfc57b800703720884133400786ae2bf2000c001000e0054008800d040e09f400140078006001c00d86610079001e0088007020e00346ba40138792000a008c00300221fb40038009092e000412e8017047d00466028002800f001c008802900121aec09c80948023001c008802b0052004c01880208027004c0144021800e0044010800301d2041c015800104ba2a6c122833f12d20fba010c003000e03a4083801100560014000825d0042443c550833f12d10086003800301d2041c3438029172e0912003c78d0372009c016868700422a5401780070c7a037c0128002800f009c01686870042)) (q (ReplayFast.packedGroup 2 0x1c0018000800f000400386c103a5001e664800080071b0400140058d7639944c98002800300045b24003969e00060058001188600240038091001a06e400180050fe61fb40838fe9003200aa004c6b90011001e00081c5000d00360058009000e000c00083490d7203e4135400b8d8200260058f330016) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2022970 : (runProg 6 (evenMask 217) (s2022970,get4 s2022970 0) p2022970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h53 h58 h59 h64 h91 h113 h120 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2022970 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3973,Z860,Z860⟩,Z1587,Z2343⟩,⟨⟨(R u7 Z292 7),Z3509,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,Z2432⟩,⟨⟨(R Z495 u27 27),Z3733,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4120,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1965 7),(R u52 Z2659 52)⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R (R Z2193 u44 44) u59 59),(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z3991,Z905,Z905⟩,Z1626,Z2368⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1126 7),(R Z4058 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,Z2467⟩,⟨⟨(R Z549 u44 44),Z3775,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1389,(R Z4136 u120 120),Z1389,Z1389⟩,(R u71 Z2002 71),(R u113 Z2738 113)⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1508,Z2253,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z969 52),(R Z4007 u120 120),(R u52 Z969 52),(R u52 Z969 52)⟩,(R u113 (R u65 Z1676 65) 113),Z2387⟩,⟨⟨(R u1 Z385 1),Z3618,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,Z1880,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z574,Z3841,Z574,Z574⟩,⟨(R u91 Z1410 91),Z4152,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R Z2061 u120 120),Z2797⟩,⟨⟨Z746,Z3937,Z746,Z746⟩,Z1528,Z2269,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3441,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1041,Z4024,Z1041,Z1041⟩,Z1733,Z2412⟩,⟨⟨Z450,Z3666,Z450,Z450⟩,⟨(R u57 Z1223 57),Z4104,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),(R u113 Z2632 113)⟩,⟨⟨Z622,Z3878,Z622,Z622⟩,Z1434,(R (R Z2140 u44 44) u58 58),Z2847⟩,⟨⟨Z792,Z3957,Z792,Z792⟩,Z1562,(R (R Z2325 u105 105) u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z876,Z3977,Z876,Z876⟩,Z1595,Z2351⟩,⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1783,Z2437⟩,⟨⟨(R u91 Z506 91),Z3742,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u91 Z1354 91),Z4124,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1973 7),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2201,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3359,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z929 91),Z3995,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1635,Z2374⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3591,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1132,Z4062,Z1132,Z1132⟩,Z1840,Z2473⟩,⟨⟨(R Z553 u44 44),Z3787,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1393,Z4140,Z1393,Z1393⟩,Z2011,Z2753⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2257,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨Z998,Z4011,Z998,Z998⟩,Z1693,Z2392⟩,⟨⟨(R u65 Z405 65),Z3635,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1176,Z4092,Z1176,Z1176⟩,Z1886,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,⟨Z1414,Z4156,Z1414,Z1414⟩,(R u57 Z2072 57),(R Z2805 u120 120)⟩,⟨⟨Z755,Z3943,Z755,Z755⟩,Z1532,Z2275,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3469,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),(R Z4028 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2416⟩,⟨⟨Z457,Z3707,Z457,Z457⟩,⟨(R u57 Z1235 57),(R Z4108 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z631 u69 69),Z3882,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1450,Z2156,(R Z2854 u120 120)⟩,⟨⟨(R Z814 u49 49),Z3961,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u91 Z1566 91),Z2329,Z3294⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3981,Z886,Z886⟩,(R Z1610 u64 64),Z2359⟩,⟨⟨(R u71 Z302 71),Z3540,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),Z4050,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z4128 u120 120),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R u7 Z1978 7),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z677 70),Z3913,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,(R (R Z2217 u105 105) u123 123),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3376,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z939 91),Z3999,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1639,Z2379⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3598,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1848 u116 116),Z2484⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,⟨(R u91 Z1402 91),Z4144,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z2025,Z2767⟩,⟨⟨(R u71 Z726 71),(R Z3929 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2261,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z187,Z3425,Z187,Z187⟩,⟨(R Z1003 u116 116),Z4015,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1710,Z2396⟩,⟨⟨Z425,Z3651,Z425,Z425⟩,⟨Z1187,Z4096,Z1187,Z1187⟩,(R Z1901 u69 69),(R u52 Z2554 52)⟩,⟨⟨Z599,Z3864,Z599,Z599⟩,⟨Z1419,(R Z4160 u53 53),Z1419,Z1419⟩,(R u57 Z2080 57),Z2813⟩,⟨⟨Z763,Z3947,Z763,Z763⟩,Z1537,Z2297,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3488,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1751,Z2421⟩,⟨⟨Z466,Z3713,Z466,Z466⟩,⟨(R Z1292 u58 58),Z4112,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1946 70),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z641 6),Z3886,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,(R (R Z2167 u105 105) u122 122),(R u52 Z2860 52)⟩,⟨⟨(R u65 Z830 65),Z3965,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1571 91),Z2333,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3987,Z895,Z895⟩,Z1617,Z2363⟩,⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z527,Z3760,Z527,Z527⟩,⟨Z1375,Z4132,Z1375,Z1375⟩,(R u71 Z1994 71),Z2730⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1499,(R (R Z2222 u105 105) u123 123),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z958 52),Z4003,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4084,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z566,Z3833,Z566,Z566⟩,⟨(R u91 Z1406 91),(R Z4148 u53 53),(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2038,Z2784⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,Z2265,Z3200⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3434,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4020,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1725,Z2404⟩,⟨⟨Z437,Z3660,Z437,Z437⟩,⟨(R Z1212 u120 120),Z4100,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,⟨Z1428,(R Z4164 u120 120),Z1428,Z1428⟩,Z2122,Z2824⟩,⟨⟨Z786,Z3953,Z786,Z786⟩,Z1549,Z2306,Z3247⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3500,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,Z2427⟩,⟨⟨Z473,Z3719,Z473,Z473⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u70 Z1951 70),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z648 6),Z3899,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1477 u89 89) u125 125),Z2181,(R u52 Z2866 52)⟩,⟨⟨Z847,(R Z3969 u53 53),Z847,Z847⟩,Z1576,Z2339,(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3974,Z863,Z863⟩,Z1589,Z2345⟩,⟨⟨(R u7 Z293 7),Z3512,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1091 70),Z4042,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1777,Z2433⟩,⟨⟨(R Z500 u27 27),Z3735,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4121,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1967 7),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,(R (R Z2194 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u27 27),Z3992,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1628,Z2369⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R u7 Z1127 7),(R Z4059 u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),Z2468⟩,⟨⟨(R Z550 u44 44),Z3776,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1390,Z4137,Z1390,Z1390⟩,(R u71 Z2003 71),(R u113 Z2739 113)⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1509,Z2254,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,(R Z4008 u120 120),Z972,Z972⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨(R u1 Z386 1),Z3619,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1168,Z4089,Z1168,Z1168⟩,Z1881,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,⟨(R u91 Z1411 91),(R Z4153 u53 53),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R Z2063 u120 120),(R Z2800 u120 120)⟩,⟨⟨Z749,Z3938,Z749,Z749⟩,Z1529,Z2271,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3443,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1045,Z4025,Z1045,Z1045⟩,Z1736,Z2413⟩,⟨⟨Z451,Z3672,Z451,Z451⟩,⟨(R u57 Z1225 57),Z4105,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),(R u113 Z2633 113)⟩,⟨⟨Z625,Z3879,Z625,Z625⟩,Z1438,(R (R Z2141 u44 44) u58 58),Z2849⟩,⟨⟨(R u1 Z795 1),Z3958,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,(R Z2326 u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3978,Z880,Z880⟩,Z1598,Z2356⟩,⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1099 70),Z4046,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2439⟩,⟨⟨Z507,Z3746,Z507,Z507⟩,⟨(R u91 Z1356 91),Z4125,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1974 7),(R u52 Z2664 52)⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2203,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3996,Z931,Z931⟩,Z1636,Z2376⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3593,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1843,Z2475⟩,⟨⟨Z554,Z3789,Z554,Z554⟩,⟨Z1394,Z4141,Z1394,Z1394⟩,Z2016,Z2764⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2258,Z3158⟩⟩,⟨⟨⟨Z161,Z3418,Z161,Z161⟩,⟨(R Z999 u116 116),Z4012,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1698,Z2393⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3639,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1178,Z4093,Z1178,Z1178⟩,Z1889,(R u113 Z2537 113)⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,⟨Z1415,Z4157,Z1415,Z1415⟩,(R u57 Z2074 57),Z2806⟩,⟨⟨Z758,Z3944,Z758,Z758⟩,Z1533,Z2276,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3470,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1056 u69 69),Z4029,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,Z2418⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1269,(R Z4109 u120 120),Z1269,Z1269⟩,(R u70 Z1940 70),(R u52 Z2648 52)⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,Z1451,Z2161,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3962,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1567 91),Z2330,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3982,Z889,Z889⟩,(R Z1611 u64 64),Z2360⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z4051,Z1105,Z1105⟩,Z1796,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u91 Z516 91),Z3757,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4129,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R u71 Z1988 71),(R u52 Z2673 52)⟩,⟨⟨(R u70 Z679 70),Z3914,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,(R (R Z2219 u105 105) u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3378,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z942 91),Z4000,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3602,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1849 u116 116),Z2485⟩,⟨⟨Z561,Z3824,Z561,Z561⟩,⟨(R u91 Z1403 91),Z4145,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2028,Z2768⟩,⟨⟨(R u71 Z727 71),(R Z3930 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,Z2262,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3427,Z188,Z188⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,Z1716,Z2398⟩,⟨⟨Z431,Z3653,Z431,Z431⟩,⟨Z1191,(R Z4097 u53 53),Z1191,Z1191⟩,Z1905,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3866,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1420,(R Z4161 u53 53),Z1420,Z1420⟩,(R u57 Z2081 57),Z2814⟩,⟨⟨Z771,Z3948,Z771,Z771⟩,Z1538,Z2299,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4034,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1754,Z2422⟩,⟨⟨Z468,Z3715,Z468,Z468⟩,⟨(R Z1293 u58 58),Z4113,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1947 70),(R u52 Z2652 52)⟩,⟨⟨(R u6 Z642 6),Z3895,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,(R (R Z2168 u105 105) u122 122),Z2862⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3966,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u91 Z1572 91),Z2335,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3988,Z896,Z896⟩,Z1622,Z2365⟩,⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z4055,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1802 52),Z2462⟩,⟨⟨Z528,Z3762,Z528,Z528⟩,⟨Z1386,Z4133,Z1386,Z1386⟩,(R u71 Z1997 71),(R u113 Z2732 113)⟩,⟨⟨(R u7 Z694 7),Z3918,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1500,Z2250,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z964 52),Z4004,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨(R u1 Z377 1),Z3614,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1155 71),(R Z4085 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1853,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z567,Z3835,Z567,Z567⟩,⟨(R u91 Z1407 91),(R Z4149 u120 120),(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2042,Z2787⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,Z1523,Z2266,Z3204⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3436,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,Z4021,Z1032,Z1032⟩,Z1727,Z2409⟩,⟨⟨Z440,Z3661,Z440,Z440⟩,⟨(R Z1213 u120 120),Z4101,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u6 Z1918 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,⟨Z1429,Z4165,Z1429,Z1429⟩,Z2124,(R Z2829 u53 53)⟩,⟨⟨Z787,Z3954,Z787,Z787⟩,Z1550,Z2311,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3501,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1768,Z2429⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,Z1952,(R u52 Z2656 52)⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2183,Z2869⟩,⟨⟨Z854,(R Z3970 u53 53),Z854,Z854⟩,(R u91 Z1578 91),Z2340,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3975,Z868,Z868⟩,Z1590,Z2346⟩,⟨⟨(R u7 Z294 7),Z3517,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1093 70),(R Z4043 u53 53),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1778,Z2434⟩,⟨⟨(R u91 Z503 91),Z3737,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1321 u122 122),Z4122,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,(R (R Z2195 u44 44) u59 59),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z924 u27 27),Z3993,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1629,Z2371⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3581,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,Z2469⟩,⟨⟨(R Z551 u44 44),Z3778,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1391,Z4138,Z1391,Z1391⟩,(R u71 Z2004 71),(R u113 Z2745 113)⟩,⟨⟨(R u7 Z703 7),Z3923,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,Z2255,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z4009,Z978,Z978⟩,(R u113 (R u65 Z1682 65) 113),Z2389⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1172,Z4090,Z1172,Z1172⟩,Z1883,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z577,Z3858,Z577,Z577⟩,⟨Z1412,(R Z4154 u120 120),Z1412,Z1412⟩,(R u57 Z2067 57),(R Z2801 u120 120)⟩,⟨⟨Z751,Z3940,Z751,Z751⟩,Z1530,Z2273,Z3211⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,Z4026,Z1048,Z1048⟩,Z1741,Z2414⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,⟨(R u57 Z1226 57),Z4106,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1926,(R u113 Z2636 113)⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,(R (R Z2143 u44 44) u58 58),Z2850⟩,⟨⟨(R u1 Z798 1),Z3959,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,(R (R Z2327 u105 105) u125 125),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3979,Z882,Z882⟩,Z1601,Z2357⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2444⟩,⟨⟨(R u91 Z510 91),Z3749,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u91 Z1365 91),Z4126,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1976 7),(R u52 Z2665 52)⟩,⟨⟨(R u70 Z674 70),Z3911,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2205,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z933 91),Z3997,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1637,Z2377⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3595,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1846 u116 116),Z2482⟩,⟨⟨Z555,Z3799,Z555,Z555⟩,⟨Z1395,(R Z4142 u53 53),Z1395,Z1395⟩,Z2019,Z2765⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2259,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z163,Z3422,Z163,Z163⟩,⟨(R Z1001 u116 116),Z4013,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1701,Z2394⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,⟨Z1181,Z4094,Z1181,Z1181⟩,Z1892,Z2541⟩,⟨⟨Z590,Z3862,Z590,Z590⟩,⟨Z1416,(R (R Z4158 u53 53) u120 120),Z1416,Z1416⟩,(R u57 Z2076 57),Z2811⟩,⟨⟨Z760,Z3945,Z760,Z760⟩,Z1534,Z2280,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1747,Z2419⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨Z1275,Z4110,Z1275,Z1275⟩,(R u70 Z1941 70),(R u52 Z2649 52)⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1453,(R (R Z2164 u105 105) u122 122),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3963,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,Z2331,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3983,Z892,Z892⟩,(R Z1612 u64 64),Z2361⟩,⟨⟨(R u71 Z308 71),Z3548,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1798,(R Z2459 u64 64)⟩,⟨⟨(R u91 Z519 91),Z3758,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4130,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1991 71),(R u113 Z2727 113)⟩,⟨⟨Z682,Z3915,Z682,Z682⟩,Z1494,(R (R Z2220 u105 105) u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3380,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4001,Z947,Z947⟩,(R u1 Z1647 1),Z2381⟩,⟨⟨Z368,Z3606,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4082,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1850 u116 116),Z2486⟩,⟨⟨Z562,Z3829,Z562,Z562⟩,⟨(R u91 Z1404 91),Z4146,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2033,Z2771⟩,⟨⟨(R u71 Z729 71),(R Z3931 u120 120),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2263,Z3198⟩⟩,⟨⟨⟨Z189,Z3432,Z189,Z189⟩,⟨Z1009,Z4018,Z1009,Z1009⟩,Z1718,Z2399⟩,⟨⟨Z433,Z3654,Z433,Z433⟩,⟨Z1194,(R Z4098 u120 120),Z1194,Z1194⟩,(R u6 Z1909 6),(R u113 Z2573 113)⟩,⟨⟨(R Z602 u5 5),Z3868,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1421,(R Z4162 u120 120),Z1421,Z1421⟩,(R u57 Z2083 57),Z2815⟩,⟨⟨Z781,Z3951,Z781,Z781⟩,Z1543,Z2300,Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4035,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1757,Z2424⟩,⟨⟨Z469,Z3716,Z469,Z469⟩,⟨(R Z1294 u58 58),Z4114,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1949 70),(R u52 Z2653 52)⟩,⟨⟨(R u6 Z644 6),Z3896,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,(R Z2169 u122 122),Z2863⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3967,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u91 Z1573 91),Z2336,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3989,Z898,Z898⟩,Z1623,Z2366⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1805 52),Z2464⟩,⟨⟨Z532,Z3763,Z532,Z532⟩,⟨Z1387,Z4134,Z1387,Z1387⟩,(R u71 Z1999 71),(R u113 Z2733 113)⟩,⟨⟨(R u7 Z695 7),Z3919,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1502,Z2251,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z966 52),(R Z4005 u53 53),(R u52 Z966 52),(R u52 Z966 52)⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨(R u1 Z379 1),Z3615,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),(R Z4086 u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1857,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z568,Z3837,Z568,Z568⟩,⟨(R u91 Z1408 91),Z4150,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2048,Z2788⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1525,Z2267,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3437,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,Z1730,Z2410⟩,⟨⟨Z442,Z3663,Z442,Z442⟩,⟨(R Z1214 u120 120),Z4102,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨Z1430,Z4166,Z1430,Z1430⟩,Z2126,Z2843⟩,⟨⟨Z789,Z3955,Z789,Z789⟩,(R Z1555 u27 27),Z2317,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3503,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1079,Z4039,Z1079,Z1079⟩,Z1769,Z2430⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4118 u53 53),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1958,(R u52 Z2657 52)⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1479 u89 89) u125 125),Z2188,(R u52 Z2871 52)⟩,⟨⟨Z856,(R Z3971 u120 120),Z856,Z856⟩,(R u91 Z1579 91),Z2341,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,Z3976,Z873,Z873⟩,Z1593,Z2348⟩,⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),(R Z4044 u120 120),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1780,Z2435⟩,⟨⟨Z504,Z3739,Z504,Z504⟩,⟨(R u91 Z1353 91),Z4123,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1971 7),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,(R Z2196 u59 59),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z35,Z3357,Z35,Z35⟩,⟨(R u91 Z926 91),Z3994,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1634,Z2372⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3589,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1834,Z2471⟩,⟨⟨(R Z552 u44 44),Z3780,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1392,Z4139,Z1392,Z1392⟩,Z2005,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3924,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1511,Z2256,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z994,Z4010,Z994,Z994⟩,(R u113 (R u65 Z1685 65) 113),Z2390⟩,⟨⟨(R u65 Z399 65),Z3632,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1174,Z4091,Z1174,Z1174⟩,Z1884,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z578,Z3859,Z578,Z578⟩,⟨Z1413,Z4155,Z1413,Z1413⟩,(R u57 Z2070 57),(R Z2802 u120 120)⟩,⟨⟨Z752,Z3942,Z752,Z752⟩,Z1531,Z2274,Z3231⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),(R Z4027 u53 53),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1742,Z2415⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,⟨(R u57 Z1234 57),Z4107,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),Z2639⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1445,Z2154,(R Z2853 u120 120)⟩,⟨⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1565 91),(R (R Z2328 u105 105) u125 125),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3325,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3980,Z884,Z884⟩,(R Z1609 u64 64),Z2358⟩,⟨⟨(R u71 Z301 71),Z3531,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),Z4049,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2450⟩,⟨⟨(R u91 Z512 91),Z3754,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z4127 u53 53),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,(R u7 Z1977 7),(R u52 Z2666 52)⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2214,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z935 91),Z3998,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1638,Z2378⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3596,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,Z2483⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,⟨(R Z1400 u27 27),(R Z4143 u120 120),(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z2022,Z2766⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2260,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3424,Z164,Z164⟩,⟨(R Z1002 u116 116),Z4014,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1707,Z2395⟩,⟨⟨Z424,Z3645,Z424,Z424⟩,⟨Z1186,Z4095,Z1186,Z1186⟩,Z1895,(R u52 Z2553 52)⟩,⟨⟨Z596,Z3863,Z596,Z596⟩,⟨Z1417,(R Z4159 u53 53),Z1417,Z1417⟩,(R u57 Z2078 57),Z2812⟩,⟨⟨Z761,Z3946,Z761,Z761⟩,Z1536,Z2283,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3477,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),Z4031,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,Z2420⟩,⟨⟨Z463,Z3712,Z463,Z463⟩,⟨(R Z1291 u58 58),Z4111,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),(R u52 Z2650 52)⟩,⟨⟨(R u6 Z638 6),Z3885,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1454,(R (R Z2166 u105 105) u122 122),(R Z2857 u120 120)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3964,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1570,Z2332,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3984,Z894,Z894⟩,(R Z1613 u64 64),Z2362⟩,⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),Z4053,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z522,Z3759,Z522,Z522⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4131,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u71 Z1993 71),Z2729⟩,⟨⟨(R u7 Z688 7),Z3916,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1497,(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4002,Z951,Z951⟩,(R u1 Z1649 1),Z2382⟩,⟨⟨(R u1 Z370 1),Z3610,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4083,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1851 u116 116),Z2487⟩,⟨⟨Z564,Z3830,Z564,Z564⟩,⟨(R u91 Z1405 91),Z4147,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2034,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z730 71),(R Z3932 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,Z2264,Z3199⟩⟩,⟨⟨⟨Z190,Z3433,Z190,Z190⟩,⟨(R (R Z1027 u5 5) u53 53),Z4019,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1721,Z2401⟩,⟨⟨Z434,Z3656,Z434,Z434⟩,⟨Z1200,Z4099,Z1200,Z1200⟩,(R u6 Z1912 6),(R u113 Z2577 113)⟩,⟨⟨Z610,Z3873,Z610,Z610⟩,⟨Z1427,(R Z4163 u120 120),Z1427,Z1427⟩,Z2117,Z2823⟩,⟨⟨Z784,Z3952,Z784,Z784⟩,Z1544,Z2301,Z3246⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3498,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z4036,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2425⟩,⟨⟨Z472,Z3718,Z472,Z472⟩,⟨(R Z1295 u58 58),Z4115,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1950 70),(R u52 Z2654 52)⟩,⟨⟨(R u6 Z647 6),Z3897,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1476 u89 89) u125 125),Z2170,(R u52 Z2865 52)⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,Z1575,Z2337,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3990,Z902,Z902⟩,Z1625,Z2367⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1124 7),Z4057,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u52 Z1811 52),Z2466⟩,⟨⟨Z533,Z3764,Z533,Z533⟩,⟨Z1388,(R Z4135 u53 53),Z1388,Z1388⟩,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u7 Z697 7),Z3920,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1506,Z2252,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z967 52),(R Z4006 u53 53),(R u52 Z967 52),(R u52 Z967 52)⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨(R u1 Z383 1),Z3616,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1158,Z4087,Z1158,Z1158⟩,(R (R Z1875 u5 5) u53 53),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z569,Z3840,Z569,Z569⟩,⟨(R u91 Z1409 91),Z4151,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R Z2060 u120 120),Z2796⟩,⟨⟨Z745,Z3936,Z745,Z745⟩,Z1526,Z2268,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3439,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1039,Z4023,Z1039,Z1039⟩,Z1731,Z2411⟩,⟨⟨Z443,Z3665,Z443,Z443⟩,⟨(R Z1215 u120 120),Z4103,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u6 Z1921 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,⟨Z1431,Z4167,Z1431,Z1431⟩,(R (R Z2138 u44 44) u58 58),Z2846⟩,⟨⟨Z790,Z3956,Z790,Z790⟩,(R u91 Z1561 91),(R (R Z2323 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3508,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,Z2431⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4119 u120 120),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1962 7),(R u52 Z2658 52)⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2191 u44 44) u59 59),(R u52 Z2872 52)⟩,⟨⟨Z858,(R Z3972 u120 120),Z858,Z858⟩,Z1584,Z2342,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2022970 ok2022970)
