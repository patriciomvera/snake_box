import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 15704342545) (lf 22542605918217) (lf 22542605918217)) (lf 5570650179) (lf 53332690001951)) (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 138550679928886) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 7315693637)) (node (node (lf 963870386419851398) (lf 3539315) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104465886920854) (lf 139653010145376) (lf 104465886920854) (lf 104465886920854)) (lf 123709085573321) (lf 139104127639781)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 48933972287513) (lf 141304224653533))) (node (node (node (lf 1597603) (lf 3162395) (lf 1597603) (lf 1597603)) (node (lf 828759099802157192) (lf 1785880) (lf 828759099802157192) (lf 828759099802157192)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 401425) (lf 3457357) (lf 401425) (lf 401425)) (node (lf 106114751783085) (lf 14362869846) (lf 106114751783085) (lf 106114751783085)) (lf 7315497035) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 3506557) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 51133264076821) (lf 8523735143)) (node (node (lf 11208532131) (lf 1572999) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 1008925627905638600) (lf 141304358887615))) (node (node (node (lf 1237127) (lf 3162411) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 123156577386536) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 53332555735073)) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 136352864600136) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 6778593321)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 52232775721043) (lf 1076488969238724782)) (node (node (lf 125906229436579) (lf 15704580202) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 53332555767837) (lf 141304224555201))) (node (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 128657222615126) (lf 31339772698647) (lf 31339772698647)) (lf 16040730831) (lf 16040943787)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 122060220711062) (lf 16711876792)) (node (node (lf 56628540203047) (lf 1572881) (lf 56628540203047) (lf 56628540203047)) (lf 106115557171361) (lf 123709890928845) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 2751766537) (lf 16912449553) (lf 2751766537) (lf 2751766537)) (lf 1614019) (lf 69825364418591)) (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 15906676933)) (node (node (lf 31338296188951) (lf 3424633) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136309) (lf 138553766936676) (lf 66524279136309) (lf 66524279136309)) (lf 1008921229322158224) (lf 139104127639725)) (node (node (lf 53328528793625) (lf 1187975) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472877) (lf 66526963769369) (lf 140754468831452))) (node (node (node (lf 172037) (lf 3178785) (lf 172037) (lf 172037)) (node (lf 58827831894059) (lf 15704342552) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 1450129) (lf 3227987) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 15436611686) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241755205) (lf 6913040425)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 12544182333624451366932) (lf 69826438324303)) (node (node (lf 1400995) (lf 14228185172) (lf 1400995) (lf 1400995)) (lf 69823216672815) (lf 122610379350219) (lf 140754603065534))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 12986944728738332016672)) (node (node (lf 29139004497941) (lf 3162463) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363446580124630417428) (lf 14631469140) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 8120770601)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 94905178115550791936065562) (lf 47834326425623) (lf 909393)) (node (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 68725718556701) (lf 1157564759124213952))) (node (node (node (lf 1679493) (lf 3178809) (lf 1679493) (lf 1679493)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 99135164195684672269221896) (lf 9445746396616225063072)) (node (node (lf 47830836387863) (lf 3391851) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437260579666835947558) (lf 15034171488) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972615) (lf 7315742821)) (node (node (lf 4228112411) (lf 1785989) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 66526426882133) (lf 8389615723)) (node (node (lf 100616656707747) (lf 14227767313) (lf 100616656707747) (lf 100616656707747)) (lf 141300197630113) (lf 139103322218653) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 11274616856) (lf 101716168335497) (lf 101716168335497)) (lf 1613893) (lf 140202833862875)) (node (node (lf 1695879) (lf 3375433) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 84628054252200188107210772) (lf 3539321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638497305) (lf 138553901154406) (lf 31339638497305) (lf 31339638497305)) (lf 5839151171) (lf 1135037413930598572)) (node (node (lf 123708011454621) (lf 11275395112) (lf 123708011454621) (lf 123708011454621)) (lf 7084401006900703232156) (lf 136903762043093) (lf 2089087))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 98967321215016) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 17047224446) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 8121016393)) (node (node (lf 837756402579759250) (lf 3539327) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120780468) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 55528894275619) (lf 1785991) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 122060556427466) (lf 141304359002361))) (node (node (node (lf 900799099506311300) (lf 3375413) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 123710025179345)) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 13355992209000642732106)) (node (node (lf 14832345243) (lf 12214902838) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 12617996333166656798742) (lf 679987)) (node (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371810785588751483038) (lf 123709890977997) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3440955) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (lf 119310502109321) (lf 1876131)) (node (node (lf 84023517546408279781031942) (lf 3408241) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 16644784248) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1712209) (lf 68726792478821)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 53332287348761) (lf 8255266875)) (node (node (lf 127005875314855) (lf 1785873) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595480224) (lf 8265136760400524181660) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 828759099802173604) (lf 1572888) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734412161093) (lf 140202833862863)) (node (node (lf 927837191354318982) (lf 3539273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 16040911047)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 139653681234026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 48933972369429) (lf 1957999)) (node (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 123709622493385) (lf 1720444884831944766))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 53332690051161)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 123158724870216) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 827465)) (node (node (lf 1946378261) (lf 1106053) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 118761551593620) (lf 140203773452495)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691372703) (lf 122060489179290) (lf 141304358969537))) (node (node (node (lf 237573) (lf 3506485) (lf 237573) (lf 237573)) (node (lf 7315365933) (lf 117659824472116) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 141302345474265)) (node (node (lf 117110136348821) (lf 3375461) (lf 117110136348821) (lf 117110136348821)) (node (lf 103366241058964) (lf 14631485526) (lf 103366241058964) (lf 103366241058964)) (lf 100949364644900102929465414) (lf 131407546245323)) (node (node (lf 12684861589) (lf 1572997) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 122060287959238) (lf 141303956054201)) (node (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744829) (lf 139103053766869) (lf 3260675))) (node (node (node (lf 253959) (lf 3162431) (lf 253959) (lf 253959)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (lf 936859236700815496) (lf 1925315)) (node (node (lf 118209782210711) (lf 3391859) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465954168998) (lf 126458870415456) (lf 104465954168998) (lf 104465954168998)) (lf 6510223437) (lf 8389501005)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 53332287332425) (lf 1711436586065690684)) (node (node (lf 6715398561535624495238) (lf 15301640209) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 9298167940976408625308) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 15704662122) (lf 2751782949) (lf 2751782949)) (lf 11880072519325024026691) (lf 69825498701903)) (node (node (lf 647215) (lf 3490115) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (lf 58829174317131) (lf 7315693605)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 66526426865689) (lf 141304224653501))) (node (node (node (lf 873787397950718084) (lf 3195163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 15033171992) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 140202699612367)) (node (node (lf 663569) (lf 3457359) (lf 663569) (lf 663569)) (node (lf 106114751783081) (lf 1786048) (lf 106114751783081) (lf 106114751783081)) (lf 5436448837) (lf 843877)) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 51132995510293) (lf 8523735119)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 1117015867454570708) (lf 141304358756543))) (node (node (node (lf 1368199) (lf 3195179) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 12986944728738600517712)) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538661834773) (lf 138551887888456) (lf 33538661834773) (lf 33538661834773)) (lf 15906611405) (lf 991305)) (node (node (lf 6241394717) (lf 196613) (lf 6241394717) (lf 6241394717)) (lf 34638576050203) (lf 52232775720983) (lf 1144045712696787118)) (node (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 68725987057741) (lf 141303956119745))) (node (node (node (lf 1679505) (lf 3473719) (lf 1679505) (lf 1679505)) (node (lf 11879686309) (lf 128654940913716) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 30238247673875) (lf 3424615) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307680279) (lf 136353804124246) (lf 34638307680279) (lf 34638307680279)) (lf 13893198023) (lf 15772246187)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 1777753) (lf 140754200232120)) (node (node (lf 88858040197222780681601030) (lf 1573009) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197728441) (lf 139103322218709) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 16912621692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624729795) (lf 12913153249393488019486)) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 117660227125306) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 15906676901)) (node (node (lf 48930482233367) (lf 3449251) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772715033) (lf 139653278580836) (lf 31339772715033) (lf 31339772715033)) (lf 5839167571) (lf 139104127590605)) (node (node (lf 53328528777241) (lf 196615) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 66526426767385) (lf 140754468831420))) (node (node (node (lf 303109) (lf 3211553) (lf 303109) (lf 303109)) (node (lf 58827831861283) (lf 16643981336) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 9371954918371161194702)) (node (node (lf 1712273) (lf 3375445) (lf 1712273) (lf 1712273)) (node (lf 864788446912512144) (lf 15705047146) (lf 864788446912512144) (lf 864788446912512144)) (lf 7315497029) (lf 991335)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 12544200349672429617172) (lf 69826438324271)) (node (node (lf 1351717) (lf 14362001415) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 122610379350171) (lf 140754602934462))) (node (node (node (lf 79791760533807327459983364) (lf 3178801) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 12986944727638820388896)) (node (node (lf 46731190542357) (lf 3277151) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464594523139899412) (lf 123159530176596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 1925227)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 94905178124557991190806554) (lf 12617996333166656897094) (lf 1657385143260282928)) (node (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833775) (lf 12839366271999003951132) (lf 1157564758855778496))) (node (node (node (lf 1417373) (lf 3211577) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 102266795671606) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 1892581)) (node (node (lf 47832447000599) (lf 3441003) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579666835947542) (lf 15302606948) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714439) (lf 8389501035)) (node (node (lf 6375596059) (lf 15033171973) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 48934106603545) (lf 8389615675)) (node (node (lf 127004935774371) (lf 14228267092) (lf 127004935774371) (lf 127004935774371)) (lf 7121298999747529801888) (lf 139103053717709) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 12080021528) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692867) (lf 123710025195679)) (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 1892455)) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119913) (lf 139653412798566) (lf 66524279119913) (lf 66524279119913)) (lf 5839151123) (lf 1067481769849749676)) (node (node (lf 864779649745649808) (lf 12080021511) (lf 864779649745649808) (lf 864779649745649808)) (lf 9298023808194401697964) (lf 123709622509769) (lf 69826438225983))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 129204361732267) (lf 100066832859176) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 9371954918370892693662)) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 116561655005256) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 8121016361)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120764072) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 15033171975) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 122060556427418) (lf 141304359002337))) (node (node (node (lf 237585) (lf 3391797) (lf 237585) (lf 237585)) (node (lf 4094042157) (lf 12886376500) (lf 4094042157) (lf 4094042157)) (lf 127007486189767) (lf 141302345490649)) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (node (lf 103366442524836) (lf 136353669906516) (lf 103366442524836) (lf 103366442524836)) (lf 6375989319) (lf 13355992209000642732074)) (node (node (lf 10805813397) (lf 12482723845) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 122610110881991) (lf 203417839091762)) (node (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588483047582) (lf 139103322218715) (lf 3195139))) (node (node (node (lf 253969) (lf 3506491) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (lf 119311039013001) (lf 1925351)) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 16913219708) (lf 105015777091751) (lf 105015777091751)) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 66526426882121) (lf 2072701)) (node (node (lf 100617059360931) (lf 1786001) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933327044768) (lf 9298167940976811344028) (lf 3227913)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 13422362648) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042054213) (lf 140202833862815)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 139650460008506) (lf 3288703017) (lf 3288703017)) (lf 1679437) (lf 16040911015)) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115288719541) (lf 138555109113976) (lf 106115288719541) (lf 106115288719541)) (lf 51132995625029) (lf 7449960551)) (node (node (lf 2885984291) (lf 12482723847) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 136904298930389) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 53332690051153)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 125357748158536) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 827433)) (node (node (lf 4093878299) (lf 139269) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 120960574849172) (lf 140203773452463)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117047) (lf 1810525) (lf 141304358772929))) (node (node (node (lf 368669) (lf 3522869) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 14631206964) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 810733704834072708) (lf 3391845) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846777897163456660) (lf 123159664394326) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 15906726059)) (node (node (lf 14832345237) (lf 13422362629) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 122060287959190) (lf 17181909208)) (node (node (lf 56628540153895) (lf 12215001142) (lf 56628540153895) (lf 56628540153895)) (lf 106115691389089) (lf 121510733455517) (lf 3285391))) (node (node (node (lf 385031) (lf 3277119) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (lf 972888033719779464) (lf 1925283)) (node (node (lf 819742003734659206) (lf 3424627) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465954168982) (lf 128657893703776) (lf 104465954168982) (lf 104465954168982)) (lf 6510223433) (lf 8389500973)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 66526963769429) (lf 1711436586065559612)) (node (node (lf 8486285992611741450374) (lf 15302008932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570601027) (lf 1826911) (lf 3260685))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 16643981329) (lf 3288670245) (lf 3288670245)) (lf 13356277955) (lf 69825498701855)) (node (node (lf 9961593105864873607174) (lf 3178821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 12886425658) (lf 11879702695) (lf 11879702695)) (lf 58829040083011) (lf 6778560549)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813353) (lf 128658162139236) (lf 31339772813353) (lf 31339772813353)) (lf 941365585509941392) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 66526963769417) (lf 141304224522429))) (node (node (node (lf 1089541) (lf 3244315) (lf 1089541) (lf 1089541)) (node (lf 32438613270563) (lf 15301640216) (lf 32438613270563) (lf 32438613270563)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (node (lf 106114751766697) (lf 15033958496) (lf 106114751766697) (lf 106114751766697)) (lf 6241787981) (lf 8121016421)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 12544200349672429731908) (lf 8523735087)) (node (node (lf 1351843) (lf 13422878792) (lf 1351843) (lf 1351843)) (lf 69823216705583) (lf 1117015867454570696) (lf 140203773386943))) (node (node (node (lf 1630343) (lf 3244331) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 126455112319016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687883331) (lf 12986944728738600517664)) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363464596172608782372) (lf 139651399532616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 991273)) (node (node (lf 4093878293) (lf 1089560) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 52232641470535) (lf 909421)) (node (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 68725987057693) (lf 1157564759124410592))) (node (node (node (lf 1286277) (lf 3506487) (lf 1286277) (lf 1286277)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 5436416069) (lf 9445746397716005126304)) (node (node (lf 47830433718291) (lf 3457383) (lf 47830433718291) (lf 47830433718291)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 14362386518) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 53332287348821) (lf 140754200232120)) (node (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728433) (lf 123709890928797) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 3227925) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 17046683665) (lf 92919941079177) (lf 92919941079177)) (lf 1630403) (lf 123710025195735)) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 14631256122) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 15369543845)) (node (node (lf 48932092846103) (lf 3473785) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524279136297) (lf 128658296356966) (lf 66524279136297) (lf 66524279136297)) (lf 5704933443) (lf 139104127590573)) (node (node (lf 10625473221738958618640) (lf 1105944) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100905971885) (lf 123709622509781) (lf 140754468700348))) (node (node (node (lf 565253) (lf 3277089) (lf 565253) (lf 565253)) (node (lf 10994520702001000833058) (lf 16912449560) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 8265145767599913156766)) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 16644571256) (lf 3691421747) (lf 3691421747)) (lf 7315628109) (lf 843849)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 29139809902627) (lf 14362402902) (lf 29139809902627) (lf 29139809902627)) (lf 11732412989545260630046) (lf 121510733373595) (lf 1153061708313116862))) (node (node (node (lf 79791760605864921497911300) (lf 3211569) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009387) (lf 139649252048936) (lf 4094009387) (lf 4094009387)) (lf 118210990497987) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 61030211084331)) (node (node (lf 10537361557) (lf 12080685108) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 12617996333166656897046) (lf 1007699)) (node (node (lf 8412490009117514285188) (lf 196625) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 12839492374438441746460) (lf 1157563659344150720))) (node (node (node (lf 1679517) (lf 3359035) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 12886392886) (lf 15906349229) (lf 15906349229)) (lf 110514274869385) (lf 1925349)) (node (node (lf 84022336846697872777953286) (lf 3457387) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437233557518980268054) (lf 15436824678) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040845519) (lf 7315742797)) (node (node (lf 4228112407) (lf 15033475168) (lf 4228112407) (lf 4228112407)) (lf 11658617006051033448476) (lf 53332287348809) (lf 8523833451)) (node (node (lf 100617059377319) (lf 14362001425) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595545776) (lf 139103053717661) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 12214255640) (lf 101716168319113) (lf 101716168319113)) (lf 46734412128323) (lf 140202833862871)) (node (node (lf 1695903) (lf 3424585) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 128655343566906) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 7449927719)) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279119897) (lf 136355146301546) (lf 66524279119897) (lf 66524279119897)) (lf 12470386349580669698066) (lf 1135037413930401964)) (node (node (lf 1008894837821505680) (lf 12080701492) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9298023808194401697948) (lf 136904298930391) (lf 1720444884832075870))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 102265856147496) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 117661166649416) (lf 3959873587) (lf 3959873587)) (lf 14832738507) (lf 6912811049)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 120960776315076) (lf 140203773485263)) (node (node (lf 55528894308389) (lf 15033491552) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 999920078253801626) (lf 141304359002305))) (node (node (node (lf 368657) (lf 3424565) (lf 368657) (lf 368657)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 123710025179297)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (node (lf 103366442524820) (lf 138552693194836) (lf 103366442524820) (lf 103366442524820)) (lf 7449731143) (lf 13355992207901063725098)) (node (node (lf 12684894365) (lf 12483338298) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 122610110881943) (lf 2039929)) (node (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 123709890977949) (lf 3219847))) (node (node (node (lf 385041) (lf 3522875) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 14631223350) (lf 7449485359) (lf 7449485359)) (lf 972891882211819716) (lf 1892547)) (node (node (lf 118208171532435) (lf 3482023) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 17047437438) (lf 105015777091735) (lf 105015777091735)) (lf 6510223439) (lf 68726792478765)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 48934106505241) (lf 68726792364093)) (node (node (lf 127005875298467) (lf 15033171985) (lf 127005875298467) (lf 127005875298467)) (lf 9445602263833815416992) (lf 9298167940976811278492) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3490073) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 14227767320) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 139273) (lf 3195211) (lf 139273) (lf 139273)) (node (lf 11215841098488869093392) (lf 13423345736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5167996997) (lf 15503777959)) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107974313) (lf 139654620758136) (lf 101717107974313) (lf 101717107974313)) (lf 51132995624981) (lf 8523735147)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 136903762026697) (lf 14093884496544365527102))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (lf 43435608825923) (lf 53332690051105)) (node (node (lf 10403111059) (lf 3473751) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 8121000009)) (node (node (lf 6241361947) (lf 1187845) (lf 6241361947) (lf 6241361947)) (lf 33539064487979) (lf 990910679573102740) (lf 1144045712696983758)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117039) (lf 53332555767885) (lf 141304224751841))) (node (node (node (lf 9887797121271134814212) (lf 3359031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 123157382692916) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 141302345474209)) (node (node (lf 954848892909928580) (lf 3424613) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 14832607389) (lf 13422862408) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 118761685827734) (lf 17181909176)) (node (node (lf 30239724199971) (lf 12482723857) (lf 30239724199971) (lf 30239724199971)) (lf 141300197744825) (lf 139103053766861) (lf 3293443))) (node (node (node (lf 647175) (lf 3309887) (lf 647175) (lf 647175)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (lf 972891882211819656) (lf 1053968771944300706)) (node (node (lf 963857191810515078) (lf 3473779) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101167352037526) (lf 136354475212896) (lf 101167352037526) (lf 101167352037526)) (lf 101553310987325458780586000) (lf 68726792429645)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 53332287332377) (lf 14020088513050138345532)) (node (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033746499) (lf 53332690001999) (lf 3293453))))) (node (node (node (node (node (lf 286727) (lf 3260687) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 16644186232) (lf 3825541157) (lf 3825541157)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (lf 58829174300739) (lf 1603340847750348836)) (node (node (lf 48929945346069) (lf 3408249) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 136354743648356) (lf 31339772813337) (lf 31339772813337)) (lf 1008921229322190992) (lf 139104127639757)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 53332287234073) (lf 139104127525053))) (node (node (node (lf 73733) (lf 3277083) (lf 73733) (lf 73733)) (node (lf 58827831877675) (lf 15435874328) (lf 58827831877675) (lf 58827831877675)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 1319057) (lf 3162451) (lf 1319057) (lf 1319057)) (node (lf 797232803100295312) (lf 15302393956) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315529805) (lf 6913040457)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 12544200349672429731860) (lf 69826438324327)) (node (node (lf 1368227) (lf 14227767303) (lf 1368227) (lf 1368227)) (lf 69823216705567) (lf 1117015867454554312) (lf 140754603065566))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 128654135607336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687948871) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 3342685) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363464596172608782356) (lf 117661971955796) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 598057)) (node (node (lf 6241361941) (lf 11274616837) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 52232641470487) (lf 7449976913)) (node (node (lf 125906229469349) (lf 16912449543) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 68725718556749) (lf 9482770506747171569856))) (node (node (node (lf 1417349) (lf 3522871) (lf 1417349) (lf 1417349)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 44535120437257) (lf 9445746397715736690848)) (node (node (lf 30238650343447) (lf 3359083) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 139652339056726) (lf 34638307581975) (lf 34638307581975)) (lf 16040714443) (lf 1941613)) (node (node (lf 2080595991) (lf 1785861) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 48934106603593) (lf 8523849851)) (node (node (lf 96218610196643) (lf 13422960712) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728417) (lf 139103322218701) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824393) (lf 17046839422) (lf 97318121824393) (lf 97318121824393)) (lf 1663171) (lf 123710025195727)) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 84628054144109948558278664) (lf 3506553) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524279136281) (lf 136354877866086) (lf 66524279136281) (lf 66524279136281)) (lf 5704933395) (lf 1135037413930598604)) (node (node (lf 10625756950164884652048) (lf 11274616839) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100905971869) (lf 119311441764553) (lf 139104060407996))) (node (node (node (lf 1122437) (lf 3457315) (lf 1122437) (lf 1122437)) (node (lf 10994736874783114616866) (lf 17046683672) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 9371954918371161194654)) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 16913006716) (lf 3959857203) (lf 3959857203)) (lf 100344827939109294114947140) (lf 843817)) (node (node (lf 120409073868947) (lf 3506559) (lf 120409073868947) (lf 120409073868947)) (lf 864792845495992488) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 55528088969251) (lf 1785863) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 122610245001371) (lf 140203706269886))) (node (node (node (lf 756683911430455428) (lf 3244337) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315234859) (lf 100067638165556) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 141302345490653)) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 59930564976683)) (node (node (lf 12684861595) (lf 12214255621) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 12617969311018801217558) (lf 1007667)) (node (node (lf 8412526037914533249156) (lf 1187864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7084410014100092207262) (lf 123709890978005) (lf 3162371))) (node (node (node (lf 1679533) (lf 3391803) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 109963377180726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125705) (lf 1876163)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579666835849238) (lf 15705260138) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8781650092566125297862) (lf 7315742765)) (node (node (lf 6375596055) (lf 15301640197) (lf 6375596055) (lf 6375596055)) (lf 11658900734477227884572) (lf 66526963769431) (lf 8523833403)) (node (node (lf 127005338443943) (lf 14362484822) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545760) (lf 9298167940976811344076) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 12482723864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 123710025162911)) (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 1612349146650951718)) (node (node (lf 84628054252200188107194376) (lf 3375485) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279021593) (lf 138554169589866) (lf 66524279021593) (lf 66524279021593)) (lf 1744981) (lf 1135037413527748780)) (node (node (lf 1335331) (lf 12214255623) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 136903762043081) (lf 1720444884832075838))) (node (node (node (lf 73735) (lf 3309861) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 12886278184) (lf 129204227498147) (lf 129204227498147)) (lf 8412670170696942895236) (lf 1843297)) (node (node (lf 5570256915) (lf 3359063) (lf 5570256915) (lf 5570256915)) (node (lf 3691405331) (lf 14631370824) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 991333)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 34638710399027) (lf 120960776315028) (lf 140203773485231)) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 120960977551514) (lf 141304358969569))) (node (node (node (lf 630801) (lf 3473717) (lf 630801) (lf 630801)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 141302345490641)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (node (lf 101167217803412) (lf 139652204838996) (lf 101167217803412) (lf 101167217803412)) (lf 7449862223) (lf 13355992209000575352874)) (node (node (lf 14832378013) (lf 1572869) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 122609976533143) (lf 206716306915384)) (node (node (lf 30239321546787) (lf 12080783412) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421881) (lf 121510733455565) (lf 3227907))) (node (node (node (lf 647185) (lf 3277117) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (lf 7969930299079227113608) (lf 1892515)) (node (node (lf 118209782145171) (lf 3359091) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (lf 53331750395977) (lf 8389501029)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 66526426882073) (lf 1711436586065690716)) (node (node (lf 127005875364007) (lf 15033573472) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 9298154428528259072156) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3522841) (lf 1597587) (lf 1597587)) (node (lf 828759099802173576) (lf 14362001432) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 270353) (lf 3342667) (lf 270353) (lf 270353)) (node (lf 97318524526761) (lf 14228652116) (lf 97318524526761) (lf 97318524526761)) (lf 6241755211) (lf 131407143297191)) (node (node (lf 1270031589472165906) (lf 3473789) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 136901614297269) (lf 139654889193596) (lf 136901614297269) (lf 136901614297269)) (lf 46734814781461) (lf 7449960495)) (node (node (lf 10699336765825203077155) (lf 1572871) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 34638576148527) (lf 136904298930377) (lf 141304358887647))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 14631108648) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 53332689952801)) (node (node (lf 84672462880915) (lf 3490135) (lf 84672462880915) (lf 84672462880915)) (node (lf 31339638579221) (lf 128656283091016) (lf 31339638579221) (lf 31339638579221)) (lf 14832738501) (lf 8120999977)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 34638576115755) (lf 1761367) (lf 1144045712696983726)) (node (node (lf 99517413499043) (lf 15704342535) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 68725987057749) (lf 141304224751809))) (node (node (node (lf 1286289) (lf 3408183) (lf 1286289) (lf 1286289)) (node (lf 12684992683) (lf 125356405981236) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 9445746397716005191888)) (node (node (lf 954862087519248516) (lf 3457381) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (lf 14966989007) (lf 16040943819)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 999917878962077846) (lf 140754200232120)) (node (node (lf 56628540137507) (lf 12483436602) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744817) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 972891882211803272) (lf 1876069)) (node (node (lf 963870385950048390) (lf 3506547) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855785096552431766) (lf 138553498501216) (lf 855785096552431766) (lf 855785096552431766)) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 66526426865737) (lf 1711436585126035516)) (node (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 69825498701911) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa419d8751055a0ad44a58953107225cc4ab832706e2308449a802505a60b540e381bd01ae25bc01184590d7a2ece5d8895a9073255c193837106831a945f7896e86770ba45f2885c8007042c084816701c207545d98947183e03ac4a7800317b230ac3a7894f128e07546134003929e251c0ea805900060004499839d04fa078c41c87d5104604741a0833b05fe0c944bd802b181a252c60a82c497b303845d98c1f01d6253c4a381d517b230ae4bd8c29864a0bf25ecc0e102ce04240858bb3183e03ac4a789471852075402c893b000224cc606830112960abc4a9811d17b20f1441184c713061f544018757010a241413f8c1c985304240858bb3183e03ac4a7894703aa0384613c02b0052303460c4c258f7e1d72611c5cf0b65216e39780848fd71fac42d4c1f92c62ecc4a380e1183e25ec6118973175a256c33586b912dd308e4ab832d0ec2165c356895a9843257c2948c131159307e35589730cd61adc4b74c1d8fda24943cb4c1b88aa1b0c4ad4c199296305e1648c1590a6304e3f18c11920e1d5a607c38900e1303618e82fc98171fa44594c0997da1d72603c529180b237c47a88b097db1ee43df8bec98070b24600c8b317ff235c42c4bfd923622b25fdc32b0ec12fe63b7898297ef156c306896697eb0c9c0e3821897e724145f8c92712492fbe0e382d297d7187c2b04bb381c22ecc075894f0d8a2fac4bd4bed93061d9c4bf4beb83aa0bf4191895697d3166c3ad4be7924a2f963f689050ead20ee481883a9767059c02c80011266258c5d98bbe97c71efc5dbc3230eb92ece5d9897b01c2076c5db897297c32f1c3ae4bb38d662ecc4b94bdf97aa252a5eec34517b71fb44364bd9860224f449a83c3078202625ebc7b50f112f561578bd3805600a41644bd186461d7a5e7c95f179b256c5e5c45517612f26217847e977b02145de8802978f0ca4164894a978b1f44410811e97871c043c54bc18b3a1d6a5dfc0f110222ef63ea8823023d2eee45d8bb9921624aa5dbcbad176b1b1c4ad4bb38d7e19ac4b7488d920622325d8c58f0ab92e665cc8852975f0c7c17e4bad88aa165c2ae484791de211a5d5c2af06c60b125d1c4b517452ea62c8855a974f0fe424e84890842226e44d891311092dce2758b72974b1cec2758098973b1ba43694b9b8de21b42473c917124e239a5cbc4e716e70a5404c4b5f8cee008a5a8c4b704c201c259fcb7315f61da45748aff172e2d445af8b3f172e16cc5744b51967e2d445cb8b7315f61db4580876915fe2ba44fb89b512da0e041bf8071173616d42458b9d0f5d2e6e5b98afb167e2d443b68b01069a1eba5afcb5f0f1d2cfe5b98afb0ed22bfc3b68b0113ee2ba45a889b517020f1c59f87a8972b12dc2db4b5196e62bec3b68b01136a27dc5748b5117021cec57c876915fe2e5c3cf878d070225b41bf80710f121c2c5ca4b51972e2dcc57d876d16021da457f8ae913ee26d45a887a1173a139c2da834d0f192d465b98afb0eda2c043b48aff17361ce457c87ab0f622d425d1c4b70f112e6e5b98afb0eda2c043b48aff0f561ec457e8b9715d216cc5b98afb0eda2c045cd8ae8974319c40114b9f84620d5a5cec3c9078e02625cdc9b513ee04b404c873b16852e5e5b98afb0ed22bfc57485dd13ee25b42ef807106fe1db45808b9706a6098459f878a972f2dcc57d876915fe2ba42ee89f712da177c038837f0eda2c044da83c9078e02645c0876915fe2ba42ee89f712da177c038876d16022cfc3d38739172e2be25ccc91b120d2e5e3c5870d172b1a8c57b48e591ea23925c9c1df03c22d2e5a5800e972303042934b75879218a43d74b7396ea1b8c5b94b8f86aa2e360c185b2971704bc2d94b8981d60baa5c3c54d0a4e2e165be88b696f313b42d84b7396e62de42dc8ae89707158c2ac8b2296f32dd411e823915d227dc4da896d0b6e2e04580876715fe2de42ef807097031894311809896ff1f8c42982c696fb1fb44554b798bba16da5bac9f712da2dcc1ac8b7516f22c043b38aff15d20e041bf85b716f717740384b7996ea2dcc1ad89f7136a0f241e3809915d2188c2dc4b7596e60d641ad89f7136a2dd458083c9078e02642498ae896ef0e045ac4b758ece2bfc1c08b7496e72dcc4b689b516d12dd64fb896d0ece2bfc574837f091e01c25b9c12f15d12dc639b873501312dbe4018b6d80ba2dae3ea87f68f9f1f3c0074b698cf219ec0114b67801e01743e789130fe92d96493885c96bf1db45808127025a27dc4da896d16be026431185b109ce122c038870d15ee1adc57e8b638f621e9a5b0c73b16592d7e3b68b01078e049c1a983c713ee25b4118828f00e21c2c57b86b715fa2d763d887a896b71adc57b4b3f8f622cfc57e4b598e121c1c0384b5789262d5631185b096a70dc41aa4b518d562bf25a7c3a30f2d2d3622a8558969702143e9891510052d264018084968f1ddc5a2c7e512392d0e3558af8968310bc55c4b3f8d561adc57c8b3d8cd62bda59dc6ab15512ce63558a7a966f1aac5304b358d562b3a599c563164614d42178b3196622b6c2c28ab4966315bc2b98ab8965f29b41848a52965b2ca4595cb070d462c3a594c6b7164f1aac5814b2595ba15bc57b4b2396462c94563856f15952c962bd856915b52c8e5698ae30aca2bf2590c03101760534098808700e1) (q (ReplayFast.packedGroup 6 0x2fa42dc9570052009c646811710321f8c4298be085cb0ca43af410d8052009c086897b194e327464d8c9085c3246c429410d8232016449d8029004e000449987c30f7225ac4c183a90746047441187d510060214301872309ea3144492892d0fda1f9c40b88cf1146045c3238c9d193616ec4ad895f12ce2ec421d85b709021362085c00301c200a40138c81021a0b84172885b022e206440e87e30fd2214c4878be10215315e1c38c5697c300ac0148be098f718342ad4bc7805600a45e3875e90b7323c2b1885b12f6160c2c4858b12be25ac4ad81d5127a24d45d8855b09d211542fd861712e602640ed894705461e6449287ed10a200ac01482c90d4a252c5fa896e90b7158c42d895f0b02256c5d6876312e60cb4645485b805600a45d485fb0ebe0ca463d894a821b3204001811901c2043442d8303061e1d744bd4c2b9236236a42dc029004e045c40b87ed10ba0ba415682b51296254c6418c2b13050436640816701c2158c086875b12f6162c4ad885b1912260a640c00302ce03840148027193e0b846408117102e20743f687e9124a243c657896b1962260c3dc810a9963016449d800112661e643cb860304fe2ef2657c7c30215320664d895f193a256c2b18bb108aa25cc6408cad976211544b981db1957251c650c32d0ec1327e00180e10052009c64f8ca113061ee4654c97b061e329e3ab8117194b243c651c8d710393286016802919060c2c183830f128e252c4bd87c30f7e25ac4bf8ca112be16fc29588ab115a22bc3f687e30fca2494468891d0f2e192c3a38776994316445fd4c83805a00a40138117102e206440e87ed0fc61fa442e8925115a243c6414c9f82ce03840868c9f13061ee4644897a993f32744ad885b8ac6216a64dc5830afa326a640c6ab12f52ee65dc879690b70164000855b0aba17ec21d84550f3225cc49587e510c2238c17482b510b6320408e4c9d8b0e162c64dc96b0f8625ea42dc93b1266216c34b4c8f991e260a5e7c5870afa2f3a64cc7270d2d325e2158534992b160c2c58c9192be32444ad4c938fca2422648cbb108aa3122410c9131041323e2b18c890eb625ea646c5630eb5322e0ed89469913160c2c4895f17ca25aa643c79909ae1e5a642c5bb06ba1e32641c79905d21d5c2fd875112f614a45d4895e9903200c19dc91510450cde30f896682171d5c4bd400382ce046407081090216000c19d80eb129e255c19b8b8197020eec1d7898318eb1dbc4a94b81927a24d463a897f0ed61d9c4b3895313060d6c63b87ab06020a2c5c04c75927a24d462d89530ede1dc44c1897712ce1ed43d487ab0e6e2e025e2c0590002047a19bc957129e061c5e2896b066e0e741dd89830bfe31d44bd832317c625fc3cc89250fda2144455875d18fb0c8c1d7895307b200ac5d58c691296257c5d782d318fa251c363895b18ff16743b04c7d83e2071c4b986a312dd31ee1648c7998e6214263ac5ff18e90cde4ab894f066e25ec638c32305f50cde4ab894f005600a40138757120e24343f187e710a620fc19b8c1f12960b341ae83ef07e20c8414c8c6e866f253c4ab896b066e0464638895318ef0bec1f1835498e325fc3ab89070fc6214c0158bab183e252a19bc119066e31c44a58c77055e316c4a94c77805600a460b433780b224ec0158029000224cc3da87571306241448385ff0fda1f8c49288530f321e541408723010a200c60f87d51296208c16482cd066e04725e2c0591276000431b818f178a20a263ac75717e61e6226ac54b09aa1e52639c7ed124a1e62638c38706360fba637c20b128d31b61be835498d7166c3b04c69805a00a46324c67863e1d72632c50b0a51318e18f82fa98c31f9c41f4c5f8ea6214449388f698931aac4b9433b8676258c0c3811901c224f449a895718922dc44c1876f0eda254c4b3897707660ec404c8c5d8c3a124c2dc4b71927a24d41da83bd077e254c04c876b0ee2189c4bf89770f6a2dc43d34c499892260c3b7876712a625fc62dc37706a931663b3897f12ce174c30685b298af24f401287b50f1a1e2c2f585ed189b1c34038433b8676258c0b38059000224cc5df8957073a04240b3811901c2016449d802b0052000449982e3189a260c1d183a912a604745a988211046252c3e887d5059220a44018851031e02143f68603124a314262ac32d0eb9314e2df852a98a31c8c3ca4c4f92960b2442887ed124a1e52626c1871891312e4118915102131264b3893d126a187c2d985b90ac206143d7840b096a138c5b88498988f241c622c91b1231310e2ca8bb58f861d6a19dc963067625ec001810b0212059c02c800112662ed45df4c418b221d8261fc325186530f62c8875e9877255c19183bb05f530ce0f882fc90b71cb442d4c2f8f721d725dacc33129630bc4a3895706521d842cb8bb498731ee461bc3290eb930d62cb875a985f30cc4a5802d00520cac5fd8c2f0eba16542c8898312d6257c4ab87bf12fe16fc29588ab115e1fb43f28925123a1e5c3a28776986700ac01482ad05920ba4618cb6510a130be195875d185b1ee44ab4c2b876a2d4a613c7b70eb50cee4b18003021604240b380e100b20004499833b177d30862fd855a983f0c6c17d4be58b1a18542ad433b86762f663628946907324ec4998757120a1fb449287990f2e135c42d433b805a) (ReplayFast.packedGroup 6 0x225c40e811705c61e54390871d18e625ca19bc957000225ec1878bcf01c21d5c48387e3115a18fc4c187bb12d61f844af86c312b6163c19b855a90170a8c1f547e1805a00a462947db86e20b4a1a0c327068118fe0138029000225ec1878bcf0eae243c3f4881d022e24343f38897120a1fb449280e701c2016449d802d126618fc4b5818f10521f4440087db0f2e1e541d480851842134c2658593195d1f6e49d893310b518fe3c880010ee618dc3e242e3805a00a401385fb0c7e18f4295895f0ab615842c7843b195d0b7e04287e11015042640387db1196182a000c2e301d600044a7893d197d000607082e301d6253c0008bcf02120b7c6614bbf873a32d2436c363068d0b7e181802b0052224c436894b12ae1f0c3df87b9197a25ac4bf898312a617fc157836305be0b2c4af88530b3a1f8c4ad88d109f61922436c89318c60e744ab87c30f7e1ee44b5897f130617fc65a89250fda233c324864509f616fc4ad859d12bd000617180eb129e03840008bcf10da32fa46fc52b12bd21b64368bbf12d521b64a788df0eb2255c3df87b9197a25fc4c1895310da252c60f839d196a24943f68851115631f2436c02b055e0d8c5d588510fda21b41a38bb1873a0bea46fc94f178a255a171cbcf01c2258c1718c0911bd2e0609785b891bf237c4b5859517ed237e49e874f0e9a00b40158029170216444af852911661fa442c82c91296255c19488df17622dc44a78983197a31d25c0c75b127b2fb44ab42e392c62f3c17181091986224c2ca85910b2e25ac4af895b12ae00b401487bf12fe16fc27d8c810a55224e181876085c7258c5e7800101c20b8c5c085950b2225ac4af8893073a255c46fc8df11661fa442c8bb1129e0c8c65e8c6317be254a46fc93d005a00ac01480250a5616ec2df897f0f1a1e241ae838707160e24373894b00e20b34385885712de1f9c46f8686912716444af859512d6224c4c18957005a00a4655852b11661fa442c8bb11876253a5d8c75d17c20ca4156894a912716544b5859112be165c4ad8957005a00a40138bb1195614ac45588ad0fda1f8c49288930f3217ec31f8ca908d132ae01580290b7616fc4bf878d06ba0e1c1bb894b12a60b341578bc790aa0d1c3f28870976300b40148027022e20643f188ad0a5616ec2df897f0f1a0d741c38cb897030b8c3ad4891880a117a171c963179e03840168029004e0b8c2ca85910b2e25ac4af895b12ae1efc5d8897e85c72e044b18bcf01c200b401489570f861efc4b5897f1122257c2df852b11661fa442c8761005600a41918329129e252c17182c891231ee44c187c312d624d40168027175215742fd843b09d22f1c4ad84fb08d2224444a87ed0fca249446986430b7614d4202845f0f2a1c74639c67312ed2f1e2ae8455178d2e064b18bcf01c200b4014802712ae1f0c3df87b912d625fc4c18b810b22165c4af895b176316fc27d852b115a1f8c44988d108d232ac3214b81805a00a40138b8112b613ec5d8895f0b7e14ac45687e3112623442348643087617ec2af4bb189f600b40138ba90aba17ec21d846918e622425c0c02d005600a45c0895f0b7e14ac45987e910b21d841918329129e252c15682c897032ea45d885fb08aa25cc390879912561f944718bc51702253a655c5fb195310ec2b04ca7863e1d825e7ccb3179d32561be878e99130a2c62cc12f06b531261c3878c979f2f3c4bd896301c23252616c6b3128d2f3e4b189570ac603843ad85630f8625ac5e78bc792e61abc6554bc586461d825c0cbb1087632b434b472d8e5a1e52411c29107a11f5619287608217158c3b040038ac62fea000c0e10232042c00080eb129e2e044ab400182ce2f1441187d51022000c0148027000224cc0788c2d195230b4085896300062f1c604c3031812255a5e3c74f0e9a00b40148027022e20643f18853115a14a44af859112ae2fb45e34c2d92c6042c08c80e1185a25ec2c48c8912d631644c14c2d8216255c5f68c8c8217000c070810b01d6253c6598c2d12f6329c606c317062a251c4a58c0d03e2312265bc3bb183d329e0148027194d30b608580eb129e0384616839d18e2255a5a2cb4510a930b608580eb129e000c6598cb71982260c6168cc285bf16fc16f8c68998b2d144574cc18006042c075894f196632dc6608cc386061d72660ccb70606255c3e187bf12d625fc2ff8799124a1fb446786490c8a13ec2df895b18fe257a65bc029004e045c40b87ed124a32dc65fcbb712ad32f61d782fa99770f141aa4cb9991e252a65bc9570f861ee44b58983196b17fc3cc4cb38ac615dc2b8897b12d61d6c5dfc7c312ad042e0b38059000224cc08582dd177d32c639c87a6995f11a44ad4c9f8d8a251c64ec1f11819326e3ca8c9197e2233a647c02b0052009c08b82cd19170b8440c4c8385220262640c8af0c962df63f288d290b71c8c392808485bf22cc3bd87e9124104765be8924821b0c7c3af410b92c6000c0b380e10052009c4a7895702160b7c171810d10b625ec08e8ca6989f20743f4890f0ead1336301864906a313343ca411d873a046402c893b000224cc2c185890b1632244af896b12b6260c1d483a312a6047441187d5100602142638563127a24d401580291762156c22a844d0bf6185c4b980990e5a313c49a802506e20d4411d802301ae))) (q (ReplayFast.packedGroup 6 0x340c4e7859f13ee334c501867f00c6018435d86a30e26274c4ff8c3f0e9e1da43b88a0b13be1ec43c5878906fa0d742dd89d719a230041654c3f8a1630fc3f688ab19a216ec2df8a0b19ee1e22681ccf10b3e27dc2ce89eb0ac6280c507876d0bfe1f44680c71d0f291f4628580ab014a249449587ed0fca22ac45d87d099eb0c8c4ed4c3f916e153407080eb187e276a603c32b0eb930165018cd3180e27dc3b48c050b7e33d2602cc0513de158c3bb891d0fca22bc67a8cd18a16149a602cc0713ee158c2c88cd113d61a1c2df8c04995b02a40528303061e32b267fc6b7140d3016602852a99fb174c3c64c078b2a301c4f74cfb893216e267ccc15059933de3d88a0f0e3a33ba67ac9eb19e71674678c6b913cd33be2ff87948efb142c2df877d0a4d301e2b1859f0b36279c4f5850b0836301c3434cd399a6278a3beccc50ef933a61958cec99a7334c5038ce9065a0ca44e981b513ad33a60d58ce919db1aec4e94ceb81d6273a674c0a9014a0882671c31f05a5334e2b18cd30fc6241c6714ce7873a0e8c672c3f106ee277a671c1ab0152029435f89d304420c0c3ab4ce18a221f3a66dc6f10ef9334e66989d319b61afc5034cdd8a1a143c5b34cdb99a6274c0da89d7123223e445681ab0d0a336c66e89ef0b2e338266ec56319ba27ac2ce8ce18d82279a66fc85d124e205a66ec50b0a52030416b4cdb863e276c36089e70b3a165c4f589ef0a16280c2b1852901820b641ae8cd713be0df45058cd98ed21bc43bc4cd78ee20ad43a94cd58f621e22669c1ab0152029435b8a0704420cb44f14cd18b2e16444f3841b13d5333e1748bb9977221823e9c9150fa52dbe5b78084999b10ec2a74ccb81d6153a664c0eb05d9331e15682ea99831b5c36984a1091132fe05480a7061231bc4f14cb981920b1a632c0cd18c932ce30f89f2995f17ec2d947f58fea0172656c21f03e2276a655c50b195303342934c9f862a1d5a3e8c54b0a5210ec20884788f9f1f443e74c818c1a27ca63ec4430a9531be63789da968f2d1c4574c75921e302c2934c73923a1f94484875698df0eec1f94c57819a0b1a1cac407096610e21c9c39500d60e4a629c7670ef6245c3f68925169d313e1908c3b83e2087a607c38b181d30b619082f89833306460dc5e70e161e2260ccc4d0f121e2c2f48c0e982f1e9c3d583bf16e5304e36386af158211545874c0d897e10ca604cc091572165455a4c098b2e167c56d4bf9897e10e25fbcbf714721aec55d4bf78d8e1ae45214bed814e02ac4f789f70b2a199a5f2cadd0d462b7a5f0cbe1132228e404c86ad0e7229125f0c6c7134a0264357873915792f3e5d9870b0e1a2f3a5efc95d0d6a1b045ecc9750cd625c25e7c93b00e22f361c5878c97671e243c5838912752dee1888049022d2dc6573859115ad2da65b48abd0d8229125b4c6a70d5228e249ec5b90b62158405e85df026124ee2ef8b7a926b0eec3d548df870e0b5246dc2a3043d225e47a889691930e8c65a487b97fa241a42dcbfd0a5520fe181875e90731ddc3f4cbf1122d1f9e5dd854a8c7f242c45d43518002250a171cb850a950a6649388b680b304743ca400181c200044bd829901d6253c606829901d6253c000897b179e038402c835113060b8c4ab43518e9e00ac014876f0ece1db44a9897f12ce25dc60c802d00560df43ab89070fc622b446d8c6912be17643c786e70e021a1c4b74337810a0eb440388ef10f5016614c80eb129e00044bd80e9179e03844ab805913060b8e1dd82e305f501664ab8029004e1d5c483890f0fc61fa4429881d022e01644a58bd512a632f4171c32117b101663ab890d0fce20fc48287ed124a255c02c893b0056009c4998c1f06360e7417e87990f2e32d40ea8607031e20a43e88801066e02144b9827503e231ba14cc00112f603844b1829905c60c0c18a830f1296253c4ab8cbd183e254c5b88bf885c70a640708bcf000225ec3ab89570e9e1d34016802b0052241c3f18853115a0b24294894b12be0d444c182e30d661a944a3896f064e071c3ed89530ed6315c4bf4351926a00943b7876d12a6259c4bb8b6901ae04bc05f429981c22f3c000897b12c60a6431f894f12ae0c54609802d005600a442988ad17aa0b244a98751197a14a4190895f06a2251a31fc00112f60c545e784f1805600a41568c1686a31acc364885a853300044bd8299129e252c07086ab193e25ca1a0c4cb06a10cde41c839d05f60c74616429981c22f3c000897b12960cdc4ab830f0532260c278897f070e1e342dd8341005a00a43ab89070fc622b417188de86830e1c1a044f1861e258c0148027189e045c0c3863f12d61d5c5f2895f0c2a00b40148027120e24343f187e7115a225c2788bf68c7f0c3c3ab89070fc622b43f0895f0d560b8e4b189730d86306c5d9429992960cdc0138029000225ec1878bcf12c603840738957189e045c0c3805912761d5c4828907121a1fb43f187e7124a22b441f889705321e5c3cc84d705c6063c41487d11192182a14cc02b004e0e7417383a312a60dc41f883ef05320c9c63743418d660d044a344f18b2614ac4ad85bb0ac2199421d84f108d10cde000897b12c62f3c0708957066e25fc3da87c1130625ac187863f0ead216e5e689728c7f00a40138905120e243448787ed0fc61f9c3f48925115a) (q (ReplayFast.packedGroup 6 0xeec19183f28733342450586350f8e27bc08185bb010e26244f18399139e15cc48487e5123a1d344ed8cb701fa02f45c3474d82061f1c4f78d091416278c42989cf0ae624143f688b712121f9448e85fb0b761d3467b4b878152029c1dd831b16a60fac4ef835d18dd15ce05480a50ae60c3c18b8b86990302a405383eb0f460fd2429c577139d0e663e389ef190227dc2b786350b76342450589d71a5e241c3f18919073224243f288d310a624143f688b70f8e27bc2fd808b010e27dc31686450b5632ec4ed8d3b0e9b1d343bb86b70dd6350e4fd866d140534ee3e389ef0bf633dc4e74cbb9416275c65f89df139e32ec1ae877b0e9a1d3c2a68105058d32fe3b583630ef50e664eb8d2f120e1f8c48c89050fda22dc4f18d0914161f1c4f786350bf616ec05480a70116021c030805f06060c2465f89db0c9e1e8c4fb862d07d615bc2d5835d07321dec63b874d01c21532697c9e30f8e27bc08180a9014a15cc1848313170f276c4e986ab189e27fa2b9c0ab014a1d5c35b85630ae62e1c4fd4d2381c202fa684c7c70206022c04385d90bc618b2640c1030b9e27ca31ac7c70206022c04386330b9e18d23e3c7c7020622b45038c810b1e3422640c6b7190227ea659c7210f29320605580a50d862e1e5e489e6915b16443ad47c79966320408185fb0b76022c043864f0c6216ac3e38a070b22283c505876713c61d8419483dd07c6275c69d89250fda245c3bd8363170d1f1e659808b010e193c31885ab13ee22b44ed8c811416283c2fd87550f8e34bc6a183dd07c6348c3b389050fda24943cc83a3170d350e45689db1a5e32cc6408a0b141e17ec2dd8d431a47348c3ab4d438ece02a40538905120e1fb43f1892512321e643bd839d06ba0faa6a0c7e90ef534fe3bb8d3d8fd21e52691c589139d342636189e6915b342450381030d86279c4568d229a13040c2c88d090ec134ee3ca8d010e42280c33989fe9a7331144684d318ec20c8c3e44c818206022c04385d90bc618c2456cbcb01ee2d7a2fbc0d705b1040e031805f020617dc30a861f0be117de640810313ee283c2fb89eb0bf616ec45689db1a62279c69c8a071a761aac33589fe9a77283c08185f7190227dc2dd88ad13b617ec4f58d3113ce34e450386b713f534e62cb8d2d13fe1d8419286af13a534c668e88cf0fda24946988d37940634063b68d009a6319b4672c6b913f522b650789eb0bf633943a6876d140634c45038d3713ce15e468e88d10fc622b4292841b0cda27ea69bca0f0eda280c69689ff1a6b19b4699c6a313f534c6672876d140619cc691c6ab13fd339669189ff19ca281c2bd8d31120a1fb449287950e3a19cc5014d318eae34be18789ce99cb348c4ff80a9014e34b44f38d1d119e1fb4492879913c60e741d187bf19c934b605580a51a5711542cb847c9a53165c3b04d238e421e5449287ed119e347469189e69a4f1aac5034d258652278a691c6ab140e165c690c75b0f7e278a68fc0cd059134762bc8d1b89f6190a640cc81020534661748d13925632b6485886091c7242c47145f78206018c02f85f90c1a17da081c08b010e040c6568632970f0d544ef410380c6017c08185f90c2217da432c8bf11ae2192081c087011632b431685ab020626244a089e3170e344c33786710046168c043898900be250468c83290646040406f80be9a331ed43ae4d1393fe27ac4f78cad13ee15942fd85bb1a25345e00e801f0cf92e1e339866b170d345645c891b11f12e1e4fd87b513d627bc03180610e261e2c1c389d719fe2e1c3e84d1393f6345468989e69a2b142c221841b0a962e142924d1381560294689840d081211e2689c0ab014a022c4c480631282118421c847896bf26244a0867516bd32b63268cad13c534364ff866b13f532b668989eb13de343450385fb0b76273c68a89ef0ad202a4052875706060c5418b89d713a632b411089ff038e1a944fd4d158ad2142c05480a7120a241c3f687e3116e22b448c8cf719a2276c06689d706360fcc1fa83af06ba0e1c4ef8a0b18df1dac3bd41039a2627ac4f78d0d140e15a4081850b0bf616ec04580870c66278c4e78c6f0eae241448387ed0fc622dc4568cf719a2276c0668cb713ad31be05480a706060c3c6374d138116021c031805f0c9e18cc2fc87b513c52df65be89089a230d743bd4d0d9a1a343e327875a85c70b8c6684d0d8116021c031805f0c6617e4683c7b10eb5040e4f585fb0b76022c043898900c6017c08189f70c6617e46838a070f621d7c0808d098646278a683c9ef0aca038468380c11a12334e4eb8b87819a273a081c9eb0b7617ec327810313ae03844f7850b139e15ac0668b86821b10ec6694103810e26240818d09140e04340804d0981c227bc2858087131215a42a688b70fda22ac29281010822342468589e7083627ec16b81c70d92274a685c0ab014a11fa684c0ab014a0c744e986c908fe279a081c0e113de021c4c480c10172040c0868a070ad2341e2858b869a0b0a644824d038182033416a89d699ef03ac2a64cd388fa279a61fcc3f058d301628585248fa3340c3e885fb139e334c35d86a313a627fc67b89db01d630143ae87ab06060cac1ce89d7055a0b24618cc3105d5301650186e90f6230145054cf7815202941928c3a987f0a6442847d18ac633c42ce89eb0fa2) (ReplayFast.packedGroup 6 0x15326cdc1a303a1219e3368671103b090c1a94711855a118c0ff89e912be269c3dc87bf0f861d8456b8ad51596158c50e80eb060e1c4417681d5043e011c2378115103a235c4978ce70e321c843508ace8e2303ac2ff876710ba219c4938881119e205c4988649022a339c6b184f5009a1c943884d9981d628726cbcd7314e20ab456687b915ae28743b386f701d60c1c3bc891d1216215443082c505da06ac0ea82189b2b2eec67b4d93923624643bc4d9185160d6a6c7c6e70d21363639387949b1708fc1a94d8986aa35e41f54d87889a15726c2c5890229360e0e387da9af7187c3d74d7982e6052c0ca4d73864235e4569875d1b062b1c19082f903e22b3c4f589a9197a07b46bc8ad31af62b5c0f489610f7e36146b98ad5004624a439086a30ece02f448d8acd11d219b456886eb0da6088c1ad4d858d4619bc5664d8386420be46bc8ad303e236065678d291aff1ab455947638f861d8a6bdc7b91af535f65638577143935ee3d487ab09da060404c4d7986420be40f88b349aef038417f4711810a20043f7470f8e1e01bc3884d758ed22e72445c913111535ce3df87c30f722b545658ad70ece339c65a8721073a2b3c6b8c1f105f135be15a83a3068d35b65a78a6c9ad707d41804d6980da01ac3894d678bb21e346b2c5b30b6209b40a78ba300e1050648e88d30b8a1dec0a086449ac70eac30487989ac303ac2ba854e9abf17b42f580708bcf179c2f48070842b085423f4d5d8bfa1924264854a9ab70f8c1ec82f89ab301b403783909aaf060c1e84d558aca30126a9c2d705a6056406e48f991f21d4a5b4cb6916062aec35a8a429907010c6414d51878e1ea26a7c031006a14e26a6c9b10131352e1e687aa9a93322c1634d47855e0ab45354d458b2214da6a1c3cd0c521eaa69dc9c5013134d60bf85609a2b053c2db4cd799ae345467b480192262002699c40709313486578859d156d340e3a98d150a9533ce01880350a752f263d787a7076a1f32492c08501da201c4778814915f0abc162410d878a0c02081c1030e9a04344ff8bc913e6174c4fb85d913d616ec69a850b0aca27fc044808b14061d0438d8b63141e1db42ff8795125624944858927115e22ec467854d0c8a273c677c10519a133a63b486f10eed339e3b38cee99771d9c3bb4bc999ce1d34086853f197627fc3568bc913cd32ee673810d13fe167465d4ce7821a27fc08180ab014e017c03185f919ce199c2cf8cba99cf1d3408689ff0a7e02ac05289890116196467389e71a6611fc23e842708c1339e0868ce58d5a27fa086c6730219334e37b841b17431ddc662852491e7242c457410d91e61d6c50188f3021a1d344f985bb174227ac2e78cd30f72278a669c9f714161bac3b48a0f0bfe20e46804ba1940623cc086806300be145c69d85f8821b1d344f980ab014a16ec2e985d913ee27ac3ad850b0aca1ec4507871d0eda17fc3ca892b124a242c49388bb119e152c484810c91e71d344f9866b13f62e842ec89eb0fa223cc4f985d913d61e143ac8d03139d2e86031866b13f6017c6698ba10bf1334e3358cf313f52e862cf8cf091bb242c46e48f38eba1f446748cd28e9b27bc081874d140e27cc672856111e6165c4f38ce713fe350c5d0866f1a41350e08189f313de1d345038ce50ac2339c4ff88f30b2e279c3368d209743158467389ff0b2e279c04580631a122e84690c6a713f5339e045806316be19cc6844ce593de1d3450388f30b2e279c4c4808b081a117c3358ce499771ab44f3481b9216206a479c74d140e34844794bed8f7e1d6a479c8f30e9a281c4f7805f00c616442ca85f891e716ec4f9874d140e282c479810313de2fb44ed89d7055a156c07080a9014a02240438061128226240458063139e03ec18380bd1a86283c3b38cbb05d6217c48d8919197e1dec4ef835d19ce15ca65dc08b00c632ea6a1c55b017a007468485b90cda19cc36f81d103fa1e9c10d87b91a4b0cbc3b04bed8e9a2fb45034cbb873a0e8c4ef8cbb0ae51b8e37185b897db34943b048f38e9a281c08188f30c6e2fb469dc7c313c523ce4f7874d140e040c02f80630bf216445d4855901ee16445af876113fe017c4a0898901160c7c19280db13a614e444888f30d5227ea44ac90b112934be2c78b4c9a37035c16a4d0d9102219a5d0c94113122e82684c01f017a33ea67ac76d0f2d33ae3368b2c99cf16e43718358997716e4640c6e306b531be0e3821697ff106c2954bc9815602944c4808b08fa11fc2128460970f02a4053839d170e33d41f94b878152029c67349098ada346a479c0ab014a2f2246ac8f511e521ee43d8524916722cc5ff82c690a71f9c3ca480596ca22aa3f6c80501091f9664886448fc7234c32547c78f6a24d23bfc8d711a91d3635586b71a1918d63b486eb0eed15ce00f812f19f50e6647386d28207278c31a8399140e15cc4ed87b91a12282c3e389ef020617ec2dd874d073a0ed44ef876b056a1dfc65f877b13ae0d741948c808eff245c48c87ed0fc62174468877f0ebe158c2ce859b13ce346c4fb477f860633ac175474d8f8e27bc31a8399140e15cc4ed87b90152029c1f983f106060ca4196835d13ae274c4e782ad01d61d3448b891d0fda1f9442e885505da080c162474d86ba342450585bb0ef61dfc3b486f71a8515ce3dc80a9014e)))) (q (q (ReplayFast.packedGroup 6 0x162451249b58dee2baa4d8ca791302293a4d6ca2101d629d24ccc99915b615dc51149a98a72056c29a49a581ee0bea4d0c36314b526763b58a8c933315bc2c48a1e9273007449c49958ed632fc3bb86f714bd264657e8ae30ae228aa4c6ca5d14b215bc532498986c61dac37b8981168a1de22a4c54905d926060da8baa9273035c493c2d705aa09a40e645a9892a123c2d484350a691df62b2877c92371f0460c402392ca008a481c961120524064ac890091ff254447f48fd930223f247dc96d11f523e64be88f891ef25e447b48f592ba23d2477c94d11dd235e4a288d6919b25d446648bf92e222fa454c9491151229e4aa88a6914725a44514915875e316a04cc941013121fe4a0887e807f00bc01f49138066366a485c283172d013e017804e80a300bc028404b813a012a026c09d0099012e01b804a809b00dc02640999272026200dc01b0131006600c8098802f005c04c4023935a008a481c9a9004524064d0802291ff266401148fd9392008a47dc9b5004523e64e2802291ef270401148f5934a008a477c9950045235e4c68022919b26f401148bf9372008a454c9910045229e4ce8022914726c4011487f9312008a047c08f004502360468022808b011401140438086008a01fc03f00450246048802280830104011405d90fe0172007c87f001d021646680848fbb23343ee47fb91de1fea3efc8ef0fbd1f6647787d88fff240c3ff47d792061f5a41ac9031069204e4818812901b240c40647f392061fca44ec9151139210e48a88429067245441945159226145243cc91310f121064898840905f242c4174881923623e2437c91b10dd2026493880890eb220443a481f9102207a201c8d70805228646b88be89b323d426c44af91ea12ba0cfc8f5033d1d4e4808752910723fc3a9482f91f61d4a404c8f70ea5201e47e87528a2b229c28a47ff9152145226cc8a309b112be45084ae8807220c201419f905e067a042c80901091fee403808480bb1ffc02e47f98ff201723efc7fb00b9003e3ef800e8fbb1f7400747d98fb2003a3ebc7d7001d2176187885c972700ec5c94c17808a305a599c755166523263b788c898270f1463b4ba58d8a304a278c30909e12d3e0228ba481df00e4077418d813e06320c7c09f031d034601480d0853b1dbc5a740a181420a720dcc02b037103c601c80f081db00e407641e5807607920f1c03b03c5112601e8448889700f42254421805a10825d3c02d174d107e016841e884700b421144fd814613f2025c02700950136013804c9b431d9c3cb4b9b8ed22e6a6cdc25d1b35360e3df8da09af30ca43ed4b9781522e5a699c3271b0522460228890981b00d46064bf9806a2fe2284c0ab0a111186022846088bb011422e445f808a117a21bc035086d141e05585068a0b02ac28240db8062036a06ec03101b90a9e05482a6855702a41554193814e064a027c03f009d014601f8050832b029c0ca4b73808a2dca07dc04101f503f602080fc8203010408040ff808203fa0fcc04303f110ce01a843281bf00c406f42a981520aa20e9c03303a507f602181fc83f7010c0fd4439806a10e221ac0350869074601981d0839b00cc0e641cf8066073a0e5c033039533360538d78916f12cc6994395806a0e5242ec57701d61d5c482892710ba22dc17782eb03aa1d4466686a09ae706f40e18242972f096c1544b7982ba17e448cc06f07351c463888ad31b8635cc388c71118a921863518acc8e23372433587111b6a2b4a388cdc90cd61f0c5658711076a2b5c1ee87bf15aa0ebc5388dc9135227ac1d883b301322b3437b886111771ae455948618ece0e746948ac70bfe32d449589291216246c43088bb12321ddc2dd8ac90ec2114c1ce89a913d6158c50e80eb19ee1d4417881d50d422e5c5bc4dc99b9235ca6e5c7570b1228726e4cacf0e220f741d78a71076a2b5c1ce87bf15aa1c843b387971256242c43086a3159a360c52b8d7f055a34a45638a1d1b8b0c1c5c44c9199221922476c8f511d936d635b8acc9b27364c3ab4d9f841a11e26cbc1c50441200e5f38ce68e231c44401481d9b862b4a388cd970e220f9440e4d978e220f9415282a3159e1a8c4338acc9b131b742db485592162152388c71115a6370c3888d73966a2b4a474c91b11d11c463888ab30d5a1ae46e08ace8e231efc56a832d0f8627ac3888d8906ba0dc452b8d971a522b1a388c7b915ae1efc56a832d0f862b2c3b38d9f1a522b1c673892912362464388835d0ef21bac3368ad08e230cb46c18a571a522b1c6b98a7107d6061c3884d9f9b3e200e62a8dc48fef1d9c6db8729010a200c48a87f71b6a1bd4379805c9b8f10b43484d939b26241a6cfcdc71b3e2b5a6e3c7b91b8b2b4c59a8dc38d6e37063358acc9b7f030c0884dbd96b21e2a6ddc23906a5200640080849b73098412146158c2a1eaa6dbc5c506d61dea6dac7790eee0dac1b485c300b936ce140827f05d136c61d58daf8c0a1e62064c0c906d60b1a6d6c147058d042608480848ffb017446687fc9b571da46d4c6eb0ef1219615680eb060e0bb443285509b4f311445c42e785ce04426d2cd011b471fa431a481d85460a94339867710392dae3b387788fa71f4c007484d853a01745b5884c910f240c4434d9f8e421c746cf8ace9b430ddc3c54d9f8ce62b426cec90b1176) (q (ReplayFast.packedGroup 6 0x105c70e8a3f1c160c4c71f86050c062b244d789f10d7e15ec5758757120e241448782e117e21dfc7318b490fda20044148e61110139b62e085bd16d9399618982c5855e0b12730cac90af627c44d7896706260abc286850f0fae06b416488af019e033428e835f031a2db472dc4f90c9538fe51f8313159215ec3ab890517e21afc575866d1a022bba705c2af1c3a38fc70586050c062b244b389af13e22bc472d8aeb1cc62d243f68801102628847308e651cd732a4734c8091155399e390829c9ccb033418882af0b8216f43fa835f0366317c1664e618c0a0abc286850f1cc226bc4b387d3035a0cec4f882af0a7e15f418880cd05921d6c42888590b2e2f6c6058ca3156e14ac5bd80490832062c0898b6d023e03c41af8d6e9cc70e943cb872b1cb939864f889af12ce18e431e851d0b8216f466e8e63144133760d681b319b9396e15781b51cb639846018a209cc3396c31c863d1442033470488191cc1396e1578e65144206d42be8311019a0b2442c8c0b0a56106c72d4e658c7218f428e8a21036a398e18882c910b2328c730cb7b1cb730d455b4e0b9c3a2bc47058aa298070c440668c03195138fe578892b1c7e2b244f889af12ce215440d88f3055e1d6c3ae85630b2e0c0c5108ab7019a0b241638b7b035a06cc1b0863d195214ac72f84190fe938fe5648e5b15d638fc72ec66d15dd38fe4f889af12ce24bc3bf892b10aa0abc3ad85630b2e288455b8311019a0b2416381ad03660d8472e87f51c7e397e286850f0f9d39762de8e4e9cb71d6c2cb8e598d822ada72bc4fb0b0e190a654c57d1951394e0668a109c0717ec0708ba892d328fc4b484171c0622b45784e4193fa26ec5b7496992d217ec7208417147e2bc47298d2f0d662bb2729c6c9156d25a657a8e4112d2389e7138a4092d339045798a5b12d21aac5784e4f89ee190a4b4ce1d1c9e19ac2b18d4f055e2c3c52289ff12d21614189892b157a215421785350a72357c060870d059206ac3484e4f9c9e24ac649866b1ca539563638ac09ca72c3c5228e5186261d5a727ce1d0cd625a2162c35f03660b12720c8ad082d38d654e832314dd25a63ca8d011c69105e20b89691c8139362858e129c97366c5408bb7155d39263bf86429c832bd456c8e4114b5391e6cd8e45949e390e5db8a529c8319b46fd8e1d055e2b24577850b1c7f38e46a649ad935a2b2c2b38ab8935b15942b68ab292d326b44b44e3d9b360e8c18281db1c7926b657a89ad14b538f66898df8935b37ec56c82af1c3a2a8c705892b195a1d74181832314ea26b471dc3a305d538e639388811c6f24a43ca4e358e4225d44ff8aa91c0e2c324b4c41715e6296c4b48af49c6710bc562496992d22b8c718c6c5147938be6498c9f142138a651b8e071a02291a4b4cdfb12d1389e3628afc92d328fc70e8ae912d227cc578856f06261d5c4828bf10f2a2a8c7038aef0e4e35363358aec8c573404714441795d618ac19a84171c4e3532716c6bf147938ae1d383a516dd38a64be8a071c0e2c52713cdfb15b2145c70e8af512ce26bc51f8a5b036a0abc5518e0b12562154656882f0a22144c7128a7507460c1417482eb115e0b240eb80eb06c203443ec880e9c4b2edc5514e23856a384a710c75f0646286270fc303058d3836051809f0c91381e70d85ed0bd638165ac8c0f0f15105e702839d1c1a105c5464d4d9c0e28fa20bc4170ee22bac51f8af315de3534703c6bf15e135365b182950e6a23641df8aa291b327cc6a64417882e2c8c5648ad914b6142c51f8af106260abc3ab85239102241a20bcc8d082e2baa007c421001e222220bcac915b20e742858967135e27c451f8a5b15e606d415788090ea6236445588510a462a8c29283bb082e29d41828e0703ae343417445238b761e243c686e706ba1a1c29182ca9c1b2a345648dfb15b238742858af514b61e6470489289c0b38143d58a8d1c3a383452d4e1d8ede2bd2706ce0d1591386e3c4878d07162d6270cc3a51249385e40987ec9c2b366c709c8811251381e15782c9115e033c063835d06be1f5c3c687f90b76381a708c18d0fbe20b2707c03d099e112c007888e9c1b37ec57a8ad91546142c70489291c17366c5db8a749c130abc4404e07883a1492702caf1147e380e35f8aea899b191426685bd16dd380651b831314a537fe6ff830d0626293a6ffca31061228ca6fec76f1ba537ee57a8ae90bfe2b626fcc2b505d108ce11986e49bef137c274847c9beb1aec51b4df392f62bf44e18a0514561914321818b031237c627c84f516dd37be5708adf0ed21c6c3694ded81b20e1416a4deb81d615426f4cde914660c5c50a4de9861e0c345084de79482161451c4de582ee06526f1cb0719b22c526f0c76b0ed22a526efc045008215726eeca270d5a286a6edc1810201376627484609baf1da45774dd39ba62a126eac3a314d9374e6cd8a6c9ba3366c6808a7c9b9f1c6c3684dcd82fa04c26e4c08b010e18ca6cdc3a30f3131de04986328c5f00cc01882d68c5718bc04a862a98b70244046863298331dac3b38a9a972f060407e49c5938a27264e485850b16288a4e4cab90b12286a4e2cafd1456161c560499193322642431c6bb0d8a2c1a0d7c1a505a5067e15a81d7035e08ac176819f10c5270637586f7160926f65248a9714ca262458349b995ee) (ReplayFast.packedGroup 6 0x3aac74b4ead976e3742755c6bb1c093aa63c5878906ba0e2408188af127621445f88d9b1d453a9675289749d4f04642d94ea58e3a3a663908aab0ce62aa273fc35d1cfe1e32747c1ab036a3a9474b8e8e9d233a64748870d12763592748ce991aca177c7484ea5836a2a9c3358ea18e422aa274fcd0115553a6e3c5878906ba16ec2be80cd058e2164605877f195214ac32286431cbe062c25187f49d2f3a6474b89fb0e021c745014e9992e21c0438e89789d2f2f345e78e9196b23a2638e8b04970f1c7455549759c0a25d42fd86050c0617fc7448e970f2e0a741ce83a51d322e1c74882af1d363a7c42c8ca31d423a8e5db89509d433a6c6b285bb0f0e24ec13383ed07e20c8c74e8187132e27642be80cd180604443fd850f102a03c274fc2af115e0b241ae80cd0f1a3a741f68267128a24ea74ec32314293a6e3c587891d1a0e242dd88591276302c0088013002a25944a883230ebe158c2cb894511ea03345ff4e998f2e0e9414e82af12b2278c4f0899f15421fec50c88151aca15f406685bb0592300c42c850f194603c40898049186a2a7274bc92b10aa22bc1ae878d0f16040c73f86bb1d323a5a744c9750c0618142fd8e05005606d40d681b31d121e5c14e8e9b170e3a4274dc797074a0abc4ac89e313c2267c55387ed169239b46b2893b0e1a1e2c1ae8a19019a0b1c42c8c0b1952143428787d69d1338140da89750bfe17ec157892910de3a2474c8e9702061e341ae85b302322e1c1a34bcd8bbe2f3274cc965186a2f7a74bcbcf15ba3a5661a8bf69d1b1e2c3c4835d0712040c163893b1d1703344a24e899d1625644f18e7f1ac925d670282af0f2a24ac42a82c512ea3a2445782c906ba03343c6878b020639fc35d8a25128a2f3a744c3a70f2a24ac42a82af125e1dfc494886f195a06d47468e890f1a0d741638347019a057c0b382eb1d2619142b18e2113b63a1a749c51d105d3a260da8795125632b40818e889d1f1e240818e8e9d1b06b403c807312562154162862b055e2f4c497877f125221bc4f18e8b1cfe1e341ae8e7d058e0d1c063815f0fae1fe42de84f90c8d3a2e1578e8a92eb38144ba83a31d1a2e1c35d8e91976e3a1a747c78b0f120e2449d80350d2225c2746c3a50f2a24ac42a862b055e278c74688af06ba1e3473f878a9d1b267c4f0892b10aa2f4c49688d51d161b9c6f88205840a1d2a745c92b10aa1e2c1ae82c71c7b033450c49759c0a1e54495892910de215431582af17a625d41ae88af058e0d1c0d680c7019a047c4128827104220a40c68e3d1d16261c73e87d69c7b24bc3bf89e10fbe16f4646864492eb38143ca892b10aa0abc3c6878b020639fc74582c9019a2edc35d8e8d12e225443358e3d12e93a365e78a249d1724ac65681b51d13080c5db8df91d0f29e44a88bce9d0b165c23f4e7f92b224ec38686bb154d39f6286882e9c0b330c74289d3129239fc2fd8d651276177451b8c0f0f16099c73e8797053a0e747028a329cff39fc742ca371ce725244e9871d1ce53a0e285854c9d0325244e981b714862f3c51b4e7f8f2a330c73ec92b195a25244e982af146e2f3c5db8a4317ee28cc35183a305d629140708bad147a39ee0758a109cf3142c4174e7398f2291a315c2af06c2033c163405f882e0cd402f876f0ee2283c5268b1f15ae2c642ec8d150f122c7438086bf1615017e20b805f0c5639ca73bc01b002e010a6b3cd6715c939d61638139068d128636984a10dad39ce5258e29963638a458486b30cd62c42738c33b108608bc1a48e638162047a714c6bf1635359e35986c9162234bc561462b866a18ac4c28a0f149a2b5c58e85d90f1a1e246b2826d0d7e2c2c5e787011cc60e42315c62b16422b4a69bc18d0c8d2c863628a3a8c5717646798e290c560c4c5038aad179e218a315ce290bb21e343c4826d19e60cd4738862b0bf6359c2d985b100c6022c5038b210d7e14ec4fd8701116d18ae71485d90f1233cc19a8e730c561afc73a8bcf0e0234da73ac5d919e627ec7038d01160939ce2ec878d0f1209b467989e3072235940a781590b6e14ec27288b70e0237d66fa8aa69ce317643c6835d19e60abc4958855195e2ab44578a07179e06d45834e298bb21e341ae878919e60abc19a89d314923594714892b195e38046e6c38b181e2e8c26085b71b9a14ea714c5d919e6274c6b285fb1c5132be42a8c93058e1d5c06085630a6d017e20b805f15aa2c7c65785ff115a2b92657ca4b195e392c56a82af125632b44568ae5155e2edc54083a305d603ac5164caf862228b202fc33500be283c68a8ad680bf017c6578a3a9cdf09ec5de4e0586460fb26b2c78d1aca1e22657c96113d61aec5668bcf153d31e670d85dd0bbe381202fc2af066a17643c6878904da3454031805f1a8a31e45908cae9a2b17643c6878904da33cc6b38d150e021c2c0388e63829e05642db853b1cc3139445b405f8bb21e343c4826d06ba0cd402f89ef1b920e442d98b87023232d471fce0b068d34562ec878d0f1209b46798d671a2a05640388ba30b6e373605d8dcc9a2b09b42ec8cf30a6e14ec2ce84c1086a01c42038d1498f309b41ae8cf30b22351429a875f018205642608303072201c41638b8718f1105e52d841715d131d663a87569c3b1c7414e4e0b90ea24c24b4c72115f1105e57a82af12d2))) (q (q (ReplayFast.packedGroup 6 0x388418989c3140a2d2419d8e2f1d93047c06782cb0a4e06b47584e2f8a1e031c2934e218b7e32fc48e88f30fc224843bf891717e2324c42a82af06c63814457862b058a0b1c4e18a05035a031c63a4467866a017c60c83a31c5e119c5528869976e29da26ac60709a91f9e30387e70e59119e1d283a3074e0d8c2df8cbf123a245c49088f3103621545ed8bf10efe3b245198ecb021e158c2be8e20821f28dc5198323131e251c4e88755055e105c4008b490fda21a419d88130632033465482cb0a5633442878eb1147a03c40cd8349023e34a40c58a390c96119c0874ecb855e394c1634ec99d920c4450c8ec906220e8c5db8a149d9316fc65f89210efe245c5f8891d10aa23cc1d283a3074e0abc1b18bd3115e18ac16282c7035a031c0668ec10ac63b1e7108a149d8327344c58c749c5f3b045208a490b7e15ec65f8e2f12393b067608afd06263b0c762c7570b06288a761c313055e0d8c4838905188a0b8465f82c70a3a2022760c51f1d3716fc65f891d192621541578363058e03347028a2a98eb105420bc6031d35105640084151691017e20b805f18e937362ec87890f1a37346b24c7594ce28c463a86bb14bd3afe6f886429d7b1c845304ebb8e3a298a63ac94d13ae31d275cc78d0f161c3449d4eb78cd6298275ac3a31c8931d65e78a52818b15ec4008b491cda03147588c74818b032c06284158fea10543e94e738bfe3a0a02fc41700be2bfc5208e7315493a8e335866d15f21c9c57d4e7f858e03345114e7393ee25b45e786bb15ed026e38e8afa80bf017c04d8a4b163e28b45578e7f16360334188876f12fe28244e382af1ce60b1c428885917b62fc46058ea3035a06cc72586050c063acc5a483a5068a09ec3cb4eb39cda32a4758c50d0a1e1f4a751c0cd055e0c4473f8b1b1ce60b1c42c8ca310a22fc45ed857d0ede28244e38ea3068e0d1465a87990f2e05ac13d8ae50bf6180c5a4833b1d622dec0888ac301c2165c2ad4eb182d6062c31e811f0a1e300a754c0b501e139ce06683110afa1dbc1b08ea91d462edc5408e7315ca17fc2858d95196939ce0da8b090ede25fc50489c7055e1d6c2cb8ac31ce63ac470987969d6319ac3908b109ce70abc286850f19ba39cc2de8419115614aa754c311019a0abc1648859181621445f88b6506be0d842be876f12fe28244e38ea30f321e5c3028603176e2a0417582e91b66038c0eb8e8d90022d243f687d70fea39b420a4e7f819a0c442be876f12fe28244e382af193e241c170862b058a0b240d68e811d1a0e9c1d287231cfd38661d38e189843217c49482eb0f3203846104e738ede2d945ed8bf105d21e643cb8db103ae180c7394ea3874638065db8a80941f15ec3ab890705c20b14315890f0efe24145f8876f035a3a0474683a7074a1e4c13a409b80be105c04d876f0ee226145078b1918f22ac204dc09b1c01396e2858ae69c0329345588a0f130a2f3c4f1c6bb161525d616380cd145d1d363648ac4813725d404d874d13a6252452489e31c01318618a8a1093c72f3c4c3c6b714851d3604d89750a3f0c4c266c3111455082e10581f50ac2187473b420b83ea116c73b409b92ea0abc4f1851f1d523ac42bd8757120e241448782e117e21dfc5e9862b058a0b2406686bf0136261c02583a7074a09d4301820a84ff2f0c4bc8bcf0e9a1e3213ac57b1d460634266404b855e15ec3ab890705c20b2406680c7058a18ac5e9890f0efe24145f8890d18c221bc3cb87990c0a180c025820b90022d2441487f51cda063472d404b84ea09ec13f820b0696047c36488250fe6012a758c6bb140d3abe2be8a2a9d5709ec5b74ea9855e00ac0da81ad0366281c2bd8757120e241448782e117e21dfc315809b130e3a347408793074e0e9473f83411d52190a73fc57b0eae241c5fe8e7e930f24dc4c38bcf136d3a062bd8757120a2fc43cc86030c0a1e5c48382e10c5621bc0d6802b055e3a0401582af1d5316f4752ccdd1101026e49f809b179e27e2740cea51ce614344404e738fb21f5c41387ed023e3aa2503c97d140e2f3c583451f855e274c4a48a49179e15ec5218757120e30ac1708e730592382428f86870dce2eca739c9d312922f3c521898f128e274474081b11ce63a32754c27b069510762958e5f083a1fd2748c80116921fd4736841d0a553a362bd8757120e0b84315890517e22ff43ca87970c0a180c1d28e7f90021fb45a487f51cda105475287d693c725d451b8e8d1cfe17ec3028603155a278c4f0899f0af63aa43c986bf1d221d5c48382e10c5621bc157878b0f120d742dd8347068a3a947374ea98af61d5c48382e1058a18ac5fe8957133e27841578797074a20043f68b490fea39b420a8ea50fae06b471ece3d05913a9628780c718e9105628684150a49385e1758db31c2e03ba747c57b145539fe74682af0f320e9c1d28aad13c627844cf89570af61d5c483890f05c21dfc31582c5099a3a8c0c680cd1d1e39fc1634ea3905220ac4008e6d1d370d043214e8f92ae267c4f080cd059206b474d4e8d9256324c5568e058af61d5a4baccc31c0a25d47478ea51d52181430185ff0f263a3435d8e969d1b0abc3c587891d1a0d741c485bb0206214449d8b6517b6009449b893f068e0d1413d87fb0fda205475182eb05d202d407781d70fae14346014ea99d52) (ReplayFast.packedGroup 6 0x330c75340ed8c923574264851301da1542753c05f066a3064233851f041124c63938b0e90d306cc16548158182081e10382ca841310f464682088c83267c4cb89a309b30c8c63f4209874608244f08bb713b108261d188691d4e08244cf8bb7132d08261b182af10aa0b1c06180c9115e06b41628bd3074a0e9c104891f122e24844768bdb17e21dfc242879509b23b443fa834910823bc440044d9874a0e9c2e18ebe890b0e941d382af06c6180c3c987ed16921f5c5b68e71090a1bcc368420986c60abc42a82c70186032416288af17a60e941d183a7197e1de42e18ed10fea2d9c400860304120d2443a893118a1082642a8bd30192170c3fa88010c0621043ef8815035a206c117882f0fee1b3c28883ff0f2a03c449684d90c82082408a4ea790aa0d8c15782c707463a9c490877f13163b042e2813f0c8a17fc50e8ec71ddf164450f4ec19d4e24843bf891717e2215416282af17a60e941d38ec10c06105c1a085c31c221922760c855055e0b145e987fb169220b45b6818d0b863aa66f8864a9d4f0d8c42a82af058e0b145e98cbf1b6e170c3ef880f1ddd21a6438891d125632fc2dd89c910a2216414c8ca310d23a9c01e8039006e269c0898115018218f46a2855113553a9e0008cbf0b860d8c3bc8db71b7e3a9a000c029004e00040894ea78f2a1c8c1d283a70ff62d244138ef29b7f0e941d183a7055e180c2ff863d0ff62d246478827102a2db41278349023e3aa46df486993162724428891d197e170c2dd83630ef236dc43883a5074e3b04753886912863bce65f85c306c61de46db83a7055e2db41278ee78692047c05b88089d4f0e941d382af06c617ec3018b4912863a9a4e4c91d197e170c2dd83630ef236dc4958871074a0e9c1578bd3115e0b141638ee71da206b43fa80c1134e0d244208d45045e26ac3668ce6887b272448e8c93087a28143ab8589139910f61b182af1392247442a82c701822604490877f122e2fc45ed891f11da324c44a843d0d8a3bca77ac42f0d213bce2b18ad3160e14e421789c49de31ca4117443d855e1d5c21e80c9145510f63ab8363115e06b415782c7058a2f4c77885bb0b8610f2778c9c3074a0e9c1578363082e1fb45a48b6d1ce21bcc68089c30f2628ac06187d7090a1b424e4c2af06c632fc6db85bb0b86378c4e48855112a324c5e982c5058e1f7c060880f087a158c77585891ddf0344059882e9dd714dc569443d9bc60abc5e982c506c60b1c0608b6d13020e941d3875715a6270c5838b490a7610442178ac109e628ac061804916ce10f42344de3855e0d8c50289e90d7e27e46f185630b0a3b944f24de38eae241c17082c7018214ec21786c913c9272615789c91bc600a4013897b00022f4c2c48ee990b2328c0894de3939224ac4388cbf0b860d8c3bc8db7074a0e9c1578de30072001c01b89c30b121d5c483890f05c2328c1628ed1022a1ff41a4863d10921e54366822e9bc727244958363197e36dc1d283a71dd2170c2dd87790ac6162431c89c515a63b945838de30dfe2db45a4872d0ce62c3a774cee70fd62444495887106c61de465f85c30b7636dc1d283a70eae3ba43ca87f7162a3bac37f8eed8cda2c1a775c92b0f2a3b761d283a71db93ba61d283a7055e0d8c2fd860316923a9e5b6824f1d4e0d22773c92b10e232fc2e18db7074a0e9c1578363115e0b1476881ad16da1ff41a48b491092180c11787f70f29272665f85c30b7636dc5158a1d1316250c35f8a251dc2158c77289c89dc30e941d38ee09dcb10bc29a4b67915e0b140d68b669dc7144c05a854c9dc31d5c48382e1058a2db45a4860310d13b7e21485349dbb2db476cc72316913b4615782c5058e1f7c0588827023d21a649588d3105621a45a44e65982a3992760c92b11a6209c41087fb1052180c434c341031a1922233c05f08ce2c0452688691cff0c44517497582c61912434c5bf197e247442a82af06c625d2233c05f066a30642338ec1148221a473f8ea38622288a73fc2af06c63a8c3cc8e7f12553a8e157836302d60d1c4388e7f90aa39fa434cea314823b6443489f512d60abc1b1872f1da21e5a397c72b0e5e3b6e57d867315f13b667518a41136625ac4fa8ed310d32a9418288689daf0abc76ac82f12393b4e15783631d92321c768c92b12522154622886f0c560b1465f83470b8e3b3441087f49d930abc1b187fb1002209c7648cbf0ef2171c2e487f517bb0b141278bdd10a13b26157891d122e21545ed8ecd068d3a8e5208afd06261afc57b8ec5120a2fc475187969d8b3b1457e4ec1855e0d8c2df8cbf123a245c42a8bdb17e20d1c1a287970f3209ec30286031d963b042b1857d1d9227444c787fb104e20fc7664ec98ac624741b18ec9060a3b1a764c855055e0b1c28cc519105d3b062df8cbf122e2fc43cc86030c0a1e5c1b182af17b60d1413d834712421dfc48e885511e61f847178ec113a2263c3fd8b49104e047c06782cb0a4e066c7584ec191e638bc3cc86030c0a1e5c13d8855055e3b0418889cd13163b22767c0cf05953b263fd8b49104e3b22760c8f31c5e1e64302879704f6215415788af0c560b1416381ad019a3b02765c6030c0a16fc65f891d19263b2c5248c611c093b2e7658eaf8af63aba766c2af0c560b1c063811e9d9716fc65f891d10aa23cc15783630fc2)) (q (ReplayFast.packedGroup 6 0x2b9c2b1859d082228bc56280c300922d9c288843f112a0abc1a38ed102d6340a0afcad70d7e2c2c0af87eb1246244465f87570b76230a0afcad706c61afc58582af058e03040af8cbf123a324c5de875682bf0d8c15782c701820b1456b86bf16160cd460c8d85141a260c2dd85c3195e14dc29d87f910e2158c217880d068e1d5c5628ed10162243c0b3815f01a2328c024811487f7119c0048ad7149a2c04157805f06c60cd460c874d163a0fec48e892110aa32b43bf88af058e28bc1018ed90805080e2e1820288070abc42a82c7145e030c5268a0d1396260c5b3882f0a2222b4573420395ae1d6c2b1859d158a13dc32581051562080c5db82ed15050fee56b8a4d0e9a2c741b18335183232fc6db87790b86100c42b885110b2225c14c8ca30df62b5c50689cb13062db43fc8887145e1d6c2b18b710b3a2b140248e3307f60e7c5588bb715050fee5ee8b49088213cc2a5868107f6108a719c16d02c60452279c4f3088211a25eec1710bfa2d22201c5bb141a272c4c182af115e0b1416381ad0ffa03044248d450a6e14ec57385630b3a10445178ac5018601245b38511087e100c3678349112b21c444a863f08d218ec2a546cf82d23b42201c279045e1b3c20188828e9b2b5c15783630d7e2c2c3a6891d10aa324c163875701822ef62b185851c6614e23a6c6bf16162b5c65f85bb0e9a1fac48887571187158c2c28ee515891d361b18ad70d7e2c2c15782c7018214ec217874c8013119c19a805f1832002452088c31d461cbe4fa896b13660abc1b18b41123a245c42a8bdb17e20b1c1a387970f32321c09c80b10e5e05ac5de4b41855e0d8c65f8779095a2f743ff813d028e0d1c163885510e1230e7518aa5074629dc1d38209176e2bf23ffc5cb0fbe2312104cacb055e0d8c35f8af70412247442a8c93058e1d5c06085630d922d0429c420995960d8c35f8af713ea25ac1578cbf0ef216ec65788710412051c16387eb12221d5c2b186c91dca2ae2104c4ad055e0d8c2e588c3118e208402e82c5049e3b9c428400988ce0abc02f8363066a30641048009147627444a387ff1d561e64495892910aa31144378cbf1b6e1de41a383450b86093c3fc880d106a3b8c5248a11060e28dc77bcbb714653b8e18a8ee29de700644544ee3849e3bcc06882cb03363b8a779c00b01620b2c771c68303713aae18185ff147a318461e8a488fff251c4e882af06c636143ff8799125624a442a8c4510de22bc1638cbf068e0d14125819b0162170c3fc87fd0fbe20d442488270372047c66c807f80fe08ba3ffcd85131e274415783630c0a180c3ff891d122e21545ed8bf1058e0d1c1a28797016239ba3ffc5ff147a180c3028d85131e251c4e88363197e1de42e1863904ae1d5c4568a4884af0abc483890505c221bc5f888af068a1e5c12b8eaa80130abc1b1833518323bcc004830306260c443ff8799125624a449788550c7e21bc3bf8347068a31141578363066a306465f8db70ef2170c1278a2b13161d7c753c5631dde38344a187f90fbe20344138ee2904b006447c47ff8bfe28ac777875e80133bcc15783631b0a204473a891d122e21545ed8bf117a60b1c1a38cb50f3202c4302811f104a2034068882f0ffe002476088ad13d939d66c282af06c632fc3bc85bb0b862f740028799125624a4497885510de1dfc5e988af058e0d1c1a281ad018214dc2b18e0d1a931ff477c4c3186a22f4c618894e800b32fc31e86390bfe17ec2dd82af06c63bdc002809d13da35145d489cd018203846a48114800b32fc31e86390c0a0d8c3bc8bdd0b8636141578ea70fbe001401c8037104e047c4c58347022a206c4384d85855e0d8c73a4811855e0d8c6c28811123a245c42a8c9317b62fc45e982c7068e32d43cc80b10c0a047c412880d01a220bc3ff80091d8228146f1c589193d20461578363197e1de42dd85c317ba378c4088efe9df33b444248efc902332fc408863912f613c6278894e9b0b0abc1b182dd1df2247448b881b10aa2f6c5f88bd3058e0d1c65a87990162181408f8825101a204c06880f1105e1ffc0048ec1013e02746c28a049df30abc1b18cbf0ef216ec2e18bdd1bc63be477fc799125624a442a886f17a622bc1a383450fea06b476888411dfb01fc77dc6eb045d3be665f83630c7218f44088ef7991e250a408ccbf0c722044753875713853bce6e58ef7060a3bcc5384ee39dc6034408f82cb02ce06b42a8854d07fe1f5a77bc2af06c63bcc5388ef71ceb36dc48e891710aa2f6c73a4ef793d2257c15783631dee1e64495892910aa32b4622886f05d632fc1a381670b863b4277bc9a713d2257c7608a1c9de72edc54f4ed99b6e2d140644ec18c06181415783631d4e247448b885517b62fc41638347068a1e5c0618e6e9d4f180c30282af06c632fc3bc85c317ba2db45a487250f2e24ac494885510de3b441a34bdd855e2f726e5c9e912be2b4c1898dcb10230abc1b18907120a3114170886f17e232fc6db83470f32170c3028ed084130cd402f8c19074608245198a3710222edc5244e4f92421dfc3224d5d8b86393a408cc61099103b6408882b1692063407644c9931e251c4e883a5074e0d8c50885890eae241c482890f188a0b844378bf1194632fc6db8779115e170c12b8dbf16da3b643ca420988ce0cd402f8c190412) (ReplayFast.packedGroup 6 0x24361b08dac912f06346f8864884eb1704515876f0f320e941d383130af6121c7288907121e0b843bf8bd51c1a262c13a47e38b761dbc15785fb0c0a180c31c87e313a2251c4c78a49147616cc08c8a11062a327c066890705c221bc163835f1cda2dc43cb834b068e093413d8e6d16911f8e3f18b67062218e431e80cd112e02745028117194a394244bc3110c0618142fd85bb0ede0abc03d897b138616cc08c88970f2e1c945a48e6d06be2f1c162489780f6270c4bd85bd0b820c4431c863b0c061dbc3c98b711cda0d7c162885710a2216414d88d517b6328c6df874a8fc7287451589cd0c72180c18984871ca2241c1708bd51cda225c4c58b7080f7180c30280c5074a01ea025c3130af6394448382e117aa012a209c76f055e104c3f18799074e0e9448689d1128e263c5248a3b062a15ec64f80cd120e243c170877f0c560b1c321835f1be124363b78799074a0e9c18881b312be27a44d38ad30b12327c2438907121e0b843bf8bdd1d7d06ce188876f0f320e941d38795055e15f40668b7d121a25ec4e1872316e20cec600835f03660b1460188510a1e3ac45ed82250692016c08f4c01938625ec188857d019a2df46f988d311e6215475981ad05912436188857d019a2df43b78c9f018a243c3bf84168fc71dbc15787e313a2251c4c78a4914760c542bd8c9f019a241c4868bfd05c22354295862b058e0d7c60087970d561c7463aca450ce6291a600c6030c0a0e943c98b71100237c45b6884b095602843a547e38fc62d9a5eec2af06c232e23f1c3110ede15f40668b7d0fc61e5c188857d019a2df403d87210e3a2ef65878673162901ee066857d0622180c302876f055e327c062890700f60b8474082c896fb028c04f809d0c96045c40d88d28fc7181430183a5018a218c357866b161d0316066857d06220abc64f8487120e243c5fe82e119462f5416481ad018a00e401b81128827284420987e316cf1b1456947e39d1e2d9c50287e31c192d9e5158a0f8ede1e641d38313090e1dd47288907121e0b843bf8bd50c8a190c488c18d105613e45b64413943a3a3c2098a0f0146027c502864b0fc72df472844139d1e104c48880a3013e1f8a507ca2b112f250c4c5804b86261dbc507804a88273a3c4888897082524466498e511455225e515877586261d5c5cc862a8827234c2098e8f1456121e1898e6488273a3c209802d005225ec295831318022f52209c4130d8a270a209c3a50c061814400882900bf063475440098012017c19a8c1914d2104c52b89d51326252c52e8a31112e2d9c4958929125e32b4622886f11d21dfc48885c30b8a390c52782b50746093c5b687f510422104509830b05d637e407380e3016a075c0ec834706961f3c5a48775045e1ca424386d0849f0d943bc824f06892dc61d383a516912446622877b06ba294c4888a13115a29642b88645030e2dc45db8a4f056a0c2c5c44b71873a0e8c1f78323149d2d9e004805f066a3064534841314ae225c52e8e470bfe22b452c49118bf617fc52c859117521d7c070830314a60c8c52788c3856a38ea44bc009112e2992253c799074a0e9c3bd87770c86105c1b284a716dd225e51886bf0d66203675b8a5e882720345328a310826284c1858e44901b104c5188681862e284a209ca5d0b7e27544c9894b14621a045328eb5101a247448b8c4511e632b45f88cb50f2e1e646438a590c0a284c2be8a53176e293c15a82eb1bf230846d980e303ae165c5a487ed1d621f5c52a84130a49203652e8a310d02299475a85bf13aa264c4a5877b0eee0d941b38a130afa20343cc892b125e23cc656877f0c8a190c25387f51c86293c15a82eb1bf204140eb8e5f0a4d22564eb801700360064477480d94ba28c43408a65142615f42df877b06ce0d943bb8eb513aa264c4a586050c06390c52782b5101a1e5c49588f3195a0bac6fc80e303ae076420a480d94ba180c30289d51326252c3928b4916da1bf43798a5f0cda298a340ca5d0b7e27544c9894b1c0a15ec4838905121e31145f8877f0ef61ddc20b836506ce20343cb87990c0a1c94340480d93aa264c4a583a7074a1a065a486f916d9080e3598a60801300241018af489e704143224203801228fc101831100122882233c5bf1591080e0048a3f00122ba4004833500be306423384f315e227c44d789671b0a080c5108ec10f3224a46228e7489e71afc57586b31a99119e1d184231c4a29d2211c6c515e1080e15783630406259c4d789f1159216fc65f891717b62fc41a287970f32321c13d86051d91100e3f487988407057c1018ac887f71c845674203855e0d8c2df8cbf123a21545e988af0c560b1416381ad018e16fc65f89210efe245c5f8891d11e60e941d389af13e2323463a415f95920e941d38e210af62bc2004c009149a39fc233800915ae2934506898316020abc02f8363066a30641fd8d8502be2c74101885110b21fac5ed8ca312460d1c1a28cbf0ef2093c2e187df104e02d4517875b0ac616745628049022a044c0c48e62816b059c05a811e84072b5c0af8b1d066a30646c28a0d1396260c1578363115e0b1c201891d122e24846568bdb0efe0d1c0588a2f04063b445b38ab102ce0bac541882f064614445b8875e88070d8c15782c701820cd460c8d85141a272c4c18cbf0b76170c6a285370a76))))) (q (q (q (ReplayFast.packedGroup 6 0x18e63c9876f055e0c4476c85ff0c0617ec1b185bb0b8618e431e863b191e37cc14d868313550a6e5b88e2b1a6e0a6c37d885711aa1d2a6f9c68313d9379e1d1876f055e0c4476c85ff0bf60d8c3ac83231a9e265c4a789d913b629cc34185bb0bae176c65f8071123a247c48b824910aa23b45ed82c7175634e606181ad090921ce051809f0c8d205665f8d390c8520462dd853681db012c0af881110e624ac494892f10aa18fc622886f0efe262c3b783630ef21bec65f85c30b7636dc28b82af01da39d41a38ea7102a14da076c76f06c61de437d8cbf0b76170c6db82af01da3bbc6f340ed874a0e8c1d38363055e03b46f34df1814637c2076c5631c1a03b44a18b6c9bcf14dc0608207058d04fe02d82af027e04dc16589c9869206b411749119dde1d82439c76f1a021e543908a290ce6289a408c04b02be0d8c3b782af06223b64408892b125224bc42a8c4510de1dfc5d58bd3058e0b1465f8e750ef206b406085bb0b860e9c1d285370ac6383476887f50692210477d48118096057c3b78d9b122220444cb89c913552046025815f12221dbc6cd8311131220446e8866d14f120463b787950e46340418887990a2e0c8c08588111036215400088731b9731044f649c986463102488c76f0f2a366c3cc85170ae224444a789d9132e3404391887310aa2042488c32318fe244436389a292230c443b787990f2a31fc2b885171a021c8c408881b10aa000443986c713c921ce1888bab035a0b141b182af058e0e941d3876f1db22dc46f88d371ce2170c724887290230e941d3876f055e0c4476c836311a624747068cbf0ef220044e485c30df621643fa8ca30001057e025800902be292c3df8a368a3729143518a4282bf012c004881112222b54557815f0a3617ec2ff8ae5191a165c2ac84550d5e2c4228dc51b145936fe0708e829acf142c2a5451b925e1dfc495885511e625fc50489c70ede0abc18880cd0afa2f7428d415f9b7e1dbc0af87970e3a359a0afc5ff15ca0e8c0af8d29191936fe3b787951a02359e3908b170ce62c42488c7bf12222862657ceb1110124463b782af062232bc495892f10aa1dfc5ee8a9f122217ec2ff8d671b592446066831110aa2f4c4cf89e111e615f428dc2c91222146c4174caf995e36b63638a9c969b165c5a64caf8ede32bc2fd85ff1acf2a842cb855908aa1abc5544caf8f2a340474c4811902232bc5794d3786222f741628b6c99731c743398aaa995f00245d2804a994b06245b74bbd89ba141a5d2c7bf154520460258ba5102232944958cad155e28b41578311177a2a0417582e901c203ac0ed8ae516222f2c6464bbd86462ef2652c76f196a2b943cc85fb0f2e1c845888d2f191b1b1c56148118bb2002402587bf102121a6157835f10d12e96004804b07462e94557815f177b1b1c63f8ac2974b1efc2ec88118d8e1aec54e8aa70e5f167477246839a8a108e3ba85b284af138c24c4209974a16c20afc3230f7e2a02025c2091492012c2668afd14920d8c3b782af04ae057c56985bf197e245c5ed8bf1068e0d143cb84230f31095e57e8a4910222bc2104c04b0ede095c520831304122b2c7618ec48413145c189876f0e5e0e9c104425784ae13261898c60884709ec765425780960d8c3b7843d04ae24ac4948855192631145d587570ef206ac34186e7084628ec6f38ef51485095e0258423131e251c4e8876f09921e64643860504ae378c50842578ede36141b18907188a32fc3bc85c304ad108e025843d0ede108c0af8dca887b16fc7028c47197d057e3b7815f1d3610f2211c04b0846204628b876f087a361428b876f087a2042025c04b1c4d146e66e851b09f2190a488c52b0a5216f466e42758c8a190c0b089108097012c13a8a490d5e104c58746c987462e22209ca490cd6218a13ac92b1926378c13a404b8096104c57f8a41177a17ec3648ae8809301245bd8115018603c2364cafd0bb216cc3ba853b0d7e2bdc21786c915712ef63b787951a022d9e3908eda8827104c5b3876f177a1e52601c17d017d2f1e3ba85b696cf104c3628b66974b05f42db4b678ede283e6808a470f2a1c843398a44921b37c469b418d831a1fec41647e383e60be23bac14d0176036a209c04b082629242fd85ff15c61b1c5d28ac10b1e1562209c5ff0bf6012c2098d671495104e13a83150b121d5c48382e10bfe17ec02582af066a1b1451f8a3d0826163c3618a38890f1acc58844138bb233cc29a85370b6616c4060814d017604c420384b3058e0254043835d09322d643c742758d8a28420d9c2af1219012e0258e26818b1b14520407b855e0b1c1a38345018e05ac737404b84ea012c51f807b159206cc57885c10b7a031203dcac90ede1e6403d85c10b7a259c4d789f115e20c4c2bd8e5119263b8203dcaf10af63944507890f0efe3832025c6050c06259c4d789f1147e2b24578857b00f6121c72887750096243c1d28b710efe1fec736882d00bd09d63b784130fc61e643ca83a7074a09d44e88947131e292451d857b0e462d2419d8e6d14220c5464f8b9906be0abc3ab88af1d9a241c125886f069109d613a8bc716cd3006380878e978f1dbc3ca85c10b7a03145decd010e422ef2062c0cd0afa0c443b78799074a0e9c1578c9f120e243c170877f17aa0b2470680c500fa3a9213ac27516cd) (q (ReplayFast.packedGroup 6 0x35263de875a8d93281c02f86c90f861dbc725892b0c7e1d6c2b1859b0b2a28b456a8ae50a1633dc70046c999de2fdc3e1866d1a921b244954d5d8d8e29ba364c7c3188631d415787c30eba32b467786c7060638d43648a1a9a931dbc7564d398f2a34043908b0c9a6f166c3af4cef8f8632962cf875a940f281c51b8a071496292402f8ca5130d179e70d85e90bcd32963e0894913a62f3c51f4c8f8ede0e94626c7250f2d27ce3858c4c814f029c05589f30ba619924bcc66d15de25e45e74b45806200d44b085e30a79281e5038b448bcf386c6de83890bcd31d64b289ef179e2b62625c5e30f19283e01e80390a9d281e5078e290d8a218c33f8a06978b0abc1b08ece940f281c5784a0f80be283c5a24b7d819a14a25b3c5990b9e3b925a2c6c51559283e3e08e289393244440687f50b861be43bb480d8b8a0d9c3bd405f80be2034518464989f6161c72b8d5d0c921714652491186ca243637d8778912f18fc4798cef1d05203635786bb101921ce495892f09e723cc31f877f19a213cc74147fb8d5e29823a6c1db1bf11a0e20384b3086910f63ba853a80bf001402f8a4d1cfe293421e8989161510f6526843d163a1d343f58923197e293458085bf15ae16ec3fd859d0d051fee77286828e9b29341b182af0ff61d3452648479c9e32fa3a6c43d163a0d8c15782c701821a0c2ce80ec887b2c04189843d0e99017e0028009163e1f4c02f47fb8c822b5a3f9c7f30ff11f4e3df8ab08d071b1c5624641821628ba31dc43f01851216217810f8b1e14d202fc005163a1b14526404b8bb214da024c929188a2d02002c0050012012c02f8aff0ede012408784850f2d14660b58224890b1c745b3418d82d63b22087c363125231143bc86eb0dee2bec3368af680930024025800500be1f2457f8a41074629dc191810f1596063451183a3074e0d8c4fa896b13661dbc1578311021621643f58ca3124632fc3bc85c70b921bec3fc87df1c56204c4168607031e2b6c6948ab90b0201220c6c0050096002402f8aff055e0d8c5208acb136625ac4fa815f0216288a077c7fd10920d8c15780ee82bf0d8c3b788510fd62fc44918795197e1de439185c70b921bec715410f80960024002805f0f920e8c53b8323148231fc3638ab880bf1efc552400580961dbc0af8363000a063451d85bf197e247448b892111e6206c42a8bdb17e21dfc02f876f055e0e9c1d183a5142203342be810f058d0636002815f031a04fe3b7813f00bf1e5c38e805e840f311442f413f86c604fa0c6c005009628dc1d18a330646057c0c685ff188228f20c6c3630ede283c09fc929188a1de437586f7148e19b4521405f8e4231d2002c15f0096001402f876f06c604fc0c686050c06081c2df8cbf122e2fc43cb898b139a0896157891717b60d1413d8347123a215431c87fb1692209c76b850f1d62047c0d68ece840f04fc50e418d86c61dbc3cc8929188a32fc3bc85bf0dd61bdc568866d159904fe3b78363055e04fc3cc818d0b7e042c5a28cbe831b0c440c6876f055e3b644af89a71d8104fe188818d055e3b641b1892b12522154622886f0c722eac1628cbf0ef20d1c1a281ad0b86352203fc7fd1da2212403f405f86c60abc02f8a9f0b7e32fc48e88551432042e1888c5680bf042c09f8683143a27344c582af06c632fc48e88550c72245c5ed891f11da180c1d3876f16e20cec2428207018e033c08f834900be0894758882e80bf0abc65f876f06c60e9c0678603074a1fec416891d10aa18e4490877f0a32017a242c2af06c618e43b78bab058e0b1431581ad018e121209fc363055e0c440c6813f134e16fc0668cbf05372d14163418d93d216fc066857d16f904fe3b782af06223b641b1813f197e247448f891710aa23b45ed863917560b1c1628d38827f1dbc15783111db21e4c30185c30b7e18ec4af829a82170e8c3208e9d1316042c490877f0fa61dbc48b8bf10f2a0e941d3813f00b61a0c391818d108d1a0e2df8a1c827f042c490877f0fa61dbc48b8bf10f2a0abc1b1891d10aa18e45ed86830ede1e541578639074a0e9c680872316e21fec421882d121a04fc423c7490c8d1a0e2e286828fa727a42df88728d9f2dc473e87d28d07170c76e410b874a0e9c1b1876f197e36dc3bc85c30b7e257c4f489a70df638ac3ef8723105a1e54497877f0216225a320c3a5074e0d8c3b782af06223b64320891d122e21545ed8bf117560b1c1628795035a03344f489a71a021c8c7388b708c831dbc15783111db20e941b18cbf0ef2170c2df895f13d2269c37586fb1c561ff439188490f2a24ac494885510de03be5d586cf139100160af8773001200143e440ed885e14e2061c5110a950016025815f001203b40028dfb0b2228844f889af12ce1dbc15783111db23b041d18bc514e900162ff860506c61dbc15780c30c821a0c18280051b0a247448b8855195a2f6c16382eb068e02c40778c4b01691a0e74e85ff122119062ff8eef07463a743b0463d95c219b456e4639805200ac16540c38c0a0d8c3b782af06223b6431c8005123a245c42a8bdb058e2eac1628347068a030c0d6811f104e211c5f887970e4a1c74117463986221dbc1578ed906c60e8c6f38639197e247448f891710aa23b45ed8bd3058e2eac16280c3035a18f436386408c7b17fc3b78dcb0909) (ReplayFast.packedGroup 6 0xd8c03e82af0c6e042c163851d0a4205ac7688dad0c160d1c01e803910e218fc2a7416b8ede05ac0b7834710e232b4175886880fb1dbc040807d01063b4a024c1ad01de01220d6c2af183a30c2077c98913f21abc33589fc80930d8c3b782af0c6e01240778143923a245c42a8cad17b62fc45d582c5068a0d1c6478797035a05ac38e822f1092021401c82eb0a3d01263b78049190d031e03f86370286166c2cf80c706221b1c50d40c7855e0d8c2b1850506a2379c10280c710b21fac65189231b0a00e401b898b0683033408940c7874a0e9c1b182af021618ac5d582c7058a262c0d680c7137a36146628414840b181c3638c08828701fc0a1820506220e8c43442058f260e941d183630ede0abc4c4894f0a3e372c2a3891d123e245c42a88d517b62fc43158bab058e0b140d680c7068220fc10243418ede0d04367454787460d8c3b787790dd6151c366caa70c7b19b455545478f862f4453c866d14f9050e449807f07460d8c15789890d9a050c48e8855058e030463a8aa3099a29d20a1c3a30d9a372c4a785fb06c61dbc1578637197e1de448885bb0df21bac3ff81350366051c0a1885110b2328c31e88090a82151c088886994321f0c76346cd953e1334538463d8c7a35145d486398172036a0afc76f10e224ac36640ef8ede2d0203fc3630ede0abc07785630b3616542cf850502be1e64495892910aa18fc622886f0c7232fc3bc8911068a0d1c37c86eb027a1f7c413807f0622287470c8a1e82bf0abc1b1850502be0c444c58943143a287c6ce8a1a82bf0e8c15783630a0a18dc1a8815f123a245c42a8bf11916042c4c58869143d322e54f8a710f862eda282c09f139a27a464589e482bf057c6f343518052009c1a88bd31dd2250a0afccbf06c61dbc3bc89110a0a1be41d387df02be20b401c8037131626ac0c78e83022a207c4604de78d8e2aca077c3630ede0abc0778799125624a442a8c4510de18e465f877912220d141a386f90dd604f46f987f51bce0c1428f8e0b1c36397c4174e1b90aa06b474982ca9c1704f46f98e018c6e1ffa6f9cbb513c1379e42a807f855e0d8c5d581ad027a18e403f40ef91260e941d183a706c61dbc157851f1b9603bc48e891710aa2f6c5f88bab058e0b143ca8d01035a1c8c5a48843045e0d2409c8e709b97278426689d881df1dbc1b187790dd61be465f89110746253c28f83a50a0a38ac3918795125624a442a886f01dd253e4a78c1d899a255a28fc99f099a265a0afc363197e1dbc3bc89110dd6141437c83a5137a057c39180ef1c161e52282c76f036621445f887450f2913363e18bd08847029c02f85050d8a108c266851e844b372c48b82251839372e285876f055e32fc48885c90b8e2db45a48e13191d147e3628de7140a270c4bd8dcb122e063428f4dcb8d8a372c6f3c363055e37cc48e88551bce38026f9c3a70ac628144e1897b06c61dbc1578637197e1de448886f90a3e36142e486070fbe2b8c4168593031e2b045158c8b819a042c6458b7a8a3f379c56944238a3e108c3628a05138625ec1b182af15e237cc48e891710aa06341638ad3018231d26f9c6c51b9728144e1897b06c61dbc1578637168206344288df29b5b0d8c3b782af1da63b4471f8c8e831b0d8c3b782af17b62fc41a38c8f190e0632211c6c5099a1b141b1876f055e36b442887eb17b6248c65f877912221be43758af10b760e8c53f83a5140a270c4be897b0bf61dbc21185c9137a1fd4303884115c631ec2ac85b10b6603dc205811900820d240cb822e8847108c77546cd868a1b343cb4505814e017c2828dca9c3302d474145058d8a13342824d9d8a1621a449589290c7e31142a584411b0921a60af850b07461dbc3ca872310d23614063891d1c323672282c6c50a0a379c1b182af1c032b4c6f9c10b1455379e2cc8e549b97029c02f851f1b9520fe37c883e9b9714146d6c2af06c60b1c06086c5145603345698c7515e136163b78cbf122226f2434c76f055e21a44de8a079daa32fa4dec5c90b8e38aa41fc6eb01dd1b2643a89228a0b0cd44288bf11a021b1458a866d1379029e3b782af00be0cd450380a71496274c4a487bd0d9217ec41f85630b3616542cf8a11147628f451c80cd0a1628fc2828bcf1486106c7348528907f17ec3de8335107e361451f483f8f7a25244e9876f055e179c5e88a4714661c741d18797125632b441f82eb060e284241fc7bd17a228cc2fd80e11cf6156c51e46c9946e1ef44a489d30bce291c680892b0c7e1b242b1859b0b2a284451d8a3d0a1633dc77b46c98f7a25244e985e7148e34044958cad055e2f4451983a30d9228f43af830305d6038463d8a3e8d931ef45e88a331292274c2f38a471a0224ac65686c9107e0baa364c7bd17a239ec51940a7940e017c36480a7155e17ec19a87bd1a92167c55185058ba61e243c68d5904da0e440a781550b6a199426d85049b0b174c33187890f1a05544bcc26d0721029e3e180a712f21d6a646c405086931d62e7853692f3167c64640a7976a167c5fb8bb50b2a1f0c1578dcb0622361416e8c750bf6029c4bc8dad1255372e4e78945179e28826c2c67f0f8617ec0538bb71b0936b6656867f0ede36141d182eb0a8e20ba4bcc67f12f21c7414e8d859d0e29d2364ca0700be1b245578d490b3e36b22f4c5e90f19))) (q (ReplayFast.packedGroup 6 0x106466e815f98aa252209cc50f0a1a0ad449f8937004a0bac17480e703323ac472f87d90fba1fd44138849083213dc05a852b115622c45ed84af069609dc06384831691016e3df8e7f0026004400a8e6511de228c3b783a3056a24fc49b802510ae214442c88ed17e22d945ed8c0b05d60ba407380eb01c6008c2cb895d1012143402d835d06be0d843c6878b0b761b9c295841908361fe44b88e970fae09fc0ce86d280b714343b7893f126e00941a38345033a09dc75887d90fba2d2441388490c0602d43ce805b1de102be0098011002a399447787bf12aa0e8c15a8d9d015e2fb42ca896511ae228c07580cd19fa0bac1ae85a8815f005400980111206166c5a2407b92aa02644a8813900f625340578daf12f902be4a8809900f625344c2862f0ede0e8c15a893f126e38cc3ab8907120a324c622886f17e22d946d08d9b190e0bac1748db302de021442480ae820f171c3bb40af8ede0ad41d1824f00620054009801100660b5c16c832706ba22a43bc834503ae057c117407b8c6e26143b783a3056a24fc49b80150026009400883631b3a09ec47c807b015e0b1c428885517e22d945ed891d1b42366c64382eb1b660d1c1278cbf0ef205bc40084ad027a1fd2057c3630ede0e8c15a893f126e063465f8c53123a245c6568bf117b60bac6cd8c87068e02bc08381670a86385a0c6c563002a004c00885bb0a420634481407b86c61dbc1d182b5127e24dc0128d930eae241c4828c4505c221bc5f88cbf049e36846cd8c87036612b403d87fe84f736741b1898507460ad400a801300222ed42ca859b12ca258446b80eb019a182a09cc099130a25543b7895107460ad449f8937002a004c008896d1a0a23bc1b18e3f197e314c48e891710aa32b45f88bdb1b62321c1a3834504f62d2419d81391b3b0c1c4a24139858e0bac09c80b49a0b02644c2895512a21dbc1d182b5127e24dc01880150026009400880331b5e0b5c16c88f906060d7446b85890eae241c4828c4510de2fc45b2877b101a093c1a28db1190e0ba42e187f504ee200204cc015002600446ce80991a09361616b83d705b112261fc8488988f311c7024d058022004c00a8d851cea1ee43d44099877a0efc68280989b3b36146ce87a68cc70f6c3314e7f8afa25126cec013002200543dc8e7492eb18044ba436d8fbe21dc1b64d85802a004c0088d851b3a39d647c8bd98d6e1aac5ec4e71809a044a4e4c76b139136761df8015002600443dc8d9c9b5f00c40198dae9b0b361439d8289052600540088013119a00bc019821b1cdf1abc4544d85813213ac2708739002a004c00888cd006a00bc00a801300221ab46c24e65806200cc1c382d88c5f0c0c184862f129936be19482d6980b1dbc1d38dae82870c540a144a58ad233420a4c4a3094a30120a2c149028a3342731c7230c061e5272ac1ef1c9f0a8c14b4e4b8c221eaa724c7c10f19391e1b18d929c8b07b41db82fe9c870ea46d987969c7f005400980110b7616fc67989029c77321c0844d9d9b3a1eaa719c0350062158c29c89610b0625126d6cdad0a7538a62ca8e278f860b92712c32b1c313886033802f0066087411082850551386e47a85971b95337649f8937004a0b243158cdc9c331aec4544e0b8d7625c26f9c883114235826f3c6a3119930fe285856b019a30fc67b4dcb806a00bc0348bbd88f62ef423f4dad8bb2228a6cec6251145361623c88f49a0b188c4514c8b876a1ee43d54b858aca142c67b8b85195130c627285b697bf2f7c4544c1d82f60f3a5e8c58d0a6d2e66222844716952dfe1c6838f00e12df61bf83811abe01c45a0c4c10f1126f668a85d90f1a1e241bf8381098201c24a7c6af1499251e285856b16f9232e09385b6900b0bb4402852890e3142c2b580cd116614a2434c40508c1214e2b885fd1bd520fe2b58caa8d9f09841ac460b85d616a65bf885e84bf0d5412f835a8a8f1a8c589451f86aa0d641468db88a3331d42e787750b6616a42db417782ee064a282c3c506a5119624e841e887f27dc00c801711f5108e1b486ff0ef1105618f82f887c3189c39c87ae86a305e407d427d85d609f417642c58a2210fc2a7425183e20c9410e42258856043a102c019003601020d6c4110d21063601880350a7905ae2ae84e9112104fe2cd8bd0814f19a41f0875e8093017c0538007009204fa0a1c583019a327c5cc82c681df15a474140c78336092c117407f849606e2024c98f128e27441b182af074628cc51b8049099a158c2cd85950b3e284451d8a3d14720334285807f0f26181c6c2891d123e23cc42a88d5195614a416589bd0df60944232874a80ff142c3b782af00fe3b546c2407f8e46110442940498092292203ec5690a161534682875680931aac35b8a450cd6290a003c0a7055e017c31b842300fe031c02485630b3616542cf800712860c441a84007855e0d8c2b185050ede001c188898b143a287c10286090449001e15783630ac614143b78de7040a001c48e891710aa2f6c5f8810b068e1e5c4c58518800f0d8c1578cbf000e171c2e488510216262c50f86091b59012644980ef009206b41b1876f055e01f40a18049035a001c428816a800f32fc2e4876f1222171c3fe884906c61de437582af17b62fc40c68345191e001c117416b809232fc2e4876f122206b42e387df1196) (q (ReplayFast.packedGroup 6 0x244f94cab801236f263cc0091c0d31be0048d6498b7002475c4c0f801231e25d9c00917652ffe0048e76841700241054bed80123732047c009011d2f7e0048c5a811b0024046404180120102048c0090121010e004804297b300246ef4045801201125e7c0091abd2ec60048d5296ef00245e7491b8012246a5acc009181d24ee004893a96a300245a84071801201c25a2c00916b126160048b7692e3036c29d496d82ba05441ab4959898210d24a6c4b70931228e13282a88e13053c09841538012010c020897105fa00244b687b50f7e23e41c3808d011e1c241ea81530f1e228c1c3897105a5054e4b8838705a600244b8896d0f7e23e41c3808f10fe09ac16a86b7117e071c4f982a702a60faa384c00912e225b43df88f9070e21fc3ed82d511461e3c384851f029a2562451c8a3001221fc49d81c9129925b60048387011e25b44c28327054e099c3c54985801225b41c3808f10fe31243c5870904ce130c15380710e26056c0e382da92fb253447c496d870e1e34004838712e20fd443f896d1b7a02343c589f309861c4c13582db032a178c06e497186520c9c47c86c5115125b65e688a292cb055c0ca496182a204ca4aec32718dd25664f9894c8e131c2447c87011299255616a82d906560732384c009008621fc5ac838f0e121c04047803f12aa0aa44ac82d3043e07324acce25117d25561c7894d11f20ca43df878d12a3056c16a494d8d6e22fa2f3c0090bcd25262ff86428a9f153c269854c82cb03a42a681650221179e3e085e6928b0c841d78d70827f06c415882c880670c8417f402f8f8604fa00ac7310f51004e0bc80fc801300cc00440118f7a3292004c02f00120054009801112920c9473a494188be158249fc6590b65019e07c8300805f00bc00a8013002222a4019c0671c1500be0338971001200bc00a8013002200cc10e81f11bcd24de14283f2921b1f0467e48ef8e4e33d2462c59f0ec922ce0708bb09163166c3db875e90b3142c2a748578e6a188c3d7483b82c605943cc4805850e0aa2033c0150022004c5ec897d0cd6233403388050eba1efc7108e6e900b0054008801317b225f433588cd00120c9473747ff852207ea3ecc29303f51ca63b587788c5f1da46c942b7856e143c440460b86fa0b622e6c769110114862b58cf689ef07bc35044af8b7e32fa241c23d06b5107641a81b8867720ec0f242e7852a0f4a0ecc23d078e0d6a09cc28f0f51026638e8cf480cb1f7c46285cc80b738ec3cc40098012256201ac0fb0ac100c6066856b116632aa012c58117fd002600a8013002200245ec897d004a23f41bb87bf027200240088013002a009447e8bd912fa1efc04c898512a21d6c4b687bf0026004400a80310046165c01a403186ee1efc3c685bb0026004400a80331af223bc4a280150026004419d805a804b004c008801500122f644be895101322614012890319e6004c0088015006635e447780311a9e235c183896d0b2225942ff80eb0b3a257415685bb17be00bc019832d043a07541738908806300c400a80130022166c63a88a2804b2f644be802500ca25942b5894480cb0054008801300ca23d42b18c431b9501962c08944804b2f644be802500ca25b2034c11319be0bb2032c7c3194a00540098011006b31545ef40258026004400a803300122f644be8d7911de235c4a8830703b225c428b87730132261403280690c6e16fc2fc833b004600d40128e1a806b00540098069002217ec45185b10cda16cc24c835109c61582012c5bf0026004400a80331af223bc3b382ad127e24dc012803517e22d946d887951b6634744688c450fee19b447b40358b7e00d401989171b1e1dda19dc5ff17090b9e1768b65119d07664a289510026004400a803300122f644be8d7911de02644c2841d11521bdc1568307019a06d4164885116ca039c42a891d10b2328c5f88767127e24dc012833b084609fc3bb81d906d616fc2e387df16da20b45a4818f05ce321a20ec0cd060e1d9c156893f126e00bc0128033065a08740ea86f704fe0dac1b4833b059206c42418777123a23cc20e8526890724fc49b80250b7e171c4b687f50f86397c3b285950b3e25944ae80eb0836201219dc01500260044428885516ca2474176877701c203ac2df802312da228c2ca8c7a84ff0a6c3bc427b8e3a35d213bc729100105be1d582eb02de1e620c6c28b0485059e1b4890c81cf0eac07382ea80cf019c01a806900661a443368714815f176429d407b86de1f7c43b400992a202644aa807b001202bc4a2415f8ad21d5a057c0150026004447e80af00b7016c48140af8022004c00a88fd1cca0054009801111f223bc0578984827333f445140af819a160c187876f07460ad449f8937004a327c483890505c22fc45b282c91b361e5c64382eb05d206640b78db3195e2d2202dc0350062005400980111b5900264a880110026005403d88fd1cca23bc3df8009060a057a004c0110026005403d88fd0f7e254404c8985015e25044518d1512c23994477895500123a2c02d40098026004400a807b11fa39943df89510132261405789550ebe0cb4004405b92da26144a287bf1cfe004c00880151cca23bc3b783a3056a016c163835d0f1a1e2c2dd86e71cd60ad4163835f059218ac00a80130022142c011859712ba04e442f8bfd0a56) (ReplayFast.packedGroup 6 0x2ffc00b801b003201143504f5b80c2176c2eb807082371fe408d87ec9eb319dc33a88f89eaf19bc33888f89eab01845bf878b1ea709ac16c482580c2006c4124d3b80c2188c3128d3a9ea31ea476083009e9f155c6ed4de780c2379a7a6c2691e9705741cb4f498b7e33a26d7c0611b5d3bce030801b1de53d1e2738f458b722fac2d88f4382a23b727a0ca7b0d5629fa79fc55b1e7b02e407d4f3b80c217842f280709e7300745d7831f0172249a79bc56d18f93cd62eb85b69e672bd43b38af29e632bac35b8af09e5f1a8c5484f2d8d6628d2453c0610032005c00d88a6848309043724f2b802a1aac57642418cf60a341204f298d7628fa793c0610bba177c5bf8caa9abf01846af8788981f01843df8c0e9e4b03dc1804f23803e03f2790c73b0f5d3b760bc8edc9e3f1bac5314f1d830605ec2d94f1b824e0d6278cc4510ab13c5e1878a4e9e2b0efc1de88949e2703d40464f1182fe02fa787c92905393c361d182b505e13c2e35d8a309e131d9c69f4f0783da30b2782c8970c893c0e2cb89fa9e0303d409580be9dff16542ac4e4f8ed234f46744b5f8aca2d7a0e9c1a11c9e074a129c2530e953bf619182f89df70ad47774ef994a20ad45274ef7896a1262778c50b1ddf3b543bb4eeb95221a8c54949b1936228ca774c5b90b6205440984ee780d617e2771c6f715213b860668e869dbb02f40984ec380c21eac76187a6995f32bc530420580c2005c10249bd937a2982233c46715d13b6e11d83529db3136c2dc85b102a212ec2fc44db89b612c42834ed7872a16e42d88151097e17e2769c1ed05f10e6e0ac839a9da30f2c7664ecf8c4e1cd43d34ecd8e6e1ea2765c2950e8116a62d48b8891fb018400c801b002e23f2764c47b08fa12e421c4ec78d722af2762c287043d3b0e0bf8b729d830a4c5ff4e4181f2156a5ffc06117fd30fe35d8a44800f07fc00340498f220122002c2bd00091cfe1568c3e8e7b01840a680708be71cf404b873e8bdf17bc03685f284eb383413a487986d621e2003c791000d274e3b489d2973300f45cc48978ad6225a024c2bd0091093e3b5824e800b1e440024e398eda38e26e8c76f1ba130fe1838c3e9c1f25cc7204dfd866a37f26b6c76f1ad920363b5880c92231dac48843fd87fa383a739c76b1ce5366e3b78d9a9adf1dbc6b74e4586423912232c3f908c927ee27189fa9cdf1a247374351817a0d4275fc47b09ba11fa75cc0610032005c00d88cc9d6f018400c801700362402009c0bd00253ad652481f1161d320e0308c8297ff00645ff4ead95aa2c7c5058ae49d570ddc3c64ea98a5606ac0d64ea7885e14ea752c3a31bf13a8e2df8d549d3b00740e08bb09d3703042954e998bfe340274bc3c505f13a4e2a88bbb19693a2e00e80da988f16fc6238cba89e7247427989209c8f1dac7234e878ed60d8c13f4e81819a0c1c163472d8c061cb273bc5a50a6939ce1b187789b93071c19382d29b8b351405c8ba89b4f152467b4d2d83460732693c1e905f1342e1da87a899ff00740d08bb099e30ab41764ced855a3712672c01f01b533562df8cba97431d6417d4b5f8bfe142c2df854b1b4e32ea505c5651ce5280e0d081cc93ff24ac31f8e8293f7102c22f49f7855a0b1a4f7c79902db05b42a649eb82ce2dba4f3c5c90ef5277e0708c6293af2ebc1e949cf8e4a0ea46d040e981d218242a6487f864235c226ac29917e21352081c0dd05b102ae24a85b081530b5c05c8bb0814b0624322408b881a117a044c40d08c1021e097835880c70c8417d406180c627ec0308cfe80c719ac4ff8d2700c302ac05280870116018c08180610ac602a44fd866b0cda19bc3388a03093221fc4e789e70e5e165c2cf89eb13de11844fb850b08f2104434480891b9218b42db812f13be1dc466a8a0b0b7e274a044c0a913f619b4337808b0206018c24c8089010e3a024e9c6eb1741273e05489fb0cd633923e8c759043d02a633f8061015602a405280630d461ae435d89ff13ce274c3398d2d0b3a27bc4e789eb1d1611e43e8869d019a087c19589d680c3040c05580a9014a01840318cf113d614d429b84091cee27ec21a8d0b0cee2d7c06b847d03a21a7410d8cec9a1739dc74389fa99e339dc4fd8d0b19e13a3e2df86349a17018c28b8e771a163a2e20484389d0f1a8c4ff4e818b62236273fc12f0b6d39de3b0866b13fe19c405580a9014a022435689e708fe1a3435789d3064a07f410d4e75881210d2737c40912b139964408e3f90be2e2271dc47d10d211fa719c3af1c4a05345a94e2586360b52710c3250eb9386e1be83529c2f1ba436845498ea215223ffc2fd0ffe0bea705c01f01b9377e16b82d302b2377a703c2d31bcf0de41bd80709bbf09b4038427384e631326e6c7770ef61be41b387f49b970cac0274dbd8b4236be02784789b5b29e43518a7a9b3b188409585b29b1f164429a4d65898605740384d5f968a0e3c3c6487986c60da41d688790fe9354e1df87aa9a9f1ed4682c73b077a1ea24edc7b918a923fe4ed8019002e006c47f4cf39a5e2f2c0c080fa986330c42d948d7939e006400d801711ad337e27c85bd129133760ac80da995f1ab452a49bd8e36298a174c74d05d20bac0ed80eb144d1d3656f874d1515030e1fb80c2801300244de4b7d80122df25bfc00916fd0816004820493e7)))) (q (q (ReplayFast.packedGroup 6 0x16c285ac5d917f142ce00b8130a163173c5fc50af954e33a455550ad8e421c7458650ab86520b525c0cb81012142967bf90a50ab942a6146828704dd429e53c830914bd429630e8204a1470f4c83bc18320ed42861a8855ea13f33b4516509d8c3e156284dc6eb14f9426600f849520e9425e3df8b768c8329343208a68a12b17540385049a11e41243bb50938c3a0062848cad50a162b92847ccbf211b18d4531508b82b6057416c5079812a41e2844c31d05ad421e31a8a94a10b2a2c0758a168ccf0a543d343db87b60f74333508395122b5c0248a56a103160c2b48a1ea0ff1ed45bb507d86c6294a83dcf8505a941e604b83d4a0eb41d42dc5077812a05ec45b85b8a0eb05440bd8130a0e7379c16c4da192523682838ca7920df0c3c51244079716101c2d8506d802e139473f5021952e2c5458d902114c941ae7c285f6a0d30f641375067a0be418a826c50b209941963bd85bf1b522b42831ca4d20c31abc589505f8ff6012482eca9320b71abc51a47fb8ff628c282cc3510ac1415e54d8b1f14d2411c739504fa09e2b5a75dcebb14d1198e1ee8662a0ab2c443558b1a8d932a5c58a8a65055e1bac3645053952e2c740248a648e9b29cc3a68a3ca0a33e1416c504f958a159c573504d8dd62b82825cac10d5a2c3a4a1c001128541263758a94a08f1bac58c50458d6a28d2821cab30d5a2b3a820ca9d0d5a2aa281ed03d195e012481fca870d5a2a4a81ec05f15352f565ea8952a0772aac4778aa8a073025c1e74407916e101c04850378636249a81ac61d0036005c5ec503395221adc54b41cf839e09ba818c57915b540be58586b9158940b6816876f0eda2a52816ca9b0ee22c62815d01b1639404605d9010a053378454c8771162d3f665918ad316362b8c2858fd8a04f27043bc50258d4e2c4a811c06d00de0e5a810c6eb1ce540764e0901d1611407e1e383c9003140763748b16a0371adc5855015959a2b3c3548a3a9fdb3fb480a501998321dbc54c50178f321e5c3908ff8a02b401c58f46bf946a1afc548501380be3baa808c14d02612cc65988ac115c615b457e486d855e21b2243c48714953e3e1dd8f8ea01f3e14806c31b05a5402e545850b15113f867f08acca01324ac3cc50078ece1db458b493192622c527b9c32b1ee540167fa8ac2a0072c0c800c6ad15753ffe19582d29ffb2c2458886a914953fee58f8ae50bfe2bfa7f1cfe315b93fe657c85ff15bd3fde2a38b0a9feb1ab45884ff3958a3fc63568b129fdf2c0456b856515cd3fb63b3876916313f6658a8ad31fb22bf27f5cae30bfe2bf27f4c2a504dd2c965928b069fcf1e3c3c483770f953f967ea8b1a9fc717fc57b4fe18b7e2bda7efcae31fbb1adc56e4fdb9fb63f7450e857115953f762b2856b14453f6e56d8ac70afa287a7ecc5bf13a53f5e53786ad14f53f5635b8b089fa71adc52f4fd18d4622fa78dcde71e35246e14883d28bd31f042f4891a9f9f0a8c1db83f29f9b24ec1c485df0ba624541d7812d032a0fc26d3c8b910be369a7e5cc31116e16da60ac53b0a6a03042b18c15058d3f2661885b7116e14ea15dc2bb10113f1e39887ae9f8b03d42b04fc383860b6a7e0c4550d413efe1ca84789f273e4c5f54fbd879a186c3d7433386660be27d7c1f71f5d3eee02183008d930d8c73986c9068d3c662c78f189f7314e44d480da9f6f194c32785349f6b06a46dc4fb19f4618a47d84fb3879a03cc1804f5f8e723d7a7d8cfa30c4e005a7d7c3011e4a3e4a7d6c5830afe286a033c3cd00cd3eae37b87769f530c846194fa7875e0d527d2c0f71f253e8e07b85609f430ee4641831b076e081417e469f8c5203e434f85609f3f0c746b84f9d88b2116c00b80448047006c00b801900453e6e3628a449f33056c06e4f97843e087413182a89f2b0c747694f938cee19d40204bb19762037403581cc9f2307dc1e582f89f1f1f343d34c9b878a1eba323cc9b0c8d01ee5c28d1f0e7e16fc2e085bd036e01ea7c6c50b1a0525b614282a682af130c3df896d07e2055c0388f8b84c20d4a4b6c4c304ce01c44b68283054d3e2619683ed07de0a940ab807084ef1cac13b4f878b06327a7c2c385070601c27c1c5b30b62049c24780709f030c940274f7f8b2215626ddc37f1b753df62ce87d49bbf0c746ef466994320c3c53641778cd205dc32f4f7b8ee22a327bcc78b0f1217ac5bf4f7787963c827bac7bf18f13dce0de82d28ec7166c3b1433d925624a4474882f067a1b4a7b8c73b0f513dbe4f9878e9edb0dd41b980709ed71e3c7b4c38106fe01c27b3c78d0f120e044f94f65875e0be27b1c7a90f560a3c27680169acb2c2435f8a4a80c301846b24dcb80c2372a6efc0611bbd381e0308e069b7b01846de45e780c2179a004c06100112df60308b7c96ff01845bf49f380c227ca655c061195531e60308c7898df01846374c5b80c2316a68ac0611a292ece0308bb2841701841054bed80c22fb200cc0610031005e03080168037018400d4bcf80c22f3a5f0c06117c12dde0308b769237018448d4c1780c2305a5acc06116b124ee030893a969f01845a74b5180c22d42027c061009d0146030805096e701845b9407180c201c25a2c06116892616030898486db09641b6496186b20d4c0bd89608a47142c291815e9ec314342878b929ebf114c3504f5d80c2) (q (ReplayFast.packedGroup 6 0x48ce1e49195011945b625a85b8a2a32b3c8b69150a46322541b188a6a3731dac8dc522f8b6614ec0bd9010a3eb1dc48fa522d8032006c45f522b855a30528c3c5ab230d48a67739180a44f450458b4cfba166006c67d50afa2a612627a4d0af1fc2450454f8f491549489633d808e8e5341f439452238b66404429d52219756294a371c12f0dc6021a8ddc06b2375487e30f87a68f5b0efc31287ac84eb09d4741521d8bb21e343c4837d16fe130425b90c70a75486e5a285df130b26143c652198a1638da90bc5370a6a48563ba8fcaa42716242c18acaa42329742c48a12a41f294418a8a16a41b08e4043520b92761e0415283ec9c6f1dbc7048e36a41304bc0484e098ede3822903c5dd0f1148162478f68a4072d143c74d89824e362478d52018916123423051ff81823d528fec50708ed3c9e7938d5ea3f7160c5124cc78612331a8fcc6f90b8632ea15dc7f51cbe0aec3e751f7851a0d528fac2af101147ce1188352887f006c21f51f1803a037242dc85b120d36363b68d8ca3df08e41ac51ed8642349c8f5c9a5220547a6051809f0c95479e1d791e59eda47428f1c1ed17fd1bf62e186fd19751bfe1bc90d886cb1bfc1b28b6aa3c3024424c4237837608dc13748fb920616fc47d4f11a32a3c4400b4f1b9e3601c28efc1c304dd477609691db84be46aa8ecc12f232a31741ad91d78c4208f400b51d583f60bfa7c1cf5b1f053bce00b8ef2a3a72dfc3c751d186aa0d4c09391d0a1870c6c228844d1f42269486151d1847201c28e7c93b1f05464624784c493cf0dac4f3518d8b324632696c25d1a59134626884888a8b134c2a283ff089105ce0b9814b8296064a19ec929067a46428e6c0f7089a01127d6cfad143a162c5594ddf9bbe408c87f51cb89f62b128e4c0d70a75471e30985b2a38b23b449651c3a2222a942ff8aa0a38317242e387f49e5b3cb454951bfa3563d6c21e51bd94aa0c2453751bb81b246628dcc363055e0d12340c3130d0146de1b18c52a36b3db47d351b3a22e1d9c55751b1a15a1e5a7c5c3731f1546be4948481235b23a436851ab9eb616ca177c1db05dd46a624c8e7ea34f2acc2df8ab8a30b46145aa51a586fe24ea8d1c3c3078200628d0c35b052e467e0968018a33b32540e4893aa33720e43cb51999eb614ea8c0c12f23022e2a8cbc5b30b62049c246807083cf079c5ff5195825e2e2c12f83550b723d6c84a815d096a17e28c9cf5b12e146466228da8904b005c41250958ba242528c7c9fb0ac1250600d8205128146362e78534a31700740978b8b01ae46042eb81c920e546267d19182a30f097c7ad5185892202428a9c49100353b9e0378ee68aff454c2bd857ea30745f42b051818b7212d46f3917f86aa0d641468242a2fb19bc3388040a2f70ca449351799fc62c2a8b4d169104945de00d812d0b7145d66ea8ab0a2e72b2c27d8ab2a2e31abc520516f9bce040a8b6ca3b03b629c28b5c1c305ad453e839825d229d45a636188f48abf0114020855ea2cf3db41ab516594761aec5664bb38f7e2eca8b1c6230c4a3dc400d4b9f86fe2e7a8b0c6bb1495457e814906515f640a46d450a58b2242928aec4ed0e85456e5618a4b0d822c228acca770b7e29c28abcac30d722c228a0d14115f5455655f86c1148d454e5598585159545465388cc9143944468888794836b295c0da8a3aa29f379c1a9510586e608c4882457f8afe2ae28a6c50b18f932065ec8bde8b5f16bc640514b8a1638e28a4c2ad0d7628ca8a3d0ad1a790e663b486eb073236a28a2c23f06b5450e2189072a28316fc568513f825a184c2da513d959e2c3487489d2a277017c89cca91226f1aec51a4c77812e31da89ac08f012202347e851338092297a898c1f705f144be77c8eeb1a3301245308a311426293c0ed872106160e8c68c829ca25b431c7e588b7225702548085129863e0b5c0d28926a0631ab455c49ad935a2ad48188ac6a24f43a456750f1a1e22b92874d0e91621392e3db8e4aa24b30643bd5123983244863bd911fa0fa2a1288ec7770dd62aaa88dc60d0b6144663b791179d421e5288ac0eb118544468888aaaa2272ffc10282fea2231c9c554510f9ba2340454a510d952a0124531510b817a0102884cff921c1441e54c8a8f0b7e2a227f5cfeb1639396e72d8ad6a1c7438c3ca5105854209ba881c041008600ca880ca8f0bfe2a2a87fc31d05a543f6249860f0b6105a61a28169023d43ee56f8cf7144d43e63578a10a1032b2c56d8a5d18ca288a6becd7d15c62b4c2b58a2a9afb42046be434986920d1c13c822ea19b1dac86650f7951643c465f4e478dd6391a87aca6f18fa29ea877d0ef151143ce70689f4a1e32b6c2df8ac6a1df0d8c52b50ed856a29fa875c0b9008143a62df8af8a1a3434456650e786120c5450a50e595220a7453c50e38e4243865498d9b14f53f4600b8eb900323f4286fcae515aa299c6328a2ca1bb1bdc73950db8f5e433c2d850d983860b4a86bc60d0ab143563518a78a1a70a8c1f650d18d462b3a867c4e7116d43361b18348a197157405c8bd8a18b04ac86250c98aba03dc33d8040a18f16c40be85b6a18b19ec0464ef99a8e3be2861c2fb05f201040f98204a1830e8c538417d82fa404285fc1f7060142f657e8a2b0afa2b4a85dca9907462a0285cc58d18f542de3418435097e) (ReplayFast.packedGroup 6 0x454656f912f8d5e28f2103c303040e21c4508ca110d5e289a103cacb22a2081c8325001962629ec72688c89d432a3c545900b15362a5449fc5ff1c7123ee8788a7314b22b9c93a91b6806348c400d8f150046006400b88d711f600c44814869955e21a48978ea1063e319c3b09023127d3a8654283db10d244bc8008a9f154229b45588ea10a160ad414e89290b9a18f2950c6af146d493e3578a32a487167c5fd4c5798ae2c4a800c7b718ce4002897d12f150931962b58a93152a36a448e891f122e23cc47684d518ca1ab45d3924ea25f490c434912f1552294c5588049064a1d842cf8ec6a25f0f6c3368a851df2490c54f8aa114da2ac47508aab0a1644bc14e524390d20f6c72587b70f4e1d743ad82950b3e40041e6832517c140063db900090d32abc4348aa8a2bf399c573512f8b9a24a2890c5a10ec141f63568abe90d321a4763c6ad153921a6542907d1d8e0f6c4348a9f18322ac49508dd5202e24a4622866d223941f64348a85153e2a942df92cc90d32a141ed88691d8e2a7c336907d0ed6457c48f88ed2486294c3b582af25953b1e18f895090eb4b143d3486987b62a7c76387611db221a46e5887490d311f423f886909d642c681c87ae9d8f0f6c54f90b10eb221d44a8d02312a216ca491c095249a1ebc0bd8ec690eb41f43b58875073a1ebc4918a192242215c39b8eb6a243457c48e891f11e623b45299243107e2a82491c66d249921d643a8ef920fa1dac1a38119225d21d63b5887512464484950c5bf154944be77c876b0b6616ec96550b187b6400633692929d8f16cc2dc84b50cde12624d8c5950ab63bfc3db8ec287b726c496f8ec716062a4480087c30b3e0f6c3b28b0b06520cb49504ec78d4626c496f8ec70f86167c1ed876516260c8c194832d225d0f6e3e1859f0eca0cb40278e4b182e49241de866307b611ec280801b21614aae3518ec6a507167c3b04df3946a1b045434c579cb62b145738a2f1506110c6f949df860e28624d8d2e113be4b7c3dc87ab073a4a0c971830306520cb477592e51362449c7f085bf255926c67758ef9132a247442a8cad255626c46fc81db146228441b18c56a5cb2b3452b898914754b8e4ef8c2f25bd4b8658486a3162125462dc8ee7096a3d2c4a885f8a5bf2a9c967c6a315514a7e9678aa6a31f165c4a0817b02fe463c2dc4cdb950a2a9c555907d19b5277e4ef89fd155227f43518aa693bf277c75950138f921d72759caf70d462be24fec329065a404a4efd29f16222b3c5819127183248fc48e88f30c7e245c5f889210efe277c5308a93055e0d8c42a8b1313fa26ec4b98c05191e289c2be80cd082e0b2c5a481b703623aca884cef115bd277e60c89df0ec2165c76349df9626277c88452db963e2b947fd9218a53f4a7c96d92dd8d462c2294fc7610b2e4a7a96dd28510c23f6c96cc6a30b7e4a6456e8a251fc621ce4398ce6a5a338244945255a5a22c22811d2d705aa0b5c8119254a5af02ec0a680dca5ab1d842b18b90a5a729344618a32a5a31a9c5614b918ea22e4416a52cf8d4e2a72966cab12032294c15792cb155d009654e8a19019a0092965d121123a20bc964c50b15411b663d88b630f121b642da52c794be1ba453152c58f560f3414a87351d6d495e92b8bf8a587007c93385b8829f053c2d952c198b6481c5bf52bf99fa174c5ac8ba30b614af61fa907902ea320a95dc93b0bbe17741928bb316b20a9490583f50772065295cc05f15254ade35d8a4ca56b1aec5204e6980be44da292ce690a4948d63de85d319fa1e245bf84b724694ace5d987bf06520e1c624893b256309ac16952af95ee4ab63548a40a5572c0c5308a4515522624941830514f54aa65888acf15261dac91f891d122e18fc5f889df95f22c4c56f901714160e744ef52a7860a0c4450a52a59df2294468c8a68a54716cc2d889fb20b14a863519132a53f1a8c800529d852207f294dc721163d4a663908b0aa52f130c38b5295811a02440478cfaa2d7472406b916b1eb54a4e3d587a720723b2a8fec045012247f2948d0e516154a3e856871b16314a362e7859b0a694a2e3f48cd4a513040405f5287a1d6249a916c01724594a163518b0aa5071ee449a4da3960a2bdc7f08add1b463a62940c59124ed37ce15a8df2a4ff2284441527d888617fc6f5527b8d6a290293bd2770ab549e618f867b22521ffc33c90eaa183430454452778ab227ec7a1527595ce1c9c570527395a21c9c56b527195661ad451d526f8bb231ba936c7a724da1eaa903c70b240d1eb692687aca4db3d1c7654f438b623d0c2dc526b838a09ba934c3bd077e2092778c5bf1de139e673c8ae29c7b2a7c71e8a52a4cf139c24c526580da1262931c1c7211149862ec9222a4bf174c3d98c6ea4bb1adc553525b8d6e2a4292ccd690f1d40e604a9038a4af025400f8491026216e292ac26924a7053c038525192761e140e190fea49f2a4c54a86eb1b9d493604a80930e81492e3dd8934a4931eec6a950c5a18a16e27a3c4eb1e8d490e2dd9127244e16c437592429a1302f468485b9096a16ca923cee70b65491687b8a58a48712046e75087a11e421a920cf8f0f5d3eae7d58aa6a0f70c9c83d523f96062a4c89386f7247b1dac3bb523b877a0efc47e5239854a0faa91bca9915aa2b94540850b056a202291ac4c30b61))) (q (q (ReplayFast.packedGroup 6 0x2d8c27385b10bbe495a1ebc0310f622d8c3d5829507ae303c1e7817b0db2426436f90c49363289c3518a2487af00c43d8875d0f562d8c9498ecb16ee0f5c273878d1a2e41d24a8d1f510a10f6e53c8a330d8229ba15ccd99158d00c61ed8031057216544d88c430ec2156c18180e112a20c7c195866d156242b482e8d6d125632b446192d30d5e29ea4a8c03107b60ae42ca855b12a23b8607b917c92a300c415c85950ab603841ed8761188626c43368303155e3be44a88d81a0762a124a8cad714d22a6c51790471dc10ae601882b912a20ca41968d8121bf4ae402f905a9b031ee4604875a92a30ae401883db12a2372c6c087590ab6156476c92771e863a14228866d116d40ee6ea8a6d2076401668988c29b032544018875b0b2e0ae41959013155130263d3926d0f563b3c39b918e92a30ae40188951155e30243ac9276981336041ed875b0ac619b46044d8180620f6c336926c9813437c54f495180620f6c2cb855b0ab2114433688699a1245f215cc0311a52401401883db0eba302415c89511a523fcc856886900a236045499127161a2af431a891717e21b1c14e8a4521ee29ea6c0c03107b61d7460488691a5201446c0901321ef071c87f904987ca08826c0cd2900a23604809c6ad0d5e28e26c0c671038e088410e82a303f93026809895190d21d743dc895090d300c4694900500620f6c4348c2f1a520ae43b0853f1b0207a457c86ad181107a681f85bf183201447f98caf215a41241b182af123a245c629885517e23f5c6ee80cd059606ac0248797043a0e740f4866f23d536066c08030a1bf2aa45528ab1205216fc891891d123e245c49088f311da2fc43bf87e1082e444455586050e4e294c5428bf119ea47d41d289e1133e14345a4889d1d6243061158cc090d300c46949040857319b41ed403190d200c415c908f8f8630da15cc3db006221a41948671185e0ae45888aff15ca2c7c7fd929b20321e54495863f1d5a03848608a81176e423c63150c195aa142c57f856513a733dc51642b987b621a40188329185e306467082b921e22a2c3b0856315ce2b7c3908adb135627b44b1867f0b4219b42318ae10dd618d448f8917124223b45f8877f0da21b4c80b8417174e08ac5b88eb113a5305e3908a8b053a0aee4948c450c6a19b457042b987b621a401882b90576260e1948ce10a1630bc60c866d215a260c57d8a8f15f21bac194833d202e0e7460f80a9038e45c24c1c50b183216fc673892b125223cc4178c4525aa0d7489242bb85720f6c434803119c20ca46178a1485730f6c434803119c20ca46178c191536032e58085bf1fde28344e589831626142c517866d182e2c64823928f057218d44e9891d123e245c47988ed19a21b4436980cb093a0fe411382ba99c30ca46178c1919c22b5a847c7ff20bf0f6476ac1c721fd33865678721158e2b2c2ff8795125223a462289a713d2257c54489c90cda2b4437586d304560cf4632c51319c109d648885bf0aca17fc3f0880d04e928562858c191fb628545498a8f14d6285c2ff87211b2a1e5250acfdb0a16285457c8a7b1ff243ec5dd88c8942b3f6c60c872124ea24ac497877f1c9a0ad450a8a7722b221ce2ff8f0480b31abc51d403190d200c45db87b90f86016454c8b1115aa299c40cd29b25b501664348031176e1ee419187610ac61f0c60c805915be43c454589ed13562b6c52c90f715ce0abc1b18721123a245c49088f310aa238c5f8877f202e30143ca8c8f082e2dc43f6888d15b626ac4b18ac70b42287c23180cd19520b2c2a28eb103321a5a02cc86900622edc3dc83230ec2158c3e1805914ae29745348a131d7a16fc2ff887280b321a40188bb70f7230643e1881915262a24547910720162a6c50b85ff19521c8402c481990d20f6c0188bb70f7230643e18819211e19b46324da987be087a632cc65224e315c5134c658a160d8c157893f18ae450476a8da898af32fc662883e927f288c49f8a2890330d8c60c8acf15962b5c2ff87210f2a24a4622874d8cda4192018c86907b63be401886370e9a2a64588897f14122b545728a67150228b42b5830701d64ab458f90bb118616a442f835f06c22ff441f90df095201923a6cef910322b7c5638a8b14e6296450f8363019a0c1c163885117e22d948af87c31c9631541ce874c903319b440c4bb998322b3c56b8a5714e2430450e8721177233b240cd2c518321f0c77c867f18ae2a4c544900b153629445358a95142e17342b580cd060e03ac632905f213e2064088835d065a0e740c383ee98af4b1460c8c570f863be462a8d1898af1f0c8318c57259b0cb446252c58f86392c92487a70eb631541de859f17c116a606683070b51427e39385cd125233d2018c86900622a645888aff15ca299c54092ad163e232485d892b195a427a956c7b924e7315447dc6af149500c61ed80310cda23ea847cb0115ae29a42df8cbf200324744798ea1907e28ba47dcc191df223ec7508a9291f7400447d8adea003423c567900115f1423e8478acb15ae295c568927319ce0d8c3f48da8a11f142c60b90ad24ea24a462285cd244e423a93acce7236f0a7453b4c179602411c77840319df221a43dc87ab0f4e1d6c3ae8c55182e0ef41df83030b4246dc39a8030a36f013c77c90290e821fec270847908224544103836320b9) (ReplayFast.packedGroup 6 0x3824417888311a224a448e8c0b21ee10cc87484a7162110ce6078e9916190f565548acf190a2a4a103c4d70bf60af4219820707aa2a2c573876f0e421e544948c45248a2b9484b8be487ab081c2fd874d07aa2a6c50b9123151e142c8838dc711650f563a6820718ee17ec4a882af0a163f6c40c8c0f0f7e40b444088b91d0603844428bb707a925463a682070bf6060c0c08885855e142c7ed8819181e40b444088b918e2406471b89509033142c40c91110fee2c023a6c2070bf62a245658ad70ede1c843ca8929188a22143b7886115aa0d8c3a642078c4a188c1038e1f15162d1c4535123a12e3cba5a3c7b9077a1ea439b8a17168e1c263848bcd03292d1e54a90291532441c3758b47107d387e3118625190a081a6bbc3bd1d9932163dc86250c4617ec6bb8c0f179a3794384843f0e821ea41dd8c8500451c265d98c0f212e1ee41de87a905120fc45ac8061096e16dc68b8708990b235c64288fe9aef3f6c15787b91aee2b6c57290f10046287c1b183bd019a32fc42387a9123a061c14488551c3e0fca6bbc2af0f72142c89188fd247628b43d48ec10e6e40a458b888119ae22e45408e83064635da891c50b055e0d8c3b588810ea622e43f58e8301c24444511843f19ee042c53b8e451481081e3dc8a8912060ef43d487190e6e081c442d09710c1081e5688771055e269c4af8acb158e1ee456a836307321bac35690650456247448f882f11da31946e7888508ca31546178bb7040d22ce2b28ca9170a22ac5358bf105320c8c65a88b31d0544462858a0692a328bc67b8a829207005c00d890288672a1454f8951086543fe968911888672ac439084329b33005c00d801911e9254626b8d990c4a188c54f85fb155e1ec487f8c5b06ba2a843d882af0a162a9450c8eb7190a29b47108ed1146e2aac4a8810aa1ff2a843d88aa5143232145368e211be9321639f8c851709240e00c8902a1f716843af4d99950a366454f50cd897a141a6ccc76b055e1dcc15e8d9921e24b2a6ccc50b140e2a9226bcd99219a00c426b8b070bd200c426b8b07152e0abc5718ad30a162c6c3b58809122e19b415e9020900f09a434844d79b3243340188a9709ae1f0495f468591da201a26bc2af16361dac1b18ad315c6142c4048851115628ac06689470d0a0b2a265c4d709961d2a866c03115a62a5c8668d98a1ef033c2e08526a19b2bf4571850b161e3ebe5038b1b1f5e40d683f8b2c9f5f2c747f587f78e4238da395c72b0fed0cf6375833c9b9b24446e64cdb9bc2336a719c5d32199074e0e981d08b530ab42d44e0d8c4240d260dc3cb1f5d055e0ab8d8286f70dec71945e98f8217a460d8b58894f3834253407b860e01ea19ec771067937363b58dcc9b1336240384f11825e3c42364cde10d91435e18d90f6a19b1efc95d50c5807e47f2840cfdb2101074e48981d28fcf111c3f350998bb210f27e8c06124151e1e00d8fd082af1e1c0ab4f5580de3d5266fc56519bd001e15e8006a0eb01bc8a7506d8a6644b27a2c61f1e893a1e1578e86841707dc10550678ace453282ec61b24914066349928ea02b0abc8664fcf8b1a435a793d06d171521b63b5886c9e070c847e744d18bb214d224ec49d09a13a5618d88de891312742444dc78f224062030c26d00c1281e15785bf0ed6281a6ccc031155936563558b10927f1a9455343498bfe3632058c0b106911f4e4388aa68dbf1ae4581414f953e2f943908d6d125618fc50c8c4314d900c60a7866d0062053c60792de88672a9455085ff24310f5e3518aba829f10cc36f814f0b6616c41eb80bd22f90f5e2ad8f030ac1053e36f84330062053c3de87bf127e1f4c1eb8a848fa70c7c3b085b30b624b5c26d82d705aa071c3468b7f240236f21ebc031029e1efc550814f00621efc3de87d307ae2a7c285902d23864b4452947d387ae00c43e9814e96ef071c3ff493f8062053c3de83d7127e2ddc54d493f8062053c3df8aa107ae00c40a787bd205a1efc8ba8ab1202e24ac31f8a9f0a16365415a8c43127e289a6cac7bf14d9310e0758a0b154930263c18dc716fd2dde7ed8a8f1516402c50b8a6b152a17fc6ca8e9890eb43ec53d4869896e1c4a219c869029e00c43c08785127617743de86df03921a443378fff05a60b64219804f0eb24b5c2dc84db116e138c23e48698dbe053c0188781127616ec3de87bf07ae21d443481c521bd2dce2cb855b239a156243ad02d150a294c54f8fdb055e017c0e2869108224b2429248718d722a72434c6910cde30342cb855b0ab2114443446df8062053c1c8c7bf25bd053e1eb8031029e1b7c633875d064a437a0a7c5d3246a33f43c4826d257e053c1c846df806231bc1eb902d006216ec2ef893b10e2425c62d92c113e609a4348866f0eb630342cb86de90e300c449d85dd0b760f5c4388c0725663a547ed8aa91e5e405494791510a164a146b6892b11e647fc293487187ae00c496f906712762ecc133826b0bba2d64196920b257a086236fcef91fb62a1454f91751542142c4408809125222ac80b8527145e033453446d9a55e2be21ebc0310f621d741eb8f2706520c7c94943d780621ec41eb87c710ea00c43d887ab16c60f5c1e68b730eba3e043e3875b1812497c76585a109c211e420886d918b60d745508a850f621d741818a9f14a60abc4388a188db3)) (q (ReplayFast.packedGroup 6 0x147a31ec63d1541317e0ec88571166008a31ec63d1551316e33690ac97730ac4007410d97fe081408688fe8c7b2a7c96f875501962ee448e892b154a18f455785bf0cda18d4555463d954a2d1c5588e990c79305e1ad825f04852ee654f92df0eaa032c479863f0d5a294c5528565133e255c285867f143220fc4a385bf155e2d1c55885ff1416030c07282b11c7218f2072c83f128e03945dc4c0b8cda2bea5dcc5bd001d2e4631283c90f552dde156882e968f1ec4525cc5b142b481c7b449d38b82062c32249838d5e290a4a8c789234a1e2a49bca5f0d462982486c7f703b223f4430c3c911650766430812f03b122ce09691451143024c3128883246522161e383c91d6d220e24a917690c319e491247f78c46215c249873516aa16e47739297069e1b9232acba71b9d129e28584a68acf0be432a89372225081e14987c3006218442fd8a6114b2295c534876f1d7a1e54495863f20ce29542cf8207099a4a92149c0310c2217ec1498a8b152629448058a8915363bac2b38dc70e421e54495863f20ce2a1c3fb8819863e4a0a3fbc5fb15161c843ca892b0c7e1c265358521142d0a4e52982931551159e3de92c085270a4c01885fb223224ac31f8567063e4a0c6bf8a9d20ce2a822b3c0310bf60a4c54f8aa10a16129c536429380621844558414f8ed61dbc58f40cb81960a4c58e8ae315a6142c54b876f16460f5c532814f1fd62bf45968567070e19b469c892b0c7e282c070870906360b4c3388b768e1329fc67b8a2a8acf1dbc569850b161e2c6c25385bf14fe0c6c35389291965129e3b782b51c290a4e0a780cb16460f5c5328ae315a62bf454b8b2d20fe2c6c2df876b0a16159c53f83bb196e0c6c17c80e10d4e22e42a685fb248219c414984a68acf2b4c57e8a97165a41fc58d85bf0ed6142c15a8809122e18d43368b148867071c33882bb8442087414281fc829f2ab4065c3d70196053a13ac6230c4a1ee478a8ecd1129032e01885fb01962be45678adf1526298428592b316221dac13a8b130576260c95442bb952629ec71190e084eb1dac56f86230c4a1ee475c8433077a29ec3d482b50e6e3bc43758b0c819709d49598c3901962a2c5448a9915363cbc4c18a1481974acc61c80310bf6159c0658aff163e4a6c3b78795125618fc75680e118c61a8c58486af18ce417c52540cb80624acc2fd876b01962b9c87886a30e422b7415d879481971c243fb89830ed6032a3fbc7091d66159496c92848e1333844304567a56630e401885fb0ace2b9456a8aff163e4a6c540850b0aca1dbc3ca892b0c7e274a2b3cc392566159c57390f114e61a8c60b8adc8acf30e401885fb0e12338450a850b0ed63fbc2b347098ed63acc94286a310c229e428582b51c2623222b3ca8309ae28ba219c7b906520eec20a8433222509d601885fb14a2296452b8a5d0a16159c534876f0e421e544958929125e31143bf8275212e1efc52f8e691102388477c42758c7e23cc52b856514ce09d42df8f048acf00c45288a5914ae297428586230c4a1ee478a88950f523b0439b8a630ee2159c3848a5714ce20242df89170c69159e77e8ef8829f2aa4542803107ae2a7c2b38c771aae053c40c8a5918c61abc6338a3d0fee1f2240cc567006231dc6ab8a5318c62a94070850b0bf615942a6863f1256446455847f7830231dc10284e5180e494400985b68e9b24ac31f8a0a829f4a841eb8a9f0ace294c0a7832b006231dc0e3867103fa086445182d2829f0f5c54f8567029e2ac22b3c74d0acd1e7655c86b915ed1d363d8874c8ecb1abc518474d94a6301c95045678062189431185fb0ace1d3453388fd07963e5447d474d806217ec31186250ace1d3452c802307963e54897474d8062189431185fb14a61d3421f83cb1f2a45c23a6c31f0a161dac2df85651d6e0f2c63180e10a9a22e4353cbfd188a22046888b908c83388419287a31da6444a2b3caaf15422a942b28a6d0a161dac50c84d7856a49fc67b44a783f6071c054443385261ea21ebc4d7014e2b4c54b83d715c62c3c3088b1d0a1617ec3fb43d7814e2bf454b8ad315c6142c5878faf014e2ab2103c32d0ec9029e26b82070c220f5c55487c308662c442e99097176624345818b590d7212f40538abc88671f0c5678adf0a162a4c589876f055e20244288363144e033466182c687af135c10386110c1e184c2fd83d715362a143e184330ba6425c5d9890d15222d6435384bd014e2a1a219ca89114e2a2c15e8dc708662a1c22185671f1a3be419183b705f207b482244339b8e402c2cf87210f2a13344958d47105d0f5e26b82070c2217ec15784330ba61ef43c4878d094e425c6078b59205a12f443080a717ca142c44188a120ce0f5a053c59f014d129e54f801115421d343b78ab088670abc26b82070c2217ec15e8433094e19045728b1f0a161dbc4418881114224a48338ac30b3e4a6c3ce84cd2175190615e86130c1e18442fd84330c82129a3a6c50b0e9a1fdc82746418ed61f0c2fd8641065a1d942b186550b3e01443a6802305460fcc641821e8e9b0abc2858d0308861fdc56246418ed60d8c15782bd0092396c62f8640894f2b5456387c3176e2ee2219ca9f1542142c87f8ab087ab29143638abc840f135c2fd820713762be4567897315be2a4c2b2850b055e2aa41ea8b130ede) (ReplayFast.packedGroup 6 0xeac00b835d047a021a1d6c3c107861e1a1d5c7730ece35048d9436d8512087a0c6c66d00b206347fe8217075604bc1b68c5d06b2475c37143ab8cf619e445488cd0d5222fa0c6c66d25c2063410bd21b12a1063602c818d0cf219ec10b859717b204bc1b680870dc60d5411e862107a50db63c28f69091e39fa10bc0590cda19ec33c8051086e085c3ac8bd9025e3174284808b075615742ac8087030208f410242178cf619e40c6836d025e317428483ab010e1b8c1aa89131216188448d821687571e147b4878323210db6021808f1f2d063619286790cf605044d2812f01ee0f0c62e8c8305f90506020804305f901663aa80cb031a016456f81410f720ed43d5827517221ea43118c5f0e820a243578a3d065a0fcc1f682c382aa06520a0c05902822f9214dc3f5076625920a0c059031a1d5406581411a6645420a0c059031a425c56390f10eaa032c0a08a58830f0a6c3bd414195b62b9c84b8ae50ece2b7c4d589ed12c60cd43368ae10dd61ab431a891d123e245c47188ed17e237bc680901704f2181430187ed010a223443e83ad055a20247b08545193101660c68141065230bc0a0818d06521d54065837105aa030402c92b3030e4344759856516062c4c58891270dee33446628cd4830f01640c6814121a23acc2b283290eaa032c1b882d50182061c2df8cd111562fc43518b0b2532339a0c3c18d02824acc02c92dc828301640c68755019605040c387b9076a1eac3d687a90c463b041d5827521a23acc80e836d14c22c3458882c314f50db6617832d13050b0e3b482ad1de109d61da87b906ee3aac2ee8f8902ad061e02c8141030e40741618eb321a223ec7f685bf0eee245c5f888392509061e02c818d0eaa032c3df8bb306ee3aac5e6893b04ce061c36c832d1fa20fd41d98194830f0164868818d0eaa032c3df8eab176624ec1338fcd028201647fb85650a161efc75585bb0bfe061c1968157073a385413a892b0c7e21d213ac32d0bfe159470a82751256225c87c41878aca1efc75585bb06ee0fb41fa839d030e09d62ff87e51c29050602c818d0eaa032c60781410f720ed43d587f703b224345c885fb04ea10fc48184450219050602c818d181e3acc86888fb0eaa032c0a08ff70ece0db45308b0314f60ab437b910886db43543b387210d46339c52f82ad1c990506759833505ba0ebc1918cbd23ca038424d8ff70b7e15943b385ff141622e431f8bfd188a234c495814118d233543bd90f30c8a339c65a836d10760a0443c48fb80b24b8203dc2ad0a16148445c82e100f501660c68059065230bc0c680590eaa032c6998dbd031a425c3aa80cb00b234cc194837105aa19b43b28fed01820b0c8b885650b7e334445588f317e224743bb9047107317fc69c476591f62c4208ec7670b7e17fc3cc811d19a1152e24985b6888b235c2df8b8481cb16843ad4059831a01643dc8c551b7a1d54065818d00b219b43dc87ad076a1ea43d586231d820eac2fd909701ca2be453091271d9a29ea072c18d00b21ee462a9171031a425c33680590f721d5406583b50f5617ec3d492730b7e1eb43118ec107563154072924f0ed21bac77882ad0ec90eae1918e9681cb298c5db8a29170a29f202cc66d031a425c3aa80cb0586039402c42c39fda2be45898b0d1622449c74c86eb107103960c690970cda3fb40728a5d12d626cc4fa8b0115f62bfc1d582c314ed0eae375850b055a427c71c882f1dde0eac1d48607123a171c2e489ea8587063484b8afb0eaa032c1d78fdb064632f407082c30bf646548be42c393fe3632072cfed01ca29a458f90470b7e40043bb40e58aca142c85685ff0f2a24ac49488f30c7e31145078a0b1e6e152c22280e50b7e41948468cd105863932072c56518d217fc285867f14ce2c5c71c82b101ca28b202cc71100b13b365c28a269d7b1c84673418d831a2a82756c983187e2c0a4c1c6a31305338657b8b0919c22c120c6c18d25bd3a0e95590029cd34adc5854e23a2c22c2270fc7c9180d38562ff8dc69c274ad457b4e0993062c0a6e3d0ad0f35362609786e3172a16e2171c50b05c5351e69681cd04d2021a4ebc37d1a8e48346dd8043011e023402089d69a8f24ec64a87071b112e562478de6929f1c5c94b8b948c7b1894919418d929e19b40c68d470c7936f602c8ace8c7b19c43378755019618f45c68dc71c1236f4661806f1dce39fc5c584e5093136f6338866f0eaa032c1698e070ec20de42d09181085a376434884bd1b7938260978fff06561d741bc91810c4618943d1801706b60a0c14582189b8f19c4337803f008635fc195821c9a8f19c40c6863d129e19b40e38d471aff19c433788a90d5e23326a3c1c90eaa032c097918122fe189416892889a2301b40358714831b1d54065863d129e19b418f83c51d2e318c337867122fa43ac0979075031a0d6a670c7690ef9330e8c0812f1bb645fc16780be9967379c038812722fd31c63538928929f19b43aa80cb0c7a2e343e48c67180e2aa44a78059154a142c7ed87c90bfe3a7c49589290c7e31143ae832b155231c467b90f898e32a0484d8cd4971b4b041be8b470cda31c45c687810bbe24ec8ce8103025e021c6368231190b428c3484b8d86fa32544f9870b0e1a049c78d8c6d0a3e08ec5c683d298e319b41be831f0ce20b4c8ce89f3024e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2320c9c093012a220a07cc12d0786097c84a91c681c71ef42e98cfd12a23aac1c08f69097a2e8c332913f0325016602c80e30c3e00c407c8597213a156c228844d1d861ec476c8157040a0f1c8ca80410ce23b5c07d85970faa013c74240f980b2038c30f8031191603e20f4c3b50f55055e04a8b75079222cc92640f99d060164071861f006219c407c81570cda0164071861f00622d1c9518ee703d2090c6bf894d16f2021a0f4cb470c3e0f1c0f3d1951afd055e02c80e30c3e00c407c8671168e1f3c028815703ce025c0fe8f970eb2487c27384eb1235079e30f8941078e35ec3d58ec105121f420abc671012a228449140f98ce22d1c30f83c5232a4624337804481c7038c02c815701f20dd20abce8301f2055c02c80310c4218742fd80e3212e3fcc4a783d5221e0cb4495885500a227ac82181e9035608740f382ba83d33be46ea8caf1fae07a45478a2306c63a024a7c0e300b203e401886210c3a0c8c4a789832079253e191876118aa15540288e4522262ffc6d4415780b203e4071815706eb34a4194832d21bd055e0718c0f0cda055c02c80f90062188430e90d10f0e3acc4fe894f0af20f54151867b1d6617ec33c9135137e30642df8375224a1ddc1ae86e705aa0b4c06981c31bca01c41f5848f052a09024dfd2551621253e33680e3181e3acc0ab80f9006217ec2bc89371d6643448ab8c190b7e0dd44ff8cbf1e5d0dd648b892117e21dfc87191cb0c85055e071805901f200c4310861d064619b43c383b7134a1f8c5e640f980b226fc310861d06ea165c0ab80f901c6361c68b878707621d6c3b083e31db6253a6f7d1471975361e2cb8d290ce2253c3ad812f002e2dbe1f18c0c937f01641ba859702ae03e41d64977825e005c466c0bf0a12303243ec977137e28045b7483992de26dc4fc8b6e8537130c38a4041808a01042b0415780b2038c0ab829b0abe20e4310859701f219ec4a7455f8b2e15642ad8451089a19ec2af90eb23b20ec478848398c4218748ec83b1002d0a6e0ab866d01c6016414d861d0c4219ec6c3429b8cda055c33d883882af0a6c07c80e300b2303c84b81571a2e0ecc1d883750b2e253c849887c86eb0f5414dc0e300b20cb414d8d331a523a0a14dc05901c60cb4694829b0c3a188474187610ce2155433788cd025e005c60680bf06ea037a6eaca6715020ab46ea48cd919a1ab447a4dd594ce2a045168dd3860e347a6c3c787076247645e6c679226922363568eb885370164071832d1a5203e44468e8300b20cb469492a3053631543388051179a0ec41ef81fd043d2f3602c86711dce465462e80fb0ac22f340224c5d812a024c096808d22ee090c25a9166911b0164071829b01f20cb469492a31dce19ec3368051111920e602c80f901c62f3489a91d9025e0ecc1d88c5d12810a6e19687bf17660ddc755893b1fa20a9414d40f981c60ebc07c832300b2013c17c89a5197a45f40d38141081a3a0c2cb887882af1efc0ab8eaa81f301640718323197a03e41d789a505f220e43f28d2717fe440c24884570b7216c40938e330bf212ec27786790be534960ed8a36998b344c6e94983930615543b04c5f8cf601140978d890c423d3c00b80bf059e30368fb8358979b103c206891a976f49ec57c494d8ce219bc02c894d008a460a5cacb950dc92e3607c8204929f2f6407d8d8692871dec5b592270de23f8248dd0590b7122360e882ba90730c943f28839064a1f9444641ad835a14aa1d6c5590ab60eb4228891a8af315e4559857d143515e62bc858714391f3e2ac855b13f60eaa071c0e309734a84554418d88fa11ec25c850681c74b7c0c6894f00b241042cb8bfb156200c42fd8d2906062a94507892b0cfe07fc336902d215a2a7c55480e30afa2862071c81b1286215477c8a19150a267c5368a53207638f46ea8ccf1cfa3a0407181df0f9e0d7c41881b8941f37f454249ffa47e2c424f5c32b0865258e33692de929f063402c894f13d6165c65389629307260c5d749eb929e0f524c1cc8318c525ae5ff8f9692c7017c542494f80b2063401886210c3a0c943ea855523c60bf21ead01307a9253602c92292545063602c818d0b2e410248dc351121b16e477b85b2831b063447dc7c90eb5223630e86210aaa2ffc614418d831a4b7a43ec55b075a0d4407d85b90b66025477b487988f6102476448398c3a188400c8e0c8fcb0f0476947ad961a1aa4523478394f210de35c8a6e831b10dc338866f171a063402c859712021e0c2ee85df127630347b489f3010e09743484783825e2e2c73f861d0aaa126405f806d01bd1b8e2ef893b181a27cc222c1c50d2110de338866f171a063402c8bd9025e10dc30e8621002e11143718d2480d3033403446e3825e03dc1e080bf06aa14260ac80de888b01640c6866f0ce22f6409784370c3a188400b85fb171a1d843ad8303064a142473f894d0889142649d87850462021a222ce7f116e1a440d58ab1088a24ac2848a6d055a294a222c4451551142642a8e3c888b363455544378ab2156c68484e30b710eb62ac855b08160eae1a885b8831b01640c6867b0cda19e44eb913523b204bc6c48c5d0c420eb400b82e7047a021c6f38379091e253c372418d8cda43443368059031a1dcc75985bf0cf219ec89a8ff707561b8c5bc8b8a875704bc62e85fb0c42) (q (ReplayFast.packedGroup 6 0xb8c6618aae85c72b8491382e29987336448e863f168d1996195866497f30f1c7b84bdfa45a1ae46cc4b7981c6221431180311d6e2dbe33a808e910b21e44428a158062038c4bb801d025e2e2c00b85b90e72124c2458b63198525de1e38f20910b00c433b888491eb1da46698a9c910b21e401886750ce619ac022803f011e024491686b911ea1c5c5fc84790976141a43cc0e31c9600c430887b7196222120a0c6bb1de5038e01880e30cee19cc0a0812d0306343a2b3c1f70d41142625a8b7923510f0e33584550b2e013c43c4141806219cc33b86750a120f0c1d78323226205040978c168787142401886730cee19d407183c30c3a285402285531f3a04bc3ad8b6f0ec10f0e2b38509006219cc33b867501c618cc63b8bdf09d213b40978f270d42305c0fc832d18aa30941ec8ee70785159e071860f0a12159c3e1860d006219cc33b8675142a30dc080897700891cfe49d8b788c9b0f4c60b4557974639fa284c0310cee19d4071864d0e7e1a6427480451eba18cc09785570aa6303405f8761059e14226a0d149058d1cfe018866b0ce619dc33a80e3142a025c26f84ed012204bc7938c1717f21cfa326c0310ce619dc33a80e30c1a183c326845d142b28546418c850d41285650a8f5d0d4232240474a15a2ba0a3c50a464d8062038c328864d0c1e19ac33986770cea167c3ad87610f7a350434c80451eba04bc73f8c0d1cc2126423f8dcb0969350623e8475007e0e5473f4d0f8126305a45fc7671a821e52328c6510cae1d6a326c64d1a1d0f0e121808681c70f0c01886730cd619dc33a8d7f0f86315407185731c3222fa071c0e30062025467e8091025e46545c58d47075e17546bc80df251135fe01886730cee19d46bf8573011e02343a18f5c9aff0f0c07180310cee19d404a8097012204bc8ca8b8b0b720f4c27384e30d420bcc3ae86590ec134465738a69150633b45174cfd88b63bfa670cad71d422b9a48cc71d157d1e1e7448b0a8ae704bc2b98b8a896b01b448c43c380620f0c04b86750cee19cc048812f171616e425a878719873b9c2fc824302ba021a3c3c3c3006219dc33a8091025e16e427184e709b619ac5c58bf9096a19cc04b80950f0e3da40438db91b061cfe1e986a103e236bc5fb455f8e3a2e521e1c0310abe19cc39f83c3025e15ce8b68572990b0a543a14b958eda2e525ffc71d0eda1ba45cac6d1238a33d24ffcce115b90b9e1738b0492a3114c6d7473f806219d433b866b0e7d250619681ef0546086248dc7bf18a9233655a8ab91d322afa1e1cb8b006219d433b86730cd61c5c1e148c58f7e3aaa441c01b0032010240cc6750cee01023c3c0310f0e19d433b8091025e46545c5825f12751f4652f82ad14f11e1e10b80310abe465433a86770e7f0f0c76b8ed90e7d1d9638e8ad08137026c580455f842e00c42af86750cee19cc38b85dd216a141c2b9873f808a00fc23c4717971616c42038045007e136c23c4715953e2a845528ab114a629b450c85ff0e7d19963b0846f043d19761928d708abf085c0188673078615cc2ee8b8a878719dc33a88bf0d7223d2173c6b9157d0a4e5668add16163f8c6b342178cd600c20b9c0210156101a018c03100b21edc0b9420789ce079e2dc812f13f903e619287e4814f138c23a403180b2029c30685950062038c07c84cd0f9e157c1d640f9814e0164306803125be18342ca867101f22dcc33683ac81f3183477f85950ab627ec2dc812f22f9029e02c8755123603e40538293040e05de3e18329118903e602c80f90f8605ce652891a81f305cc75680f902ee0f0c0f38173123601644a082171a220b9c6f387151106098404342e780b2246c07c817302ee0f0c0f382170ba212dc73f8d7e842f19c46bf9283025e330c1bc81c9181a32120f3c059042e19b417381e71bce1c5c035920d12a10b9e336867b0cf244d40978d890c1e184c3c382e7051a2e5460643c382e60f0c9678e0883cf17442478e7f03cd0f0e0bb817301f2246c3368059250635fc00e812f04be330a0bbc0f900b2206448d417381f20164921891a81f34b7c02c894102e603e41ce8aaf0cda3fb455881770b7619941e98101051a2f3409780870a1202fa0bbd1b11252311455586eb197505ce96f8059123605dc2cf87d501f20f041e1839d0cda3fb43b29063009e46c44948c450fa232ec2dd865d0c1e140423e866109c605cc2da47d1925623cc78f8eb70a0211fc20886eb15a22b844a38a288cbb3ae43578ef281f303e496f41e78cf219ec89a41778b3e1ef42e9878d07023da4281817681f3016448d859f119a013c3ad80f9012e38ec32d8657171635fa07cc8cd00b2250448d80f90cba3adc30781e681f3250407c87d1232a183c00b48cd80b2246c2cf87d513fe024c0808bcd025e23325e6c66f0ce2023a5a3caa114da28642858520942b316404749ff923601642cf87d51282197475b860f232a27f63378671012119764a0859f0c2604b48ca80ff030a1d6c32e91c69283174c4a049bf8ece1e644c1c7e916d52546135916e840f081c528494f855a22024a6c32d21a5159e3e184cd075e0c8c2b342178f7a085a4a0c7bd142a1e32491c7c318a9246e02c90410f8631541ea48b38ece466a450c2ad1d01220e0e4916e8fa319c4337917d1f75199609691c686eb064c0969195228a) (ReplayFast.packedGroup 6 0x33ec33a8819166304ac48646bd889e055c30f85b10d06488c6ce881882f3113c0ab81790c3e35ec6f28b3108b619d42ac90b70ac648bc93085bb0d7a3d6a598c61f1bca05e40aa8f5d1c7a1764740444f82ae05e430f844f0e721e962b98818889f187c4bb815516ea2f247ae85d9089d05e630f90b918463f3c05e817908b611645a780451c66407c6bd41578ce619ac3d281571662173c61185b10d063a5c9114e778cd21d5a598ce7702ae175c2ed87a516621ce439d8cfb1d4219d49334ea18b723a5e0958e849d131b0c55d4b319cee17647ad85bb02aa2cc43d281570d79379604a8de49a8f1ebc6a383cb03e23d7427186a09a8f0f3c6d38d468d7b1ebc3d381550e1e38f43e68f8f077e0f641ee83df0cea3d7435e8e890cee0242744c01d1272073a35ed0d91c123f54843891d19261af43ab4e778f4a05542d886831ced10f621e85b28d7b46f435e90a69d0b19d433b808c9d0316c404b8093116e488a71ec73b1e4238663d383bd0f99385681488e91aa22aac5cd8aa69aa32c5c70b8b088d7f1ca435f47a58c4619ac5fb87a51a8f1cec0f78d470d411e96312862302aa1e925f0c6c91635055e339815692fb035c70647a3878e461a0abc1570cd62f840ab81551cc219dc33a866b1c2a39fc4be444f971635420abc1570cd61e8c22749ff92ee0b7464d83c50e72477408647a392ee05542e78c23171604b46a887a2889f055422789fe9aa319dc8c249ff82aa055c4bb8bc90e7215cc4ff83b51c322d4c0968d508f4736643d188249c33055c0aa8bc90e7215cc2d28fb89c132b0435c8b069aa319dc00d916893ff05545e4873912ee1f345c88eb68de32c5458386f11635055e0ab879f13fd2ec67b6835293ff05543088e768f4b34ec6cc87a38d7a48b23cfc3b5230d055e308815502ae113e2d284d082af055430886250c461f346a88e770f4a461a0aac1571c12055430f8d2e82ab055c33987a302ae382463f81550f3e113c39c8da71ebe0bcc3d7444f8f3e38240ab859d0cd61d6c3d8901d0f461edc63f830302aa2ec4212906d121a14dc2dd8f5b089e04ac00b8f2113fe322c6fa49ff8e1e0e4c55790a913fe06ac42a92211509113e2ce8677089d1e7e70481570b3a19ac3ad87b1203a1e8c3db8c7f02aa188c312879f1eba2ec42128e191c7719dc0474e198b3a31fc335901d176241b429b85ab1c323df46fa4e199bb602fa5d8c3030b3a14d429c85d70182141c23f8dcb17622aba3d1ce090b3a055c3ad87b718fe19dc70c87a312ee362404a873908a63d7c64d867503f21c5c0488211025e040423d8533017d36262b9844f889e109401f8d88889f14d42eb90c50a0e113c23a47a39c32055c33b8e090b3a1d6c31186250f461e7c7ae8b6f025e461c7e585349c673d0c24c890d00da3b7270cc67302ad38562eb8e749aa335447ae4e0da0e60de412e83589c13055c33581550fa537963d7817b1b5319d44864da78e7242c26a3c67508b9336e00f812f246604045c5852f017d2f8633a90b696e70f2c7b841cf848e073a442c8851dd122a60f88f96910b454c33b91e082af055c454861f110a2dcc7be86711d5922a60ab88a90f6e22145f0859d0ec210bc7c08ebf19b5258e83e8b0c875b188c312801a82af258c45487b11b4e187c2c88ba902ae351c1d68da70c3e16443e74d4783b219ec6a382049b4f258c45487b717c222142ce842f19b6188c053c9fd025e16e426d80a69b1301140c64d478c46124c2dc8679241125ae00b801b007d258e6a3815512d616449408963075925ae0aa888525be16746a388a90f6e0554397842f19b6175c29c8095207219b44fe901125861eba1b6c96b1d820db26c3d039079e320c7624d7fa18e14da6a9c91d188a18fc6d38dea9a8f188c30f88a90f6e05545f0904119b71674397842f0bae02242838474998740c457c4c8b8b3a2fea5f0c15525bd2ec65428e8714a52e563418e6f0dc92de62ce9040968f0cac37f4a15879e1e940bd85b9081e24324ffc91d19b5253629d90c701b6103c932400980121342458ccdd06ad22a65e0888582aa41021f9c5d9243a1e340048cdd0a7505563dc815507e6198e3118cb087e71ee40aa8d0513b621e4779866b0d7648b20aac8790f72055404b86230f4e30bc3ad832d0b3a2f820aac1550cc621e43dc8885002d055643c87b902aa188c64588a882ab198c43c87b907e60ef40aa87ab009e187c04483d50b3a06321f9c01907e5198e2e7859b0c22392c33188b091531e9c2738ee8910b05543ad859d07a90fce00d8eb90d5e276c4544155865a1ee41de894d05461eac1f981551bc921e63dc86251aa51d0e54386b915211c2654386c7146919965d889268a432aac5c38b948a132a2c544900b0e1109d65a38a9e80870114021808f0d4219cc3a140158062038c00a862507923f1c33b812d0792343a00ac0e30062005443c866505ba0f1433b8275003e04bc50a8c5906aa188c7b1810d0f623e440ec831f0a1109d65bc801581c600c43dc83b504ea322c7b88e4b22c600542fd861f0c46008c086843f1206006400b88f711fa142c2df8635123a18fc29088d68ccb038c44286230c3e17ec43c80310cee2de400f812f002e303439d83c703b23dc41ae8c590f620a0c14585090d4219ac21d845d0cca459480e812f1fb6040405f80c113fe))) (q (ReplayFast.packedGroup 6 0x16ec0ab819f085e1894311861f0bf605541188333132225941d6801704e20ef4150846d0eae0c0c1f58061100d11b6483890f188a1dfc843897f138e2bfc5b98a2c875b40a43128623179a0eb400c88fd112a235c47b92310dd60c546c943338462055409c85d91eb616ec0cf86250c46187c4c88eb7179a0ccc73b8907188a421c55743339d6e0e4c3e6902907963d8c3d48ec105120be41998303038a1d5c13789070dce31143bb8aae889f189431183ad00324312118c1390f3e04e47ad819f0c4a188c75b83c704620e0662c8bcc8273067c09c866b02ae10bc8e486250c4608ee5e686ab1d7104e60cf8157085e14ec060861f1666188c3ba85b709b6113c335856708da04e459d823b01720e047228dae87030e0435586bd97da2a4a11dc42f129904e60cf8157085e14ec3ba85b708da187c227866b01822ccc3128623078e04e411d80b9181a0d743d183818702298c35e8a7c8f47304c7a846bda1ce48aa1c0c381120e1aac3ab8b37061229ea1c0cc4505c20e046d590e713ee2a0211dc42f03a608ec337808e827305543e6813888db18943118157075a005c5eb84988273055c21783c70272074a227c19f20fe19ac59d43318e16356214fc9bd0dad074e62c844e833f055c0aa81d31a762c1c19886bd033e3d6c35d8b2d14921cec0f781c3053e11b4350419f8d7a39840ab842b084a0cc40aa81d3162a34ec30f85fb132228ac47c8a9720da35fc2358be1165a2c6c3b88b0715c62bf450289c312f61cec33b86a10f4607540f78a7f149203ac18584d7033e354c63289c897c3474c63687128d7b05540e98d3b04e22c1c57e8b15138625ec30f85fb132228ac35e85bb1eb617641248b1b19d224843bf8b738c8619140c5c18b16c306246f846bd8662074c0aa91c91eb22cb2198c15503a62c5458386e91a76055c19884110d7a16ec7ad85d916361da43bb86bb165a2474524873b11ba0a7c0f786870d4206ac236c46d04351af60aa8b2d02aa074c1988157084a39847e588f9152e04645328b071a761cec35e8b1b20422f8448b839d17b63dc435d90150f9a29241118e5491f339fc65988f8866305540e98b07162a34ec311861f0bf60cc42dd85d9163633a448e863f0d76292459688b124d22ab2458c73b03de1a8421d8ae30f521f3443f8a7f132237ac515433182aa074c5838d3b06621af4810891d0c7e1aec5248b2d0e76055430f8ae31a7617ec1f181ef0d422644515843b1bd614ec53f80b907960c0235ec1550d7a2ab2198c15503a62c541988155160e1ba469d83c7163622c459681551eb122c63b48c591cfe04bc111848106aa1b541ae88ed123e3362198c15502ae0cc444dc7b51559074e312862303a62632232c465113612220e9c15516c2074a227c53b0eea22c2198c5d9243a1e243c68eeb04da1c4a0e9c6250c462634198815503a617642d5861f089e007406b80bf0f46376a592cb25018a15bc71647a387963e543d490370f990cc60e985d90c4616ec312861f02aa30ac00b87a313222cb4814901d196e0f2c0fb8b7305f21f341818321066132de814901d19073f547e98777123a324c873875698571894311844f131919f66ff83318eae241c62287771ac9074e3128623131a074c31286230c3e055c0aa8331089e472406b841108563f2c29b8125017a11ac0388c6d0cfa2cb480e89910d42075464181ef1ee237a43e68757206641444838905035630ac5b286871fbe29e451282b5199131b68e98b7f1ea519f61e58cb70f9a3d42227c155089d159e2058dd88663074c30f815702aa31b44c8833120da14dc235867d165a159c35f467d8d7a4972198c1550c3e264400f801d0c4a188c29d90c70172126403784b703a2356433e901d06620ef485f86bfa0523f547e990e718223114813836320650cc63e68aaf16e63dc473b833119060a1c4838219188a1afa6acc6bd1a8335643c74c6d82ae05546368425011e32ce33b8b2c98db188c0e9894c97af01b4215897083a7189431181d3131b1adc91641d38c4a188c1e381d3131a379c7238353046232ca4c6c15502ae10ac8e4844f965a0f8e33a8e3a83a705540e98b2c8703298c6d58a6683a70e041e386250c46187c0ab81550f521f3433a81d309323db477941d38f9a4074037842b03a619dc047812f18b23034145828306ba0f8c6ad821917ae298c4c6844e97af37fc80e8d650a6a30542b1874f1b250e0663683c702ae05545eb8c950f1e0d747b4837f070210ac8c98edb0a6a02bc00e8c590ac6030487581d112160a2c1808669066239dc48382e1154e08646a08a5298db0f1c0aa870f1ad23bdc70d8c6d047604bc047867516593bde1e386250c46055c76d8eeb09323da4779ce7f1c8e023a775c42b096e42642db4edb803e10948c99099173d218643088249d932a4c91e8b1082af3b240ab815520953b4e3e6926c9b2f0a946cb4ecd8bee4a52358c6a50d613b260ab8b749d8b356c2824ec38f6a49ba759c3c70f5d3a061e387aa8d631ac455d4e47803208ec80f83529bcb0c246394d9d961a298458883091c8d2fb6530836316212df63558b0c96eb1aac3618abc92f3055459648859ad225e235ec7b517d918be5be878c889f37fc3178d6482af19cc335815682f3187c04b845b1b4e3e8c442415782ae187c22781790e721cec35e85db0bae) (q (ReplayFast.packedGroup 6 0x554095870f014e40a401991bb02ae04e471e8d2f1322083c2dd8f5b0bae09bc38c873919f60d0c1c183bf0f563a8424085ad0cee0de49618247120e03fc3ab81851bd20fa48ef434382aa04ac09c8e3d014e00cc8dd820f0bae09bc39c8cfb0e32055c69789910f9a39dc3d5890702f6385424085b884df05548dd87a70f5e1f341ee83d90cea06bc94a916b1271083e0538033027247247429222825700cc05381390bb216cc93081d30bb2472474292608067029c09c815702aa00cc217842502562c1c13786a30d762cb471e820f24823ad439c88251c6641dc180420f82aa04ac0ab8139006610bc5838a6508222c5437480a704de408448e88dd165a34bc5718e3d0d76292434381b70356245c5ed891f11aa1c3c58d8a97055e1dc457e842514fe20bc2898511066604642d985b923560cc4486852d09b6433c33b847d0d4232c46d387af048e083c834412b82ae00cc2178155165a0e7c2ed826f02ae00cc2158425014e04e40aa8e3d0686490439c8cfb121a38cc83b812b1ad64a521a1c15502ae00cc217826f014e04e46978342873f04e42d88033116e055c78c815504de433c920842f014e0d0e4c886be84df055c019842f02aa2cb401981390bb216c445b90cf02ae029c836804b08d63b0c21786a11b4e07c46fa4033814e04e40ab8155006610f42dd85db1eb6175c2ec8249205219ac338866f252a02b41378b0f12f6270c5028b1515fa299458d8a9720421c6c37582af06c6247448f891712420e6447188d511da2f6c3bf822904561b4424085b9023202ec36485390ac6163c57189751dde2e6420086970fba1abc41e833303c509be09c8033087a175c053866b0ce219bc0aa85d904de49049338f43073e0c041a187d8873f0eec59d43438f56018c3e6426f8272055c019843d0bae3d6c05386710bb619bc94a85d902aa09bc2dc8331121a136c23a80951e3214bc944426f8ce219ac2dd80bb0a72158c666826f038a1a44373806104ce0d0c1cf8303165e0fd43d083ea873f1d5c4838c450d563b221a1c7a70f5e1f341ee83bd03fa0862137cdff0eae241c6229087090d08ee0e2821880670554596815504de2c1c58a823b0bb2029c81086bb1492247c4769029203a04e43498e3d0686490475a87190e721b444128481079a3d0c3d580330f990d0e0aa826f02ae04e46978ae3160e299458a823b0bb2029c810891d0d76245c5ed891f11da23546568a9716362bf4814901d1eb6092453f91f50a26144419981190b72120436a834319da28aa199ca9714ca2c5450289c312f61b2480a839d073e0e8411587af0fae1c6442787ed014213d43a5426f82aa09bc596433189c6102c486426f82720ccc2dc84db02ae34bc0aa823b0bb238f405390290e1e175c7ad85bb0cee091c1d6801f258612643d392410f5e138c3e6833107be0f647af8d9f04dd0eb609c83330b7208ec2eb867523c10de680e8c4511d21ddc6a8433382aa08ec2ec81391c7a029c814901d0b760ccc095801701761ce429c92410ac6320a199c23b0b5a04e40538e851dd10cc680e8b250cf908ee09c843c83a749340bd87ae83171d5c8738fd2826301b4246808d0261029e09c80a70316462c0e98157085e3d6c2eb81c906f20cc411d89fd20e6391c00d852f2189074e09c818b014e055c8c585b10b6604b40e9806f06f208ec4fe90ae83a719c48cb8716831705540c58b15160e04e41d6819f82aa3b0c556418b827205540cf818b03a6055c215842502aa16c424c84e71791062e0cf813902aa17640c5423b878e47ca0cfc1550272029c596815512ee19dc33a819f179218f439c898c833f176464a85b1239212dc8f040a78272055c0aa819f085e113c2dd85d90cd608ec0538b1516362c3c3b486eb0c6a1c6c48f88ed0da212042dc812f1ead08ee335815524820f141038741232a2f32053c139033e055c217823b014e04e42b9823b033e055c217844f0bae19c433790c4847704e40cf8157085e113c2ec833313fa08ea199c1570b1e007466d423b82ae04e40cf842f089e05542ec866b0ae62f24926823a833f04e40aa819f162a2c1c19983ad875a2cb2227c5b31716049c4b843ad82aa2c6c4bb8bc90e321ce4412812d0b6616e42dd84810c6a239c5cd433382aa17642d9818b21310cc61e4812d04bd074e2968b2d02ae05544bb8bc9219e1ce42dc919f1b11067e0aa8b2d033e176480e85bb0272055c0aa89ff1a5e26440e98fd321ce1d5c4838c450eee1da4118c6b71609074e0cf85d91fa9067e09c85b3024e2e2c0aa8971031732cc203413982aa067c09c818b03a63d6c2eb81c91eae41ac55641d382ae10bc0aa91c91ead062e0aa813903a62a5c69d827115fa270c4bd819f0c3e17ec53282310b763d6c2ec82491636264451588150316211a118c155162a2a5c3b88157085e188c29d90c7090208c400f8499066219ac58d9021161e0a86375891f11da373a118c157085e188c4a641d382aa04e469d8157033e10bc0e982a123922f320e9c155027234ec1e3918702aa04e469d83c7162a055c0cf842f0a76074c3ba82230cd63034587835d0e3608c41cc8b1a8463055483f8aac8273055c0cf842f0c4a188c09c8f5b0462072411d85f700c21a4211dc66b04750a862d585d71eb6055c706897d06f23034297844e846304e47ad82490bb2) (ReplayFast.packedGroup 6 0x159c7a4891d0c7e332c50b412b8126025c03d803303b204ac57e8ae315a615fc58d846b077a3c843d587af161e1cdc760828f162a412c3b48e8f0dd6247c4768dcf09020a247628f251dd10a261de87af0e6e2c5437587691e422c3c0198ad31d1e247c4768dcf090216e408c87190da6245c5ed88d5123a0a2404b80931d8229fc3578a490c3e2a5c7a28ee91e860ad411380ad0ab639f4237833312ba2cb230fc093087a025c2b9808f0ce22cb22fbc7cd0f5515fe03d846b077a17da235c12b155910f600f843c833f2a242bd8a8e825701ec0cf873708d604aa1c0ce3317d60c362ad84550b4d067e03d8097070207642358623012638f40958ecb1d820c34792819f0cde2cb20cfc0971c66067c047430d80660e04235807b1c7a055c0ec86231da604ac144809701263b042bf8b350d56187c53d8d9d0d6e24745818c9317ea1d5c1868a448c4738f41f4446b88d6188c67544db8066169c93b4395872a136c31ac5a308e9188e339846a8c03295435c8a5e88d70e04235807b0c0249b43da8b3a8aff00cc2b1857f213a156c2268e328c0311ac1c0809700f619d47198beb08aa19ac2fec6b71d11122635c8aa688d7076423583e888fb0c2459b438180f625dc1c0443d889a00d20ecc271006614fc21e847d0c462c3c06581d905c72c6c58a876915a62bf450289c30a7e0b8c7ec8e8f0dd617f4300891f05be23b444f84891b9d188e019807b087a11f43118b350d5614fc31a8737025518d65918093012e187c48e8c930eae1b141818a4502563b041448219038e29847c38a268c4711f4596461f95f22c447478b0c88fb00cc21e853f164601ec7908977077a0f2c3358673205211f473b8afd15a62a5c58d8a7f0de216ae28585bf1df511f68148907120a31147a49236887b00cc29f843d0b56032c23e907f167517de3da87aa87030f1c1c08b2c8b570f1c03d847d07033acc147838088fb10f4596444789b63efa21ecd4f073d050635b8a7880f71894311807b087a00cc018866b245a3adc4ed8140887b01ec3118625087a3ae43558d3a887b01ec69d86230c4a054e35b866b245903be00c80170066240c0a988950612148a03dc03300f603bc209c67300610d0e01c892482af1aac54940ef80f633ac339807b806601ec07780310f723412077c07b0c3e17ec019815701de2c3c065834305c72c5458d876915a62b8c57e8b231fb21bac74786ad123a247c31f88ed1ace373c3518447174d03be30f80ef02ae0fa2077c61f02ae00cc59185fb05c6104c5be86ab15f22c448748e8f123a2484479863f0efe33440778645020a289a209c07b02ae40d21a1c7b5077a0ddc1a1878c85c700cc59a41578c3e055c2358ae282af01ec6a7861f0bf60b8c814847d02ae2c5457e8b1b0dd616fc3bb891d0c7e104c6a783bd1161055e23e82e3006601ec39d861f16460ef42d5815f060610f43358fd31ca2261c15181ef02ad16ae285807b1a9e40a439d85fb120e241414c8d6708761a840fb8881087a3be223ec03310390b8e019807b1a9e187c59185fb05c611f458a8afd16361bac3b485bf0eee2474479863f19a2030433b8b6f025e36fc05f447d85c601ec1de873b08fa057c181867716de3164097828b05063e445a9866b02ae37fa23ec2e3006601ec39d861f16460ef42fd89050532359c21d867716de3224350446d8cd62fda171c03300f62b4c3888b2080f70eb42d58df5006617ec1d680150b56187c3118625006201ec7ed846d153e2a146ed873b0656301c1f184f70f6210ec81180bf01820b8c5508a6d1432142c66b407b95562a7c03d87711bea3f6c23e407b951e2944548807b226d16ae01982168acf2a3c2b28a8a890f296456e8a3d13122b9223ec73b0bf613dc21d86411df23e34550407b951627744a985fb0c8229ac03d8a1688db0c7c7c8446b8d6e113e3358adc887b100428585fb0d8a1adc335873b160a290c54884f70ee210ec68182b514f20f2c7cf44018066370a1d6c3ad15590fa63558ade875b0e7c59d43a18cd649721cfc66b24ba2ab21bcc78d110a1e221a1c93b0b562e7a137cacb19a22b6a123cef9120e24146228b6505d62a045278cbf14d5083e0f88f5e83e70cc42dc41d387921eba0cfc3cb03e60c020abc21912260a5a0aac0611ea5052e3398b2c82732634412412b9c321eba07fd0e71e2e284a019c03302aa029e3398cea8067055c01985cf0c22166461185b1014e22dc04a85010cbe19843dd814a814f00cc8c681568067055c0aa8139014e00cc07f842f025503fe0aa80a7006604e407f81d3165903fe0198155027203fc0538a97162a1dc40cf8b1b041e407471e82470b76175c31a826f123e1c6439c88ed104a1b442408ea0848f05548e48f5881ff05540ab80ff085e04e4053803302572cb40ab842f085604ac0aa83432482433c2d885db048d0d0e0aa8157085e10ac0958e3d20da0d0c2ed852d06f2136c2d690cf116e19dc19887af1b4e3d7c23e8d85041a07e21bcc5b91d2e16e40ab8ee9216600746d38f5f20f607e21a1c5b121b6433c83b83cf0f4e3e141ee82d4825741b42ec8be081ff00cc0538139237604ac10780ff12f2091e0aa92411c7a1ce433a869b121a38cc180817b2165083e33581d3a37619c40e98f5b0bae0724348866f00c23b320e9c5b303a6488a07fc155165a)))) (q (q (ReplayFast.packedGroup 6 0x20c5698afd004604ac03d8139078a326c75787ab0e32019c58d810d0b7e2c543b480cb098e1ce43e68b0f1d1e1bac48e891f145623cc47686d3044614141b88a65019a138429540cb80f604ac09c80230106019c086819280cf326c06580670e720cca033cc9b104a159c34f80668273020c095807b040e062c09c88608317081c011807b1792064c04a84e709d6062a0c9c07b179204ac0c94207810601ec2bf8aac831716e40978034810f04b44864083804601ec1718083010e3d1c920818a835b025422d817909163d120c5c18b0cda062c03d802305c6021c7a387a7070235ec1ec83dd0066020c04a820717d615642b1824106a23cf42d985bb1dce0a6c59a82d5089e241c5fe8c4505c2421c0d642418cd6062a103c08700f6008c17181e788a2116c26d418b80f6008c17180871e8e35ec04180330316124c5ab8ee7252e09020c5c2e30046021c03d8f470f4e0e040f385590ac62fac0708d7b07b20f741ce8083012a0d4479e85b30b760b540c58907048e3114873908714cd079e17185730045021e171802300f6021c1e283e10665021e04182e300f604e41d6802305c6025403d8083053e081c04182e300f6079c3388491010d0eb604182e300f613ac5e4420781060b8c01987f7040d0a7e1da91950069081e011829f17d60b8c04a82071a2e03ea14fc20705c6008c22884eb1af60ed43588aa8840f008c04182e307c219d41da8677010f04ac03d803301222e2c773824323021cfc0434083810619b403d802305c6020c14f82070ce2025409583ad127a3ec4245849123c10eb603d802305c6020c14f820720fe0eb4019845109c6115c2d886e307a90eb604a845b02f2122c49e4207840e326a14fc08320fe0b8c011807b070219b414f43819e8e40e46bd429f810641fc171802300f602540958a4b0ce219ac1c08beb0ab203842b183ad087a00d4875866906a22e2c2dc8c17127617743c28481073a38340438e770446241c48288e916ca2aac53682eb198e1d3c14f43ad804601ec041866b07590e0627181e681070b8c011807b0702124c0418f450ae7116c596438187022cb21d6c0330b4e1f3a1c0c2e3004604ac22d83811f623e4a1c0c02300f60b8c22d85590ac62fac07086630f6a0f841ce80951b4e03ec33483511e7a39dc5c585b9120e241449d85dd0f0a12044748b651c1a0d64555822314da0bac663874f258e1b520d6ca2d1baa299c0d580cd03590dd69098a1d0af6288a171c0410cda0b8c59641d38cda0762020c07b0256008c0e982bf00810b8e335807b004604ac0e981d908aa3f1440c42bf82fe05ec0f98bea808335ec03d8741008200cc1c0812b004635ec33a874083a7005c4414041804604ac03d85730082074a0c9c741004601ec0958573008235ec01985f7032604b448685b300423b9c62e40418792407c00d804083a701ec09580231af61e943a04193840a2d3c5f5414b922247046e640cb810620940c983c90196074a086c2dd078a215c1ba810c82731cd45e440838e6a020c3d340cb825a451404686e118b1008e011866d0296008a041c49316aa473c3c082390dc9008e0198023075a0afc57e8ad315c62c6c2df808301962a5c09c86f114ca315c515413996362b8c58a86eb0ed216ac53f4083857e008c0198139161e2c6c58a8ae315a62bf47ec82e31d1e020c48f88ed09c31a8c32a42bf875a00cc011812b00f60afc30f83bb0f5e1d0427584e10d560fa45918b350a162c4489e84110c6a2dd230fc2bf004600cc59a8d9516862df45918e8f123a324c3ab86ab1e8211f61878a26889f1d5c23e8f4088031acc51d42bf804604ac1d682bf00f624d49208739089e1a6c20080331646187c2df86f1210e1b2448e8a591926394435f8a3c8de30eec7cf866b05211b2628586c50d7e28d45038a308d7f0eec43f444f85ba1afc08642bf8d6e113c0118401057e19ac81486b7152229e483785228c3f1adc59e4523856a148a15fc69b080201ec1d6803300462c8c0958bc90e720afc1b8861f02a50afe15f8adb14e62b8452c8de51d1d0afe335901d0d9208c42df87690eee24744798c93094a1d5c7e982bf1de11b2659f8a7714ba03be18480ee8d7f0eec096861f182e07d46ad469b804619f63358fd48cab1da435686eb0ca9198649f8aa88c8319dc493463d8f5e0f341078d4716a9188e0e386908c3f04b41e48354872b0e8459d4023804640d41ca457f8f6a07a22b3c74119350cce1e2833288d70974121433386662cb21cacaad00462cea199c2070f5d03be1568522804704ac03d839f0f6a1f1c3d58cb1076a0efc011926911fe229c00c801700360ad447b877101dd0cc601e803910b226aa09cc66b02710a2636186c5147104e614483c9025604e414483c903b204ac03d80331eba19d42298677072a2e02148c863130e2922144c66b051201ec3d78033025604e409685b906620e5209cc73902710a2633581d98bfa3822095c033025600c4339812b00f607640198031169a024c39d80151e4219d43d38b6307960ef41ce80971c6624342ad811920221d64028866b0cee361c493915b1e92245c5ed874310da294a0ecc033025600c43398033025600c439d807b1e420a4400a866b16c6407481483cb077a1a8421d8aa503b22a7c5578a6d056a3bc455041d99512402c5458a9914d6) (q (ReplayFast.packedGroup 6 0x2402291cadb0a162b2a282ce5b00460aaa275c39d06a6136a270caa10a1600d226dd1751509131e5758e59147d121e6f98a9085570aac5644457a2ea37e21f0c6170b2a156a07ac0f51806156a1ebce8715090e6e12f839b06a90f3e07d83918b221d8419682a98f9222b207dc591115a1ec43df87bd0ec20c941c883cf07ae03ec2dd85eb0ce619d433b8e750a7243ac5d485fb15623a7c497877f14322a7472b8aa481f70f5c45687b10b221d8419287bd07220f3c0288bfb0f7e363c6a2868307c2115c07d840508b610d4036806f01b63714318809305521a7410d40fb8aba15640c080fa88af39d4222c06d00de036c00e81d087af19ac1c8c5910ec20c9418188ad0f7e1ec41c88445085e10a40b584571a8a0f5c79e445786a203843c286710cda2f6407a8457181a1932222c8ad1b1e2f3c3c0844487230e44456445d9ed20d5222bcd811561113e6b68a84887b1db457743e9a1b201c21f0c04b0bb22f1a0b5c59102d62ea21ebc095030222447bf40fb9e7a03ec29b801f0bd610d21e7ccf3179634bc05c80f5009618c46fb84ed04223f021e2c463205d0eb60188af48757072403842cd83560b321d0c57915721604511439f80c23de21c9c78725210e060c082e286671adc7f142f7a0120a4e31f86b705250bae10f821d054a0742171c62d004618ca15fc2ab053e149a155c50b15b10a860f788da853f119c57942479f0a3f0c0384241958a081e3638a4c83d31d840f3c32d156106b66128ab082f32b140b1c66b1fe1058616a8e0701b209ac038415380622a32098c0231519029e54b8e8714c901ee36186ab0cd62af2020c16302c20baa019c6ab1625008e0a9807b004618443db80330062198c09a80150ce604c402080a682a701ec0118611258900d65368a19056a00d2098c023006601ec00a8611006219cc72587b7026a30743318da880f701ec3398ceb00f504ae339815680f701ec0a986630046184409587a724da139c27581ad03cd04ae09580230c2204c49258aac826304ac53f803302562b4c571850b00f6054c58a813116361bac3b480230c2205e454b82b51dde16ec12041798256054c011861103d22ab203dc12b00f62094011905d1559054e09580230f762ab2095c0230c2205e40a9820702563d1c3d3412b82f2081c33183e9025605e40a98207048e1dcc81486630d560a7a120c2410f4d0a7e0118611249600cc5678a9314f611f4291424782f2081c3318b3a8483139c01186110b61081e103807b02f2008c3088240814f008c30880a684831d043d34207804601ec30881530742417405341e787562faa0a9c07b02f2054a0e7c6f30dea1fe20a9c153004618440f48b3a835b0f143d5419382be0fa20a9cb910cc6054a0c5ca53062a28620c4ca37062e28620bcc0230f760e5209cc6ab144d041e37c8106825704ac0988d950046184433187ab24762aba095c0230f66365401187b30cf901ee011861100f6062c09a8189006604e40958de102f22b4c58a8ae3161e0f5c53f8a970a16299415a8809122e1abc6d58a4906ba2ab41518327077a0fb20c5c3cb0f550626333861482f301ec0118611026a2cec1de87aa8273008c308807b026a04c482a41358e761e9a098c0230c22497a095c07b00461844740410d8cd61f4a065c143144d01ee01187bb155a01ec01187bb167501ee01187bb073d01063128d4a804700cc01180310ce6008c01980310cd60102033d08b02050106019807b0046010404a80311d2e36a2020c03300460054018812b00ce032c3dc87a1008206b47ae40cb804600cc00a8031025601ec65880a780360064065404180ce01040118033002a00c4095807b0f721e841e780a71eba083c76b8ed912a1029e0198023002a04ac03387b9079e1e84020803100f619d405385bb0cee0432053c033010600cc01180310256010403d86751db2005403387b9079e1e840538677021a032c2778091091616b42fc815b017e0bdc35040cb802e24340658ee8821b1c3c01980150b6616c480880cb0122122c0928071026244a41c9810c826300cc00a863d0061043615581ce8197005c0988498814f00cc0118015008240a44d680a7006204ac03d867500ce1ee41e7845d03e6138c8088ee90b623d0c00e8ee71e9625540868325019628948ad8add18ae297a086c023006600c434e82fc819726b4181832522aa456c47a850b090d029e8058a911532334c5434067804600cc00a8031025601ec3d78739169e2f7c00b801912d6019a020c07b00461ec43d58041079a21e4019803116c61cc4658801502562852041c8bb159901060208033004600c403d87b1196200540958017003225ac3358bdf00cf111c77440418066008c018807b0d322d8a01ace651541008e01180351659008e3368022806b19cc011c08315fa00cc56980a71636019c54b876b00462c540658f45090200d458782a11d1d00d6335803301062b4c0538afd16362c5403d80230082019c0658f45091602540bc8e8f12421dfc48f88ed123a23cc3758f471af60eec24085590ac62fac26385bf152e1dac50289c312f62c1c70b80350daa1c7c05680bd145608ac11385b30bf204d474681890e92192a065c02300f6019c0f38040814f029c0418067004601ec0658f4711361e9a065c08300f6008c0958825057e226c3d540678066) (ReplayFast.packedGroup 6 0x3202045c08b05a60b54696835306b205ec0998018811706bc18f86271a5a08fc16c8679011a43ac05d83550aa600640c1808b0525154e04a855307a5189e1a983590f6605ec1a880190aa7189c76787590ab504ce05d814d25ae04cc2c8861d24f23cfa0d7cd7906e20ca469682d506a606bc1ac83af0762006405d814d25ae0d4409985910aba19cc3584483864232f2167cde7059e14dc25f853886db0f0424142a78c3a18842a9836d054d0f4604a809707a11f663ec8ac5035a0f0a3ecc4630f9f19ac81741ad83ce06b23e6cabb0d462af232ec39d0cb91ece1ac835302f60f4a3d7caa114a629b45c28a188f4b2adc3d1c6ad15d91e8600a8ac88bdf00545518015123617ba3cfc6b915d51e161aa8f8b02a201c206ac0d501191dc60188aec8e930ddc1a9473f855a374a39bc0ab17160232385cfed1a711a6611f83588b5703642f285368b4728bc38e8a28861b0dd46be830d0ac6156430685a286eb0dd485e45a38cd63cc2135c26b03990c366be84551f5a28ac5698581158106be1d9835281bb0ecc00c409181ba02441c38717064e31247cc82d481bb02441c3832711be0b4c069826b00e2130c624409181ba19cc1c38327035e1e043e087b50e621c5c46f82d30cd64b5c13586750a3e21a487590c71f520bdc2fd80911256324c57886b7032b26e40ca42f7861a1582149c1831a69037633980dc84271adc0cad0710ead037606e8387064e19ac958871281bb0a4c38386770e1612f4260806d0f821c5c39885a30f6a0e1c19388df05a64b5c06e851f01723ea40ca81d9042611fa149c7170e621c2c38384bd096e130403787c10b461ed46be8781070e0c9c372873708fe11d421d88df05a64b5c0de820d04260a4c28f85b7205a091434c8dfb15e20a5c1ce82f70b550a4e6be80191ae60d641048af1052624ac39dc6b707251cde0ec87318f7e30da38fc6b715d51c5e1f484c109861c368e487018cee023a37fc46f0d411bce1939049186d1b967d08f9e811f19d4046c08d011d16ae5178a8310ba2b9a1f4c3271bda3e141f44091a21e40aa047c091011e00620cac09520f20fac1f687c103290fbe260853a824304842db420f8f822d641f741f795ce008c56c40f3963622fc58e407d80fa19d42d5866b03ee03cc37289db041e0c9402888a88dcb19ac01183e39e522baa0c6c7611f0237da079c07d0cea16ac33581f700323ef47d983cd01e607c434e87a905f62fdc3ac8f81031907de0ec829103e2083c7d9801880fb025c0498f7718360f2c0fb82e30bf60f8c33587a91f220c04329864f0f6e0c0c07080b90a6e1b8c6da807d1fb91b8e0118af08db71eec68246298c4e18a422a82a789ee006212dc25b054d19365f38d9a8c63166477240f588aa19cc555876d0cd62a9c33b867512021e4461a8b4d0b2e17ec3b090cb0aba0c0c07a80e101ee02f45368795125624a46568c4511862a143268097181a0d7466c8aaf1a921e143188d4500291a2e31486270031196e01c803b19e2265a140c79505021e6232ac03114e9182e63f842f1782372c23f865b0e5d17c62bb87568acf00c4551453da0721ea427687aa88ef130429a443f812e0f4a045c55b0b2e022a130c66515d5097618f82d4834b09840338ba482072eec13a406780ce007c00e82610f621efc07186f1171639fc8e489d71cc1019e1be8067192a097421f810305aa037496b8d690db60d62081c43f04ba019c64a837d06560694081806d00d619520d2c26b034a073221fc43f00ce3254386870106fa097496b867122fd10fe0338c950d16182a12ec067192a09841be825d13e61c2c06c81610c161d64347853c84bb10fc130406784c21ec43df87bd06fa1e04378896100ce2f3c2f68b470bd6097411a804f05a617c42b3831f0eb21b843488095081a19d4283847716d1019e03381a304ba159c372866f0dc51b962b380dd0cde2552130c37d0f1a1b9413080230de3176407146e586fa1e2c3c684c3008a00743718cab00e2147c05d8f548dc701ac0ad895484c30df43c5878d098601144b08261179e01c4033815b03462552370c133181a0f4c1aa45678122023c0468016887f1efc551837d0f7e10fc2ec8c950dc20cac16a816101ae13042b38b790a691b863df8df48dab164422a8d2f0d9337dc0c6443f802a2a8a022c37d0f161e345e189f30e1a054484581c122fd010e589803f80462bb200dc3af0601006600b88250d6e1aac916866b1d71005e75b8017007e2ed421f40178daa006c00c8017008600fc21f859b0d9100fe36a80170032006c3708d99008618dc00c801b002e011401f818d0b3a1b22370c88d0032005c00d86d500850bfe1dd82fe8dab008c46c46c98062236235fc5990bc63b92359c51111011ac627484510f9d08162ac855d0c4218741a88c0d04091a7e29c84bf1a891a6e56b85bf163d19f60118ab68ccf0ca420a8c1f03ea169a332c6b9156d198e7d28c9c8cab379c839873d06b2303436d8fb48be312fc16c908b0a6617c231ec7c3259918d619386fe8c5b27c40118a0c8c4b17fc541861f804629d230ac59b18e918460118a208bf32ac42fbc023154516b603585f48b5719dc74283e301223d722d3c927017219922bfc31f18ee355c20a8c6303ea4a1c00f8b968aab30cc2d985b70aaa13941c04573a2b22a022b3c6770cea))) (q (q (ReplayFast.packedGroup 6 0xa747fd876519aa026a041c04b22ae40743ce81c31252311466a808283870e8c17341858096008c0188c070f9202f45fd8563203a0cac071808f06ba0b441f283d91f3e03d4694902f00a2455c10f877903aa247448b8cad17b61e0c3a18d6f1e1a046469140f5a03a03d45808a9b0a0a2a0c58f869b1df503d680e80f5221e24ac494863f188a14248138a2d1502040e84884d715c903d67fd8779122e2fc407a85ff013646dc54740f594e62b8454590f10e3a314a05ec0af00622fec2b18c0700961c3c80e832b0046038c0478fff01520b5c1ae8c9d01824b5c0ac839700e21f0c379894107b20f9c028846f08e634a423880f5017a17ec7fd81850ef2006448e848b11e6131427785bb0e3209bc8cd85ff14e60e8c54540bd8e1e02f48878481125624a449784c511e631143bf85bb04de409c3228ad5145a225c57240f595ae2c04573877d163d02f68878929188a23a48138d510e3a2c5a057c32b17f6301c011804b00de070c7ff8f8504ca1f24110859f00a1012e05e893b097a03d41c6804b03863ffa025c04f009602f425e80f5015e174c018802301c6040c380820b2252329c2bf8f3925ae168434e84470b71082e25e80bd0096008c07185d3015e040c26d916515620a9c4958a19154229b431f8c428207040c25e8bf681eb02bc05e85d3009600c401180e304160de407a8ef9064a07c433a87011ae230cc3f183d1070234221bcc023156103d60258031015e02f42e985bb011e2a7c50c8aa514a62e1c3e980f51542142c735420b817a174c1e440af817a17742e9893b17661efc5ac826702ea0ca405e85d30f7e012c62a9097015d05d61fa83ed02ea25920c6c6c7150d040e02583c3006102f602580310046038c244863306f21ef425e818d017a136c08181ad0416046405d83f306ba1e12105c0230096038c31983790f7a00c424484bd031a02f426d8103041606b41958d29054e24ac31f85b30bf609d21f9c2a7125221bc5428d6f14d90a9e04c8aaa8417012c018818d02062fec19586330046038c24483790f7a12f405e80510b420a9c2d9811901761e141ae84db0fb2082c173c09905cd082e494886f0e8635bc3c14103809600c4244863306f21ef425e818d004602f400e820b0eb2249c96b85b30bf6040c40385a082070f0c55881031d3d082e011804b01c6136c018808f17ee0f0c3b0830322ca138454240bd803a008c071831f0416169c05e855517f5082e0118c63175e3c74411418d897a0de43de86330912012c018802301c612642db82090b6202f4268818d07e6082c614913a87e716843ea913a831b008c5d683f305c6355c5d0818c89a317ec02580310046038c04784d1175a1f4a268cef915622a8474f892b098320bc2858a9e893318cc1bc87bd0046012c07184bd0912007c01884810982499c24c84e509c616cc05e856122761a840f884db09a20d743c786e70a422ac2268c04b00461c52260c4b71a8112f6025821686f3012c018866b0f121e341368c6f0c66012c018802301c60de44348713180e082426084bd0de230d426846f18096008c31980e306f21ac66038bf68c67012c018802301c6425c5d987bf18aa1e346248c6f009e2d645d184c1097a0824319911b1a562072319cc5509a231545fb44d192a232943194489809610f6380803087e7008c63b85b08793012c057c02301c644ea033ce6f0f1d012e0338d150f7e02bc836804b0b3a2a74820866b091102be0338d150f7e008c5588b870f7a2a9455585d9011e13446c780af0b3a2a848638e99090224a447490411c2e036e3358aa680cf176403383f3118a1ef421e83c90d621344057859d01b619ac82046b18bb223141f987bd087a0f247e581270d622a9c35186b915522a7433b8425011910f603385910bb2485a1e4c5d9003a10f206dc0db19ba4962047c3c9004640b400a86f10b3a023c4b1876d1fe51bc61e480231fda40b437881a5002a14d490a804a8d6310c44f98f6a8aaf298c3b68a68811f0f24011902d002a3fb437881a5242e0f24011902d002a3fb433b83f30f7a1bc42c8808f087b008c0978b8b186231dc3198f1d182d0fce01186f1002a1e347b4855707e50f263d9843d10ae1ac455141358f5632c409a83c90031215e6eb8af28d631ec47558d83076a1ac2427c6af147d10f621e8af4908f2adc412c6c7147d207602f848690331ab455b47e3864a34a4028821f1f2e0a1c3f18f25011920564ef8a52901300c456445678cd6246c07d8566900f159c2cb810c8b0f285c2c38a8e8fef206c08a47e980be2a3205fc0bf011900d601a8a848f673dec577478586560b523a6c7b91a151b863d583bf00311b260118a3e8d63130c030878484d709ac3d4464398c228c2313c64516c2190a30dcb0b00462baa30ccecf1da2350c00c455394b2296c2ff802314d1125e3a68e98887f1b242ac43c780622bca14ac6710395034e069808c847f186411f42938f561ea4926826b89da0b8a11fc61b003108ce192875d0ec207362cf87c8835f025421f41338f2e1fa4394408b826619cc0454133835e025c11e8c0d06a60f0414a835102660b6416a867b047e073413586790b2201bc1198015092d08fe04b867b0aba0734135867918be01bc24b82328267303411e835307820d441e380930176053496b86e10b2219e45d4860d0cf6) (ReplayFast.packedGroup 6 0xcb43b089db18fe158c2cd859115362a1c028818503e203d2098c13106522a12098c15318fe2a1c1ef8a8f09f60fac13481dd031a28d45fd8591151604c454d89490bfe233c5f88673221d063663f818c87bf31fc1ef4269890e09a42988ca684d3054c18f8c7f00a20b5416b82690e12301c7cf8c3b02662012243c153194e121c386417f863e07d40bf4487863e14bc16a82d704d23d6c54642538cee19d4046417f85f22ebc0bf801c83bb077412987c3150902ae0558c75088319ec04643df8b36194a129c48715122fa40eeca8f02a604c454d83df03ba170c12943df82a61714129ca990c4a2a320eec1dd04a628d42438a890b761cbc35d8a9084a71c240eeca85090e2a240a9832d18aa31fc02881dd189e07c41ef82f883bb054c1968c7f184a2a645438791079e2a2c1f58a17151e254c4ee899b14d6421432c84fb0bfe339c4958929125a24bc656863f188a23543bf863b0aa2153422087510a26094c3fc86490fae0ea40ee82f084a71bec1298b6a81eb29ac8428a8b151e17fc50b895313ba266c5288ef9060e1a6c673892b125224bc656863f188a1dfc13e855102ce03d234dc1530cb31c7432bc6731529194e5fd8708890f145c2438637220e18ce54681530c4b19cc025460182a61c243358a8d0b0f19cc0f44487951e15fc54287c302a6315433584868aff33bc54245738c0e31420a9c57302a5141e23f847b09ba0a5621790cd0a0e1a4403782948ae72a4c82d8573065a2a122b9cc7f207d15a6931855f8ce219bc046439f82d614e2137c26f073e357a2aac0d71519140628087b28a472a640a78023133904ae3b78791025640b2290c59717f6013c61a8d2b08aa10fc32b8efe89570eec19083ec85cf057c4838c450b8e0b9c2558cba8a13181441d8644814b18140524501804640b2277c23f0f55079641e81e489c719d433b90ea857f145c15f44e1a00e250a238c53f08e1135e3c8870a89a317fc749445785ba115a094c1291a1d04be2be89d281af303c025408d81ae0232091c123011904a6094808c81ef03dc04640fd825e023205dc0bb011902b6056808c803b007407e40af8cc619ac05744bd85f626948be44998d563e6a23ac50108a211d2244c5970f4911ce3e187e8874315e41d08aca877f1ee46bb87a70f561cd41df801688e321d487a854d18fa03ac50d446f943228dc1858a6c88cb213c576445b8d362c0221ec5bf19510fd635583f395f2378c51343eb8b0e2a1a1f3c9a51a4e02321e4cb37062a289a092c1250119053e0a78c1915310f0e36286428407080c51843798a1615a426a42eb8046303434c90a285cf15a4285887b02bd0b363c7869106ba0b32153c38701221e2a150c3a91b661e6a13dc2fd034e1ffa12cc2591c2109be3c685ed195508ce1c283ea84173d6c29a85371f9610ac39e41e9817a07a419692de83d3007c05e87610b3a3a0a0e8c6ad0dbd03d62208648817b007c0258023011e02f42c8859d0b36014407a8c07065640743e4813303860d741b8902f22ae07443bc891717e21ae446641d19fc629e454883a3137d070e68d8700826730ec1ef8f9e81eb007c05e859d00a204cc196818503e2007c05e859d00a204cc196818503aa008c81785910046166c2ce808f0c02070c35c8a1b156a29bc466830701e9070e512878715ba3f8c53c83070f2a03d607580f4830b19dc1754133803e02f42ce87d281070c940414103902a29b207acd1319e1038e53b862514e502f600f8761065a012c5fd8023017a23ea06fc761065a1f2205ec61501734a342e79214815f0c94694867700a2020e1288c3b04c6074200fc0830046038c025808f003e02f406f8233017202bc2cf81e8817340745578b870171037e00f87d2817b007c21e8031017a16543068c7b19fa342205ec04b00461f245538c3510e1007e21e8031065a007c49180f5017a037c110894100a200643108b4c81bf0cb400e80830062074403580df1a5201441508f01003103d600f832d087a007404180310046038c025808f015e07c47d482190ec2004c0e88ee70aa902f600f832d087a007404180310096187422d8b4d19fa3e8c82c80510442491c0e8401f865a10f400e80830062008c071804b011e0a8c62a87c307be35c40578d29003e40bc02891570f0600647ce82eb0c3a158482c81d501c216cc2dd9087123a32b47868742803f188400f40af9fb602bc54c8a2d02062a0200fc01f012a2cc205cc4db02662a12057cfdb1df203d480e90ef015e0d8c52e8ef114b102be50b8a8f14a2441c8058e6a810700c4380832b17f6301c01180e30096020c32986590f86408c2d94083803a02bc018804b203a0cac01180e3011e06144aa80b9193a020c56b8b0115362a0c58f902f056a34a47788ae6810700c4057801d030a255405c8c9d0656008c071804b017a020c54a8a8f15222a64883871d1c9e1ae42ff8a871a522a2a05ec32b00962a042b98a7d14ee29e43c1871d1a5229cc3128e4e810700c4057801d030a255405c8c9d018202f40d580ad17f6158c025901d06561a4c01180e3011e020c2318d2903862374479863f041609bc51681039ff6040a137c92911d231141d1901d1b461ddc87891410e3a09ec2af833d0d0e08ac291850b005a0ff450e885308c9082e1d1829d01321d949138cd115c1070e48e892b221e)) (q (ReplayFast.packedGroup 6 0x448425ac39b00da12d44ed82f0898307a457a44bf80da0e6c178c2f115e912d603682410f721d6c01187551a42008c4124445811a0b5221ac6c91499098633b8675011a190203ec39b00fa0614130832d04d22fda130cd2900fa06140368c2f205d0616335839a80fb0e6c335807d0ec2165c0c2807d0ec2165c036902e830b008c130407d873619ac21a802307361c6403e82610c522d3203ec435030a0e6c38c807d065d06161cd866b065606141cd443f8b22351425f8538886b01b455843cd80da10121cdc06d079a008c576806d079a008c1cd41858a422fda036c71d00da2bec0c2908f170d06160c2871d00da2bec5778015170e1f0c62a910c830b1c740368afb02622e1a052c677011901b63c8871d086a2c5c3918725215a023c5c384b51d7601b446888cf188a2fc46db81670e8a1ddc7398b6b0b8603d41ae887d0cee36c453e8323087e32f40098fa680db1c7421a8b170f2212d475d85a30c6e1c8c39290ad011e06143b292270afa033422b80a515c211140578a7d055a0c1c0c3806d06d60da437c887c888b42b438e8435162e1e442d181850eca12d475d80cd148e0c44036866b138101b6743806d15dd06163c884b50e3a1304523804f030a1aec3c341858e3a291c31b90ad030a1112260c71d098242b225ac7910b461c7485684b5088a291c260c2f115dd12d65c383290ec2158c31b871d086a2c5c04785970b3a2b843b292270a16115c35388d088af17fc4a486450e8e225c48e8cd4888b1b1c48c443580961c74577440580962bd21f0c0c122f50f6e2cd8e26879b4064589439b8e362bba1b6c6790cf61cdc07e836d0b6e30c400c8f1d0b5d0e360bc902e86af0d8c450409b94ee2c0404d829c859f16442cb859505de469c16785bf0d8e2902177c2ef08ce0164178c66b01790bbe233867300b10bae339801e859f469c162c6c7147504ce19286770eba1f24099866b010508161028c0d0b6616dc2728018840b04b45c741bf8eda1c7470b41738eea0e6a068c5ff0bf102c6068800b01610366217859d0a0d022e018859d0116329c536408b80621674554802315620b740b9892b195a238c06c8aa1191611bc51b81db08ae03d43b082cf040a10ec64c8aab0cda022a0b9c023156205cc0d28a0e82e7008c5588aaf0ece05ca06cc023156200c45548cad0c7e03649468aa50bfe06fc50c85711bd633dc64582dd146e11bc0ed854881b318fc0118ab1006203642e78aa50bfe06fc21792de837f2aa454e82ef14310366471863f195a2aa40118ab10062255c4f08a1901b203ac3038609037e2a742218575058a35843a8851317260bc43c98696837f1cbc96f40d98c7e036465682dd00462ac450c80eb05de2a74215859d084a01c429b808d05d606fc542838d222a3c34169846f03aa099410c42ef888615d46f540d980462ac406c85db0a6e18542b1859d154a286493e8a9c85d70b7401183571bce0bbc09382eb06a90bbe16e8de700e23dcc11a8a19146e11bc27580eb05dd0d5e2158431253d05ce88b8ab0821b2a84558899f12ae27842fd85ff0c0e18245529235155e05cc542810d123a24ac647880102962a7c2cd8ca71972113a086c5ff154a0d5c653859f02190d5e65685fb0bfe2a940b98a85246a2abc3b38a6d056a0d5c260438d8606445450c435794da17ec2ff8aa502e62a142cd8bfb143211bc88a4173802a18542e7928d184619dc0b980ba83df05ac09acbcf071a04d20b5c16b13e603641c7853b0d1e0b620b5c55f0a7610c48e94135979e07242af82d880db005407a403f8b2a00fc456806d0c9e17842f28ba91efe18e4646853880db00fc45687bd0f8601442ca80351b1e2f440608775026a101421a806d00de111425a8e8b21d62ea40b583e10bf63e745fb87d50ce607bc081901d04362014485835701ea0f3474f8929188a1ca455743cd963e3a1c5344135807e2f446c78595026a01b473a413599ca3a2c865403f8b2a2fec5fb4035984e180401a859f0f6e1ac201ac4ef007e1edc01a83cb079a08fc6588018806b180409a84ef0ce6023c01f839d0f2216542cd85050b3e1edc0118611098e0f6c62a81030069131e77c808f098e315440a8e6515b1180633584ee826b04d4277c0230f46180201fc4ef007d18062cf867c89df167c0118818807f00fc3db8f7109dd04d63db813517f208fa2bfc79100bd15be07a913300923c2a21fc323087e32f22aac91d125636c439545318f5a2c12297c6171c8112fe25f8e748a47008c57744fb81fa02fa243c23f0f4d10fe33a80f687d715bc40143df8c42187400c433b9a26232214ac05f01e90806215853883bb18244f7418d876e0ee400c41539076063a07aca8d0c02008c2bf8a9b01ea18cc54c81dd0a460634771877712421dfc48e815314d6180450b8a89151e05942be859710e62a2a0b2cd310eb5054e542815307be30da0a9c0f51512285c14a8a8b0ad6421416e900b03ba054c34989dd1336294477c80cd060e20fc45588b516ca0a6440f87eb19e209f42a7811302ca1cfc0cc87ed04020cea1efc295210a2a2c54280f51512054c3dc87c315362a3c24b8656852b2a140a9860104d3165c61a84550f8610fc650804e831b19ac0a940f5950a15540a9866b01e906162ce842f08f611fc22982948263166c5da40f58a462a6409881532272) (ReplayFast.packedGroup 6 0xa401580c703fe0c4c02f81b31c01031e05b8029188a39cc37b876b06c61dec0b38dab10de031a05bc335057a1dcc62281791ce61bdc7769020816331140bc80b101662b4c3b589e7163a0d8c3bd82e1055e001c05b83cb059502c662280b31ce61bdc3b5816706c636ac3bd886f005202c456b8007018f02dc09e9015018e066c20e8844816f00ac6228e730dee1dac1b1877b095a059c6d583c510de0abc3ef87fd104e20dc42488810372031c05b80ee816300a40158c451ce61bdc3b583630ef612b40b38dab078a21bc17082af13ce052c3fe8821108220dc06380b1058e0c4c0dc800b01df066c0b440b1988a1dac1b1877b055e0f2a014cc450ed60d8c3bd8e73095a059c6d583c510de0b8415788af05960c5401481470fbe1ff44078849079602c2059c02301662a8a063c76b06c60abc1a3901504f2031a059c02302f22bc405987bb039e0c241ab823f077a24d407787bb1d9e417400c40ef85c20abc5e9876b188a059c1e283630ef639cc25681b300ba231c05986370046172c53a80ef15b10ef60e7852286af073c0118aef077a02cc3dd80231e550c263dd8315061208fc5148ed121cd0c2618487bb004624d453a41cf86c631146d541b5938625ec5a540e58f520ef424340b381ca008c0bc83c505c231143b583630ee60abc739877b095a16ec14f8aeb15e2259c5748db706ae073c37a88350fea06d45d582c70cd62bb42e680c10a2e3054059842f0a6e2adc2d2853f0a2a003435a81b886af008c0728e5d15d506d60118315144105e60bc8c451ce626d406dc02302f2036c0728b0a82f3036c3b981b506ae008c33580310b3619b40bc4357988a0d8c6d58e5c836b0b84622876b06c60abc3b083031ce61dec16385bb018219ac336853700621bac57740db81b606d40988c4506c639cc6d586f70d9908be18390051b3506d662290dd188a0d8c0da8af71b56302a0dac1b5045e0d8c62280db1b560d5c3368b0c86af1e443b982070cda41f2117cc450ed60d8c3c8877b0b8a036c1e2886f160625bc94c8dab02ce27240028821108208bc7be86ad0f9908be1b1833514f243946b783a3125602d48dc8cad1e1a077c0f0822e836b31143b583630cd619cc81340db988a042c01880db036a03942578b3c836b042c62290dd1b8200c206dc10b0062036c6e080e5988a437206dc0db021600c417080e506c60abc181832d058e06d4066866b1449036e0858c4521ba036c01841b586c60abc1638bab057a260472981b482170b846228363055e2b2455183cd0f8628841ab810b14ea388451f43cd8ee60a7c65f43cb8a3a22021e2cc4506c639cc6d586f7140219b44fc43b98cda41b21c6c023135d0bc63e08c7885a73d6c8c3825f06a22ea215fc42519ca14e2102c0fd06b1073633580588343101c73085b6830b2c7480d817f8cd600ca0aec9850f1104860ae81590242125405f411d81fa16dc9028204821b0614128810d00db19cc036410d830a0b94290801d039a0f8c1288015089e24ac31f810c803b33bc1728731065234a408e87610ac605fc01890d113620aac15f801d082a068463142bf9bf62f946d68cf711722ff415f867b07c105fe1948d290ce604720a7cf33002a053a08ec25100da0b94398832905e230dc0278fdb071a005407a83b90bf63fec08e8929053a038c0bf8667206e169c0c683d925ae2ebc22982d31406111c77385b487733f6c128806d011e0ee44948e23023b23a4622901d00da023c6d184e10eee0d7491390f1215635d406083391c261aec08e8a3a87731e54128439b873a199a1c6c25105ca4074036808f1bf60a7c69f8af285e3023c0188dfb203a0a7c6f78af284eb3be468c410d8062043413a42e58cd606120e6cc67039a329a061c92f0efe24ac31f88f31aaa15946348cdf018638bc5dc8e4c84a3084473441a199fe169a00ec32907720684791801c83430ca417e87ff19fe06842ce8ce307b20b9200ec01d250d0846336816283ef03d40a78363030d079e33f8ac5047a2e543999024801300240184185806211920b1c405030a058c1e2418582f22b146778ab082f30e340fb8a4d02f2081c260417983ee29340bc8a69030a2474479845b19c2079c69441f78d7607dc585417982f229344f18179149a07de335906082f30cac2608af502f231fc10b417982f213020c2c18515ae07dc2cd8bb5156107de0c28ad7080a07dc0bc8207978231fc3e48329065a07e602780d883ef2c2c57a81e9256d061657a818516022c6474781f8830b08443b9851715ea0054558908f20ad01f6036807d006a2ac4036807d006a0e6c3e18ca50f9d03963e1875c80fb01f403681f701ca01b41cd82f1040d03960728719004606140368250840f0e6c03683cb004619ac10343cb830a0394036871904a32bd4551874d0f7230e407a8bc114b6119c5648c57144106161cd806d0e3207e40c283cb04a22bca1e5c06d04232bd40fcc02300962c7a0c2c719073601f40728af3030a0f345b18d0716ba1ec42ce81830eba0b8c04b84e91ebe19d426f867703f2276c108853d08f217bc5a08438840f4adc3c340e581ca17dc10342f38b421f52128cb6316ba1ec41e581830eba006417984e90d41081e0368ac5097e081a120c25103e20c9461d82f904c62012072c07d00da12d426382410f720392263c32d00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x315433590d713d5085621784c30976085477a43ab8756403a1d9c1c71de9068607e81a0843301f41f042098cd642b20ddc09706420634405419583760a9410c4183944e15dc56f4129944a15dc56e40878d4a0652010c129010e008409680930412060c60b4209825a082404341f387be07cc7bf4209881e16e2094c679010d04862ce8bf6812b27043bb4087825a02548d5825f0766021c1e2867325bd025604381830302461c0908208810f02540438183025a0d6c0d4812887c31c7458a43cd9636336458343c5878a19bc1e64121825a0d5412f848f228a048403843cd8ce219b409443cb8cda3f2a1e2c183012a19b43378086840b19bc3388204877b03f42db43ad8dc63faa13ac20705c906d613a80f4818718f4086405380a606d201bc0370185016e01b805300b50e3601b80530aa90cde01b8053066d0d5e01b86268297014c0a5434380a60d0a1a3c03718c9003e01b800e8663014c426406580a60192084c053006e042213bc03700a609da08dc053006e046a189c0531ec10c2602989c885bf00dc75842cf806e397a141c0531cd9096e02980371d21096601b805316e1090602980371c5508fe01b87dc842300dc3eb41e7806e014c5a44177806e014c3f6416980a600dc4004165806e014c16f4085806e014c042416380a61f7a02ec05300b9037e02987f881a3014c5b640b580a61fd2045c08b01472a940688aa080f30ca402f4077a1da2a5a03ad0e1162501a670590ea80ab0a0c12d403d868a0d2c09d80b4807738c40af8b20806f037c01b86b7138500e61908fa5186500de01c89b3006e0a6403489ab00ea028a01cc0390262267a01cc069135600dc14c89a7066215ac4c5403780ee268c03489ab006e00e440b899f007618f40bb859f0262263c4c984cd134e262c95380cd0ad6044a01dc38d1366267c03b89a3139600ec4c98329186e31fc02a89a6807701a44d589b3139617fc4cf803d0076269c2b28d671182343403c8c2517c60c0c32d407980a6269c45580691356142c2b290f7139617fc467891700f224cc01e89c7029e16fc7518b5f087a25243bd86450946096202ac069135617fc01e85651ace18fc495899f119e1efc4e385bf16be339c3a38948807701a44d589b3139617fc03b89a3007600f45e0859d0f7e05944c58055132d028e01c803d0aa217fc05140df82c626da03bc07713761ae433589b680d3058c4db80df186a268c0b481e7131601dc4dd80df186a268c01d80370072301c0578993115a265c08189a7055a160403441e781be315406f8c351346058c4db81698d82263a06fc0771376037c31289ae81bf058c4db80df0b2e1ae44d140df82d2079c4c789af0046037a0f3c1630d7626da0b4c7c3133d058e03b866b137502762c780ec80ef01dc04e40a3871a272a03bc0770d5e263a03bc07713561a4c0518031135d028e2c88ca1133d01de03b89ae813f3bd40e28bce80ef01dc04ec6ab138501de349803100ee166c2e7809c801300c42cd87bd0011027635186ad136e3b944d140778046272c03b88bd11ca00ec01e87210d2d01de01189cb136617fc01c803d0aa201d62b8898a80e70c7464e84e305a9015e2a98a5c80ab15c4432402780a6009c3f9804c80a70154029805700e601d403b81e7140a05a470789f10062084404e89e516ce090204ec9f103ce28140b4803104224a3420886150182166c4e6816313da01cc03a805500ee014c02b8e0f013a027c05184430aea11a444c881f1126045a108c169047e282431689cd02c627b4039807500aa01dc02980571c1e27d4108857121e6233c5f88ebc82c7058c4f042418d4620e20b1c16313a2079c502832d03ce2814039807500aa01dc029805702d2383c69486ad13c905a6316879102c627440f38a05047e282418989ed048227545fd82cf13ea05a410888cf17e234041a342cf83ce28140b189d1048227545fd807700ea01cc02b805300aa167c33582ce8483058c4e881e7140a0d5c4ec83250faa1d7418487c30b3e0144120430983ce28140b189d106ae27643ea8563062627b4316823f14121d9c4fa865d06110d5e18989ed047e2824316879102c627440f38a05013a027c4f0832d06ae04c43b089cd0ac605a407583070fee234a1abc31313da08fc504862d03ce28144f489f1002a27741b183a30b5227321a3c67314010c4e0f38a050626165c4f286b90cd627e2189c1e7140a058c4e88ca113c108fe0f38a05047e30944f04309813e028c1088c9119690b3e41c86b913c908fe0b189d103ce281419689e083cf015402b807300ea01dc029823f00ee01d4039805700a6015433581e68597163c21789a884a300a4610423f8d6e20e2108c5ff0c59079e3558e0e839f071c0d9c3872019058e039807500aa01dc029805702c61abc70741ad819a16045bd4179884a14d20b1c05500ae01cc03a807700a619ac0b141698ac627d450690f323d217fc16789ec82c71aec41c414784e6028209ec3150be103be19387da818f0a9403840b780e23cec64b40b382c602c633680b1161500ae0158211161500ae015928d0b9e166c128867f03d21a0c87e8d7f0412079c00b402b84a200ac3b0875b065a06b43e4402b805619cc0b140b18ce6151a015c3ad0b3a3fca014c0b10a2e31143b5836301661dec73984ad02ce0f1417082bd016e) (q (ReplayFast.packedGroup 6 0x29d406b8a6c873729b432a832d18fe3f5a1c7c61f0f9109ae13589348397072c77a427d855a09f2166c53b01820b32175c90f0efe24145f88508850b071477a414f88721dcc00a8a9f155201f43c892df040e3b1a03ec035016601f42cd828525be1f540a7428580fa166c15e92df0cda040c55586eb050a31d405780c107ad085e0f48002829f012407a8285015f166c2e7928d07963b7c33880fc80fb0054404401f94c60334514401588ae19cc23280150a2e007c5fb40158a2e085c3b98517002a00d42cf80af05d6294c3b98517002a00d42cf80af00fa0bac88f80f5043a286415780cd002a00d43b98517029e2a9c3ea86f7020609fa175ccef0029087607a8049016502be5fd810c802b087400a401f803e000a03ec517077d005628b8015051501b6497877f1a3a2ad401b8a54802b145c23385bf01660054057805700da01f43b982eb0f921d6c1c785a085d700543b9851708ce02cc057806d0b7e015c03e82eb071f0b941c7800285d7005428b80af0646448203ec0b30ee60c940f8875d0f9230b44a280f5073a19ac4ca8673122e01f45f8879a80db00543b9845700da301c70f825d9f3e0f64039406d88ae02bc00a846701661dcc28b814f0b7e04344d6806d125624a44798c4519761dec1ae825d0182149c339904c80db02bc28b877308ae015c059814f00da1e52057c517051600543b98399015e198c339866b138201f400a8467016616fc28b87d3073622ca057c51705d6005428b80af0515005628b821700290aae2088e9a802b0054001421f80fa34f404a4015843e02cc28b801501ea11a4155841300fa0a7421b42ab88d2119c15580b288d3145c01884670ee6053c2df8469125211c66228673012911a628b8015006219cc1c9421f8a2e02cc10f8773021a0efc22d42eb80be0efc07a421f843e145c175800285571bdc945421f8ee6119c2df821f0f9230d460380570f5d087e231846701661dcc28b814f043e0cb42b1859700ae19ac01882ab08d216fc3b9866d1bde135c6388f1e88d3145c33f80b30ee6053c2df866d1bde135c375803715c1119e23280030ee6008c0598517071e119a1a1cc07068602f2233c4650f39085e10b800285e702bc17944658cd6115e28b828a8867012c0014009801208fa1e3c0d700050026001862500110efe00a8002873309a43e48c34871f0054175810d0add0bae1758030853f1b5469786511a5508fe11f8e23053e08fc2c38af286770cec461438389fa0174452429f847e4b82099c13102650a2e0188002847f08fc561866b1fe908fe335821d155e087c2ce83c6843f33bc650827483b72c6c58a8b0f0e360e6202bc057043a37ec0e681db043d07ee31580b480af015c051821d1bf602cc0ed83290abe42ac16b83830d1a46620edc3bf0865015e00180a300ae0cb41df81e918fe01446cb85fb237e46ac214843100e219c40924057804602cc1df8457047e015c011805f01ea07ec0718305055a0efc059829f011e17ec7fc872703b6333c1ce86a91fc619c41c741fb804602cc05185fb06460ebc7b281a708ca07ec145835b06a603f41b98f5b232d11961df84578cd610ce2198fe2877f028c2fd83bf016619b422b8fe288b715fc07a44578ce61a8c7fc44338d463fe43c88dfb017a1aec11f43e39086079a1c7c66f01fa476a11fca4104c628f20f2c23f03c90a7e57d8ae104c717fc10fc0b3043b008c00141d39eea074a048c38701221e3a085cfeb0d6e45e204bc21d04c6087a00ecc3105c5000e00e83e31546246c04b8003053e248c5514097803a2bac551832d0d72042a041c6770105000e0018ac9012e2f041c78ab6812f025c5d28af2812f000c564809715d204c4551409780062b2404b89210efe288431b8aa3065a1ee40858c411bf6395a085c7551a421d82001ca210216296c0018af30e622a8a001c10b14b60cac0018c2f1545000e0858a5b071e2adc5fd859715b2167c5748003003a2bac0598dfb0dee13cc65d438f803a1e7a085c01d15d619940858af312362a8a085c10b107e2b64694832d1545042e479891d012f007457586f7197602cc4ed8aa2803b19fc04b8aa30f721efc3e180b31e662bcc574828515920a7c00e810b19420cb4699856314b60e3c2318d2914422b646fd883f006e1e545fe88d108ad0aee1d48c4c82170a14172401d812e2a8c085801d05760d0e1948d2900a2435c335843285772a8c0858329003a34a4423401d812e2a8c3df87c3050a0a7c57987b9016637ec1c7801d1b920d7445f866d00f9042e07a809715461efc3e18285053e2b245748af30f723ccc0598a5b197e042c48e8917117224a447982bb15b237ec1558565107e282c464828109aa0774717834285772a8c15d8ca10cd6122215dc09715461ee42394285812e2a8c3e187bf0f72081c1c742218ce201440e3832b043a0884142866b1146338c15d438f956e1ab46a64135826a1cba04bcaa30cd62bb462a884e8127025c04982e282b7056c1c782d4889f0c2c88a8d131c39110e5ac8fe8887317dc0594415882a11c42b68a1a883b366c70188c281ef03dc3ff4089885e11ec23f84dd011110562b8847083f303ec00881f8813f17b404f42cb890a0b2c04fc9f3013d103e03785ac880f138c29b4405811a14da041c0831efa01421f0c3871c910f161968c7f00a2) (ReplayFast.packedGroup 6 0x18fc656885510360ab42b880eb060e00046f5841505da0b2406f83ff0a260664108414f834e08fc00b808f011a04040578021035e02cc02b8d39125231140458167125632b442a801d00260e3c156851b105e0c14289851113622f4c07580df05da075c1084121817216ec0578017011e02340808021035e02cc02b8d39125632b40458013071e0e7406e8ced000630c41a7834d040a26c205cc0af034e08fc00b808f011a040401081af0166015c69c8095125e1dfc10f89091b4a081c55f4021803a040425c401d877e02bc04582bd0202023400b80b90b3a01440d3823f029e0cb4001802103d2365c3388f5b07ae3d6c29d801d237d02e600b81a101160404650814e815f022c080800900fa00543e180af0e220cb469b40af81160af400b80af0b36000c05c8c74815f002400a81011b79022e001808b001200540908a9f020202bc96f41218116002400a81210262295a090c009002a1dcc01a810107b61c4456780c324e1022e04681010242294c820808b0005048600b8433035e005c0e58d790242071c10b412186521d8411f8015020207cc09090d083e707cc08083d483e7167417241a3834611aa0e5c23f002a040449b8a57040e32ba0d7c08d0202005c3dc83b5052506a61f1822c834b065c233408d811a06940808eac834b023400b8216811b02341df4095802a1e82046c66f0ce2164404690eb0a6e025405fc5db0005025604690eb012a01c4001808d21d6027402885910a6e14e404a81a50202005c009876105a607cc70688ad253a0f74143868d04360cba046c1a50b2204045d4855d017e13a404680d508be2f0463f842f03f23edc0d48023040d06a6772840f0bea08540b981ca834b164408086710176442c04e839e834310cc11f41018cd6005c21981af034a04040d483bf002e023c11f8057049216740018023041602cc33b806f00d6087c0278bbd057e16ec0d0424983522fda00ec775003906be00b81a50352000c011804b07322fda0d2c003077e005c2e7928d0cee19d40d04101877e04042cd800304a631d2080c3bf02020dc419481c28203069400983bf032e1f2400180210cee22b41298675020213ea0d4c0170cd602f400141a78866005e00b83be832f008c00140fd9196000a00bc67b002e03f40014173898611da07ec23d047200847c18f5b0032139433c83bc802f005c33d80030cf203f41ad4017802e19ec33c811d81fa000a00bc017000502562c8869e802f004c0118021012a0f4c00b828d06b2379c2478f34812b03742a585d71eb63db48f740178cf6047411f802100460e7400981af07a6005c2d9866d0ce6025407cc07d126d025633d811d0042008c15482e2802f008c059867b023a08fc3b385bb0b9e30341ae877b122e2fc43cc82a900ad004e1df800300260db4339866d0bae479c96f401380060efc025827b063e0c8c0cb81730026097c7ad8fc88027000c02583bf002e025413d8323063e065c0b9843f01f2004c18081a701fa19d45b4419784f60c7c001804b047e025400b80f9011e0efc01180b300420e741e08019032e049c3ba8615087e015c239840901fa19dc5b44197809608fc0478023016607cc61885bb0b9e015c2014095802e09ec191831f0006012c11f866b029e32ba00bc27b1f020c8c18f800300960efc2ce820b00d60afc00b86710cd603b407e817301120f040f9401785ea000c025823f004609ec1df831f0b3a082c03583251d16185404785370b76025448f88ed0352069c33b81971382092407c80b300420cd41ad918706020d4c009835d04ca3c6436c91a1002e1c6413888bf0c0a180c0f38843045a1b4c29842f58006012c11f802304f60efc18f859d041601ac1928e8b0c2a023c29b85bb012a245c5f88f8101660e748d182f51bee156c02b8798864b09ec18f83bf0b3a000c105806b057e3e0401080fd04be0f0417a8017017e30c42998ebe84f70efc63f83bf18820efc0018c6b01f20c94338866b0cde09ec3b090eb0eba103429681a0881b000c1df86710cde03f402580230a76175c8da87c8864b000c025823f00ae023c1df80230166008419286770cea03f4206839d0782005c61884738b76100e2018094881b44c460b432596d203e6001804b00460efc19280f9075e1d843ae859b0f9103e607c832500060efc0108d2705f6305c07e840d214a004a0b0cde702c110262048ce50a7511a607a8a9688cf02cc58e4179979e05e21bec37d16fe1c1c28041e385fa33fc3ff400d83c606740068cc088cb157c346914288af13e405a44059a9e1a2a1cdc39d10fd0bfe3da8d4f19621b82135c31b05f106061dd87b505fe0604135417982f20e6a1f6c1790809083e47486d6818f1f045ac820f07da064406340dd87620372020c041031d03963dd80e50db6417439c801885a30b4429b414b991e05a40a5400380062bc43558d4d0e3d10e63558042886f247448b8cad17e21e6468843cb8bf646fc6fd439b8a6a14dc21580d500e104762ec8679023904d629d843108523db48e88671034103663b98009026a03621c7c4570c3e0e3c1e58a80871f0e3c519839b071e28cc3b9801514e2081c6ae439b8d7629e21c7c39b071e2a043128a74871f10e453c8437002a29c43b9845718fe2f04196838e88af002400a8a71026229b221cc66b07350f5e21481a08797))) (q (ReplayFast.packedGroup 6 0xc0188005002e0004004841306860b12004c009002e0004194800508c64482004c017211e000600080110012007400a8035002e1f0c62a90828023005c1e3800101ea08fc00e801514ae00a4468885f055e2b2c002846322e6065c0598011004a0bcc17783a1143a0e3c3258307118604140fb4025803a08fc00a81970002420a00ec01d0056004400b8025000203d401789db0106246c09880b3071e08fc1d18057086e19cc81380bd134100be00b802f06061d8c046402f80021d54017859b00a100be000802f146200fc01a821c807f000422d8434805f005c1e3803f000203d43aa823f131200bc028c45b034900be00e8a59005600142318017000203d401a802f01660e3c509844f14c61464001403f8056000407a91330c35007600b803f0039012e20282fe807f065c0158773000a118c01f800101ea0e4402f402b8cd6004600880050cda0742008c003006200ac0288011009501460188131002d012e00180230056005c06b823f0166000407a8a5d00ae036c49484d68057005c00180d7047e008c059800508c6009400080f5005634e465780db125100ae00180230166005c31b80310002015c62083cf064606d2008c591000a005c6508bb6800b005c00280111566008600a801d878e08fa008c197000a004400b8cef039a000a008c00500220a2c00b8323184a0074086825d186d007600b8323184a08fc00a80211596007456380b3004a000407a8a5700be00a40f88929177e30b2010c0170b3e1332008c005003a005c000838f002208fc00a8acd004218f406190828043001400a895f158e02cc00080f507460ad402b8acb119224ac49488dd195a18fc622886f101a093c37e80df016a221c7ed8a1d0572154467b8f0d0dee0ffc1a3841f03321a1a008c017000203d4008891b0e62017a00ec01704d20a2a002c021032e007455a8017016600141948c40800b007455a8c41000203d452a8017000a1efc11f80291252217c00e8ab50606107471a4005800203d452a802b003a2ad400b8c3d065a0012015c01d156a164400b8025000203d4004802f1c520e3c77c8a5514360e8c1838250803b005c00080f5003a008455c8035001200bc3e183db0b3602cc1c7875f14363be452a83a3060600a471f4021802e00046778bc118fe1ee419683290529007600e802109b2005a010c017078e007401081970056005c0288132805711b4010c3d5157a08fc00b801d000203d43e689db0ad202cc52a8721005224a4673401d871e00740108637002e000407a8bc118fe1ee403c4021871e007451c8a1b01d60c2c001800101ea008c19d802a803b000407a82b504c6005c012832d18fe016450d895b01d6000c01180d7005608fc1d1879909a224ac4948cad0c7e31144378f0d0a9a144c2888309101a2084445834703be0674225834b0102047a00bc0211542286403e838f01d6007400b80a314a6000407a8755045e0692012c00101ea1d543b781a48043023c01086930515008604787710042023c025801d000201f41c7808b01ea065c04a823f0ace15e40818aa7153e255c5298a9d1432106c06680ab115621440128529114204fc2de82cf06be07ea055c07d0166000407a8bf1197235b204ac095011f005c0cb802101f60aa2025c197003a005c00080f500be012c00b83ce80970a2c00b86731546012c1cc407d80fa0a2c03e8003153e0054312823e80fb01f40108f7d1d8d01f60108aa9003a19ac04140598ada023a010c017032e008400ec01d00fa085c03e8059044101f602c807d07a9023e2b88a1a80b3023c02c832b1916301c5f781c7181202aa047c04f00b2023c06c82e4811f065c00b827480b301f402c808f19160a2a047c07d160601f461f405980060074047807d002e000407a802300b202cc6458c7f06060c7c1c784db056a2aac3938d25199d007603e801d051502ae11f8095802a2a7a00ec0af0b3a329c03e80af191602ac04a80af191611bc055807d002e000407a826f0f6202cc26d876f003a405a04ac23f032e005c02b800101ea1dac04a40ab8cda02bc2ce867b07da005c33c8441017203e42078023015503e60008f4b12a902e62ec8002815f01f482040958166000426d846f01290076689801c812b331400e407d80fa02545508197015708fc00a80170f9222b454f40958006008c3128095015614fc00b8e1f021a1f2487d40ab8166022c131853f000203d4181831f071e0cec25382b8812b19ac0018673002e008c0f4804b0f922f045fb408d800203d40cb805e8117005c552407d8ce610ca010c0010529005e0048015002e2a7a00ec00101ea0e3c15a82e9118639ec5504017802e166c5fd8017004200742c380028043000c2cd800118ea0ee494640178006005c2cd80350166000407a8c750092157c529401797ee005c1818c7e802f166c3b08021002e166c00080f500121dac01a80b3063e0e3c03e8aa1146e286422791151556217c6568c4512563eac6fe85bb000617ec055407d8042372c00b829f25bd008601a8001043a294a00ec0f90011005e2cd80090c1619ac03e87fa802724ac1c68ce680030234057801d02024544000917115f1000605781a7047e00840d78017011e023408080b300ae34e44948c45011636dc04a892b00260e3c0b380b90b76170c0908003029e081c09a80c11bba) (q (ReplayFast.packedGroup 6 0x1d5c0c5830302e905460408059021a369209dc0fb120e24146228bf119763fec26b4137885e0ecc2af853b02aa0a6a090c2cb085e043c2dd809d0abe19c433780bb0b1e432c22890eb0ab617ec0908137034a0b2c04e855f0b1e10bc338866f2196043c2dd80bb08a243ac2ad85fb024210e409bc011215a1e544948c45026622fc843835d01ba0d52090c58f0ce2027433790eb0ab617ec165842f021e16ec0088121215a1e544948c45223a04ca090c19701f5046e11f827a82331ab401540f5823a09d2042c22f048e01c203bc251049e0062037c307005d014e2058256801b17ec13a400181160004373828700b21f0414a4001834a0a2c012866b05160094373800d00020b8c3c8808305d10006373828b004a01dc122814f001a02040158001006a1db417a82e306ee1e3c131825f00e20714882806f034e088c11a803d073a0d3c47781a112521204107403d85720d52006c28b004a01dc122814f000200ac01a808108d2003403e808b05c61db414e8929056e21bc495882f1cfa32b41d1808f011a1bbc376803d1ade0d14114822b059e08440a8811b0b8204dc029403d87461db4373835d0f1e098c12f8071038a01bc111834b0276054441082cf007a077c78640538c0613d4323400d811611a4145802500ee09140a7808100020b8c01a802b0dce1e4417a853f05ba07fc3b6808f011a1bbc376800d0a1e14340428d8d125624a4497885511c621bc474877f039e00c4148822b0dae03d41ce83a7074a014c2678c9903aa048207ac119068a09740d3835d037625943c7405382ca014c44f90c0810b1db42fd86050c060214477892910de23a414c8118810b180c302876d011a0e741d2825904820594029889d111e08ac66088eb10aa238c3568449193207540cc826b178a00c2006c76d105e220471c88eb125623842fd86050c0623bc647825902ca021444e8283111e20f400686ad193210ec22480f507ee1492174c2e91ecd0bd601f810d22950bce0938070852f0a5c04a4245848a0b8a14bc30b005d06a613c81a8848b022c373824506ee0bca122c28b004a0bd405c846901160a2c012879100ee1b9c34982950f1e17cc1c3838916b20e2c1ec83e500be10c429d802f0062020439384690eda1dd431c8e8b04ea09142fd8d8d00c624ac03e8cad07460c1c6678b8903aa00fc14b81a680ef01dc04542f58cd600aa179c0b90f1d0bbe057829f84c60a7a176c2b904e90ba63c5825f1ed1054637786ed016901de0a8807d0516009403b82ad006234cc172c0950cd61abc015415182a20b8e143805881ef19ac33780f685a7158c00e8ee501450b263ba853b085219c408e42c5890209ea0adc3af04d202fc7b691b500e20af41a9415185160094373815108d20abc018831b070e1e3c0ad825f075505461bb878f122a05441d78353053e0af611a82b98cde0472145c67f05150aa696b81a2853f097c03841a386b230340d1411986961b5c08c848103410a66114822b00a50a563c5878904be2d62149c311005d0a4604682df059e21ac05a812f063218aa052c5610eea1164052417d84f605f4001428d9cc222dc8958274851702043748024850f1bac04041d9857a0c540ec802914590a0614c8bf10af6142c2ff84a509aa0774140828303cd000e2db800284f716c400142758b66000a092c125000509be248800284d3175c00142638bbe000a093c127000504b6096800284c31234001425f8bba000a12ec621000509463098002849f183c00142498c1a000a123c5d5000508fe2e98002845f1744001422d8b9e000a110c4930005087e2458002843b1254001421b891e000a10bc773002236da10ac77300221dea009c769002502de2cc80b680df01bc22140898cd60222105c15708d100b60378e0c801f00b40074207876e3c1a102c59308e907ee1938246825304a401241f989e202320fbc5eb0449060e0c1802a8283050403e41f39b6a00d20f4cfd30061076e5a1808e833f067c23441d9a41e11a2062c0c5011d075e4dc802483a32cd401a41cd966e00c20e5c37d002106d63218094835f16d400141a787be000a0d0c5b90005025e0f88c3b012e20146b841858d5a015a0a7c02b0d5e025209ac76f0f3104ce6ca805882631d5c35283f32421021e043875708fa2ce2090c2f906360c8402f411f9b3600a44944001800224c2085c0010215043600083ac820b0004371410380020f32080c00103b503ee000818480ef000403b40f980020bda029c00100a503ce00080f281eb00045c140db80020c32053c001014d036600081d881af000414840c3800239e205ec001165502ce0008d7c8163000482940af80023f9a055c00110c5028e00089c4812b0004524408f80022bf2046c00112f5022e0008aac810700043e5408180022c5203ec00114fd01e600087c480b3000458d405780022b02028c0010b4900fe0008ae2806b0004569403180022992017c001145500ae0008b0e804b0004583402380022cb2010c001132100760008374802f14dc29d858f12b10056000866915590046008885700463fb2008c003004600443b380b08023000458d80098ce619b459440059fca00060018011000a002400b8001065219ac0f48260802319cc002c011002e00040048005002a0f143638a44802b074400240118d5a0012004c0170042) (ReplayFast.packedGroup 6 0x11c00f81bf0682289200fca29003e044a096c1f900de1dcc6808a7d1452298c15682a10286347c097825501fb07541ab40dd84ae09d4096801881470a641c387db0552237a043c6c31199014e13d827513f6428200bc01705320ddc131825f168a01c411c82a5046e083200bc29906ee1e3c90180fd04421b7406e8748801b012400b85631332028c0fb800d017205540b8400d8092005c051899903ee01bc0eb8673026224145f880b902aa003200bc0490532036411880b9047e05c42c780171256324c0298091010d014e0378128802f0124887805301c6005c880423f817208c406c8049047e01bc3ab890517e20034199823f00de1d5c4828bf1025619cc871400d8256163c339853721c61dd4006423f85320e1c193824e83ef0a640fb83e884630a641188635179e0244011423180920a640378067017202bc3ab890517e20bfc11841558b1e029429b406785320ddc05c806702aa480a00bc3a3002d026e05c809080a7026c54740498602012413680b30ac60a643e0823f0516092414b865f0962014a024c2990bd20122182ca471c3a28ca024d01b05e2012435b8a5f018f0c545124049860e0bc414c86b70eae24145f885e714be08fc14c87c10f0e2c1467a8d01073a17ec18280490642031c3c484b702350c2668081bf0bf60b12183c23f0532179c17882990f8201bc14c8757120a2fc435b8eab07250c1675582988603179c14c42ff9a0202642fd839d04f63e2c43442f1847e0f8414c4295880e3ea2024c04924b509b614c87c10bc63aac17882950bd2312c136886916b205f41f742fd8d0a1b4a17cc401159d0bde538857b14ed0bd6351802a83f307e44a542e99ece0ba413189f282c308fc124816084a304b4128827485c72a4c0248a6081972b3c0658a6085a7164c22a8296859b42b43cb892b19260ae63ab82b783a2160c09c429b84923b842ad414982920e0a14cc39501150a46281842d052101962548064852f09242ac40e9806a00fc28580b301d10a4610d84c4851b19d408e428b8492046a142c1271edd03a6074802e84df47c496b851e84cf028c3ab417380a21dd40b9853482531adc094875684bb19cc01140a58a6a10ac12e87751ed20294367878e84bb1dd412e815906fe3a2c0bc425da4061a64122c06b02f1049613a827b0eea04920e5c1730a7505c60b8853682e7000c730827482e305f4146853482db03642b4828882bb0b740378387048a1e3a0a6c17102d902963898071179e14dc0ac878e81071b2c23382191d3238dc4958469105e1aec1568095128a01f200bc0b90106005c5ac8377071604ac3cc8797196a17ec13d82750966086c76e853b215a02940bd401781061e4400b87990f3605cc09580671b8e19ac0ae406781721e3c9018707024e03f427280dd08b9005e05c878f0bf617fc13d8275002e05340bd806713e6049c095866b2361019e05c827504f6020c6b4868316a214ec03387751c3604ac76e80a5236105ee04c8ae0829b02e49018c01029a0496341853a802f02e43c7827504f605ec9018c01043a049c0a681250256005c33b901682f712040bd91b10cd634bc7f18bff15c105ee3b68ae1090a34bc011417381721e3c13a87910f321e6c095812713e6480c0aec6b70f0d020e05c879101061e343c4835d02c217ec3cc874f039604ac0c5862f02ba30542ab41618f121e34136827b04ea2e8c929406781720e743c8816102561e642fd827b04ea05ec808853b09662d640334161817202bc06e83b11d560f7412e80510a6e05cc0b0877504ea1394001425d8172069c13d8275043e09bc093816101ea27cc745801684af088413d424f8cf619e422242458e2e0a5a108c0291e1d083e3368060841b19e408e835883ab17042de836f02c621da0d5c2a506e608e4935413797e20de46b181e680df04dc07f806f006105d620f868682d701c40aac12704e90506110824f04f504ee10d827a826f03fc03e412182820c3c35b8a2481db19ac18b8a2681ab1abc3558094811308b4318404f80c20354027866b01da166404440ed96fa00842648757120a2fc43558b131ff21db469c40d58cd601840a7409f862a04e2030c061013e3a9c338866f02d6035487589f30f121e3c0768121006200bc183808b00fa0f640314121860603fc0c583d905f503b6030809f0ce23a9c33780d513e61e3c1ae842f0d2206ac0b580c10cd6048435f802101da33e40e640ed80c2027c3388ea70cde03544f9816b0cd6048435f842f010200c408682cd10a22fc468081a480c319ac0908671002204dc0cb80610c623a9c16980fb0eea42b433790eb01da04ec0408001005600fc0478349235e000a09dc0fb00221d5c4828bf1001a34e2076c011060603b40cc80ff120a0bec5f8839d236103b61818031005e0c1c045807d000609d417d84e5031902ee25b800280c319ac090819701760184116866b024204dc0cb80bb085e266409d8757050a05d205dc5bb08ce08b40a84061860619c4337815501da43ac05d866b024202242dd813701fe0bf40f6820d1dea1b9c0308db906b2075448381990d56060a0eac011188a07643bb8a668333073464f813882ab16ec09b81970cd6048421785630b3203ec0a8813b050a05540bac0fb120a2fc41e584d682ab0fd40e6413b8b7603ec0a880790dce0a6c03082670276)))) (q (q (ReplayFast.packedGroup 6 0xc03e801f007e0694023c035011e125c075802e807b0a6401e81f101b230b40c684530d42139c276811a807b000c03e804700de0a6407284670062009400f83010002020410c826d0eda00fc01780eb055a00d405980cd0a1622043a98e6505fa22e43f5814d0746153c09f82c7049a06a200fc299007a0e1c6e48023003e00f404d8298803f008c0018299007a0c9c12e81050092023c0128467043200d40518469003a00bc040876d011a00e403e8e1d125224bc474877f173a007c1148227012217ec2dd812f06ad0126178803c808f0a643e082a6807b00f414c87c102c100f60cb804700060114018803d009600d4001808105320c8433f81ff08ce1db410c8001011e02340248469055e019c4958929125a215441788e911aa1b4c1158229044e0b3c418884b037202845e284570e95019e3b68797073a19bc1f340658cd6017e0158051841e061201ec0470006119c022821901020004018806f009619ac001802b006a01f4156867f03fe119c3b6808d005e00f423483a31c3a333c495892903be215441788e9059e1cfc369883100fd00f6001808f08ce1db401a807d005e00740468773066a00f42fd81a71a0209c44958929125e2154474877f0e7e2284369812f049603f2025c003008e083c02b81190cd6011e14c80470072008a024c29906420ddc1d789150fca349c3a48ccd2472090a023c003004a011404080490d72015c018806f0046000c03e82ad006a00940ff84670eda0234349867708aa00bc06680470bf6069c680827109ee0a3c33a892b009602b442a8cad1cfa11a409f81e51d49012e14c83b10e91011e00e845501f203841a881a10902111c0df804711d6206c0894049808a02e406c858f0a6e02940b840458ce6003633680228007065c001400785321f1c3da83bb0f5213b4003800d249a1d041518f03058612aa006c2990f6a0c841dd87c70f5213b430c838105f5001e14c83210f8e012c0f881808007000c0bf901b0007011400380490532014400681cf1d2a06cc18d92d70382072414f866b01ee000c13a84e50702024c0c691d4801b01240228007001a017c030866b0415018614c891500ce049c4f980af057a0a7a006c00d009201440228007041219ac03081db039a140410582af03a204e418a8f8702860b34483890506be0d8419c82e111d22fc45ea8e6304821aac2508b0c80c30a641908377075e245466681bb2472219a028c00703de00340228007009202e4028812b00c20f0c07890ad00ca17ec3ca892b1926099c217810f01c5019605c82750eea14ec344815480c3001c006806100f5014605c829905922452022c007009201946f48051003a1d5c4828bf1010e0034022866b1e5a1b14182404585320e1c02280a307ba0d5496b812720ea27cc1774087810e0124028801d00ca37a43ab890705c224145f88b65121e1dfc02f800d018a17ec00380f11e5a0ba409885bb0f020be4101801d1bd21d5c48382e117fa2ce450880cd1d521cfa062cd01025a2b42043c04900ca0312028c00703de001c006808700a2038e335804f03990146043800d0092014405c81730a6d021e0328007017212141444065800e0a6403283871b9101960ff80070cfe01243b9806f021626640fc800d010e1d5c483890517fa0b844748bf100ca048c2ff86050c06038c2a98ae1143e2b1c0bd83a91c3a1db438e80cd11421cfc0b4816504aa20c444f81d5037214ac0cd849d0dad01964cc806f0eae241c1708bfd03f229dc5118a5d15b6420456580cd11421cfc252814504aa0192043c00d0092042c4cc806f000e01843ab890517e2021a085c06f000e0124006810b01e242b4092801d0eae24145f881230bf600f43558a7b053a2a4a01ec131007a071414f4155853209ec3c784b316b100f614c837705d204c43c0829f0ce20a9488281fd007a0f7411d413185320ddc1428274824701bc3ab890f0efe24145b28bf1120e0b840918298824b03c400382cb16e9048e8878dd1025a1c42085c04903b603c63358006801b19b4003c0d7001a0a6400383870d6e01cc593406785320ebc3a4400b928a035a003c00d05ba0124033801d0d6e2bdc5128a5f159a001c54880d70532251401140079f0e243c651890517e2241c1708bfd062a03344b7876f000e323c6028bdd055e398c0f3816902ee050c68f88330fde204c1af81b910720a0c140800b0a5603c420c8e7080cf012435b81d7144a297c64f890517e2019c5828d010bf63f8c05c8125021e09ec78c88b680cf1adc00680490532019c02f8a91122a1dd408540678d6e28940248a5f03ae327c4828bf1001a0a6433981d31606048c3908fe30f2a019c09541238532048c2c7867b031a05e4228806b057e4322091c2990642163c1f38d27048a0afa085c299122a0ebc1bb8d8b1b762f3c901853b03a61094091401793323f8c326400d81ae097400b8049001a00741098069920a2fc439d401f8532024433b80f904c6097c03481fa802f0a6400f8327001a005c051401f8092003400e806f0eae24145f8825d0e7609740068049003a01bc3ab890f0efe24145b28bf1120e0b8414c83350e222d6c096810b1fa60124006801d00de1d5c48382e1120a2fc45b2890f0efe097419a82990e222d6c09685fb0bfa328c474802300de007422a80f901c20d440d08481088e) (q (ReplayFast.packedGroup 6 0x2fc465180790fe220ac01e81170d860132041c05b009600843558a27032e2c4c4b9863700a62b3c7c38583019a241c482890f188a2fc46518161023601e4522882b007a06b40888abd01c2164c008407981ca041c08d80d080b7073402d86ab1526060c041405b893214fc0108637032e01e43558b1314f6016c54940798d56289c549812b055e020c065858b02062af200cc25102820062029c58d045a18c414d805280bb08b43188b7480ab18241d38134804304cc24c8197039a076c07d802101fe01740af8757120e24146228bf1042e039408286ab14f6273c05791f91c1d00860cb81cd01f6027c02a83c300421d5c4828bf100960354089405583b6027c1e1804b00f203ec06a82e3144e162402a835d01c616fc00d8ace813f027c07d816700421d5c4828bf1009605a635581139ff219b408941679686012c3558a270b12020c5498161875e19bc8f6415f809615ec388820f16e9017659b80a101f601744b48a8f042229da02ec06f00ba020c0ab405d81f601bc025857b0b0a057c107805d150d057e17b819f07f608420aec2f32369028635580a082ab1a040aa415b836a0556149803082a319bc0be827521d613940c68062820703d42c78559040e069a07ac44d08a206348f640e398e60852033c15f17e60292007c50b17fa23a42e68947107e019c15882b309520fe4007407f988a23a403f80670b760b1202dc0291252217c15783a3042203c46d9805a810700a46084053845a1634124805280370ebc338815b0cde3b8407a82c9003636440d3405d8052241c3ab8cc30b0a2b1455e815114dd011e2cc822d0529004e1d783528003012c045804b08ce023c018802500b20234005851702aa043401f80bd01ae1bdc35c811f08d2251403e815d0102000474c80830026170c2e289290a222374622810301c6017405a8889008e05d20aec6730179047e02c8363023e26fc1cd807c82ab012c233802500b2002c05e80d701b219cc5e58d2f007219dc2c78675010208647898f3d0bf614dc2dd8e4e80ab0ebc7d38353199a01541f8415384ee05a41d480a282a300a442f82110d2a3a920a6c483040e2e32001c0030599051e00182ba800300040a840838006020a099c0010265051600182ea80db000c0364143800615ca081c001020504060008100827f000c0a341398006390a01bc003006d016e001805a826f000c396413180060772097c0011e9903ce00080f2825b000c359412b80021af2083c003020d04a60018186824b000c8d841238006333a061c0030185046e00189e6823300046ef4113800634e2087c0012039042e0019026820b000c73140fd80063bba07cc00304e503de001827e81e3000c0b740e58006059a071c003084503760018d92819f000c3f340c78006321a062c003082d02e6001882e815f000c6d840ad8006358a052c0030f29028e001879680f3000403c405980020162050c0011621026e0018b9c812700041cb409180022c22043c0010e1d01fe001877680f7000c369406780061b42032c0030ef10186116806101ba086c11e8bb080c308b413d404b804601260cb901b0016001402586730d6e2bdc58287870d860fac55d8add00922f2c2c78da509c62042025c25d01b20b4c025892b192604a2025c0010006002c35b878701b20b4c582901d045a34042fd827b090204a48d68906809317ec6978fe2808f000c0d882c1068e2202005c00b017a065c000800b006a0164023808f0096022c03785bf0092035a025c1970016022c00080030016119c01280590dee011c01a808f0b7e1ddc490877f122e2fc448e885511e600c404680d7009201f41568db10576005c017801d019a1cfc20b81b704b501260008467007219cc0a84047832e002c23380350062022c001802501ae03640248929008e247448b82d3007e142c0258b7700f9012e4a284690ce647d404040478002000c02c808d13ce4374023808b08d20b4c4a2803f00fa358c2b982bb03cd0126000800300b200a4234808b05a6251401f807d0a16253a023c0030846041c068400b804607cc00586b714be031c0008b091fc22bdc702800100062c242388906801707cc005925c800b0004002400b832e002c011403d8006054a005c0d9000207a400f86b716122c2c0058a790fa2005c01e8f87144900f60008003161225bc4838905188a2fc40b38107139e034409b803c801747ec0008b090eae241c014800b152100f61698adc803f000403784c9062a2514339887f073a28b451781d90b46368200bc00306d617240678186802309242ad400380220006001801700020b9200bc00101ad001e00b8a788003000c0d28001003e000c14c8007007a0204024807d0bd2000c023803e8093000c14c8001039e00c401e8219003e00fc00380350a161e442f4810d00c238dc234403d8cda0002003c00100060192000c003004a000400182f48003000c012801f007e023414c8693007a023c024800703e2251423384690ede19cc000808101b2086474c8463125219dc33a8c2d1f5223a4056839d01c206fc369802109a208ac1fe4049800606940018025007a0364339800101020124231807d011e007c01f82190eda3a644958929195a18fc47481bf0da6007c0868693007e023414c8021005e03ac67b8deb0a2602e41fe809102ba067467880308093) (ReplayFast.packedGroup 6 0x1940994003800619ac00386b70121001e00c800701b100663358002800f000c335800724b9002e000831d04a635c484481f10ce601cc1e88c85012e04bc37f82d0800f065c0038003003219ac0434007800e0064001800b0cd6000c06d80690ead002e001866b0006006400380db0eae241c622810b06ba005c06b40078002000c33580290016001c2cc822d0b56006c05b80d700020c9c0f58194800f03ec35b80071521002e000866b0016007a014c0030cd6009e06b80010dca0fa410f842b09fe09a4262401f87d2035a00cc6730005005e03980008007065c59d80a10066003401181570032005c02e800307462ce200bc0010032005c011831b003e009c0c88385048e389476a8e9d01a600ec4828bf1005208740be4029800201ac18d8125073a08cc4b6826a804f0004011801700320eac5ba822f003e00dc85680270dce12dc01485fb014a24ac0e88c93032500a600081af25ae02cc712835d01b9009e281842d045e131410f826108c236bc010c6230001007e000808902d9006600b89990eae24145f881690045005e29f815700462dd40108019003e18dc00b89050571005e3558016803f07440ed801d1c0a16fc4838905121e05145fe8c4517e21dfc3f080c5029500660118021003200743ab890517e2007a010c0010abe027200fc001063619b4092839d0979006e000859907d9005e5498a7b07460ad45f88b6500ea04e40638016803300042c9852f21860a5a00bc0f10211002e134822480030004005808a801f19cc143400b8002002c0c58042801700040458b3b0003003c335801f001e00040378155012a002c00b804701b1003e0cb801f0056061400f8031002e00040aa80950042012c01a80b308ce006c03782dd004e11a400c800e804f00ac01f850b019e023402c82af005222e4494813100a5008600f802b0002055404a8185000201bc01380168037007c05e4017803619ac00b401b832e007c02c80250dee000403780170062119c00d810d02aa02544a2811f08d1006e00b800100de007c01c815a802f065c00f802b011e016423380bd0e421a8c00b8035003600fc086802119cd006e00f8185003e023c02c8017006a16fc2338721000201bc018801b08d202c41b180f501e617ec8c4401b800201bc00f815502c2025200bc01f002e1ab402b801f007a00c200bc01f000201bc00d8051016100060cb80010cd6005a000c01f011a016406b800b0002119c00b803101b2011c03e8637004a00bc15686b901561a4c169822d0ce600fc040821901d601240a180a5015a054c18487ef105223ac026881b10aa32b405c80c90082150408a4049855a24ac4948cad017223a4096827d19e2144c04d819d03c9005e00f802b030a007c0188467009e00d4024805b017a000402c805f050e0204007802b007e142c0468059055a005c2e680c301fa38e4494891d0b8e1824303815301ca02d2007c01f010201641438463006a00fc285802b0e4219fc31b8031011a00bc059800f019e22e4478892901d2028c19b80f904f21d2c080807b06d60da447588f30291017e00f803108ce013c01a804900b611a401580bd0002006406a4037845e017a00cc037010a017c7b68071024e303400c405f8e060a4202dc03f011a01641578029125201540a180538296030c48e4049803e00ac06a8049003e013c01a802b017a00040188059005e014c1438081030a03340ff853f08ce1c8431b808d00b2016c03e8249055a01fc00b805f01ee217c47088f112520da407380a50212132c269813f0662326442585c703be0b3c07e4053806e014a02fc1e10752048a02dc14d075e081421391ec80a70924042813b02d5012600f804f006a119c015872100620164058846900520844494807d014a028c19085fb073a00bc1f380cd0092029c2dd8287043a09ea027c01f00560354025c01f00be02f201bc7050355008601f80590b7e119c018803708c601b2000c0010cd6007c01580d5003e119c0158721000219fc047803100b2008401f810d0d5a339c02b8037006a00f6336804e806f16fc01b4021803e0004047803100b2008401a85bf005e0074066804908d200f40b0807c807b007c01586ad00b200c404785bf019a0ab40948369002e119c0158721000219fc046803d0df2041c78488b3123a181430183a911e6238c0b2843d111e15141898696807b034406f803d110e24ac47980b90a5614342104049855e0d8c094403d815e051c09b81e68043007c01580510001007e0cb801f004219ac0f4401f807a007c01040438cd6012201ec021009219ac010c0a10d560f2401040278b2603d414b4021966e1264010804b0d56009c53d82ad00c6010c01e8adf00b6014c304860700c2019c70786fb06d2060c06e4063802e018a033c04300960b9c031c05d159d01864e783a9125632b46498cc70a861d5a02dcc5b0085009e24c80210096016c3558043075e316c01e8adf00a617ec3048063030606644838c4501ca009c08d836b159e36ac0308b0c80c7010c24d82e71eda05745678013045a08d4176402783fe0ebc56f89730c6e058c416818f0d86009c5138183027a243c651811501c2018a029c04b00ce2dd41078ace807b126404186ab14f60ab40cb8b1312e6012c010863703fe014c51380cb159e160c066836b1f0e241c482890f188a))) (q (q (ReplayFast.packedGroup 5 0x247448f80b911da0cfc03d4011800a00e406b400f8002022c06c8045000a021c013400d808a0004040400b80060014000800e800b00040458197000200ac0c28001001a00ac23380bd011200d4002803f0a160044040800b00fa0054234803301a900560018721067a399a005c001017a003401580d5005e0224019800b009a012402192d7045e0542008c001005602f400a800c800b02242c980d50016001401e8010802b00dc023805701a90036000808f0056119c010800d0006000439082870102006c23480190029008600080bd041e053a00ec6730cee018402d867504d202fc08e802d00e100560008003006a16fc66a88b3123e0e74476801506a5006e0008009000600d42df8cd51166247c48b88ed17e201ec09b822b067e096416f80fc802b088c03d400980020232001c0590003000c33580008007035c000866b24ba000c00480050029000e92e8001009e000a00ac003003200c4154801a8003065c0508015056e008c24c800b03a22dd402e8003003a003401485bb045e091c020804b04de000406080211cee104442d40298006002c014804100964b5c0314029800610b433880210cde047405d401d80461264005801503a2076c07d801d0b7e01443ab80e3188e241c1ae86e717fa00a4155802080bb008c00180330931005601180150005014659d83030086000c00c8033003637a401d8e0b21d6017a00ac05d00a2005429d4063981a01dc13a404f8032001402740618cee016c33a811d0395005613480bf0096005403840019daa000202fc1e300010176232800080b7094c00040579b920002029c0ef000101462af8000809f070c000404da4c60002016c02d0001012e83980008093403c00040479f0a0002021ce9d000101066f38000807b02a4000403b86f60002019cd33000100c63ed8000805f0c6c000402985b2000200fc2db0001006e16a800080330dc4000401583920002005c1c70001001e0de8000800b0c9c0004003832e000c00281890002000c002801500163b5493181590126099400392d70606071c0548119004219b417d823b07a207b445b8d570341002e002925c800f00040018005002a15a40018005002a198400580d8800b000c00280070cd61aac0768a44800f035c002c0070cd6000c0028120802f00042c7825304020fa2002c00701f619ac06c80011f3e0e7433586e503e219cc00b8453021e0d7435087190146260c002400780060c0c003801916ea00040e38dc91f0a0b5c2168021096e130c0be40199b5a0c3c4d8400796ea000407d80030606008c76a8569038e0d747c280a90cda10b417d8021073a1b9c0928929188a) (ReplayFast.packedGroup 2 0x3114474849f02160d9404d8367016a08ac1a382cf007e00d406c801701ad003e002866b0002022c002802f001e3d940fa803b0032251400e80131f4e34b408e8e0b003d003e007866b0009003e0008469001e00d400a801101150056022800100060024006800b08ce086401f850b067a050c02a80990296)) (q (ReplayFast.packedGroup 1 0x22c06b8001000611a400280450032014c003828d0345000e02280030012002c000800d000a0094007807d08ce086470e83a312520cf44598bff0116) (ReplayFast.packedGroup 0 0x65c002866b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h45 h52 h56 h58 h59 h64 h76 h113 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z4005,Z954,Z954⟩,(R u1 Z1658 1),Z2389⟩,⟨⟨(R u7 Z296 7),Z3620,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1130 7),Z4075,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R u52 Z2553 52)⟩,⟨⟨(R Z525 u76 76),Z3841,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4146,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2042,Z2784⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2238,Z3198⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1003 u116 116),(R (R Z4023 u45 45) u76 76),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1716,Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3675,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1191,(R Z4092 u32 32),Z1191,Z1191⟩,(R u6 Z1915 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z610,Z3878,Z610,Z610⟩,Z1406,Z2130,(R u56 Z2811 56)⟩,⟨⟨(R u65 Z821 65),(R Z3954 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1546,(R Z2271 u76 76),Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3517,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),Z4040,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2450⟩,⟨⟨Z421,Z3724,Z421,Z421⟩,⟨Z1274,Z4110,Z1274,Z1274⟩,(R u70 Z1950 70),(R u52 Z2663 52)⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,Z2171,(R Z2855 u120 120)⟩,⟨⟨Z880,Z3970,Z880,Z880⟩,Z1571,Z2342,Z3306⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3575,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1798,Z2483⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,⟨Z1330,Z4127,Z1330,Z1330⟩,(R u71 Z1994 71),(R u113 Z2739 113)⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,(R (R Z2222 u105 105) u123 123),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z916,(R Z3989 u32 32),Z916,Z916⟩,Z1625,Z2366,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 Z967 52),Z4011,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u113 (R u65 Z1676 65) 113),Z2401⟩,⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1146 71),Z4079,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1874 u5 5) u45 45),(R u113 Z2573 113)⟩,⟨⟨Z533,Z3860,Z533,Z533⟩,⟨Z1379,Z4151,Z1379,Z1379⟩,(R Z2062 u120 120),Z2788⟩,⟨⟨Z746,Z3942,Z746,Z746⟩,Z1522,Z2242,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3469,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1019,(R Z4027 u76 76),Z1019,Z1019⟩,Z1727,Z2427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3701,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1213 u120 120),(R Z4096 u32 32),(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u6 Z1923 6),(R u52 Z2651 52)⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,Z1414,(R Z2141 u58 58),Z2820⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3958,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1552,Z2304,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1768,(R Z2460 u64 64)⟩,⟨⟨Z433,Z3750,Z433,Z433⟩,⟨(R Z1293 u58 58),(R Z4114 u45 45),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),(R u52 Z2667 52)⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1453,Z2185,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z889,Z3976,Z889,Z889⟩,Z1576,Z2348,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3581,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1821,Z2487⟩,⟨⟨Z481,Z3803,Z481,Z481⟩,⟨(R Z1344 u59 59),(R Z4132 u45 45),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2002 71),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z700 7),(R Z3922 u45 45),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2226,(R u57 Z3110 57)⟩,⟨⟨Z926,Z3993,Z926,Z926⟩,Z1633,Z2371,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z4015 u76 76),Z985,Z985⟩,Z1693,Z2411⟩,⟨⟨(R u71 Z310 71),Z3652,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1153 71),Z4083,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z550,Z3864,Z550,Z550⟩,⟨Z1389,Z4156,Z1389,Z1389⟩,(R u57 Z2078 57),(R Z2801 u120 120)⟩,⟨⟨Z781,Z3946,Z781,Z781⟩,Z1528,Z2252,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3488,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,Z4032,Z1032,Z1032⟩,Z1736,Z2432⟩,⟨⟨(R u1 Z373 1),Z3712,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1225 57),(R Z4101 u32 32),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),(R u52 Z2655 52)⟩,⟨⟨(R Z627 u69 69),Z3886,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1424 u76 76),Z2158,Z2843⟩,⟨⟨Z854,(R Z3962 u45 45),Z854,Z854⟩,Z1562,(R (R Z2323 u105 105) u125 125),Z3291⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3563,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,Z2466⟩,⟨⟨Z443,Z3759,Z443,Z443⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u7 Z1973 7),(R Z2721 u49 49)⟩,⟨⟨(R u70 Z668 70),Z3910,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1475 u89 89),(R Z2195 u59 59),(R u57 Z2928 57)⟩,⟨⟨Z896,Z3981,Z896,Z896⟩,Z1584,Z2357,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3593,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1110,Z4066,Z1110,Z1110⟩,Z1840,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z500,Z3827,Z500,Z500⟩,⟨(R Z1348 u59 59),(R Z4137 u45 45),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2011,Z2758⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1508,Z2230,(R u57 Z3123 57)⟩,⟨⟨Z933,(R Z3997 u45 45),Z933,Z933⟩,Z1637,Z2377,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z999 u116 116),(R (R Z4019 u32 32) u76 76),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1704,Z2416⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3660,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,(R Z1901 u69 69),(R u113 Z2632 113)⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,⟨(R Z1400 u32 32),Z4161,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2121,Z2806⟩,⟨⟨(R u1 Z795 1),Z3950,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2260,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1039,Z4036,Z1039,Z1039⟩,Z1744,Z2436⟩,⟨⟨(R u65 Z396 65),Z3718,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1234 57),Z4105,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨(R u6 Z638 6),Z3898,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R (R Z2167 u105 105) u122 122),Z2849⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,Z1566,(R (R Z2328 u105 105) u125 125),Z3297⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3569,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1077 6),Z4053,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,Z2473⟩,⟨⟨Z466,Z3775,Z466,Z466⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4123 u45 45),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1979,Z2729⟩,⟨⟨(R u70 Z676 70),(R Z3914 u32 32),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z3097⟩,⟨⟨Z903,Z3985,Z903,Z903⟩,Z1617,Z2361,Z3323⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3606,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1124 7),Z4070,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1848 u116 116),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z519,Z3835,Z519,Z519⟩,⟨(R (R Z1370 u89 89) u123 123),Z4141,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u56 Z2025 56),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2234,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z945,Z4001,Z945,Z945⟩,(R u1 Z1647 1),Z2381,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z955 52),Z4006,(R u52 Z955 52),(R u52 Z955 52)⟩,(R Z1661 u49 49),Z2390⟩,⟨⟨(R u7 Z297 7),Z3629,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1139 71),Z4076,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1855,(R u52 Z2554 52)⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,⟨Z1375,Z4147,Z1375,Z1375⟩,Z2048,Z2785⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2239,Z3199⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3443,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,(R Z4024 u76 76),Z1004,Z1004⟩,Z1718,Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3684,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1194,(R (R Z4093 u32 32) u45 45),Z1194,Z1194⟩,(R u6 Z1918 6),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z612,Z3879,Z612,Z612⟩,Z1408,Z2135,(R u56 Z2814 56)⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,(R Z2272 u76 76),Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3519,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,(R Z2456 u64 64)⟩,⟨⟨Z424,Z3742,Z424,Z424⟩,⟨Z1275,Z4111,Z1275,Z1275⟩,(R u70 Z1951 70),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R u6 Z648 6),(R Z3903 u76 76),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1442,Z2177,(R Z2856 u120 120)⟩,⟨⟨Z882,Z3973,Z882,Z882⟩,Z1572,Z2343,Z3309⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3577,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1095 70),Z4058,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,Z2484⟩,⟨⟨Z477,Z3787,Z477,Z477⟩,⟨Z1334,Z4129,Z1334,Z1334⟩,(R u71 Z1997 71),(R u113 Z2745 113)⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2223,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z919,(R Z3990 u32 32),Z919,Z919⟩,Z1626,Z2367,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z4012,Z972,Z972⟩,(R u65 Z1679 65),(R Z2404 u45 45)⟩,⟨⟨(R u71 Z303 71),Z3642,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1148 71),Z4080,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,(R u113 Z2574 113)⟩,⟨⟨Z534,Z3861,Z534,Z534⟩,⟨Z1383,Z4152,Z1383,Z1383⟩,(R u57 Z2067 57),Z2796⟩,⟨⟨Z752,(R Z3943 u76 76),Z752,Z752⟩,Z1523,Z2243,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3470,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1022,(R Z4029 u76 76),Z1022,Z1022⟩,Z1730,Z2429⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3707,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1214 u120 120),(R Z4097 u32 32),(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u6 Z1924 6),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,Z1416,(R Z2143 u58 58),Z2821⟩,⟨⟨Z845,Z3959,Z845,Z845⟩,Z1553,Z2306,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3545,Z163,Z163⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,(R Z2461 u64 64)⟩,⟨⟨Z434,Z3754,Z434,Z434⟩,⟨(R Z1294 u58 58),Z4115,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1454,(R Z2191 u59 59),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z892,Z3977,Z892,Z892⟩,Z1578,(R Z2351 u45 45),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3582,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z4063,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z484,Z3805,Z484,Z484⟩,⟨(R Z1345 u59 59),(R Z4133 u45 45),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2003 71),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z701 7),Z3923,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2227,(R u57 Z3112 57)⟩,⟨⟨Z928,Z3994,Z928,Z928⟩,Z1634,Z2372,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z4016 u76 76),Z989,Z989⟩,Z1695,Z2412⟩,⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1155 71),Z4084,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,Z2594⟩,⟨⟨Z551,Z3866,Z551,Z551⟩,⟨Z1390,Z4157,Z1390,Z1390⟩,(R u57 Z2080 57),(R Z2802 u120 120)⟩,⟨⟨(R Z786 u76 76),Z3947,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1529,Z2254,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3489,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,Z4033,Z1034,Z1034⟩,Z1741,Z2433⟩,⟨⟨(R u1 Z377 1),Z3713,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1226 57),Z4102,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),(R u52 Z2656 52)⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u76 76),Z2161,Z2845⟩,⟨⟨Z856,Z3963,Z856,Z856⟩,Z1563,(R (R Z2325 u105 105) u125 125),Z3293⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3564,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1071 6),(R Z4050 u32 32),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1778,Z2467⟩,⟨⟨Z453,Z3760,Z453,Z453⟩,⟨(R (R Z1317 u89 89) u122 122),Z4120,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1976 7),(R Z2722 u49 49)⟩,⟨⟨(R u70 Z670 70),Z3911,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),Z2201,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z897,Z3982,Z897,Z897⟩,Z1585,Z2358,Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3595,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1118 7),Z4067,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1843,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨Z1353,(R Z4138 u45 45),Z1353,Z1353⟩,Z2016,Z2761⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,Z2231,Z3158⟩,⟨⟨Z935,(R Z3998 u45 45),Z935,Z935⟩,Z1638,Z2378,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1000 u116 116),(R Z4020 u76 76),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1707,Z2418⟩,⟨⟨Z315,Z3661,Z315,Z315⟩,⟨(R u56 Z1176 56),Z4089,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1905,(R u113 Z2633 113)⟩,⟨⟨Z583,Z3875,Z583,Z583⟩,⟨Z1402,Z4165,Z1402,Z1402⟩,Z2122,(R u56 Z2807 56)⟩,⟨⟨(R u1 Z798 1),Z3951,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,Z2261,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,Z1746,Z2437⟩,⟨⟨(R u65 Z399 65),Z3719,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1235 57),Z4106,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨(R u6 Z641 6),Z3899,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R (R Z2168 u105 105) u122 122),Z2850⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1567,Z2329,Z3300⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3570,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),(R Z4054 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,Z2475⟩,⟨⟨(R Z468 u76 76),Z3776,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1321 u122 122),Z4124,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),(R u113 Z2733 113)⟩,⟨⟨(R u70 Z677 70),Z3915,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z907,Z3986,Z907,Z907⟩,Z1619,Z2362,Z3324⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3610,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1126 7),Z4071,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1849 u116 116),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R Z521 u76 76),Z3837,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4142,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u56 Z2028 56),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2235,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z947,Z4002,Z947,Z947⟩,(R u1 Z1649 1),Z2382,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z964 52),Z4009,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u65 Z1670 65),Z2392⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3632,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1142 71),(R Z4077 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1858,(R u52 Z2557 52)⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,⟨Z1377,Z4148,Z1377,Z1377⟩,(R Z2060 u120 120),Z2786⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,Z1519,Z2240,Z3200⟩⟩,⟨⟨⟨Z35,Z3445,Z35,Z35⟩,⟨Z1009,(R Z4025 u76 76),Z1009,Z1009⟩,Z1721,Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3696,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1200,(R Z4094 u32 32),Z1200,Z1200⟩,(R u6 Z1920 6),(R u52 Z2649 52)⟩,⟨⟨Z613,Z3880,Z613,Z613⟩,Z1410,(R Z2138 u58 58),(R u56 Z2815 56)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3956,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1549,(R Z2274 u76 76),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3521,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1055 u69 69),Z4042,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1760,(R Z2458 u64 64)⟩,⟨⟨Z425,Z3746,Z425,Z425⟩,⟨(R Z1291 u58 58),Z4112,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u6 Z650 6),(R Z3904 u76 76),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,Z2181,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z884,Z3974,Z884,Z884⟩,Z1573,Z2345,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3578,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u52 Z1811 52),Z2485⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,⟨Z1336,Z4130,Z1336,Z1336⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3920,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2224,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z921,Z3991,Z921,Z921⟩,Z1628,Z2368,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z4013,Z980,Z980⟩,(R u113 (R u65 Z1682 65) 113),Z2409⟩,⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1150 71),(R Z4081 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,(R u113 Z2577 113)⟩,⟨⟨Z537,Z3862,Z537,Z537⟩,⟨Z1384,Z4153,Z1384,Z1384⟩,(R u57 Z2072 57),Z2797⟩,⟨⟨(R Z760 u32 32),(R Z3944 u76 76),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1525,Z2250,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3472,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4030 u76 76),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2430⟩,⟨⟨Z368,Z3708,Z368,Z368⟩,⟨(R u57 Z1220 57),(R Z4099 u32 32),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1925 6),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z622,Z3884,Z622,Z622⟩,Z1419,Z2154,Z2823⟩,⟨⟨Z847,Z3960,Z847,Z847⟩,(R Z1555 u32 32),Z2311,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z164,Z3546,Z164,Z164⟩,⟨(R u6 Z1065 6),Z4047,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1774,Z2462⟩,⟨⟨Z437,Z3756,Z437,Z437⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),Z2704⟩,⟨⟨(R u70 Z664 70),Z3908,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2193 u59 59),(R u57 Z2924 57)⟩,⟨⟨Z894,(R Z3979 u76 76),Z894,Z894⟩,Z1579,(R Z2353 u45 45),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3589,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),(R Z4064 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1829,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z495,Z3806,Z495,Z495⟩,⟨(R Z1346 u59 59),(R Z4134 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2004 71),(R u56 Z2756 56)⟩,⟨⟨(R u7 Z703 7),Z3924,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1502 u32 32),Z2228,(R u57 Z3116 57)⟩,⟨⟨Z929,Z3995,Z929,Z929⟩,Z1635,Z2374,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,(R Z4017 u76 76),Z991,Z991⟩,Z1698,Z2414⟩,⟨⟨(R u71 Z312 71),Z3654,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1156 71),Z4085,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,(R u52 Z2601 52)⟩,⟨⟨Z552,Z3868,Z552,Z552⟩,⟨Z1391,Z4159,Z1391,Z1391⟩,(R Z2086 u45 45),(R Z2803 u120 120)⟩,⟨⟨(R Z787 u76 76),Z3948,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1530,Z2255,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4034,Z1035,Z1035⟩,Z1742,Z2434⟩,⟨⟨(R u1 Z379 1),Z3715,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1229 57),Z4103,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1940 70),(R u52 Z2657 52)⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,Z1428,(R (R Z2164 u105 105) u122 122),Z2846⟩,⟨⟨Z860,Z3964,Z860,Z860⟩,Z1564,(R Z2326 u125 125),Z3294⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3566,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,Z2468⟩,⟨⟨Z454,Z3762,Z454,Z454⟩,⟨(R (R Z1318 u89 89) u122 122),Z4121,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1977 7),(R Z2725 u49 49)⟩,⟨⟨(R u70 Z673 70),Z3912,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),Z2203,Z3052⟩,⟨⟨Z898,Z3983,Z898,Z898⟩,Z1586,Z2359,Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3596,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1120 7),(R Z4068 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1846 u116 116),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z513,Z3830,Z513,Z513⟩,⟨Z1354,(R Z4139 u45 45),Z1354,Z1354⟩,(R u56 Z2019 56),Z2762⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2232,Z3178⟩,⟨⟨Z939,Z3999,Z939,Z939⟩,Z1639,Z2379,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3437,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1001 u116 116),(R Z4021 u76 76),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1710,Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3663,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1184 u32 32),(R Z4090 u32 32),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1912 6),(R u113 Z2636 113)⟩,⟨⟨(R Z601 u5 5),Z3876,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1403,Z4166,Z1403,Z1403⟩,Z2124,(R u56 Z2808 56)⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2263,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z4038,Z1045,Z1045⟩,Z1747,Z2439⟩,⟨⟨(R u65 Z405 65),Z3721,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1269,Z4107,Z1269,Z1269⟩,(R u70 Z1947 70),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z642 6),Z3900,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1433,(R Z2169 u122 122),(R Z2853 u120 120)⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,Z1569,Z2340,Z3302⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3572,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z4055,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,Z2477⟩,⟨⟨(R Z469 u76 76),Z3778,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u70 Z679 70),Z3916,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R (R Z2220 u105 105) u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z909,Z3987,Z909,Z909⟩,Z1620,Z2363,Z3325⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3611,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1127 7),Z4072,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1850 u116 116),(R u113 Z2537 113)⟩,⟨⟨(R Z522 u76 76),Z3839,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4144,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2033,Z2770⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2236,(R Z3183 u58 58)⟩,⟨⟨Z950,Z4003,Z950,Z950⟩,(R u1 Z1653 1),Z2387,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z966 52),Z4010,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1144 71),Z4078,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1864,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z531,Z3859,Z531,Z531⟩,⟨Z1378,Z4150,Z1378,Z1378⟩,(R Z2061 u120 120),Z2787⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,Z1520,Z2241,Z3204⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3446,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1013,(R Z4026 u76 76),Z1013,Z1013⟩,Z1722,Z2425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3697,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1212 u120 120),(R Z4095 u32 32),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1921 6),(R u52 Z2650 52)⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,Z1412,(R Z2140 u58 58),Z2817⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3957,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1550,(R Z2275 u76 76),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨(R Z1056 u69 69),Z4043,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1763,(R Z2459 u64 64)⟩,⟨⟨Z431,Z3749,Z431,Z431⟩,⟨(R Z1292 u58 58),Z4113,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u6 Z651 6),Z3905,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,Z2183,(R u56 Z2862 56)⟩,⟨⟨Z886,Z3975,Z886,Z886⟩,Z1575,Z2346,Z3313⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3579,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1812,Z2486⟩,⟨⟨Z480,Z3801,Z480,Z480⟩,⟨Z1339,Z4131,Z1339,Z1339⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨(R u7 Z697 7),(R Z3921 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2225,(R u57 Z3106 57)⟩,⟨⟨Z925,Z3992,Z925,Z925⟩,Z1629,Z2369,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z983,Z4014,Z983,Z983⟩,(R u113 (R u65 Z1685 65) 113),Z2410⟩,⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1152 71),Z4082,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2586⟩,⟨⟨Z549,Z3863,Z549,Z549⟩,⟨Z1385,Z4155,Z1385,Z1385⟩,(R u57 Z2074 57),(R Z2800 u120 120)⟩,⟨⟨(R Z763 u32 32),Z3945,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1526,Z2251,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3483,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1027 u5 5),(R Z4031 u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,Z2431⟩,⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1223 57),(R Z4100 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1926,(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z625,Z3885,Z625,Z625⟩,(R Z1422 u76 76),Z2156,Z2824⟩,⟨⟨Z849,(R Z3961 u45 45),Z849,Z849⟩,Z1561,Z2317,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3547,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u6 Z1067 6),Z4048,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,Z2464⟩,⟨⟨Z440,Z3758,Z440,Z440⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R u7 Z1971 7),Z2710⟩,⟨⟨(R u70 Z667 70),Z3909,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R Z2194 u59 59),(R u57 Z2925 57)⟩,⟨⟨Z895,(R Z3980 u76 76),Z895,Z895⟩,Z1581,Z2356,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3591,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,Z4065,Z1105,Z1105⟩,Z1834,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z496,Z3823,Z496,Z496⟩,⟨(R Z1347 u59 59),(R Z4135 u45 45),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2005,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z704 7),Z3925,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1505 u32 32),Z2229,(R u57 Z3118 57)⟩,⟨⟨Z931,Z3996,Z931,Z931⟩,Z1636,Z2376,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R Z4018 u76 76),Z998,Z998⟩,Z1701,Z2415⟩,⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1158,Z4087,Z1158,Z1158⟩,(R Z1900 u69 69),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z553,Z3873,Z553,Z553⟩,⟨Z1395,Z4160,Z1395,Z1395⟩,Z2117,(R Z2805 u120 120)⟩,⟨⟨Z792,Z3949,Z792,Z792⟩,Z1531,Z2257,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3495,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1037,(R Z4035 u32 32),Z1037,Z1037⟩,Z1743,Z2435⟩,⟨⟨(R u1 Z386 1),Z3716,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1232 57),(R Z4104 u45 45),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1429,(R (R Z2166 u105 105) u122 122),Z2847⟩,⟨⟨Z863,Z3965,Z863,Z863⟩,Z1565,(R (R Z2327 u105 105) u125 125),Z3296⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3568,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,Z2469⟩,⟨⟨Z457,Z3763,Z457,Z457⟩,⟨(R (R Z1319 u89 89) u122 122),Z4122,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1978 7),(R Z2726 u49 49)⟩,⟨⟨(R u70 Z674 70),(R Z3913 u32 32),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2214,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z900,Z3984,Z900,Z900⟩,Z1614,Z2360,Z3321⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3602,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1122 7),Z4069,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1847,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z516,Z3833,Z516,Z516⟩,⟨Z1365,Z4140,Z1365,Z1365⟩,Z2022,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2233,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z942,Z4000,Z942,Z942⟩,(R u1 Z1644 1),Z2380,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3439,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1002 u116 116),(R Z4022 u76 76),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1715,Z2420⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3670,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1190,(R Z4091 u32 32),Z1190,Z1190⟩,(R u6 Z1914 6),Z2639⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3877,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1405,Z4167,Z1405,Z1405⟩,Z2126,(R u56 Z2810 56)⟩,⟨⟨(R Z814 u49 49),(R Z3953 u32 32),(R Z814 u49 49),(R Z814 u49 49)⟩,Z1545,Z2266,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,(R Z4039 u45 45),Z1048,Z1048⟩,Z1748,Z2444⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3722,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1272,Z4108,Z1272,Z1272⟩,(R u70 Z1949 70),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1439,Z2170,(R Z2854 u120 120)⟩,⟨⟨Z876,Z3969,Z876,Z876⟩,Z1570,Z2341,Z3303⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3574,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1091 70),Z4056,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,Z2482⟩,⟨⟨(R Z473 u76 76),Z3780,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1328,Z4126,Z1328,Z1328⟩,(R u71 Z1993 71),(R u113 Z2738 113)⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z913,Z3988,Z913,Z913⟩,Z1622,Z2365,Z3327⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1851 u116 116),Z2541⟩,⟨⟨(R Z524 u76 76),Z3840,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1373 u123 123),Z4145,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2038,Z2771⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2237,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z951,Z4004,Z951,Z951⟩,(R u1 Z1655 1),Z2388,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
