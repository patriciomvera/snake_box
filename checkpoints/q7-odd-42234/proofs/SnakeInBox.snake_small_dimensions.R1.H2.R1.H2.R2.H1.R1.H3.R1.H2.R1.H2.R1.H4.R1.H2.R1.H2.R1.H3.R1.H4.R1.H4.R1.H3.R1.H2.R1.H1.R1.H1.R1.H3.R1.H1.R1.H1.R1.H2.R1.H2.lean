import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2476769 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057823917) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 3318163) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638710399019) (lf 14227767368) (lf 34638710399019) (lf 34638710399019)) (lf 6107586579)) (node (node (lf 1695889) (lf 16175177961) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 3539327) (lf 128104984289417) (lf 128104984289417)) (lf 35738356244511) (lf 120960977551514)) (node (node (lf 118209782161559) (lf 3178761) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 15301927012) (lf 16040468655) (lf 16040468655)) (lf 13624713411) (lf 1585318752055590944)) (node (node (lf 12684861589) (lf 3522869) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666835947558) (lf 100066832859176) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 981897982156300482) (lf 66528037642281))) (node (node (node (lf 1089541) (lf 62129856897103) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3211625) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911211163) (lf 136353669906516) (lf 105015911211163) (lf 105015911211163)) (lf 5839052823)) (node (node (lf 1204243) (lf 1711436585126035516) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 12482723845) (lf 102816082665643) (lf 102816082665643)) (lf 96114251522628260181950494) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 3227925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 11275477032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 117111747289283) (lf 1603338648727093284)) (node (node (lf 10805829787) (lf 3211583) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813353) (lf 105565196386356) (lf 31339772813353) (lf 31339772813353)) (lf 14027432133) (lf 1117024664621465768))) (node (node (node (lf 1368199) (lf 132507192090831) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 3482023) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (lf 696393)) (node (node (lf 29139004465171) (lf 17114587327) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009387) (lf 15704563818) (lf 4094009387) (lf 4094009387)) (lf 140200551833759) (lf 6376087631)) (node (node (lf 10404368998033204142098) (lf 3277089) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827497287824) (lf 14630920282) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 98531217785703672605851654) (lf 1612349146718330918)) (node (node (lf 4362346527) (lf 3342661) (lf 4362346527) (lf 4362346527)) (node (lf 66524816023593) (lf 117659958689846) (lf 66524816023593) (lf 66524816023593)) (lf 7449862223) (lf 15772246187))) (node (node (node (lf 1417361) (lf 9372026984762097385646) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 3539321) (lf 57727649128485) (lf 57727649128485)) (node (lf 139100906021021) (lf 139653681234026) (lf 139100906021021) (lf 139100906021021)) (lf 51133398212635)) (node (node (lf 6641530511650192507012) (lf 139654621692096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906349229) (lf 12080021511) (lf 15906349229) (lf 15906349229)) (lf 12953575609) (lf 140202699612319)) (node (node (lf 4093878299) (lf 3522857) (lf 4093878299) (lf 4093878299)) (node (lf 31339638464533) (lf 98966247473176) (lf 31339638464533) (lf 31339638464533)) (lf 7047028745) (lf 66527500755045)) (node (node (lf 3422871587) (lf 3162451) (lf 3422871587) (lf 3422871587)) (node (lf 106115288703145) (lf 128655343566906) (lf 106115288703145) (lf 106115288703145)) (lf 5436448841) (lf 68727060930605)))) (node (node (node (node (lf 548871) (lf 139104127590573) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 3514795) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576115755) (lf 15435874376) (lf 34638576115755) (lf 34638576115755)) (lf 51132995624981)) (node (node (lf 1433759) (lf 8892402629997261095088) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 139269) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823350956087) (lf 6241869901)) (node (node (lf 6715326495144419672198) (lf 3244301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 15704580202) (lf 12819226791) (lf 12819226791)) (lf 1663171) (lf 1876131)) (node (node (lf 1302559) (lf 3473719) (lf 1302559) (lf 1302559)) (node (lf 11437260579116744491030) (lf 116559507521576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448843) (lf 136904835916005))) (node (node (node (lf 565253) (lf 69826438324327) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 3457387) (lf 30239724216359) (lf 30239724216359)) (node (lf 103366643761306) (lf 125358687682646) (lf 103366643761306) (lf 103366643761306)) (lf 14899929286)) (node (node (lf 5570207763) (lf 16980353213) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 589829) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117051) (lf 121510733455517)) (node (node (lf 828750302635278472) (lf 3211543) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318524526761) (lf 12215001142) (lf 97318524526761) (lf 97318524526761)) (lf 1026932878448541828) (lf 15638241477)) (node (node (lf 10671579287) (lf 3375425) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558553) (lf 119858847760436) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 59930564976683))) (node (node (node (lf 6198790635083801870468) (lf 132507192058031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 3391859) (lf 127005875298467) (lf 127005875298467)) (node (lf 68723570810909) (lf 131956697071716) (lf 68723570810909) (lf 68723570810909)) (lf 5704851481)) (node (node (lf 46732801187861) (lf 17114833137) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 16644087928) (lf 7315267629) (lf 7315267629)) (lf 9371810785588751483038) (lf 8523604047)) (node (node (lf 120409073885339) (lf 3424547) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187619) (lf 15436226662) (lf 3557187619) (lf 3557187619)) (lf 963883583311200390) (lf 1612349146650951718)) (node (node (lf 4362346521) (lf 3408201) (lf 4362346521) (lf 4362346521)) (node (lf 94300641405253634983526424) (lf 128655075131446) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 13893198023) (lf 68727060930667))) (node (node (node (lf 1679533) (lf 62129856913489) (lf 1679533) (lf 1679533)) (node (lf 89464347790445215167578120) (lf 3391869) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 139101174472877) (lf 138555109113976) (lf 139101174472877) (lf 139101174472877)) (lf 12765570287955625001034)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 12482723847) (lf 3288719399) (lf 3288719399)) (lf 12953559217) (lf 1004422578034032798)) (node (node (lf 6241394717) (lf 3260715) (lf 6241394717) (lf 6241394717)) (node (lf 11363464594523139899412) (lf 10201137176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979623499) (lf 62129454243913)) (node (node (lf 11476967587) (lf 3375445) (lf 11476967587) (lf 11476967587)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (lf 101553901283135817486237712) (lf 110016824881924623630434348)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298226494919463764140) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3424613) (lf 99517413499043) (lf 99517413499043)) (node (lf 11584834534455804051498) (lf 16912449608) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253)) (node (node (lf 139273) (lf 206716307046456) (lf 139273) (lf 139273)) (node (lf 32438613270563) (lf 10200743941) (lf 32438613270563) (lf 32438613270563)) (lf 34638576148511) (lf 68725718605901)) (node (node (lf 1253401) (lf 3162383) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 16644104312) (lf 1450033) (lf 1450033)) (lf 55530505150531) (lf 1925315)) (node (node (lf 6375612447) (lf 3359035) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 126455112319016) (lf 105015642742935) (lf 105015642742935)) (lf 6241755205) (lf 136904835915945))) (node (node (node (lf 1613957) (lf 69826438324271) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 3162479) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (lf 122060220711062)) (node (node (lf 5570256915) (lf 210015244632158) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 14362001413) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200686117039) (lf 139103053717661)) (node (node (lf 32437673631771) (lf 3195163) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 12886089792) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 15369543845)) (node (node (lf 14966579351) (lf 3506497) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136281) (lf 131953475846196) (lf 66524279136281) (lf 66524279136281)) (lf 5436465223) (lf 13355938164705535279146))) (node (node (node (lf 368657) (lf 140203773485263) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 3539315) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557187765) (lf 128658296356966) (lf 106115557187765) (lf 106115557187765)) (lf 991257)) (node (node (lf 117108257235091) (lf 17114734785) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 17046741118) (lf 11879686315) (lf 11879686315)) (lf 35738356228145) (lf 52232909938719)) (node (node (lf 120409073868947) (lf 3309861) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405331) (lf 16107315312) (lf 3691405331) (lf 3691405331)) (lf 4899528773) (lf 131407277777095)) (node (node (lf 725166411895472272) (lf 3244363) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 101717107974297) (lf 139650191573046) (lf 101717107974297) (lf 101717107974297)) (lf 16040714439) (lf 59930565189709))) (node (node (node (lf 647185) (lf 13577312605488510992432) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 3506557) (lf 92919941079177) (lf 92919941079177)) (lf 7084401006900703232156) (lf 12765570287405265141786)) (node (node (lf 47832446984211) (lf 3293443) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 589831) (lf 4228243499) (lf 4228243499)) (lf 4765294659) (lf 778333)) (node (node (lf 85837127663781805736280084) (lf 3211569) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103366442524836) (lf 125354526933016) (lf 103366442524836) (lf 103366442524836)) (lf 12175328513094859710530) (lf 57731273269289)) (node (node (lf 1400995) (lf 3277145) (lf 1400995) (lf 1400995)) (node (lf 136902151184537) (lf 119859653066816) (lf 136902151184537) (lf 136902151184537)) (lf 5839167571) (lf 132507057873069)))) (node (node (node (node (lf 1335443) (lf 69826572574827) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3408231) (lf 125906229469349) (lf 125906229469349)) (node (lf 11584834533905444192282) (lf 125358553464916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 120960574849172)) (node (node (lf 1187977) (lf 208915598770268) (lf 1187977) (lf 1187977)) (node (lf 58827831861283) (lf 12080021509) (lf 58827831861283) (lf 58827831861283)) (lf 69823216672815) (lf 6241820701)) (node (node (lf 3825410069) (lf 3293455) (lf 3825410069) (lf 3825410069)) (node (lf 35737416605737) (lf 17046757502) (lf 35737416605737) (lf 35737416605737)) (lf 55531042086981) (lf 59930430971973)) (node (node (lf 4228112407) (lf 3178813) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552431766) (lf 138549740404776) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 136905372803241))) (node (node (node (lf 319495) (lf 110621361578709332567638062) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 3375473) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570860077) (lf 126458467762266) (lf 68723570860077) (lf 68723570860077)) (lf 991319)) (node (node (lf 84672462880915) (lf 1720444884026638398) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064422562) (lf 15301910628) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200551866551) (lf 1135028616763637916)) (node (node (lf 32437673615379) (lf 3490077) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607913) (lf 14228267092) (lf 132504104607913) (lf 132504104607913)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 35736342749213) (lf 3490115) (lf 35736342749213) (lf 35736342749213)) (node (lf 31339638497305) (lf 102266795671606) (lf 31339638497305) (lf 31339638497305)) (lf 6375989323) (lf 15906726059))) (node (node (node (lf 630813) (lf 9372026984762366017742) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 3424633) (lf 22542605918217) (lf 22542605918217)) (node (lf 103916399665325) (lf 139653412798566) (lf 103916399665325) (lf 103916399665325)) (lf 52233044189259)) (node (node (lf 99516339658901) (lf 16712081601) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 11806208975238779502624) (lf 122610245099727)) (node (node (lf 981886983818403986) (lf 3375401) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482805) (lf 16912621692) (lf 1482805) (lf 1482805)) (lf 5436416069) (lf 131407143297191)) (node (node (lf 2617548835) (lf 3490125) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184567) (lf 117660227125306) (lf 136902151184567) (lf 136902151184567)) (lf 5436465229) (lf 68727060930661))) (node (node (node (lf 647215) (lf 13577312604388730732592) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 3408255) (lf 128104447402121) (lf 128104447402121)) (lf 9298023808193998979228) (lf 122060556427466)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 14362001415) (lf 7449600047) (lf 7449600047)) (lf 5570617411) (lf 778273)) (node (node (lf 14832345243) (lf 3375413) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163456660) (lf 136349643374616) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 66527500738633)) (node (node (lf 55528088969251) (lf 3440987) (lf 55528088969251) (lf 55528088969251)) (node (lf 9150449853405433495704) (lf 131954281152576) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6107619411) (lf 139104127639757))))) (node (node (node (node (node (lf 286725) (lf 139104396091597) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 3375457) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064487979) (lf 14362001480) (lf 33539064487979) (lf 33539064487979)) (lf 102157552558725185994768402)) (node (node (lf 1302663) (lf 16175177905) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 57349) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956091) (lf 122060489179290)) (node (node (lf 118208171532435) (lf 3227913) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 15435874311) (lf 11745452199) (lf 11745452199)) (lf 1614019) (lf 1892581)) (node (node (lf 14832345237) (lf 3359031) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835947542) (lf 102265856147496) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053955576194228418) (lf 62129453998121))) (node (node (node (lf 73733) (lf 62129856897071) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3359083) (lf 1368103) (lf 1368103)) (node (lf 104466222637226) (lf 138552693194836) (lf 104466222637226) (lf 104466222637226)) (lf 52232641470535)) (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 12483338298) (lf 129204361732267) (lf 129204361732267)) (lf 106115691405495) (lf 105181121517887267174711324)) (node (node (lf 720660063086346376) (lf 3277077) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91882494582086001678942224) (lf 12080021521) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 125908377182403) (lf 1603340847750348836)) (node (node (lf 10805829783) (lf 3277119) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813337) (lf 12080185396) (lf 31339772813337) (lf 31339772813337)) (lf 14832771277) (lf 1925227))) (node (node (node (lf 1630343) (lf 132507192090799) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 3506545) (lf 127005338443943) (lf 127005338443943)) (node (lf 68723839311917) (lf 139652607492186) (lf 68723839311917) (lf 68723839311917)) (lf 991317)) (node (node (lf 46732801122323) (lf 140203773386943) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 16107044869) (lf 7315234859) (lf 7315234859)) (lf 7084410014100092207262) (lf 8523604059)) (node (node (lf 120407194837147) (lf 3293473) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827363070096) (lf 15301640209) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 118211393151171) (lf 13208364209916567142438)) (node (node (lf 35736342732825) (lf 3211591) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023577) (lf 119858981978166) (lf 66524816023577) (lf 66524816023577)) (lf 14027448523) (lf 1071986469458493610))) (node (node (node (lf 1679505) (lf 1974385) (lf 1679505) (lf 1679505)) (node (lf 57728185999397) (lf 3187075) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115557138605) (lf 136355548954736) (lf 106115557138605) (lf 106115557138605)) (lf 52232909905995)) (node (node (lf 7822122132367603810436) (lf 138555110064320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707709976289488486564) (lf 12080701492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12953575601) (lf 140202699579599)) (node (node (lf 6241361947) (lf 3162411) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608782372) (lf 100065759117336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 99135754491495030974873608) (lf 57731273498697)) (node (node (lf 3422904355) (lf 3227987) (lf 3422904355) (lf 3422904355)) (node (lf 106115288703129) (lf 131953878499386) (lf 106115288703129) (lf 106115288703129)) (lf 62127843418185) (lf 68726792429645)))) (node (node (node (node (lf 286739) (lf 9298240007368016167116) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 3539297) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576115739) (lf 15704342600) (lf 34638576115739) (lf 34638576115739)) (lf 46734814781461)) (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 1187845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823350956079) (lf 8389369947)) (node (node (lf 7895918115861830975622) (lf 3260685) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 16107044871) (lf 16040452263) (lf 16040452263)) (lf 1613893) (lf 1925351)) (node (node (lf 2214846491) (lf 3522871) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091751) (lf 117659019165736) (lf 105015777091751) (lf 105015777091751)) (lf 5167996997) (lf 128108608659625))) (node (node (node (lf 1122437) (lf 61030076833871) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 3195245) (lf 56628003282983) (lf 56628003282983)) (node (lf 104466155389082) (lf 126458199326806) (lf 104466155389082) (lf 104466155389082)) (lf 14899929238)) (node (node (lf 1812127763) (lf 139104060407996) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 1089608) (lf 102816082649251) (lf 102816082649251)) (lf 106115691372719) (lf 139103053766861)) (node (node (lf 828750302635262088) (lf 3227927) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751783085) (lf 12482723857) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276495052932) (lf 15638241445)) (node (node (lf 12819095707) (lf 3408193) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023607) (lf 125356405981236) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 61030076604459))) (node (node (node (lf 684626317392527492) (lf 140203907735759) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875364007) (lf 3424627) (lf 127005875364007) (lf 127005875364007)) (node (lf 95507501207548606221221916) (lf 136354743648356) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8120868889)) (node (node (lf 83418980732527781374738436) (lf 17114833089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 16912449541) (lf 4094009381) (lf 4094009381)) (lf 9371810785588483047582) (lf 8523603999)) (node (node (lf 102815008776339) (lf 3178789) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557187603) (lf 15704342545) (lf 3557187603) (lf 3557187603)) (lf 1035941177349128326) (lf 16040927463)) (node (node (lf 87045020344130017658339344) (lf 3424585) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94300641436780481642561560) (lf 131953610063926) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 14966972619) (lf 62129722712141))) (node (node (node (lf 918828892453732484) (lf 62129856913457) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826474012186542088) (lf 3416479) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 139101174472861) (lf 139654620758136) (lf 139101174472861) (lf 139101174472861)) (lf 12765570287955625000986)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 12483354682) (lf 4228259887) (lf 4228259887)) (lf 12953559201) (lf 1144036915530088606)) (node (node (lf 4093878293) (lf 3309867) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608667668) (lf 116558433779736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 62129454243881)) (node (node (lf 1351843) (lf 3424597) (lf 1351843) (lf 1351843)) (node (lf 136901614280857) (lf 12885491776) (lf 136901614280857) (lf 136901614280857)) (lf 114912791199888) (lf 132507057873125)))) (node (node (node (node (lf 1204359) (lf 9298240007367613317292) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3457381) (lf 125906229436579) (lf 125906229436579)) (node (lf 11584834534455804051482) (lf 17046683720) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14765695172)) (node (node (lf 270353) (lf 16712016057) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 10201636888) (lf 58827831877675) (lf 58827831877675)) (lf 69823216705591) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 3211535) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 16912449543) (lf 35737416622121) (lf 35737416622121)) (lf 55531042021443) (lf 1925283)) (node (node (lf 2080595991) (lf 3391803) (lf 2080595991) (lf 2080595991)) (node (lf 104465954168998) (lf 128654135607336) (lf 104465954168998) (lf 104465954168998)) (lf 7315497029) (lf 136905372803301))) (node (node (node (lf 1105927) (lf 69826438291535) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 3211631) (lf 56628540203047) (lf 56628540203047)) (node (lf 33539064504365) (lf 138552827412566) (lf 33539064504365) (lf 33539064504365)) (lf 712789)) (node (node (lf 10134659219) (lf 210015244632126) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 14362386518) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200686117023) (lf 1135028616763703500)) (node (node (lf 50029859676187) (lf 3244315) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751766697) (lf 589841) (lf 106114751766697) (lf 106114751766697)) (lf 43435608825923) (lf 130307766132933)) (node (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (node (lf 35737953542185) (lf 136351522422836) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 1630362445917274154))) (node (node (node (lf 630801) (lf 140203773485231) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3252619) (lf 1384489) (lf 1384489)) (node (lf 106115557187757) (lf 131956831289446) (lf 106115557187757) (lf 106115557187757)) (lf 8120770585)) (node (node (lf 99516339626131) (lf 16980582641) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 139271) (lf 11611234469) (lf 11611234469)) (lf 35738356162593) (lf 69825364451407)) (node (node (lf 837756402579759250) (lf 3162407) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840803) (lf 16643981329) (lf 3959840803) (lf 3959840803)) (lf 40136939708425) (lf 16040911047)) (node (node (lf 864779649745649808) (lf 3293515) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614297269) (lf 105565599039546) (lf 136901614297269) (lf 136901614297269)) (lf 16040845519) (lf 59930565189677))) (node (node (node (lf 253959) (lf 111225344864161882050265136) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 3539325) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401697964) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 3326211) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 1105992) (lf 7449468971) (lf 7449468971)) (lf 5033730115) (lf 6376104017)) (node (node (lf 10805813403) (lf 3244337) (lf 10805813403) (lf 10805813403)) (node (lf 103366442524820) (lf 126454038577176) (lf 103366442524820) (lf 103366442524820)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 1351717) (lf 3342681) (lf 1351717) (lf 1351717)) (node (lf 136901614182553) (lf 125357211287616) (lf 136901614182553) (lf 136901614182553)) (lf 6107603027) (lf 139104127639781)))) (node (node (node (node (lf 1597587) (lf 62129856929871) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 3424615) (lf 125906229502117) (lf 125906229502117)) (node (lf 105016045559979) (lf 126458065109076) (lf 105016045559979) (lf 105016045559979)) (lf 120960574849172)) (node (node (lf 1319057) (lf 208915598770236) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 12080685108) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823216672799) (lf 8389369933)) (node (node (lf 84626873552489231146975240) (lf 3326223) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62125695672361) (lf 10200743953) (lf 62125695672361) (lf 62125695672361)) (lf 97926090784102505085681668) (lf 59930162274341)) (node (node (lf 6375596055) (lf 3277117) (lf 6375596055) (lf 6375596055)) (node (lf 104465886920854) (lf 139649252048936) (lf 104465886920854) (lf 104465886920854)) (lf 13758980293) (lf 1117024664621465828))) (node (node (node (lf 581639) (lf 110621361574202983892762670) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 3408241) (lf 96218610196643) (lf 96218610196643)) (node (lf 68723570860061) (lf 128657491050586) (lf 68723570860061) (lf 68723570860061)) (lf 712729)) (node (node (lf 1220629) (lf 1720444884026638398) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 15435874309) (lf 1417261) (lf 1417261)) (lf 140200551866543) (lf 1135028616360984732)) (node (node (lf 50031738740763) (lf 3522845) (lf 50031738740763) (lf 50031738740763)) (node (lf 7084346957107568115856) (lf 14362001425) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687883331) (lf 1062977070777794724)) (node (node (lf 2214846493) (lf 3178821) (lf 2214846493) (lf 2214846493)) (node (lf 66524279119913) (lf 105565330604086) (lf 66524279119913) (lf 66524279119913)) (lf 7449731147) (lf 130307900137643))) (node (node (node (lf 630829) (lf 9372026984762366017710) (lf 630829) (lf 630829)) (node (lf 57727112241189) (lf 3449251) (lf 57727112241189) (lf 57727112241189)) (node (lf 103916399665309) (lf 131957099724906) (lf 103916399665309) (lf 103916399665309)) (lf 52233044189211)) (node (node (lf 117108525703317) (lf 139654890193136) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 10201653272) (lf 12685025453) (lf 12685025453)) (lf 11806208975238511067168) (lf 140202699612375)) (node (node (lf 1286173) (lf 3408169) (lf 1286173) (lf 1286173)) (node (lf 31339638579237) (lf 17046683665) (lf 31339638579237) (lf 31339638579237)) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 2885984291) (lf 3178833) (lf 2885984291) (lf 2885984291)) (node (lf 101717107875993) (lf 119859250413626) (lf 101717107875993) (lf 101717107875993)) (lf 5436465225) (lf 62129722662989))) (node (node (node (lf 9961593105864873607174) (lf 16175194349) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 3441023) (lf 101716705222821) (lf 101716705222821)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 14362402902) (lf 11879702699) (lf 11879702699)) (lf 5570650179) (lf 6376005665)) (node (node (lf 10805813397) (lf 3391797) (lf 10805813397) (lf 10805813397)) (node (lf 1499191) (lf 138548666662936) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 29140078338083) (lf 3490139) (lf 29140078338083) (lf 29140078338083)) (node (lf 9150449853405299277976) (lf 136352327729216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5839151171) (lf 139104127639725))))) (node (node (node (node (node (lf 155655) (lf 139104396091565) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 3408225) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064487963) (lf 14630469704) (lf 33539064487963) (lf 33539064487963)) (lf 1744981)) (node (node (lf 1433735) (lf 16175145169) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 1105925) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356211759) (lf 1810525)) (node (node (lf 118209782145171) (lf 3178765) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 15436144742) (lf 12819226795) (lf 12819226795)) (lf 13624729795) (lf 1925349)) (node (node (lf 14832607389) (lf 3408183) (lf 14832607389) (lf 14832607389)) (node (lf 11437233557518980268054) (lf 105564391079976) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1053962173263995074) (lf 66527500509225))) (node (node (node (lf 172037) (lf 69826572574799) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 3391851) (lf 30239321546787) (lf 30239321546787)) (node (lf 104466222637210) (lf 139652204838996) (lf 104466222637210) (lf 104466222637210)) (lf 12617996332616565440534)) (node (node (lf 1812111379) (lf 16980484317) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 12885426181) (lf 102815948431523) (lf 102815948431523)) (lf 106115691405487) (lf 121510733455565)) (node (node (lf 828750302635278484) (lf 3293461) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 91882494649641645491191824) (lf 12080783412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 125908377247941) (lf 13134568226422339960868)) (node (node (lf 12819112095) (lf 3309887) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136309) (lf 116560312827956) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 61030211084363))) (node (node (node (lf 40134926082057) (lf 140203907735783) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3539313) (lf 127005875314855) (lf 127005875314855)) (node (lf 68723839311901) (lf 126459138850916) (lf 68723839311901) (lf 68723839311901)) (lf 696345)) (node (node (lf 29139004497941) (lf 140203706269886) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 16107217008) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751548590) (lf 6376087583)) (node (node (lf 102814874558611) (lf 3359011) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421747) (lf 15302008932) (lf 3691421747) (lf 3691421747)) (lf 127008023044291) (lf 1612345848116068390)) (node (node (lf 2214830105) (lf 3227975) (lf 2214830105) (lf 2214830105)) (node (lf 66524279021593) (lf 125356540198966) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 1941613))) (node (node (node (lf 1417373) (lf 62129856946257) (lf 1417373) (lf 1417373)) (node (lf 89462576903014139050622984) (lf 3219847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115557138589) (lf 138554572243056) (lf 106115557138589) (lf 106115557138589)) (lf 52232909905947)) (node (node (lf 7822230220957683957892) (lf 3162371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 12214255623) (lf 1433647) (lf 1433647)) (lf 12953575585) (lf 140202699579551)) (node (node (lf 2214830101) (lf 3195179) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782356) (lf 102264782405656) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1663051) (lf 57731273498665)) (node (node (lf 10699336765825203077155) (lf 3277139) (lf 10699336765825203077155) (lf 10699336765825203077155)) (node (lf 136902151184565) (lf 136351925076026) (lf 136902151184565) (lf 136902151184565)) (lf 7583965261) (lf 68726792429613)))) (node (node (node (node (lf 548883) (lf 9298240007368016167084) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 3375461) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638576050203) (lf 16107044936) (lf 34638576050203) (lf 34638576050203)) (lf 6241820741)) (node (node (lf 1695919) (lf 24830951474) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 1089553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823350956063) (lf 6241869853)) (node (node (lf 7896026205551489900678) (lf 3293453) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040583343) (lf 16107233392) (lf 16040583343) (lf 16040583343)) (lf 42336097181763) (lf 1892547)) (node (node (lf 2214846487) (lf 3178809) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091735) (lf 119858042454056) (lf 105015777091735) (lf 105015777091735)) (lf 6241755211) (lf 136905372803303))) (node (node (node (lf 1220741) (lf 61030076833839) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 3309933) (lf 56628540153895) (lf 56628540153895)) (node (lf 1548349) (lf 128657222615126) (lf 1548349) (lf 1548349)) (lf 14430027926)) (node (node (lf 5570224147) (lf 2089087) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 14227767301) (lf 129205167055019) (lf 129205167055019)) (lf 106115691372703) (lf 139103053766813)) (node (node (lf 1269787) (lf 3424537) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 12483436602) (lf 132503030849709) (lf 132503030849709)) (lf 8412670172895966150788) (lf 15906676933)) (node (node (lf 14966579355) (lf 3440961) (lf 14966579355) (lf 14966579355)) (node (lf 31339772715033) (lf 126455917625396) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 1630363545496281162))) (node (node (node (lf 756683911430455428) (lf 140203907735727) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 3473779) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 95509714830349899919622172) (lf 138553766936676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 991305)) (node (node (lf 86321931657363) (lf 17114800369) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 16912523388) (lf 7315234853) (lf 7315234853)) (lf 1581121) (lf 52232909938767)) (node (node (lf 120407194820755) (lf 3195173) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959873587) (lf 15704662122) (lf 3959873587) (lf 3959873587)) (lf 1035945575395639430) (lf 15638257863)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 136351656640566) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 62129722712109))) (node (node (node (lf 253969) (lf 62129856716849) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582280) (lf 3441021) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (lf 12765570287955624935450)) (node (node (lf 30238650343447) (lf 3227907) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 12885426183) (lf 7449485359) (lf 7449485359)) (lf 7121298999747529801888) (lf 1144036915530023070)) (node (node (lf 6241361941) (lf 3326251) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 11476983971) (lf 3424599) (lf 11476983971) (lf 11476983971)) (node (lf 106115288604825) (lf 116561118134336) (lf 106115288604825) (lf 106115288604825)) (lf 131955422773392) (lf 139104396091627)))) (node (node (node (node (lf 1335431) (lf 1957999) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3539301) (lf 99517413531813) (lf 99517413531813)) (node (lf 11584834534455803985946) (lf 117661971955796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14765695124)) (node (node (lf 401425) (lf 16712007864) (lf 401425) (lf 401425)) (node (lf 58827026554915) (lf 11274616837) (lf 58827026554915) (lf 58827026554915)) (lf 69823216705583) (lf 6241820749)) (node (node (lf 1677910037) (lf 3244303) (lf 1677910037) (lf 1677910037)) (node (lf 62125695688745) (lf 16912539772) (lf 62125695688745) (lf 62125695688745)) (lf 55530505183301) (lf 1053968771944300706)) (node (node (lf 4228112411) (lf 3440955) (lf 4228112411) (lf 4228112411)) (node (lf 104465954168982) (lf 131952670539816) (lf 104465954168982) (lf 104465954168982)) (lf 7315628109) (lf 132506789388457))) (node (node (node (lf 73735) (lf 69826438291503) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 3285391) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064504349) (lf 139652339056726) (lf 33539064504349) (lf 33539064504349)) (lf 5839167561)) (node (node (lf 10403094675) (lf 210015244501054) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 14630469637) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 105015911309487) (lf 995415378645057692)) (node (node (lf 50029725442067) (lf 3277083) (lf 50029725442067) (lf 50029725442067)) (node (lf 132503030833321) (lf 1187912) (lf 132503030833321) (lf 132503030833321)) (lf 56629748359235) (lf 130307766132901)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953542169) (lf 138550545711156) (lf 35737953542169) (lf 35737953542169)) (lf 7449747535) (lf 1630363545428901930))) (node (node (node (lf 368645) (lf 140203773452495) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 3375481) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557187741) (lf 136354877866086) (lf 106115557187741) (lf 106115557187741)) (lf 12691900401952093700120)) (node (node (lf 117108525670547) (lf 16980582593) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 1105937) (lf 12684992683) (lf 12684992683)) (lf 11806208975238779568176) (lf 69825364451359)) (node (node (lf 981871590655615122) (lf 3211559) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840787) (lf 16644186232) (lf 3959840787) (lf 3959840787)) (lf 5436416071) (lf 16040911015)) (node (node (lf 864779649611399312) (lf 3342667) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115288719529) (lf 12482838586) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 68726792478797))) (node (node (node (lf 385055) (lf 13577312605488510795824) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 3359103) (lf 101716705222823) (lf 101716705222823)) (lf 9298023808194401697948) (lf 122610379350171)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 14227767303) (lf 4228243495) (lf 4228243495)) (lf 5570601027) (lf 6376103969)) (node (node (lf 10537361557) (lf 3309873) (lf 10537361557) (lf 10537361557)) (node (lf 101167217803412) (lf 128653061865496) (lf 101167217803412) (lf 101167217803412)) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 24741763391523) (lf 3359067) (lf 24741763391523) (lf 24741763391523)) (node (lf 7084382990303170461848) (lf 126456722931776) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5704933443) (lf 130307900350669)))) (node (node (node (node (lf 1597603) (lf 62129856929839) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 3457383) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105016045559963) (lf 128657088397396) (lf 105016045559963) (lf 105016045559963)) (lf 1761367)) (node (node (lf 1450129) (lf 208915598639164) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 12214255621) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96111964126363120197550110) (lf 8389369885)) (node (node (lf 88520954929301) (lf 3178773) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 10201735192) (lf 62126769446957) (lf 62126769446957)) (lf 97926681079912863791333380) (lf 1603340847951945796)) (node (node (lf 6375858207) (lf 3309885) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 1080992019110461608))) (node (node (node (lf 1122439) (lf 132507192090855) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 3441009) (lf 100616656707747) (lf 100616656707747)) (node (lf 35738221977645) (lf 131956025983066) (lf 35738221977645) (lf 35738221977645)) (lf 8120885321)) (node (node (lf 15944596496403) (lf 17114718431) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288703019) (lf 15436128358) (lf 3288703019) (lf 3288703019)) (lf 140200551866527) (lf 1826911)) (node (node (lf 50031738707987) (lf 3522847) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855234388183685070992) (lf 14362484822) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687948871) (lf 1892455)) (node (node (lf 35736342749209) (lf 3195205) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279119897) (lf 12214403126) (lf 66524279119897) (lf 66524279119897)) (lf 6375989319) (lf 16040943819))) (node (node (node (lf 9887797121271134814212) (lf 8855513644349823500462) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061863) (lf 3473785) (lf 31339370061863) (lf 31339370061863)) (node (lf 139100906021045) (lf 136355146301546) (lf 139100906021045) (lf 139100906021045)) (lf 51133398278219)) (node (node (lf 117110136316053) (lf 139654890193088) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 11274616839) (lf 12684992677) (lf 12684992677)) (lf 11806208974138999439392) (lf 122610245099679)) (node (node (lf 2214830107) (lf 3424553) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834789) (lf 17046839422) (lf 33538661834789) (lf 33538661834789)) (lf 7047028805) (lf 1908841)) (node (node (lf 3422855203) (lf 3211601) (lf 3422855203) (lf 3422855203)) (node (lf 136901614297257) (lf 125356808634426) (lf 136901614297257) (lf 136901614297257)) (lf 62127843434569) (lf 62129722662957))) (node (node (node (lf 1302673) (lf 16175194345) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 3473791) (lf 128105521160357) (lf 128105521160357)) (lf 35738356244535) (lf 122060556427418)) (node (node (lf 100615985504407) (lf 3547567) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 14630469639) (lf 11879702695) (lf 11879702695)) (lf 11880072519325024026691) (lf 761937)) (node (node (lf 12684894365) (lf 3424565) (lf 12684894365) (lf 12684894365)) (node (lf 34638441930791) (lf 139648178307096) (lf 34638441930791) (lf 34638441930791)) (lf 129207314800843) (lf 57731139051561)) (node (node (lf 55528894275619) (lf 3539291) (lf 55528894275619) (lf 55528894275619)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (lf 5839151123) (lf 139104396091621))))) (node (node (node (node (node (lf 286727) (lf 139104127590605) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 3490145) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064422427) (lf 15301640264) (lf 33539064422427) (lf 33539064422427)) (lf 5704933397)) (node (node (lf 1695879) (lf 16175145137) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 1089543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356211743) (lf 6241869909)) (node (node (lf 118209782210711) (lf 3195149) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 15704342535) (lf 16040452267) (lf 16040452267)) (lf 1630403) (lf 1876163)) (node (node (lf 8117414157133615939732) (lf 3424567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579666835849238) (lf 11274879016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1679437) (lf 108807751488355205353373736))) (node (node (node (lf 303109) (lf 69826572574767) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 3441003) (lf 56627600613411) (lf 56627600613411)) (node (lf 855787295844155546) (lf 119861129461846) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976533143)) (node (node (lf 3422724115) (lf 16980484285) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 12885991488) (lf 129204227498147) (lf 129204227498147)) (lf 106115691405471) (lf 139103053766869)) (node (node (lf 828746454143238280) (lf 3162391) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 91882494649641645356941328) (lf 12214255633) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 954875284410613892) (lf 15906709733)) (node (node (lf 14966595743) (lf 3350935) (lf 14966595743) (lf 14966595743)) (node (lf 35737953558569) (lf 117659824472116) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 61030211084331))) (node (node (node (lf 79791760533807327459983364) (lf 132507192058063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 3359091) (lf 100617059360931) (lf 100617059360931)) (node (lf 68723570810925) (lf 128658162139236) (lf 68723570810925) (lf 68723570810925)) (lf 8120868937)) (node (node (lf 46732801155093) (lf 17114833145) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 16643981317) (lf 4094042157) (lf 4094042157)) (lf 9371810785588751548574) (lf 8523604055)) (node (node (lf 120407060603027) (lf 3391779) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959857203) (lf 15435874321) (lf 3959857203) (lf 3959857203)) (lf 127008023109831) (lf 13208364209916567142438)) (node (node (lf 4362346525) (lf 3342663) (lf 4362346525) (lf 4362346525)) (node (lf 94300641436780481776877592) (lf 126456051843126) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 14966989007) (lf 62129722712165))) (node (node (node (lf 1679517) (lf 62129856946225) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582308) (lf 3375485) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 139101174472885) (lf 139654083887216) (lf 139101174472885) (lf 139101174472885)) (lf 50033349713947)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719403) (lf 12214919222) (lf 3288719403) (lf 3288719403)) (lf 12953559225) (lf 1144036915530088654)) (node (node (lf 4093911069) (lf 3244331) (lf 4093911069) (lf 4093911069)) (node (lf 11363446580124630417428) (lf 105563317338136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829040083011) (lf 66528037642343)) (node (node (lf 11208532131) (lf 3342675) (lf 11208532131) (lf 11208532131)) (node (lf 101716973658265) (lf 138550948364346) (lf 101716973658265) (lf 101716973658265)) (lf 7583965257) (lf 110016382146554406048989228)))) (node (node (node (node (lf 548899) (lf 8855504637150434525356) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 3391845) (lf 99517145063587) (lf 99517145063587)) (node (lf 32439015923739) (lf 16643981384) (lf 32439015923739) (lf 32439015923739)) (lf 12544200348022960848916)) (node (node (lf 927837191354318982) (lf 2039929) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 1187973) (lf 1400875) (lf 1400875)) (lf 34638576148527) (lf 68725718605909)) (node (node (lf 7896026205551422750854) (lf 3326221) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8781505959783715651750) (lf 16643981319) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530236715075) (lf 1892515)) (node (node (lf 4228128799) (lf 3211577) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 125355600674856) (lf 101717107859607) (lf 101717107859607)) (lf 7315497035) (lf 132506789404841))) (node (node (node (lf 1351813) (lf 69826438324303) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 3342701) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738222026805) (lf 131955757547606) (lf 35738222026805) (lf 35738222026805)) (lf 122060220711062)) (node (node (lf 3422773267) (lf 69826438225983) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 14228168788) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117047) (lf 139103053717709)) (node (node (lf 17044376608787) (lf 3162395) (lf 17044376608787) (lf 17044376608787)) (node (lf 106114751783081) (lf 12885426193) (lf 106114751783081) (lf 106114751783081)) (lf 1026937276964839556) (lf 15906676901)) (node (node (lf 12819095703) (lf 3473729) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136297) (lf 128654940913716) (lf 66524279136297) (lf 66524279136297)) (lf 5436465227) (lf 1630363545496281130))) (node (node (node (lf 237585) (lf 140203773485287) (lf 237585) (lf 237585)) (node (lf 8486322021408760414342) (lf 3506547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 95509714816837451367415836) (lf 139653278580836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 598041)) (node (node (lf 99516071190675) (lf 17114800321) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 17046683653) (lf 7315365933) (lf 7315365933)) (lf 35738356260913) (lf 69825364451415)) (node (node (lf 120409073901723) (lf 3227941) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405347) (lf 16107044881) (lf 3691405347) (lf 3691405347)) (lf 44535120453701) (lf 15638257831)) (node (node (lf 106113677893785) (lf 3195211) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 68726792478821))) (node (node (node (lf 385041) (lf 13577312605488510992464) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 3473789) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139100905971869) (lf 12765561280206010400794)) (node (node (lf 47832447000599) (lf 3260675) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 12886007872) (lf 3154468903) (lf 3154468903)) (lf 1597507) (lf 1144036915261587614)) (node (node (lf 6241624093) (lf 3178801) (lf 6241624093) (lf 6241624093)) (node (lf 103915996881045) (lf 119856968712216) (lf 103915996881045) (lf 103915996881045)) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 1368227) (lf 3178841) (lf 1368227) (lf 1368227)) (node (lf 136902151184553) (lf 117660629778496) (lf 136902151184553) (lf 136902151184553)) (lf 131955422757008) (lf 132507057873101)))) (node (node (node (node (lf 1597575) (lf 62129856929895) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3359079) (lf 125905692598437) (lf 125905692598437)) (node (lf 11584825526706189451290) (lf 119860995244116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14295793812)) (node (node (lf 663569) (lf 2072701) (lf 663569) (lf 663569)) (node (lf 58827831894059) (lf 11275378728) (lf 58827831894059) (lf 58827831894059)) (lf 69823216705567) (lf 8389369941)) (node (node (lf 3825410071) (lf 3260687) (lf 3825410071) (lf 3825410071)) (node (lf 62126769446959) (lf 17046683655) (lf 62126769446959) (lf 62126769446959)) (lf 55531042054213) (lf 1876069)) (node (node (lf 6375596059) (lf 3522875) (lf 6375596059) (lf 6375596059)) (node (lf 101167352037526) (lf 136350717116456) (lf 101167352037526) (lf 101167352037526)) (lf 100344827939109294114947140) (lf 136904835899561))) (node (node (node (lf 188423) (lf 110620845065368920025317422) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 3309935) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (lf 712777)) (node (node (lf 10403111059) (lf 1720444884026638398) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 15301640197) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 105015911309471) (lf 1135028616763703452)) (node (node (lf 50031738724379) (lf 3391773) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607917) (lf 14227767313) (lf 132504104607917) (lf 132504104607917)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 1318945) (lf 3424579) (lf 1318945) (lf 1318945)) (node (lf 66524816023605) (lf 139650057355316) (lf 66524816023605) (lf 66524816023605)) (lf 5302214727) (lf 15906726091))) (node (node (node (lf 368669) (lf 140203773452463) (lf 368669) (lf 368669)) (node (lf 31338833174565) (lf 3408249) (lf 31338833174565) (lf 31338833174565)) (node (lf 139101174472891) (lf 138553901154406) (lf 139101174472891) (lf 139101174472891)) (lf 1794139)) (node (node (lf 117110136283283) (lf 16980517057) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 1187975) (lf 15906218155) (lf 15906218155)) (lf 11806208975238779568160) (lf 69825364418591)) (node (node (lf 981886983952629915) (lf 3227943) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 92484965266054652776169490) (lf 16912449553) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7047028807) (lf 15503777959)) (node (node (lf 1335331) (lf 3457357) (lf 1335331) (lf 1335331)) (node (lf 106115288719513) (lf 116560715481146) (lf 106115288719513) (lf 106115288719513)) (lf 1712209) (lf 68726792478765))) (node (node (node (lf 647199) (lf 13577312605488242360368) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 3383707) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808194401632412) (lf 122610245001371)) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7449468967) (lf 14228185172) (lf 7449468967) (lf 7449468967)) (lf 5033746499) (lf 778321)) (node (node (lf 12684861595) (lf 3277107) (lf 12684861595) (lf 12684861595)) (node (lf 103366241058964) (lf 131951596797976) (lf 103366241058964) (lf 103366241058964)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 29139809902627) (lf 3391835) (lf 29139809902627) (lf 29139809902627)) (node (lf 9150449853405433594024) (lf 128655746220096) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5704933395) (lf 130307900350637)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574823) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3539303) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399583387) (lf 131955623329876) (lf 103916399583387) (lf 103916399583387)) (lf 6376054855)) (node (node (lf 1712273) (lf 1711436585126035516) (lf 1712273) (lf 1712273)) (node (lf 10994736881380318609451) (lf 12214902838) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 96114251527134608856825886) (lf 68725718556749)) (node (node (lf 101715094462613) (lf 3195157) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446953) (lf 11274616849) (lf 62126769446953) (lf 62126769446953)) (lf 97926681115943859833552900) (lf 1603340847951945764)) (node (node (lf 86441664369572614550798358) (lf 3162431) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953558581) (lf 102266661453876) (lf 35737953558581) (lf 35737953558581)) (lf 15906480331) (lf 1117020816129425576))) (node (node (node (lf 1237127) (lf 140203907735787) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 3457393) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (lf 5839069209)) (node (node (lf 29138736029715) (lf 17114718399) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 15704342533) (lf 3020251173) (lf 3020251173)) (lf 140200551833775) (lf 6376087639)) (node (node (lf 10404224882845128286226) (lf 3211553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827497320592) (lf 14630469649) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 98530627489893313900199942) (lf 1612349146718330950)) (node (node (lf 2214846489) (lf 3227973) (lf 2214846489) (lf 2214846489)) (node (lf 35737953443865) (lf 116560447045686) (lf 35737953443865) (lf 35737953443865)) (lf 7449731143) (lf 16040943787))) (node (node (node (lf 1286289) (lf 9372026984762365821102) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 3506553) (lf 31339370061861) (lf 31339370061861)) (node (lf 139100906021037) (lf 138554169589866) (lf 139100906021037) (lf 139100906021037)) (lf 51133398278171)) (node (node (lf 117110136348821) (lf 139654890127552) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 11275395112) (lf 15906218149) (lf 15906218149)) (lf 12953575613) (lf 140202699612367)) (node (node (lf 1946378261) (lf 3457321) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286629) (lf 92369177608216) (lf 33538930286629) (lf 33538930286629)) (lf 7047094345) (lf 62129454243941)) (node (node (lf 2886000675) (lf 3342673) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297241) (lf 126456320278586) (lf 136901614297241) (lf 136901614297241)) (lf 7583965263) (lf 68727060930637))) (node (node (node (lf 1433745) (lf 16175194321) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 3506559) (lf 128104447385737) (lf 128104447385737)) (lf 35738356244527) (lf 999920078253801626)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 15301640199) (lf 12819243183) (lf 12819243183)) (lf 13356277955) (lf 761889)) (node (node (lf 14832378013) (lf 3473717) (lf 14832378013) (lf 14832378013)) (node (lf 34638307581975) (lf 98967321215016) (lf 34638307581975) (lf 34638307581975)) (lf 129207314768067) (lf 66528037642313)) (node (node (lf 29140078370853) (lf 3342685) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638710399027) (lf 139650862661696) (lf 34638710399027) (lf 34638710399027)) (lf 6107586627) (lf 132507057823949))))))
set_option maxRecDepth 524288 in
private def p2476769 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7454c88951ace000454183c9154a256407b83c7124e298c4c6495991b22b0c4678acf073a359c54880e915162a140108d391552013409380dd1b7d0f265588ac706fe0e7454c88951ace03a40008a83099a256454e80f71aaa249c473898d0792094c6b38a9101d22a2c5428021009a04a4093817b034a074a4acc4cd1ace2a440748a8b074e2a543cc8aa9158634e46b1437f9b6a0dfa47dc6c71b750dfe6dc8ab101d22b1c31586bd1b8a256454c88950eba009c012802311f60d146e18367154a25e44bd88cf11b223fc47b8acf158634e453a895b152a22d41bf826a91f72ac40748ac70c56359c31685cf0a621d74014802300022a0c54e80f7124e239c4f786551a2225ec4bf88f711f6272450985631b7a35ba688cd0f154234441ca4dc3804e00941a2836712f225f447f88f914ea29b46e14dc59ace2a444ac8a9901d2009c01283df07e22a74552834506ce25e44be88ff11f229d4536862b1b871af46dd8acf118e1b6c5658ab51b83110468c4dbb891222d24f6ca5b13d925664ac8db58c6e2aa24aec3eb112925666b38a9107d622540748a8b150a00844ac8aa512ba2a746aa8d0509ca04a413c804c92bb359c54883eb11b22b0c4678acf112a34e46dd8d6715220fac0748a8b150a008406e895c9a731d743cb87911b6e2adc55d837f103e34e44024cf999fa28324accab11ace2a441f5889501d22a2c2668959153a34141118aa919f236d46b1cacf1ac636fa67cccf91b7f19045564db5915a13343ae8027004636d454a826b12b623dc50788df1b7b1d743c98db092b313346b38a9107d622540748a8b12b22b3c6b18dbb955a36e63208aa89ac70fac06e862b024a1854372817f03a533e65458a850042037467c861492bb0134093495989121d7401380231ac6234c5618db7152a0c7c137895912ba23fc47c8a75135a22d437c84da9b6f1d743cb8791156e2aec402881f1b2b284c45988fb14f9358e45684cd1b6a2a5446f875d004e008c6b1879304d6365455b4db5915a36ce3cc88de9b63201455b4daf80f612744d1c917146a268a6d6c5390e7d36ae06b8151017116d62d985b49b5323f45304da7865e13b26d2c45106e1246e1f0833909d923d603d88f51235368e21b84129b4317e435f866a9b3f05443414d9d89fe152a6cdc833116136661a283669b2f0f4c44a4d959af620126c9c151085536463ff806a92c323f44b04d8f94b625726c6cd211419362e6c3889c900b00a401387209007200c4024d89895e34ca6c3cc8f12f9361640f873e9b07207c3af87409b03128c1ca4d7f897210926bec6c7116935ee6b6895a9af322c46908a029aef0c240474d759ae226aa2dac5b5116135ce4cc844c9ae329ac4bd4d6f8bce2b0a6b6ca6b141d2016402806a9ad70fbc44a4d6990521d224c1c98314ee26a26b3c64f1551359647c8a58925f298c4974d638f1a1e6455d822d1529358645a85c11165357e03d8141122624c653289309abb115c2124d5b8fb21d7c38f4d5988ba10926abc52500d535561e983949aa710c444e495f91f6257a6a8c88d12f229dc5234d4f8db235362be86829a9720240354d49926229944944d47913a351652b8a6994d629a26a1cd2112f135060f384df06e1338e6718a749a7f1af445a4d3d996225e269dc4a9193d34e650787411a6f23dc50c4d358d8622d2699c3cd0729345668a895e9a630d9c697c8fd130111a6234806a9a5b295c695ca6b12f60d9a694c3cf072d349e1f488949a4b332c4bf4d2394aa348653b8a749a3f33f452a4d1d94b2296c51e4d1b8db618c268cc68b1139345e29b873e9a2b290452e495794a6255a689c411132323fc4c84d1195162a1425b84b5011d343e1a38d0d804e00941b34d0b8a6218b24e2ca5313893426298873e99bf337c4bd4d078be62ab2682c3d3072d340e49a8969946a25a2680c347086e0d8a67fc345074208b41b3874512f233f653b8a1699f7145c3904cf981ba0fac46a88a90d621abc1bc806b042a0134093812b0346074a67bc46300d533d61a28a7514f623fc47c89791352261c1b284d702260e0a679c2e7053533c64e68a63137533be3e387ae99db1f3c3d64ceb94ce33a653b8a2299cf1c3c00f4ce5942e338e53b895899c3283c66fca6b14ad337607980f1192d336e1c0874119b3262450eca411439335e210868299ab12f437288c499a706142124cd1884a333e0d9867c999b054433e4ccb91f6284a664c0ef0705331e1168380998b1aac0354cc388c23292660c50b0c2d32fe05d8616997b244c65dc05d11d723ac4834cb9902e1d02472c8e5002132de008805d11ca298c4824cb5870232ce52a8cb194ee260a657c7730e3d32ae6558910995b2734655ca6313b532a62908612994f285c39f4ca58ff61fe40354ca38afa328636f8678993f11442124c9d892622ca64dc7d91933110444d4c97846208cc64ac01100f623a453289129927244c03d4c919132323e47c8a6c991b04043164c8b8ece2242644c7570735321e3b98890990b035c30b4c83841e0dd2640c0dd0c2d31fe1db8bba98fb2eec63dc3c1170131e631c864d180531de63a8bbb076e2e7263ac3a507562e82639cc73189631543af8c6298e731cc6228767189131ce3b0877318a531c663886430c723052638cc210c6630c2637c02d016a05d40a9807d00d5) (ReplayFast.packedGroup 6 0x3ade0d784c7836618aa262c4c70112131236bc49b0dae22d275acb5919393ace50d8a5b1d6329ec4594eaf860e0aca756ccdf06c53aae35886af00d53aa627384df07253a9e0d984c89d4b179c40b87690f9221ba751c7611122347c3a24ea186ea0dc40c080e29d3f12b407e83949d3b2f842188bf69d370e9c1a6847d07012926524888c9aef01046bb4e99805a00c430b4e978f261cea74ac347068a2ee2748c2031d22388a749cb11011d244653189109d2334941b14e8f8a02160a67cc73f19f21c72746c02d00621862745c8c50952238a518ca6314613a261a383629d0f12e41cd4e8599b20e02741c34519913a063e788989cff088c3a24e7d863e21e2738c75f0e39284652d850b14221c724f5ca5b13d5017e59a863700bd39963ba88991c3b323c38f492d94b6284203fca5b1259017e02f807f0d4e3872701ce6514f9339e2448e6c80ff017c738807f167a18ac701862915ae020473e80fb19cd39f6315807d151e2b5c0408063021202cc30b862b0036398438285289cf7233c73cc3f5112939de3e086829cdb0d146b7839f1cd939c659e807f0c5618a40828e709ceb1e4c44a4e7195ae0204673cce71ce139ce3ec8d851c6e2262738c5070a95272e52d89ca9cdf20a470a4e6d94da261c1c14e6b81ae0dca4c5c9b51315399650e873e9cc3006c05b8dee9cb31f042154e498fb2239a596c3ed09d9017e02f8063165a1ad2723ca5b14361cfc719c5310c512cb65968e329c6b080c1b34b519a4622c25a4ce490c552d1651f89ae965b398472c8b45168201fc02f8a8f00c622a446388d311aa2d745a88b310d86391c59e862b165a399431485311cd22d242a285290c2e02cc08f8e3507a60382734c75f1b0a383445a4e679c1a22c2732cb2d0c5222543ae853116821b0c45a8a7b14b6286c6c2874d1691398e18f87c71bb9398602f80630d7135166a98d451121397e23d8392965b11ec03e805f09062cb42128155016e18aa72ec81916b237e272dca7d10ee28fe5208a3e9cb301fc56b80810e061c1c59a854b0c5218dc59e4e57890622ca72ac7c70e3d33761c18cdd0701245648a807a940f28245034e538f922262728c01b02a237ba727ca6d11f323e44be8cbf06c9393641f88c49c9733ac3d74e4981d20e0a03fc07f167a391e31b8b349c8b10b444e4e41886e227252ccc870fb2296271bccfd14cd38d603e8ad7023e02cc0844e31913a080c703ca731a5e0d8a03fce071c6a38dc35e8685010201f437686751c6201fc5aa4b5990de2d3653a88ff94ee28e203fcb5900fe23645a88b5d16b22d3444c8a6711fe29d47204b4d96a21f643e48b450e0a2d3203fcb2916ba01fc03e8b31099636ec53a88ff14ce22742168431084a2cb2721c0dd025538ee07b889c9c5b03dc4584e079c762d5471a8e3711ba381c7164e3f94b2224271dce3b1c7e2c72720c8b11bf2207c5a6870b169138fe3278b349c7b29a45024e3b8136026471cc10107be04a271bce1d010201f435386ec9c6b017c03186db0d72231c719cb551c63193459a4e2f902e1cfa716c6511639342e0748d0a9c570d141b14e29825a19aa660c0bb1981389e074862c9c4b035c1bb43f787ee03741fc4e2384061c7a710c7bf0855387e12a88709c3b386459c4e1b8f8a1c7270cc6411669385e06383669c2b08b43a04d37845a22343a08d371491384e2448dbb1c230e04707ca7b130f296c4c34e0d94f6382e52d8a1a9c13080c1b18d2519f5381e04d809902020f5c0944e05820204a2701c06300be1aea700c01900361c52673cad7151e1c346734dff84060daa6fec31f04d937ee18f88709bf320644584df78d4e19e26fac3dd072d37ce21688aa9be3338438f4def8b061a0a6f6c4831a6937ae54089b389ae23f647e89b29bd314e46f3c8290e7d379636388b09bc70d341c14c8f991e28426f0c3d306e1377e2f3886e9bbb179c43c4ddb90521d026ecc5150e39375e2fd88e49bab03bc6e9c47d070537463e288aa9b9f1f3c44d4dcd845a1d126e5c7c70ee61c72474ca6511d137260e484dc9b8f071c65eccbd00f5371616582c509b9329e29c85e710de28e453b8ca69b870d141c14dbf8f6a1ebc2c7856e9b7320a41bf4db78382121c26d4db5818a0d926d4c42f09ad32461db8347085e0d8a482c90500b929666488a5891cf145c38e48e591ce23926b7c4411139359e06383649ac701ec41b8919140228da69ccd250e3d22de24188b6939b298c4e644758a02166c296447388ea01942394d1187aa3316122828a88d311ac2344a8b87aa0e4a511c5a50a4d283e5078a23170e1ddc6034a238f061dd45c74a1398261df46274a0f989230343be8b9493932634604877d172126363b18765170d26063618c3e92f71ab466246639142299c47f8a23148e1eb4331888c92b3119c1b94927930236a444848f7847a0e5a310c4931af9134655f87cf156d0dfe24488b280030dfc5638001073a03a40148027004a008c1e3875d09a22a9446a88cf11b22b2c5678ac3124e2a746c08aa1068e10dc1b4897b11ee272455485e70ac614c4310862d1561249e1d08d39152913463ae83b3152a1e5c3c88799156e2aec5548ac3100a283c50888f711f228ec5368c9b1596231c567881f0bce21dc2688db6879303dc44c43c7873a225207bcd2114cd00066da8ac706fe)) (q (ReplayFast.packedGroup 6 0x1d7c5c84a9381ae2a3e1ba837305ba0872546c57f0af219cc294861294c7298c44c4a87868e0ecc1018362950b11f41d384d494ef07241df84dc94d70d3423e83a7045a0e04532c98309a9298e3458bda94b7080438f4a53868a3cca528c7651d21293e3af8d84803f2b1400f4a4d9566294a525caaf14a129265538a4e948f2a7c5264a41959a292a51acac9149128ae5688a4694132b045204a01955628d24fdca9b145527de5498a0893eb2af450049e7957227ea4f2ca9713ed269e55189f48bdf128c6ae408f951e279a01eca8d13c900ae015803c80672a1c01940218042269a017c02f0bdd0136015804c809300ac024404b8056012a023c091006a011a00bc017011d005600a808e8027004c047401f961a007a529cafb003d294657b801e949f2bbc00f4a4d95ce007a525cb15003d2926588801e948f2c6400f4a419612007a51acaf3003d28ae571801e94132b6c00f4a01960a007a4fdcb01003d27de56f801e93eb2bac00f49e795ae007a4f2cad5003d0216042801e8107020c00f40438086007a020c041003d00f601e801e806700cc00f49a7950a007a043c087003d00fe01f801e80bb269c02e4011934e00424b6c9a712d901ee500807a91e3280447849d39402274a4a1ca01128524965008924921728d448548f3946a23ca477ca3511dd24f6529893c91db294c476494f94a6253a495ca531255248652989209207294c48149e394ca28aa4e7ca65139d25965328964929b29944a6491f94ca247a4a3ca63128d267e531899e92c7298c4b1495394c6254a4dbca5b136d13f652d84fc926f296c49b49e194d629220f2ca6b03c905c6535817093b329ac4fb499394d6264a4bbca7712ed246653b8918936b29dc4fa419f936a067a48bc9b5122d265e4da89969277282449d4939941224e2487ca09121d275e50489fa8b2f29042cb488d94a222324dcca4f111926de525888c92ef291c4464949949a2232301c9e50c05251e4f08602928b279c301493d93c6180a2cbc9d70b2d24ee4ec859689fb26dc27e4939937213f21abc97706ad07964a381e4926f25240f24919928a07920cfc93d033d05c649b8170922f24ec0b8490f927205c203dc91900f5242e48b807a80bb243c02e490992120172479c90b00b90046479801091e323c400848ef91de0042476c8ed002139ce3af8e7299eb0e8c67a4e65903e3b82704c77d1c1139263ec8e64992f00e464b4e238ed239226cec3d71d3d288e3b28e2281eb00dc07a4325812a0c92191c09506450c9e04a83268397024c0e540cb804a032a190c0950641082e013820a840f009c1034209804e082211bc039046d08d601c8234847300e411c453f807614fa2a0c03b0a811476014851c8a3700a428d451f8052147a023c023008d17a604b85e88bdf0b4c77845ed87ca36922f5c3e11db115360218d9c806300c4511409f813e17b22a4c0430a91152e021854c8a57010c2a54343806214aa026c03d00990cf604f85ee81c3027c2f5402d805a0382071c02d01c5039601680e4813b027419e433b813a0cea1a0c09d0681075604e8342809300f4024409b81360752025c03d009533ce15e8cf283a3026c0e84109807e0422085c03f0215043601f810c821f00fc08745278062149a073c02d01cd0cfe04e833e83a7026c0e9424f8082093a128c04104a10936020824c8a5b00c42964529806214a2297c0310a5d08860178220843b00bc10e421f805e087a0b9c09b02e53bce0168ef29d1f166c7474475806211d2799c34f040e1c7a798c1c9076a135a797c1850d763cb603484789e572d34459454f8a9e21ba794c79111293c9e2be85d49437300450d864d184128a65208a289e4b085c1464f238f761a0278ac36312fb296c4be4a258d9e305a489ca6b1449241e78c882f00f6244c53289071e2a1f5c3ea805c9ad71d7444a4a1b94361d746b54f21835a109278fc7ef0fe201aa78ec2a908452446488807a9e370b5c1594f198d3a3c5e224889c9e2b226c44c8449088e1a6c02e4f1385f20bdc1c04f1189363c3e36588b49e1b03142248364921b0174500890c9437286c785cf0718413c263e4889a9e0f19346004f038d16305a5acc5e716b2379250dca1b1da53b1e763886e94373c0c1f78c01119e236446a8c25183e308c2f38a1b112a1e4460d4f059bf203dc7294ed781d20e1250dca1b183229d63cb889494371f644378a3d1472296c53b8a1b14ea36142988ed69e07233c46c8c25183e207c40c8c1b0e163072780c4f90e7d268e4d1807a91d323a40084eff864223ae02e88eb12e13bf602e851b121226fe52989be9df70bac17483809df30ab42114ef781760d924deca6513793bd63e38c1c9de702d40ba80e49de307a41104eef83da108a776cb4d10e13bae34588989dd30b4c2114ee7902a2312772c30308553b8e11887409dc32084411807b1346127a76fc829116132ae2f48cab00f53b7615784229db71f2460e4ed98432369276bc8b10d7a18a20d0c6db118905ce0d0817303a13b5646c8c1e942f21bc47fc8ff142d3b4e60a8ed18c6e3002767cb6b0c9e3002766c65116d53b2e2fc8c169d9321c4763c89b1b2329a451d480d90023642405c80b00d22032762c24507253b0e3bb8dfa9d830d3424984129d7f32744598ebd89062eea75dc24907353ae60338065101d) (ReplayFast.packedGroup 6 0x1944833c0cb015226da832c6151841418e5a990618c9a2cca132c26520bf04445664265a0be099457d8b78a0bf18e482ec637181d416e0fb8cb684cb099463c8c3084cb120c249847b20b609945768fbb15c9416e5528fbb15394166291861284cb29ec4ca8e410d3610dc44d8f19092a125c32b834704ca1bc4458890720b2105c1618cbb121a324c51688250fce354454f5059892e0d1c21b8d5120af0d1c7db836511e6029449a814084cb29ec4ca8e410d3610dc44d8f19092a125c1a386f11162241c132841705862434479896b053a1586005800f0c05099624a8493092e02c40a08933126a240c4ab893d121623cc0078d9b03fe3edc164823912fe257c13382650ac2011a82ac34720a726dc5364d139f6e0b0c6898978a0a303241b4502f8d921b2c35e902f0c862e5a817c6971c8229b44be86050cae10dc63886430c8a2c3c5a98b79192624c482783a1205d413e1a3901306ca030c0a0504d943a2522825c643206d41265d8881f1759411e5d78819176117d62fa85f711d13e863c9878918ca315c40f822d1f4222ca822c1ed0561410e4bc8d711a4235f445a8c330d7a18ac8208101179d41064c28a7907063f8c45a503f92b6099a80dc42f203540f65ff847d17a140ee4bb8a0d0e3d40e61248547201d40de3208c0ea06b024404a826ea06704b433e503185da0bdc1334f7f87063c4c7bf80f4a05f3f2c5e6502d92664074476502b8a2e1c92553caa7100632948115029903e2fd2681c1411a060a72813cbf31fce1e4c40f8bf8a04b312440c8c46a0472fdc40c8bf8a0430fc41ec8b62a03f21c443783151eb540762fa89b6a037031c79890199aea0d9280bc42f0382135a80ac0ef16bd404e1a38435202303241b2500f802e004c020500d86ca057c209500b808a09b2804c7af0b1e1ed2803c93112ca0a7420b80a50281401644887851821400e3ed85e510dd40060e587009fef0d1c241842f1fed3ffe3f98e8e924f080c3bd89271d113ff610187249ff725f47fcc3651f3702ec30a49ff950223f453c899314f625f41a38483085e3e6a351c05d13fe1a8a6afc2f31abd3fde1b2841309aa3cc426b80a502ba0c4c065892112293e660528f989feb172c7474ff3903232727f8c99715011a6627f86308d2b1a6434a8cba9f6f0d1c7db460b86ce182c3904fef91221e146004fed903e32727f5c5af0ae13fa62fa85f711c93f9e5f9878917e93f963208bea9fc71af47f0c0e90c553f7e30088ec9fbb1fa402e8a2e9fb709547b44fd9853a25a44914e5d8f8e179c72e4fd78bce20644374fd5968e2c0c65e4fd384063f327e8c785180d3f3e53b8a8516fa0f7c5e84fcd9ada35c43908cc106cd3f2e080862a9f9319346094fc78bfe27827e2c22b044e32527e1c42f06c92d465a888909f7b10bc62a8b911f7a0edc7e0cc9104c213527dfc31f09a93ef662a8b91077622427ddc3d71f7304041ca4fb788663ed60ff83629f670c7c53b4fb18c0217fc09d8c949f273ebc2f38f9317953ebe5f583d917793eb662d85e718153eae4e689049f531e243c98f9d0bce314a768c6331da13e9e6be8f311f4b23f45404fa39b0a124c1d0822d1f43383c7b44f9f863e0ecc26a4f9d8f1230227cdc36508263cc426b815d014a062c7ccc141019624844994f9789260e0a7cac82913c229e44584f9387b22fe27c8c31f1bb93e3e2e280e09f1b125c24a8cbc9f17032c47789229f1323b44b3829c9f0f04f465b4f85924224227c1cc290d7e30da535c31f14d53e061a389e09ee73dcc09f4f7f925624527becd851ef7278453c4f7997521afc5d34f77927e072a7bac483150e350c45a4f739262324a7b8cf7107820edc5bf4f71970a0eec5d04f6f9ede0ebc1dd8b9c9edf2dfc1d28b80950f10bc5434f6b9ed63db636186c7184d3dae61a86bf18853da61a683809ecf0a8c3e14f658c2e13fc3164f638d1630fa7b0c6e30dca005a7afcf4b0a0e18b27aec47d086213527adc5e50bbe32f27acc0df08ca0dca7abcf5717020f145b14f5787620ebc5af4f5597921f3c5e24f538c9a2e1a7a8c3c5008a09ba7a7cbbd1b0a2f527a6c68b18853d2e021803f0c593d265bb8b731d4a2da27a3c1b10219027e2e3809e9e8b07243804f4396ee39f45af4f418d1630ea76ccebd1db13cfe241849317753af645a8d851d793cce7998f3d98c21f3c6274f3b9b0a3ce65e58df917913cde40b87ac9e6b06b40a94f338e3a313a778c7cf0e393b866308c4f17fe10c46e74ed997a636ec5dc4e9f8e3a279a575caeb18b61f3c6244e9196c637363278bbc9b0b124c45a4d5d97aa2c663278b64962b2df4588c64f18252c365cd8c591b9a2f42584c5d310c21bae04486ee8dcf1bac04586e6960b021c04186ee960306c40854acd959a2bee326865116d12b365bc864f181d2af65668abc813307ac1b8404d8132013257bc6170c2a169435c817f15e701340954aef95de2e041d48b5e95df0efc1d38b6295d71f243ec8c4695cf19445b84ae38d1630da56fc68b184d2b463888713003d298e5318ad111312b6e56b86b90c252b5e30b81830c252b56082839495a3226c21b868b17512b3631c865116d92b1631c8a4c952700645494ac19c8222643ec8baa957b30c431d8b78957310dc3ec8a9f1b0e226a559c06702a52a8e5b083df17392a7e1018d009537))) (q (q (ReplayFast.packedGroup 6 0xd1c3538625172e3cd45fd88d718c61f2c5e6849307420e0c1c080e9181e179c3c18637186218b430a86130a6202ec285856304b20d9a3e5c0610c4a417c5bc83fd0f953cd61d989fe8f971f2c83846a38b2a1a8a312c6251ea51f2e353861501a2036c3098e8d1f961b64080862d09fe3cd4021462594f6359432b8605077627fc448864d0f0242fa2f1c5e30f9621ba2a0cb550c2911a609b866a80c3018423490e918d10036065800d0146150431250e9916222d42418bfb11ae318c40f8c551bf21c2c62e446980c2361423488dd179e19445bd83d721d143ae31c8c32a1d32dec6c28bcf116a11ec31c8fb91865439e0d680b8a1cb2d54340446980c222c445a848308d22e1446b8b9521c337e486ec81f17261c2c5c84f4f835a1a02234d0c300c24374870886311c211a4373861d0c9a22d4241847b07fa3d3a800cf5b200111a61dd87811122295c6b88df9068e1a9c746864d0c26185405d836506ce10b410188ab180e169c23450e180c24382871c1cb12162502870c8b50906193485f4f359e6a1a0486fc7131d1d43760308d850c9a2b3463c90db9f962ef2865c247072511a659a8c0b08d2432a5aac175016a00b2564cbef11ae30ba030d0c3068e0ff435e86c300c22e5c6348c3f15922d5435386790cfa04b465988b321ae43645fd88d718c6206462e85790afe11a445590cb194a14a40ba8618a1b30d1c2178f310826264c4d550d78d8630fc3638c310d7a419c1d0807d21ab35c48204cb38d7a1b0c61f86a70cfa1b1c618849320ce2f34088862b19661852030c65100c1433e1018c4c996704140ba802c80c3430c3268061182131be3b7822d112232cc7b440618c9a1b1c3618f530d7a0eec86788910f024304602834707fa1a9c03e8e8d0cfa19e4309861512f204b42cd81751322104c637842d00c222ac4018c0ca183120c86050cf8d7a0d1c1fe8a571ae2301403ec6a71d1a184c30a867d0cf202ec0ba80b502a614042cd8365011601f42168583194a22aa860c4932182433c46b8bef1f963cfa869cbbb16ce43467e58beea19f4304866cbcb1f9630ba6afc34706ca104c20880c3032e357a865c7f3115543262ca8cbaa18f190c5df4db5868e10d46da501b868e406a862c6431711430e8258f0aa1832dec5b388d716ed42fe5f588d7181942f621c889b0586104285dc497092a324a85cc7e514b53e5e1a68f96a16f120c85850b5976642ce3268ba28b33166407050b18862072426b50af9f962e741a69040964b2c940098017002a27ea856c639186942ae5348e409e071a5c78150a986ca02ec853d0951c8142963268c04a147185430b85a50d7201340bf812aa14318e43268f4f959a300c7a78fbb17d5427e34586c31c82427607b88b493031a5c7208a671a42190c4c088b4a1373c2c1a386971c82190c5368c3f213317cc4db5097832602ac0a050958d0a1852849c38517a142461168746a11f1d94390508d832a415a845c1630825422600a89e4a10f01d414e507b979a2fec5bc907116aa3f2c7dc86dd0db212ac7495069802a28d2833cbcd20ce2de27fdc347086e39043429085116a3fec53d4d138d9610dc44d8d131c821a6c806834720f623cc002803715ca24d41c18141130a264c209500d868e10dc806493d8cae0d1c21b9069127a195c1a384371c82226c34d8d1320c6421445a8a7b14f225f44c389931a1a0d942098909014a415c490819301960e0c3288bcca0d3195c1a3843720d224f65368a6712fa26446908d0d06ca104c6be88b5014a1b2c0a089331242032c4db893d001241f43288b52a0d30dec32b8347086e390444d869b1a26418c84288b514f629e44ff897d132634341b2841311e602ec05289230196194483450858de23902806cf1914da299c4be89912019420e59b8aad0cae0d1c21b9083116a29ec53c897d130e29a44c983831c82104c0c9869b20ad420e57a8b37155a195c1a386c720f63054840ca69208141fe78c8d871e1941f636486cb068e10dc83d8a6d14ce25f44c88d2106ca104c20888b3017e357a83dc6c90d960d1c21b8e4111361a6c6898cbb121a324c516907b116629ec53c897d1326415c209507b868e10dc41882f3104e10443f3899512fa2a7a689c3471a253e167c280caa0f31af43638fcb171541de05d8368a0eb1f6438f50739f7241c682e8c30a0df3e6c1b4506d90523152835c1ff06d1419e35e86c71f9630c27bbc43712fa0d1c1b28fb71a1a390478c869b11e6419a2b3c495092e0d1c21b86c9115e245464988ed1976401c2b387d50f5932ae5df8b6b1f963052132d063086e0d1c1328a6d12fa0d9405d8a9f14e2281c5338d211aca120c24a8493092e195c83488910c9a3ddc3b7878100b21a740b28af10c9a41ac38085b5195541ae35e906b18f23f2c57d506b978a1c0c5e35069979a2fec0268c0f159a18dc1eb8c310202049a7bbc64d15e210dc536897d1d1207dc1a383651f6e34345388a0714ce34844c88495092e3ddc34d86f120ae32ec48288b1082e324c4b1882f05393dde3288483092a125c7bb8cbb127e324c0e586c90b6a1c027bbc6510906125424b8347086e41ac45890690bb220bc38090071eed41ae3288495092e0d1c36490699216419e491906684cb0d1c21b8e411e321a1434d906304ca25f46868fb706ca23cc05d892320ca) (ReplayFast.packedGroup 6 0x374412a8b3110ed3746074834706ce3a2405d80a3086a048c06581b712461c0434488f2966320643858bf6954f1b0c705897d11aa0f7c44a875d154e01345f585e710ee21bc81787c501762cc41b4842d1ba2409e34288aa9ba3179c6e84b318eba080c12a8fe70e8e14e42988c8d17dd2a9e1ef88951662409c101804d17d6179c81780bb01b60da4553842d11561a146e8c6370e0237445f7502f824e04047ffc63717dd3fe64c98347187a2c2c5618bf9090610bc1d984d706ca3a2420981c7014a07dc7fbc0cb123a3f1c4724e8d8d46018446988d5068e32cc7468483085e0ecc18f88b509aa1af43618f6b135a2dbc31589871f9603a41c18bc29d1b018446a86a307fa2fc45b386c3116a3b6423d83df1f7238d65f7863717d532ce61e8ded17f1260624188b48d47018446a86a3150223f4802907a8d470ee446988d50d460d1c45a88b31ac21b0c3658afd167e2fc461e842f200a436441389ad121625f449a8db506ca02fc0a046a391aa0996241907a80fb018430283470cae099403e8cb314f629e453e8a7f1e6a25f44c38a3f140e2ff446c8fef16f60fc43518bcf07420e0c0748895009a3e840938e3518991a8e632899315962d5c32b8605068e35ac82589812136013460885e71d1a21bc351843521152606632881913013a362f386370e0230cc6e8c1b71c0932ce5ab8b130c0a0d1c45a8d7d1ac21af43658c330c5603a47f78b7b1f962f3c1d083832082410c658899313523fdc5fe83f11ad622547d08fd3189901f6132865700c218141a388d511a61a9c65988b314f629f479a892d12fa261c51f8bf9205e01f45b386150c2602ec7468bbb07420e041b3836504aa10b46e888709d1b142c1ef8895206e3fe41b4842d11561f143998ffd17e501f61a383fd0772044435386150c2601f405d8b5506ce0d943408203085a172c5f98fff115532ce353806111a6235432b8605068e0ff48358cb31d1a29ec79a897d16622d9c5dd83a10c2a02ec06d8365154e37ca746c6a71d1a22d435e86790cfa1854309850116aa036c06881530116437c0414cb38cae18141fe90a11e6a32ca850c6a7116a1af433e861516aa036c06883df02a606ac0d48394a0d7018446a906b20f7193c5f5506b8d4e195c3028f3521b222d40968f4f8d7a19f2659cf4f17f109960308cb314f629f44be8a3f04ca0e741dc906b20f5412e35e86c72095426e18d909b10ed41ae2418497068e235446986a7154a2cbc5768bf9205e185405d8f4f08663fe41b4842d086a22ac3e2901e9ff3097c43b85e717d510ce1a3843320d509960308cb314fa28fc53d897d0906124c7fc8bfd04ca3fbc83d509b8bce304283dcb7b092641ce5e7847b1f72417e619905d8c6e30427fcc483092e0d1c46a88d30d4e3cfc5fc8ff916ce0f7c30a8613112a02ec81bc36506ce10b410188ab0e662fca7fcc6a7205e2bb45978fb7068e34346da8f4f203e1f14455842d1ff140be3c18bea9e9f20647a74cb38906124c8178cb30d7a1b1c457903711aa2f3c5bd904b9f9630ca81bcb6721a23afa817c483022232cc35e902f17fa1a9c7ec502f91aa3fbe3278c109fb318545aa867c996722c46598bfd11a62fe46fc8f4f903e2fdc3858bf49e1715043404cb391b223546328df91303207c62f870b18ad18967a7867884cb0f6446a8bce80c318945cb8061112e237413283a1179a0ee45bc839d130230fc84f847b20e526063128b9700c2225c46e826507420ee41ce84cd20f524f649080ca84cb2e5c21b8347127a099461089810d2e390453389911a42104c20888b3196622d249ecb97086e225c1a3893d187e3d8c84f8e41092629b45e6897d06ca02ec82f8b7907ae428a659c2f3205d18963128afb87763d4a312cf530c863c2c030862514f229a4720868b15f518967a986430c4a3c2a132d09b20960992312c061112e237426686250d862bee852893d8c0a0994806860504ca24f2312c3fd116a11ec85040798bbe15c2030c06100f218943e5d0371841189653d8d65218a0eec3218fee80f3018453d897d068e0ff403c86bd0d861f2c5cb8c69187e32cc86b83b900f901e603083470c4a1f2c5cb8c69187e417c57d8c551f462f3403c83b317f6235c82e40799f462f345a98b0f18d2181454088fd14f2264c53d8e0b12fa0d1c7db905d11ae2fec241842f202e3fdc209841109aa3a241b28079026e04f40fb826104aa032c6ed8fd8a1d3258c14e505d96f229e453d8e0b18c61dac40f89e10bf21cfc6188f758a62323257dcb9715f6235c5fd8f750e06312a57dd05f16f229ec4c3834711c241746188afb009a43045e68493070603a4315862d0b9e151437681a7024603443878a34a1830f5c85fc101217e3ee257dcb97073a0e8457d8bcca17f139409444698d1a11a271ac0bb1c6940162418fc1885e3cc23e5c7cb1f7b193460847cb8c4a1f2c7a94afb9f9604047dc862d095a2b262e786ec924b24944ba47cb80c229ec6b28651150223f44be83bb112218e4326877b0ede1e045648afb0f962f1c629849311ae3ef45fa47cb8ef61f2a57dca7b1aca2bec54088fd12fa3f2c080862d0b9e1bb40d98fb907ae1f2c5fa84831f792b263c083bb0dce2b24860842f1f811f2e3818c068c4b018453d8d650c4a2e6463483bb2009189632b860500c229ec4e5898712fa)) (q (ReplayFast.packedGroup 6 0x353c2a68616a1a330b43828c28a19f1b1c6b586bd10de179c5b490db1805433618d87e110e14286012802706d127ce24a88f513e63d6c7c687df0caa1e0c437508b95b22b947e58af8a0e7124c23d86c720e61bcc34e869b0d7a430445786c921763e34850908aa1832c6c5938fcb1675426e8668b7692d31b2c36188d9086e0d1c1dc907f0d46426c8428a6d14ce25f44c883651a023edc2098411017e07dc0a0893512d23484459882710320a7284dc3b9068e41fc21b909b0de239045368a6f14ce25f451f8a29132234341b28d011f6e02fc0fb90c1218b193c57850c1915e125436586c31eb6159c04a8d6b10ed42a685d8f8d154e428618d87e112fe28fc43a509b89260d1c1dc907f02221b0c35e843707b23a645728a9d164e2ca47ec86850d4a1aa4720806b14da29bc53382bb12fa28a44c883651a0241d605f81f70acd27c631b8c0482bb242c85d89f112ca41d40ae90e2a0eb1c042f38655206f17e44db5001812e024c3804f9d980a2a0e31b8c2694c70ff47208f1914c61a6c34587e1156a2cfc7c64a2da0420fc4249909f16dd1f9e8178c2e8a3f1a2c720400980c22364302807d086e400481b8a7b14f229f4496897d1396382c5348993147e390478c889b0d0a1a6c3f387e10fb228b47ce803b15062b4c0048035121226fc578851f0bce1e0c2b14f9d886e226c3f087c91c821a6c3428f19068e3e747fd84110c2a02ec1b4826304be41d440f909aa0eb1a1430a80bb06d207dc013907521371bf443b5075904e0a744b5890d16961c2c5a34f9d886e226c3f08e410d0a3c641a3847b092e124c24a8f9d20e618547ad80bb06ca0da4131825f10ee209440f90749f3b125424b8437068e185405d836506d2009c12f8f5b04c621dc40f8f9c9eb7025c7ad4a2d873a40842498ffa8fcf0d1c5618b4f16ee0fc430a80bb08660d941b4890d04c6095c1018a2d18921f9c6ed88950f12314a81bc8b51b0a11ec810903715b22b947dc8af1209718dc57c50379b0a408445a8495092e11ec45888d9099a223c81b8df9104a207c825907514da299c538897d1322281c84d8b1b164e3ee459d509b892a125c23d8605086e42ec488896513de428434e909b02bb015c1a3816502ba0da4851c41703ee0a72850c91113de1814871908b21371c042f38654a1171a1434d861520e602ec2198cbaa0eb225421b8e411e32226c34d87e10fb241cc7ea878916e22f147dc8c28a0e72a745588fb91521412e6c2902111b240dc458881f209624b47ce506b8c6e2cca7cec8950eba18dc7ce8c07209f080c83a504b9162207c41288b5092a125c21b8a6d1c823c6444d869b0fc21f6444a904b156e1e2455d504b9faa1e24821c637180d40de45a847b1b0a2f2c5bb902f1f7230ba817c637181940b621b8e411e32226c34d87e51209400603e8437068e0ee48008a7b14f225f453490a8a03702ec84a500180c201f446c8d8507721a8c55c90011e761c145e2500191621a8c40f83b915720f6480050078f122252800c64f112a3e7460346a38c9e303203ec07d0d463fbe7f78b889fef0ed480d4fef8c822e1a746c17b03a51a8e03e8b9907fa1a8c35e86c30d8e2e345c586a70c5619f430a81a9016e2d5406d81528d47181403e8061173223545c2848315ba2a5445a8a7b14f22a044be88fd200a2d7c3518b8d1d1a2e041ef8b870c6e2e2c7e58fb9020218b475b8ac89d1b0d1c21784831326104c09e813708220e7c709836503be3fda351ca8111fa40145af8347085e120c53c8993082604b435386810cfa185430985010b960344747871313c901f6030807d0d4632ce6598c229abf0f7c44a4cb38c823042351c34711aa234c3518cb31ba2120c21783b3063e13544d689ab135225f44c98d2106ca3a247db8413116a22cc6b0815f03ee065c361882710322bf459f9007192532ce1a38c1f187a32cc2f98f7a8d47195c3518d5f14f629e4540899311fa3a347cf8dd09f43270c29f46959926242c34a894120013a364be8347183e2c2c5618bf9090610bc1d9901706ca3a2420980a503ee40b48274d5f8cae0d1c6af8e8d0d963744241842f07660c7c45984d5104e20644d689ab12fa264c7db83651d12104c20880a502be07dc6814e8d916a120c6e8cfe517d9357e32b8347183e2c2c5a78bf916ee120c21783b3116a35f44598d610d7a30bc7e58bcb208235c44c990131abd1a8e1dc86a31ba22a0447e8fa09ba30ee474688b3103e3fbc4be8dd120362a1c60d8ff98e0630627f7c9ad1f4340146e84e8d890637463228bec8d47307c5fc8483203501f61a3860500fa1a8c5898acb18821b0c6e88bfd090610bc1d988b514f629e4540897d132623f47448365082640140fb8137027a3fda6e8c07d0d46310436180610c0a23646328fef16f60fc47468a7b14fe25f44c38a07009a30442f386371866430444a8bcf09260e847d090cf16f62b2c5ab83471f6e0d9c6e880bb0706049c5e781011f4718dc6194e8d80c201f43518c411fde2dec1f886c31b0a41cc45a4aa7877236d47db8cba8d47181403088d511a61a8c7468a7b14f22a044be88fd1ff22a9c7cfc483166310bc7cf4aa78c0a23544698a7914f625f454088fd1ff229fc5038a7d147e261c1a38bf1154a2cbc5b386c3154e3cfc5dd83a107060e047d18fb717ea01345f585e70f06) (ReplayFast.packedGroup 6 0x22d46be86bd171618ac074843316be41e45c0839f070639b465886f51352135a219c111076a42c47ec89ab0d0a42aa148c8d9170a2e343028a97164210dc1a38a7b14f227fc4be8a6913260e741da8e411136104c2088b5f0d0a1f14096828f0c2a184c44a80bb01b6221c1b481f305c601ac2cd86808193427c06488b310324372131ca691309032654a8b1f086e0d1c53d8a7912fa29a44c98e411e32226c2098411217a1a1434d87c90fb22424479890d129e24d44b580c90282002c052820906d1032603a829d0c2a076c83b400d80c2002403e84370926120c5c08b8511b203245af90790019032600480c884bf179c5c340c98c9e2e1a006cb95001a29e4534889b0f921f645c98705171d00365ca90e11161002603e843700c20d1c004800d213e097c46c80c904c61a5c7208a6d14ce29cc4c389911a4223f420988b51afa358445981970d7a181c2b38095165e2a1486042638192427c5f68c17076627fc80688b51afa420c35e8caa819310dc1a380c90772427c5f6826313fe22d212fd09f086e0d1c12f82910d7a1b2c36486c708661a5c7208a6d14ce29a44c38d211166181c2b38b3b21820e848204607806e00e456c8af907123f2c5724567868e299c4c8841105e6104c536897d2142242c649893520aa17dc2fa814103ee4142219c25f05221b1c35e909f182e32ac1d0900d21050a4621b88b514f229a4720889b0d2e307c3e487d9183a1c1460c425fa13e10dc1a3825f116a098c064c697019209966c38e4084c70ee40ae834720fe427c5568af520f9097e1dc815d068e41fc21b8a7b14f225f45348993214203246808fb71c82226c2098411183e07dc34d87c9121a415c4b59086801b120c0068dd081930ee46b3400d8926236400686bd0d8e03241328cab2182422c1a384371c8229b44be8a67132229bc5148a3f115e0a4412f83471c8229b430389b684bf0da4131825f0dee190443b8c0c85230d1c21b90a10d8634041b28fb7202607dc061856684cb1a5c65540c9886e0d1c1dc815d01922bd434b80c71c8209766c3836482bb191459b40c9868e0ee483f86c3086e03247208a6d14de299c4be8a291322428468083651f6e41d2064c347077241fc45786c90d361a5c3798aad2152307a006c493086e0994810825d14e2281c516800d0d16298c5338d21068e29b45388a071322223c84c88b112fa120c24a8497068e307c6fc882502b90036531825d14e2281c5168a671a4222c44c88a6d13da25f46c78483092a124c24b8437068e032402b805b03fe10cc34a800d018619044f990bb11ea2454871893113be240c4ab87010282011c2f48417103e0c6c4348291047209a2006c483092a124c24b847b177e307c5b58825103e42ec47a90e3123e271c3808fb90196179c60a85fd00191a5624a8493092e11ec34b8bbf183e2dac412881f217623d448f89c71f72032c60a85fd0c6e0032064c25d14e2281c5168a671a4222c41a3843714da25f48508aa70d2a03241b481f70c822bdc4f990ba95ef17d44db469591620d1c21b897d2142120c24a84970c8227cc34a8c0c954f124c23d8bbf16d63ee47694a6395ea19045784a2d966e1a5c80049f3904a303212ec495092e10dc7208f1911361a6c34b8aad166e2bd460f87e10fb23d6c7c68c19104a22c453d8a7d1c163ddc51f8d6b112a21dc3c48c0104ba306c29b874684cb124c21b8347077209945368a6712fa348454f83651162031c5df8c1f18320f6440f9007183509961a383b920fe125421b8e4111361a6c34b868b155a2cdc57a8c1f0f921f847c6890d104a25ac4588a7b14f225f44c98d01211a428a004c07d086e225c03083470c0a002446f82650d7a1b0c36586c713e628b4531900d1ff629b4533897d13220d947cc841294c70ecc1d090d2945b0ee47fd8347077241fc361843714da29cc4be88fd214242c45978aed20f927ce2418f3f17e22fbc7e586290c562d9c7ec810507721a143548e41005a29b430b897d09fe2a7c524870917e509963028437068e09944f9909f116a29ec53c8f3512fa29a472086851ff618541ce80bb06d2080c44a879317e527ce21b8347092e12542418f3f154a2cbc5768b6707be22543ae87930f1a2fcc5fa8beb040625a4488902d14da24b44be872119820da24b4c8330a6e380c6cd42658772099445a8a7914d23fea004c06100fa10dc44b834711b2002435e86c312d23dac5a08c3d13e628b45b78fcb15ee2f0c05d8493074243541b249f38d862cfc57e8ab50d921b2c1a383b920fe41f424988af14c642ec5e18a6d14de0f644be8a3f1ad62a9c7db87df203d25a636386cb0d86236421b834712d227cc6899073074242148068a6d14ce25f44c3899106ca0e0c20980a501ea352484b50738d8e1b2436586c30d7a10dc1a390c121161bc47208a6d14ce25f44c88d21082610444598827103201ec485896b126a41cc0a0805702be0a740fb8368a0e7002c05284330539344e36386c30d7a0d1c5618b4f16ee30bc84d8fcb0742420468949f38d8e1b2436586bd0c0a10dc447834707fa124c45790212136430484590731c8229b4537897d147e35ac85090cd13e6056c86787c90fb24344314862b112a435c5b18bc9178a03fc07d878902a6353c341857f0a55435e44a862b0c520404083810516ea2dc40a9802d0f12)))) (q (q (q (ReplayFast.packedGroup 6 0x387c458854f0e7e39cc7058a3d0de621ba2a7c81f1c3e22c43af87d90a9e16f44e38a3d147624b4534871d113213c430689c30c3e14fa306c591137a183428d50a187a60e4a4e3c81f1c3e22c42de854f007622cc857819d0ebe1f647f7886f11ea271c850871d199629bc3798898a14316f427886c70a7d387e40f875f0fb229ec53c8a7d125a382c5348a3f0e3e1c744028d831c3e226444d8fef10e20b2c0ec859105d205bc65d890d12e225441908c99040d153e40f875f0fb242844588a7b14fa24b451f854f0e39428640f90b7103e1d7c3ec90a1217f155443750a18076207c3af87d9147a28ec51c892d14d2348438f871d100a226444d88b3059614540b790af1976428285bc75f0fb23fbc51e8a3b125a29a438e8e231132142c59b90b58d0a184a857c81f0ebe1f6417a82eb1b0623fc43850ab87c63692854c1a90211428e386870f141142862de819d1925426e1c182f50709426612283dd0511424e05f834b06c9423622083b512fa24b41b58363018a02fc1a4871f0e421f8c3f2850f196d355e30a8617030a355a67bcf5919ed422e3bd8890a10f005400b803e924f0eec49350858f0a2242841c62d0b9e153283fc50b0c2541f63678c28a0f317cc3355077816600b266fccdf06c941d60ed82bf0539415e4ca8a7b20ad41ce3ec886ea0af10443d388b2a0ab24bc84b505194ce26d43344997932e29ca816c13d026e032a810c31709a9359e1da8d66a02713fc2944e558eee395212cc3b304b139561018e54a01b22c46fc881f18a1400666589489ff7080c1354fef812e025443b4fe1892a3f6e41388b29a97201c6a54ee1a06a080c5a14e3d925a1c7a701c26f04d60ba41924af78f8e1c7212cc48304b23e9445a467b87760ecc5fd4259885e3efa12bc3fd04b22edc5bf8e3d15ee380c46c8ba10906095c35e86c30d8e2ea45d3867b1aa629cc53488fd1c0a2d847e58ee08cf71a1434b8ba50c2a18ac309862901663f6407f80db023e054c7db867b0b921532770d0af074e2e7212bc8d91742120c2188b7f116a29ec53c8a81125a382c53488fd1aa61a1434b8ba517463814309850b1fb63f847708fb7175a22543c9825717553f863be877117561c0c5d64fdb96c21a1430a80d10c26120c7708fb7175a20a45d785030e2627ea7dbc78d11293b861ce86ff09ad38161df90b684af423c3a0825504ae1352701ce3d04b22edc5918ae115322dfc5d88e050d961b245d187830bce3edc77089111f9e299c6908e0311653b8641383151dc13ede3638ba70d7a124c5ce8fcb1f6d3f3e7bb8f99120a1a6c3ef88989f331a7421d889c9c0b38f444b88df04b22ec457b8bb716fe2e8c3c185e7009a3e6445a8a7b14fa382c51f8fcf10de1f645d5864f16c20fc431b8ba7112a1e245d6874107e2088c1168b9d0202381427283989f9f380c5d84f9984b22edc2498b9d08f638f457b889711be2e8c31b8ba71f323ede3278b609f330f647dc4f7788723cd63f0889a9c3f360c3ec8e1f0e3d38f612c8bb716fe2ed457b88d511a62e845d88483063e2e8c3c185e71c7a3b8672d88b29c7b234c5d88e03176d37ce3428df29c07206440f8baf0e162eb26a4c3bf0392136a689c22d1ed12d7611387409683184c590c5010b3614a257bc259216910ce5aa861884b3002412c843295e718dc61a42599736096402683b317fe0ee45be83a117a20e746098637217e30d2553c4e51f7128b671e870084b32e6c7e48c6b04b2313c55c8203153e319c4bf8d2f11b2332c5398e411dc21a5c61286850c26142c84789b18e16316212cc2591a5e29cc72086850d2e309460986150c9e184c5be852301a21c24515425984b22a5a12dc8d918cd096621b834706ca02ec6808b9b182626c435e86f70de2193c31b86171c822df461a850b14da3f2c3158987139618a45e880e90a620e1412d82590ac526c65cd8fc918d6340421b834706ca02ec609804d112e26c45ff88df0f26193c84a8b7d1c8222545368a7307be261c47e8bd1145a11f47ed49b19f9231ac21b834706ca02ec60988d918ce179c327909516fa39041f8812b14e206dc37cca070e0110ce0048c6d086626c45cd88d517fe234c633831f076610bc5538d7113561be426e4aa793622e6c46a8bff11a6319c18f83b3085e0d1c1b28e8901761bdc51689ad130e272c54b86bd17360a4430b8f6b0a1618a43158c130a6203a43c18563162a09647e59092936326c454bcc2513e7190460949b1973623545ff88d318ce0c7c1d9842f136235c44d58a8514ee13747e78bd116fa06dc0268c13025218dc0808c3493632e6c46a8bff11a6319c18f83b3085e2d6c58b8acf068e0d9474480bb03ee0a4462186150d0a28b44d589a91362264c4ec8a0713e6071c09b80c108d21c0420985ff0bbe11fc2408c9493e70ecc2178e8903ee0d1c1b289f3141528b65cd8b5d14ee13747e78b7d036e2bca505c34712ed27fe0e480ca93e7181458b8acf0c0217fc47789231826193c06549ed986a18dc60948af91fa282a434c5e50b2621ba37ac12d082d1a5605180f4886700242198c6a8c0f3f841c2456785d609b2219c0091f910a4635386148193036c30a407d92fa0d92006c7df10dd0026004800d1fdd01863228b5e801b002403e8437112e01841a383fd001a427c5c680c9172a23642398b850522) (ReplayFast.packedGroup 6 0x22ca92ac6971131494e16482cf09b949461638322a49f0f4c7db524d8f9e373c38f842d03e60dc2925c68b1d0149260f3821ca1170f0484552478fba2412922c4890eca490e11692419d661d0291fc8191e563b0a91ec68b079248ee3618dbaa473141429552378f32349a91ac44124670d141b252318d422272917d14b1b7533de18b8cf6a45b1f8418e8870a45707b421552299a0a132a913c4311135489607183768b83110c26a45b38b661704437522383e61c7a910c4891991487e2bf8678a43b0c7c26e521b86ea02cc75052198a0e14aa90bc2c909a909de1cd82770729481e40b87c719f1386623d8f30967b05442144b398f9e1c7a59ac3d507292c762208364811f27742f440818fb2481c38e4063943a29f46f2405f80be018c70c8b390c26140c294805f1c322ce430985030c2a020438187090a56023c59a80d101662c74316863f167948568b684d6a4271bb431552118d2e394a473c77511cd483e0a88680a41b3a9434b8a3b14d2394a905c5e70a2e21bc904d0af0e39481e6658a6f113148162818528a407140c8e1520193c2261466451858bf23dec8c2435791de0d5a087c12b025202cc08751ff81ba18528fec4a323fa05d464f51fd879a0dca69cc77d040634e454351fb88ba108a8fcc7c70f5947de5dc8be91cde2f828fac39722f20e528f9c37123e3116422d806aa3df12ec8f6c853118947ae1758fdaa3d31e4469351e7913222743ef843b120947961f483eb0091239e3e388e6a3c71c143858bc50a9e2f1a8f0c5a9030a01aa7efc5ff1fbd3dce3388669032a058c7b951df925a1c828eec7e31bb12ca659480150026005c52351db8e0e1c2452351d9916635848c082ed1925475e01480270e4947566438ce11b95474e06b80df02a943ce879867ca3a32c7400a8017002627da8e7c345073e0e028e6c817175d472e8e38381070608b40778b72a3932dfc5d68b9d17622e845358b9ea38f30ac6898bd899ef0c7465e4aab955633da86ecaab21b9421e55590869a972aac6a547f795561fda6abcaab1aad40e65559038a01f2aac807408595560212582caab1609020e5558082807f2aac01f40879556021a020caab0081010e55580429ebf2aac7af4eab95563aaa406caab10193c7e5558f1e9d432aac75048039556200a4bdcaab12f501ae555806a994b2aac6524cc39556330a8e2c18502f2109a732c3a11cc93bf653489e111323c6427a869b0d2e3bf28e1c5a70a51470636788b0a37f167c2c151bd9e9646ee8dd8a4c9e972aac7a551bb8c6e28028dcc59b0b0146de16d833ea36b0c4414351b382ee054a8d8c2d3056146be0bc81549d5b0e941a28ead112146b61b9837707d208728d5c9f70c8a292a8d4ca01149a18fc4fb51a795563d2c56251a583be08da8d0c4411145296e38f8a5b2341468e11590310e8146860fc8cb6a33f07f41a48366a33b0f541cc426584ca34028cdc1a90215466621e820506d5465e36e862aa32b14ac31849a3934612828c9c6851add4646217834714a1463e083839aa31b153c00f518b905222ca8c4c50f0e41461e18884d4a30b1b3c45a50998f2242628c1c8510dbe23128c0c18f032222d28bfc7590c6145f643e88c4a2f70f5c0808d80a2f30c24126517791fe21da8bad0f722e70c7c2208ec8a2e313548b7c89b22db29a44d5516985ea45a28b5c1e103b20d8a8b4c2e909a9459e1a885f713c1459622e8376a2c71a3c44e5161863e457e2f38876a28303a48a04fb5887a3ed28aec43d06c6456e16284d4a2b31a5c7205157855a10aa8aac94f0411454e2de873ea2a326ac5348d6ea29f0c34265514d855a12ec215514b888212241a2839f14f62a044be898711fa0d8c1c0914984aa451e22084d4a28b0acc2145143868a0e7c24380f30705404621f9010a28306dc0914da9873e11f46d4513f903222ca89ec1a3021d44ee3ec88a2a273080c724513784ba226a89ac82f1221066e24d8383033622d2899c591113144c618182b29e6b111c79a512f893603b41c1512d8d8622d4335847b025a1092895c44d225323cc4cd512789e615ba892c98b0709448e479899b089544865628a34a23f25dc52a511d88ae108a88dc4510845446640b8d36a22f11ec35e88c4a02f120480b5115892e3c3a889c4db02ce1352888c8250d9222c2887c1fd0be94436121832f061d442e12084ab073144261028362a20f081421e8362a20b126478988b2a20712241c04fe98ef6080c6f8cdf111213a667f4894b040d2abe07f81d295572aac74c8641155d2a1618f8a84a20314e471750ff84061ddc18f8e3d135a135287ec12b024e43ee0d181d2a1f3173434150f7919e292287ac7d9003d43ce2e58680a1e3069c0e950ef840a1c7a3fbc7f70fea01aa876c3eb21c703741b950e180ce019440850df8a7614f464a50dd88da11bc035488d9316223286dca190e81436621282d5085539961a2875f144629441168a0d088233f46588741070a0e040cc8e64a1af10c45354d1d90de347444850d585de077c14d50d3884a10a41828f1aa1a30c7c3c08876a19f080c71e507fa0fe1c72860c77710321c7485bcec3215f35b451d5001888a070c26e4e7387a60f4455e4e5f8972108a70fc58b0a35271e800871c93870d244db46f38982042a30fc2231cbd183622387e51135153e3ec875f103e)) (q (ReplayFast.packedGroup 6 0x29e448989b708061eba874c47d21d14eae21481ab02a94ea622a845300d54e9e45593a588c24e8e22f806aa74315a465e539f8a16186a1fbc37107ee0dda725cdcf0f9e392a9ceceab22514e6e25183929ac722cc6b08d62a42f0b3c90b515b8596456a9ccc3a7069e0894881539782aa01ac0d5845f272b0a94211539381a218528f0d1e1171e1dbc62251e18ec21dec5c8405f80be47828f2c05f23c947ce02f91f29557017c55550dd80be4372843c05f210d352e02f8d4a8fef017c3fb4d5780be355a81cc05f2071005602f80148027017c009401780be005a7b0c05f1ec13aae02f8eaa901b017c4064f1f80be3c7a401c05f100525ee02f897a8093017c024404b80be012a035c05f00d5329602f8ca49987017c66151af8852108c0d591ae996b1dbc1168cb511214e463b082050e3e0b3c1b1538f80be403c0098017002a010c3ad538d8ec21c729c5c7ed0f854e2602f86a90d4a01aa9c3c0dd270b05fc30a511f868e0edc88f8c8aa6e30f4406e9370826324240988914a7070ed484953818e0e1c2451a537f85be0dda834c05f002e41a2749c05f0dbe1b84749537d80be4df437286e300254df602f86e50dc600547b08a34a6f7169c2d48618a6f3319c2448bf89e8f189c7a3537799fa4d129bac489070543a61d590e911214dce7178cd9070547c602f91f0a6e3017c871837515564dbe16e818508ed4db617082df06f14dae8b69226a6d303641f18372a6cf1a5c74053658e1a1c3c4f253638e121c1c4f2536180be01ac4bd85770cf1422602f801721114d7e10c8374a6bb1f24729935b9b2221ba9acc5cd26af1a0c68d867926ab05e497753538c563c8605981089ae712ec2118307118934be0d98f20899f0e84116876504061c845068a1519fa32c44b08d2f0e821d141c083852346099c1b183670b7e066416384cf02d624446b9535191724d3e7068740a4b3207c92c8d82a69b1a943404df18ee637c29a5c05f002a004c00b89a6a68f4d1c3e15349923e24a29a3c713060a0ac2998c3ef1e522eb44678bb711b22ec453a88d526614d1611687710e89439e0d890e6a68717242828580a68304141cd533f8036042a99ec85711894bbe0d492eea6771f245d753399b9e1f3c74088310e3e47740b782cb19761b2c6495337829210a299ac1af0c554cce4148baea6632eac2a78bb4a65f0ec45ce532d8bbe21ba995c22d0462081a874ca6111fa29546588a57132629a4218834d1aa6489c7bb8f69082610442ca81630f9224148b481df21d14ca608180828b33170c2cc532794f23272992c493069a0e22991ce2d11314c8612b8b9ea63f226407b8dbaa63b153c5d8531b84822a2a98cc0af027d4c5e0e08f5aa62b0a3c3d753139cae03dc91353118c822e8a987c81526154c364f08a7911754c2e7168e80a61320a467c530781ee2602982c82924894c0e69089b5116a22c433482f90b76358a980cb9f069a2e7297fc59d0b05374e1cf8dd2a5fb414c44c52fb97c62f745c18bdf16562ee45748e64a5f32f741018b82a5ef0e7c1d98b80a3932e845cf843123914bd6341867902f2054a979c0650d754bc65f187d917b94bbe05b8152a5db2e845ce8b61173e4bae1d4847d21614ba63b1875f18194b9e02f8013210d4b9660d92e38c8a2dca970c64516ed47365d891cd17594b7e39f87650ebe2e5296ecc1f25b7190460652d98c82302296bc2ab084541368268e2ea5ab19145bd52d384820e4a968c18108f14b3e1ee842b03da0932966c05f002a005c0098a40a5970bfc14552c998522fbc6178b8b08821f641d98a50a58f0c2c80752c5820e18aa961c64516c54b063228b6ca01f017c80752bf80be1b947b0801500262ca4020803f07354af678188989ccb1f6473252bb86b24ae288cc76b22314ade12992b6a1831f1c860400986b20022910c3a924413a0e1d18e8290b71f4c877485980be05d403546b790b2023442d46b38d66019c35b52b984a6095a905c775241543fe1d990fea56f22b412b52b58fb23b22930c77524c1437e01d90dea5670d6412b4009915a00227e2c0391f893fa61dd8fe89fab2aec7ea5191876646427dac3b31f693d463c28f50a1731d9485c52b18ed24402885c3d52215387e2798e1ea08b0c0c82252398b9248e2396c72d240546c60f491b0a15302dc85450a38e16428a957c05f002a004c00b89f4a55b017c00a8013002e29228cdc0b723354aae5cb824518a935de02f8d76a01f005480752a989263da2953c01904263a82952c4411c570e7c7154dc78382371a951c0bf06cd4a862f38769102e285c880529f947a39f294ec6c71bf14a6e25c8392a53304041e88396a52f006401652959d42486c00c91f49faf1e0c7eb5293886e44da063c0c707460d92948c43115094a3e3cb927ca51b1104945c48919ea36ea944c6c91b354a1e06e928587ce0dd2703c4411c0d4a0e21b889aa5030f841b8527f8c2a02cc315527d87e6225293dc489239d49e651d8a69193149de8b68a84a4eb29b444d527383d20872894c45d1155113e894844ea4e3037430c526f81ba0dda936cccb14ba2242935c23d072549a600c80e49bc711f46f152679ada1c7a932c4d709ba0bac1915263868a0e12930c5170d2e020292fc1d90e3d497641a88b305ea1d0273fce0b1cfd496e00d802ca4b3383445c52579c76) (ReplayFast.packedGroup 6 0x1d74a2f8799291231346368c5f18ca22d43e39466a9132baca4488b514f629e44968a690e3a226ca73cbf308822eaaa44cc4f176e319c5ff8f33191e326aa2fd48929ce22d4a678a7b125a517aa73cc4f176e2f445cd8c5917fe3cf41a283a108822942a72c8930131538ea38943d083a22ac19b94e1002a12ec25288dca8e30cdca709471002953860d981ab0cf951c63899470a9af0c7c5f95471a8e2022400c94d6a9bf462ca6ecfa51c09536e60894d98c9e2deaa6bc615298a50f2a68caeb29a23132a6ac64f16f9534e25d84bd0029534662f87c718c9533e5c78c45188e2f148c594cd9c1a39ba860cc5318a243045fa54cb916a22cca40881f2905368e4c98da2a99306cc0d5867ea98f095c5f48bdd17be153c5f154c582ea054aa61c79704ae53065ea863717b152fe5d394bd8c6e2e8aa5dc25717cd52e663c9070a96f18dc61854b584ae2f9219bd471066e022c00c90f302a605d430a54b3868e368aa58c8ff1d4952be5d68ba7175e4ac45d154718e1251c2a56c127025205ec07254ab97be2fd45d68fc116e552a65f18bf917623fdc5bb54a7895e238aa52cbd517b218fc5b254a3983a4ecc60d54a1a3b2527e1e68370a93b31b462f93b318ad525e3288b7aa6131a5c60c43378e124c2400e850b066e14a42cd8ca103d6525aa4dcc13173631846368c4f186a31645e885391de24ddc50654978cf21b6435e871321e61074455878d0f3211ec3ae889306e227b445a8a7b125a382ca45945f182230cc62f8de918ad522e6238c29188a37a4603545f8e423bc45d7820317250cde879841d11564c2423d850b0eba517c19b86d90e2651aca4b878f18f2522aa4ccf6f1121525e387879ea92b0f8c8714337a61243cc20e945f0292108433c857300d622ac46e833703d60b8aa45cc5d18963154634918b1b1a3bc2836d06d18b951be62388291889517e00e946f19414c26384870f21e61074455945f0a16522c35e86d90e264c22a49c22d27654c263ae930920bd52361f493aca6132bac984948d201a29ec4968e0b0e3a311ca48cc29188a4ac4603548f87d20dc2a46cc1318c2316479990af1d494c265758c6718a6316c6248c2f28ea4c22a45c01d28de19e2a44cc4d16262d5c62b8b99179e2ed4267c345099d521e63686c7186552163638c28a9071b1c6154e6596b62c5c5cd8c4f18b22edc7328bd0a903319c3638c2ea8ff51cc61a547d98b22fd46158b9118a22dcc94e8fa5275d51ee6338c532766316aa3ccc11186618fc5bd54779e922dd2a3acc530a723032a39cc130c7e2df2a38c01d068551be2b98528a8db1b1c618546ba15a31aaa34c8b528cf363438e54659156115c47054638c8a2dc2a30ce551711517e38486df0cf215cc90252c1a58218cc31d8b6aa5834b0460a545d91fa2852a2dc41d115551665de8bcb17923a945e35457868a32d2a2acc9911321a5c5f6518da31a279a99bd1f1266d514e0d781a9085551460958a750099513e10183b304d551363b087411a3e2242a25c48f0922324aa24c703288f18b4a22c62b2887173c90c5441845650fe4168740a7e700549f9543da1e63a3c340484f909e231285ac50b216950ee64080dd0c2a169475590dd287308541bc54378c5218ac2a380ff25cd12864d284a0a86b32045df5317a62e136aa19c0fb0c613e1e09b8f86a8630f047df415782ee055aa15c6e5285550be387870d148d50b607d80b8a8571b8c80743fb81f20feaa14ce550f8e42daa13c1ad085634bc16a82b2a84b45b459854238eb21b8c46092bf27fb092c9fe541f8026092c9a04759a83e00649f78759097e13049ef4759a7de23143ac9340a83f507c46293c51d764ffc318542180820e6aa0fc4bf098222fc387941f0e1a021aa0fd08727b1507621b92832837265c2095417a82e10aaa0cc10107ae0e62a0bc303073550562818612a82710dc78454118392110464d9264a81f09041cd540d897e130400b540b8c2e2b5c016540982023f2c1ed94079ec250161208398a80707c478d540181fa0e629ffc54500854f1608393c4a7fb0e6c9a093ce8c97192c3238b68a31f13048c753fb8882135a9fac3db009a048a9f8d3f127e94fae2a384ad09564faa9fcc4a308494fde08293cea7eb06cc2e9830d27e7004c00b8a2aa7e3174c0d9830d00294fbe0828630a7db12b46bb83cd09564b9c1cb53eb802a4f7a9f4c84710924b9a9f3c94f121145fe372810722fd4f9698a8422a7c710c43e493e1863e3b229efc5450a8e004c02153dd802e004c00a8a4ca7b70f3c9df53d9a71e1d3431853d7849640e431850339aa6104c3429032a76310c485893b113554f5697384bf258e23129e9c28b05120b6419f53d18a4a184a9e7c70f0e1a00fa750cea101c6019410e53cd94d23baa9e5c5c50a914f261098374a78f092c25f8392a78b215442b92e6a78712e44624d799af21c0289ac83122694f061eb8d80a77f09141cb53bd910e220417151d988ca118c03551478c2a184c0c085a700d5432633e8679029215e40354169888226b45368a7b228e135c64c8d6f059247640b490c8a77713546ba8362a773117c78e43b187622d9c1d58b6287630f0c1d88bbaa76f08f402042b585aa0ad29dac419082a0d4c1aa843b087232da9d9c8291cce376a9d8ca691a314ebe18f8d48a75b083c1b8440394f6))) (q (q (ReplayFast.packedGroup 6 0x153c5fc427d86e609f41bb55cdab9a50f4af58614ac13173474742d585aa0ddab03cbd309122ee2689cebf1e7e344c53d5605abea1852b01c437082d580631680b31e9557fe2498cb4abe70534af943fb87360e4c1fd803eabfb2ffc6f28beeabf7338484755f98c5a57de0828713007d57d633c95eb0d0157ce3898082a60311f45e74e959d2a4c02af8cc2d2ba635f2af7c395072600fc12392e6abdb124c5df55eb835a5312af4c24b0735421e0099087201e0e6aaf3cb790c8a308263acc7529e62e72af2c4931799578e3268bd4abc32f9c2498bcea27b04ac549913d024d52266278c6118da52246478e80abbf2f9c62b8c5f179e57764148c9cabb7093c15b830eabb32f742418bf2abaf2c8429485a50cf157565f3848317f9574e5f0848317ed57461018bb4aadb1b7c370956cab9f004c0a94c6f97ce31a45cc8bcf17fa0ebc23e8c6eab9b19e4a72808b1d1d572e38a81f1002a07bc4268887061d572636d94b8ab8f0684a5c55c588fa2fcaae1d573113a3a0474e55c197ce2ff45da8fc116f556fe6068c2f2b7b18fc5bb55bbab76207c40c8c50ab77314c4148c5aab730f941b955a78c52569c31655b78f2614a2adac30505fe0b8aad9c6d92971451625a9144ab6319345de55af978a0e945d555ad897612f400b86df10961752ad5c7950a5156a63638c2cab4f1b649735569899606ccab455a598a22e4ca2b8bc8ab47462c3ea88311fa955d638995749e4f1b7c4288f26ab431b6c314555f98d631745cb8c5518c6557c5e6559f97921f245e5559d89c22382acdc81722e50cde3948336ab3337945ec5579aaee55e472051c9a3922ed2acbcbe51c822ecaacac3af196922ee00d857f1175564e3278b6aab23095cac7c64117a95636612958b8c8a2df2ac1cc1d2b063092ac4ce412b0f2ec47298baeab0b18d46195583a316306aac0c183030a0ddaabfc3cf06e955f67298be0a82731746348c0f18aa318ca098d911d4952bea578bb0a2330d3488c557b87a20dd2ab7c42f2add55e64cb8410aaef10dc2188ba0aaeb02e40414c6f97ce2f3c62b8c6918de2e62ab9cbdd1aa62fca689c9871aca22445f28b9718aa344c5e654698b4a51a219bc3372ae316949025469964251a4294556f97ce2f3c5fe8c5718ca29ac5cc556d9d262b1600b801500262b12ab5c5a50a5155a604581ab1d1e1a0aab2c8d5099143065c890c1188951a600d88bb8d0605e40d58152866f1ca419b452da3e20dda19bd56d0a5a55a4ab59469066e1d74a7095590d7a11ec5909565102a174c9f8801714021c2c95788bb14f6382c6d68f4b27b955b64609568aad714b4a34830d16425592ab4cb210cf1559e1d58890aacb1f0c2108680a9931e5c004452d8e525324a34852d29c25594009950721e55596a708b210d02054cab1c06724095396a83867ca99351a459095608a5f312c6358c6929ca3152296c4752992558429686790ba614bc03493468a5b11d42965561861a3d9c9a3555fa9ee5576706918aaab73334a948678aab3004c2e5920ea8272f9462e8c6918c6504c5d95557aa4a2242aaad1d91c492aae1e68aab06e1554eaa294b8aaa3317c5e78c571cde2e62aa7cc6118da30946098c67241a3162a0ec3472839550e5f4954318d954de6108c5d2a6e31a2aa6cfc918d5552e31494b8a3ef2f7c8fb8b82aa930cf42ea5047a08e2edaa8ec62b2a3a18a2aa3cbdf103e2f8aaa2cfcb1599550e6308c6728262eda8e3cbc1238e2e2aa34c72928d155067b88890aa7f2f945d98347082554f606b80d508e60b8c035553b97b200245d355398c6a30b2a9bcc0f18aa4834631521ba4360e5aa9acc6b18ba303c6188c55231614e4a99ce0d1bcd54c663087c918cd54be5f78beb17ea4ac45fc552d868e10bc209552ba97653e4a84800917ae2f845ea8bdf241a2f8aa84cbb1175a2e8c5d7920d174953e612b8be89a1f343c55054f5811a130aa34c33708f6142c3ae94e12a1250f40a8841d115654a433c94f5094a12a4a348503160951a635e86d928d153d6a7c9509066e50f40a895290cf2107445594e10a1654aca9694f5099554b633c847b0eba12ec65086db002e4b349568a0913ce1f3c38e8a15199623f45378c99164a1c545628e9321da1e343c891d1003e4ebc844552b897254aaa34d3f3002e4b34504946913cd54ae28194fcaa533a3c2808086a5f34be45cf5527980e311c5c78fd718914cce9998bacaa4b2f441d28bb6a8d31f3ca3455238c9a301aa90c6d9002e004c7a5551f8c524b9ca8ec1050a86010aa8dcc0b2a33193c5ba54dda9ba2602a8bd5070cfd545627f8548aa2702dc085551198be20a462b550f980e30a431f8b70aa1b2f845ee8be523aa2f8aa85c3e706e55426a7c943d0356541ea628614aa0b348445a55039816540631b8c2ca9ff1a040a894fd9e962c12a7dca79116953e62818342a9ef08b465c54f58a060212a79cc7f179a0e7c5fd4c7f98ea31faa78cc251567190c635452d8d02005c0098ab30a5953be12b8bd6a9db313c6128c1318da498463354c5816a531257bcc4d18be2bdc63254eb95d6226aa74c25717ae19145b254e58a9e318aa71c643184552267998c6ca8e3190c60c545f80ce01a423b43378e121c4ca38833729c2005425d943d083a22ac74786790d7a0ff425a84a508f6142ca71870f29ca) (ReplayFast.packedGroup 6 0x5a3c86482a924da0cdc285875d084633342298713146a27ec4f389f513ca550410195faadc71c14ab6d6e32ada5a3c19b96e71fea1a0431296ed2dca22ac20f887d110e5bbc11dc23b061d5bc65c8882917255bb6b4796e71fea1894ab683372dda108c15596efab660052b76d6e32dca56ac03484752d1e5b9c7fa868102921894ab68337083e11e419c94b90db2005411d887d061d5bae6278c612d8231b2b73d6e72d1e55b419b96dd054a108c22f96deadd356ec45856e7aada1ca4b4783372c7e053cb7196e51642328400a884d055608ec198830eadcb1ca4936879eadc71ca4936879aadc3317463496c118955b7e22988dcadbb19e433e859b029201aab6dcbc909122fdab6ccf7116a155b6936968f08ea0cdc3ae955b0d7a3fd49078a3513f627d450496d52ada599c51556d5807e01041ce83a50732291a936c70b24d94fceb4796d3219148be35e9559164a4fcc59492cd211248bc956526d8e525a3cb6a8b210eba11d43c7920f0e1e142c51a89fb13ce279410183bb24da1c82b6ad68f066e50f40a896d528ca236ab6bcdf910323bb2b6ad6090e1e55b636d80852ad95b4e22f88aaada30d145e58e55170151f6a3e8c58ad9f56ec716547d98a65a2ca3e55d1aba22e62b66cc65103231b2b5cd37917955a2e5fa8489178d59aeb458c1eac9b244c3d755cb88823c2290ecc5b17ee48745c9549b855e10aa23ad68f066e11d4a4d85a50c224e24774d1f11dd214b2a4dc4750c2a47fc06b949b0e1e5b32a4dc4750c2a035c8ff968f2cd61ca419b8b210a52575c9a695cb2c9a526c582564d8db214acb2690a90c59526eb35850b2d1e11d4894872923fe0cdc30a95d70d7a2c84ae587132d9e1e6406b875d2d723554a4d81f103d6108c2f6842d299e546cb608b9918ae524c5e754cf978a2fcc24494cead9f1e741f4820f1b4a237aae5c6250c2a035c8ff967b0dbe572cb66ca010c9e27daae5d1290eba1c4c0f895cb084651e4a68842d2a1e41fc6658a6f1b9e540ab65c45129295b265f987cf17ed5b1e292852cacd759ac23a56c5841e0054155823b0662108c1b6828288eb00c423a8342ad871a5c60e56c19de2323c6e756bfa4ba32f2982cc2b17162fbc616930517811cde60d8b8917da30749828bbe88eb5a3c19b91290e6e11d43c987890bda237cb3d968cac9b35541e9964d2bdd5af671b8f08a44b205c9f044758e0611d2293c819179511d639b968f066e11d490791290a4e019c91296bd11b9489622890ab24495af619b967b18e111d62cd847523e21cdc21184250a5a054442c82a9054a54a2b5dc2572cb2596c5ee8b83173e2f4c40c9428ad73593408546eb811a1baa08ec11d09d90ac615887c2ad6f0214043808323195ad662b8c4d18ca2e645fe8bcf103e4912b59c54f17b95ac61258392ad5f588c8fa56ada8ea30bab55c00917622eb45bf8b61173a08b440f83ad0926384464e56a996fe38545ce56a7abea50f474796a581165312b51c52b0c595a865fb8bc918a229ac5c9568fad1e1ca4b5052fba5f62e7ab50cb210a521694b02569f988a2e445fa8a871759098e1318d52ad3b2e3c5f990d717895a6e1e9837503d62a3ab4cc637185d5a5e60594f7170d5a565fa847d178d5a4e5f58bef0c7e2d9ab48c637170d5a3e3948342ad1b3b446018641182955beab78bfcad171a5c63256898d2e315ab43c37706e20fac0715307a60e354ab42ca5714d259f2b41cd5301ee395ab40c81f1cad59fe4688bfa9d3708b474d567d913a55dc5cf8d6f17a559eead081a10ba214aab3cd5772c662e7ab3bc89d11323a743e48be31aa62fe2b3acfa51cad59ce3208c20ace3260481488b0acdf554470695de9a3f095c68f9498acdb2f9462e8b9718aa2f344148e6f1c1a3272783c6431e0d57fe5f08b932bfe2f22b35d1ff159959a65f08c5f17ee2e4c7028b74accf20a45a8566397aa120c5f555d3916a598cae95665a01e4b9c1cc56639052594ab30c62b2cbf173c295565d9e122f2aafec7c910e157968ec92809e773cecafe8be0a1d32d6c5678be918ce43a4636555f97ca5794aaf565b97c600245d8565997c200245d75657816e00fa99dd33b1761347e68f91f6a07b40f45f4565597ce1a5c5eb565397be120c5fa564d83625932b28c48917a551b6a368c6aac9f06a4318564d835219fab25d61b116157f66fc8be2ab3357f472b9598ac9310dc64e8b9cac8f0cac17155ff869a0ebcaff519d807e01048ce56458d8e2f62b21cbb7076e2ffa814d02917f159061e78370a1d32ffc8748bd0ac7f19f434086df1d1d58f6208963b832a0502b1cc877059221bab1bcbf5243a2e42b1ac41708260bc414e563388822f4ab18c53914ba28749a2562f8a724d12b16c413082e11f4247849105322a945768c94a38f2f645e08bef08fa471a9f3d3e7040d58ae5fc847d17955886b108bbea9af535c5c75629869a2f32b13c0f121bd337e66f8890ac4b1c4cb11c0b3007d588623e8becac3f0e941de8b62ac3b2f7464e8bc4ac37586440f8bcb1b0a2f8ab0ccbdf1b0a2f1a8c6c013259a4abc00a918d27e5585e4298f66ac2b004c96692af002a279c00f87d9271921860448860ac272f8c7208bb0ac23053404155138fb24a0a843d08704820e4c1cd83db2a25582646296090cf1583e10a8370ac1b2f142a78bcaac17)) (q (ReplayFast.packedGroup 6 0x1cfc437855518250f261e488b2ae7b4e2430c570b82a25c2c666573b842e4e22b9ccc55181e318cb9bcc691d4a3172b9ac67d0cf205242bb806a9ccf399c46d57338a6238bab98c6850aca19e2b97c151199a43642128683271206142ce86baae3729a47844e678e0a399ab89c01320d15b6623d8426a32b005c97391949ccf5534b6c971b0d7a1d7463c8c55181e317461888291cce36b2b6cd71b0d7a1e54010875d0db21b74b6c97210eba1e54b8d86bd0db21b74b6c8f0718aa2e5c62e93b3045a2f34b8988dcadb35b6462a8b9718ba4ecc111822d179a4e04b96d3412e5712d400956d9ae3a2b34b7588292db22d448bd8f6eae53111c44e571baa9a5c6ca5c5727906a2442b92c01902a2333406b970b0d4a5c8e10d852cae37430c010971b2e433204566571f8d4a14b2b8dcd9f0c3a1e543ae971b161e2d4c62a8b97181e31745d98bcd07420d141168e6f2766286450f86c90d9627844c59263070202b424c89151256193c07a571b8f2a1d74b8d971d8c9a3022b8dcd9f2932297450e8f532dd65c663268e6f1779367e38387091b3e5c5e9f7970cae2b24444b78324ae270f343958da4844f07dc1a4822712315c462bd8086ae1f15ec00b52f380d24bca890c7070e124482b86d7030c615c2e341859d23e25c262128429060a0acab83c8ed12cd5c16383870900820feaad1d1812b45515e1d794569b3f48e46cf8042ae071c1c384803eae0331546f38c5caa4f29b4537892d147e1c74a9356ff802e053c341554ba026552ab7ecbfb08822eca903d20704995bee79f903cadf32f845f48bdf17a636e45dc56f7971630ac70a8bc0adeb179c60056f3971208b45df56ef975e35bc5fb4021804216943949204addb08541ba5301a6022f9ab75c64d18155b9e3e78bf28c5f010c01f862eadcb48e431456e398b22e6c6308bff17a22fa4a7b8cd91d35528e5c48c1b177e08b4a5156e1972a314c5e5822d28f55b565c48c1d18322fb4a148ba4ad5b0fcc0925591ad7653e2a77d59129dd5a3e5ea8b8718122ef474d8beaa40f0c0c9035647976631a45f284372dc158568678a6cabf719d486c93888043140c01051b382a653148d9806523594b5ea6892d718c9574e1f28370ab8b1b6436e8016ab6f174c42f55aba5aa308aa97d52f17ed4b5e62f8c1118464b5c626556d985a18cc60e54ff86720f5427653f3ab8a2f729d1d5d311614e563e392d79032482a936cba504062e22917c8ab0a424e8a904c89114aa34845a888b510525a2a903c2fd05c543de22990f6a37722d401e8df92d7143de15096469d3f2f342448bfa9cb72fcc6dd8bc498ff09041874c7d8c86286a23acc7d066f0eac1d78b84807b2fdc6dd8bc88043008439495d6804343dc216803d00425a3c23a83370a161d7435e8ff5241e1a04312841f18fe2354463889311a61ca4a7e870f03de1adc1c98e9f0db2005418783111cb646ec62c8c13189e319c2f387c7102e482443b51bb9cb656ec4588a7d150228fc47e91bb2dae21dc3e385e7180d46ee5d88bcb2d722fe41cf84d49cb731847d68c5b2b76396c4584e9f8eba142ca818e9f22e9410e8218c28a2eb30ac31b8c089d3f3a7c6098c35189e319c29c92069d3f56ec4588a7b125a382ca458de70e3a1f1cb564c7fad1e43dc01e8ff50d020524010847518fe1ca42948069119e11e263fd68f004243dc01e8475085a31fc38786bd0a161d7474f87292dd656ec4588a7b14f224b453494eb15ed3a7e01e968f08ea008487b8ff50d020524adb806911b211e263fcff5241e142c3ae8a0913f6290463f88cd003e45d4a7587c9191e3a7a63fcc7f245d43de01e80212d1e11d419b88ab21ee556c9ca96dca1ef142c7fa920f0c4a46ec36f90f725ae005287bc75d141227ec52088cd003e1f248ba8e9f199629bc64c90f6a2eb282400f87c90eba1e243cb89f513ca205c8ba51bba3763964917cff5241e142c3ae8a091482007c51587c90e525adc74f87911ada28044f28a3b1fad46ee63f8e5983e2108a698ca15068a0e846984ce19dbe2e4a63fc78d0f261c5201ec0212d1e0cdc01e8ccd0cf24fcc63f87bd118931fe389859b2b6e1ca472c403d807a0084b47871318fe118422f806b118e166ca7f4c7fad1e1c4c63f8ce12d1e1c4c9174c7f807a0084b478793164231fa01ed68f066e22ac01e8f1d219100f619b968f1dba00f4670c6db19c246ea01ec03d066e5a3c76e922f8e522c849078e598e165ada01ec3372d1e3b7401088ab119a00843c9968f1642483c3cc8475010e021401f80412bae189419b839b11b248ba010d26d0e521e6cb47956d004200f4ad5859b18ff1a0420f887d0f8500f601083372d1e55b463f87130e5211d43ae842d0066483c51a89fb008200fc4f289e70736080c7568a46806719dc72c40218e5231fc35e956d24da5a3c23a83370a161d7476e96e52b56161c2cd920f115628d44fd8041007e27d45008a4113ce5b544488a5714ba29546b68a69143a3484658871d0fca0e6c52380212b9228aa010c345007a0084019896924ba066c843c9111e322412670c6e102a24534aac4c7faada49b4b478475066e142c33c867d21924fcc2cd857d05525b8c80995fb2b56108c666845318fe1c4cb5b4c7f829e47bcad0801520d24abc5929087003e31fcb0a8ce1191557eeb7184752ada) (ReplayFast.packedGroup 6 0x2fa45e8834d0eba07d46358c6d18ce316458b8acf16b62e6c1d78891196a295c248848f14d2342441089111f9d1a7e350869f1209342662c822d075e2fa41a6875d11222954658838514ba287465a848f09222b3c5ad8ee30e8e14c471396271869191e38295df0c8e31540fa8c63103e31a4ad9875d18ba5abc6079631282608641e78371085a5af49588d0918615abe0fa864718d2577cad98be500122ecc5cb8c6318ba1f2462a881f0eba4f845fd83cd20114f8621893e0abbf191c0fa8c632b661c146078be518aa207c5e68c9d14fa28fcb9b46478c8e31e4aa2d54528921c1c384810529f9402e07c803e9a133424b8b4d1d8b6616f451e8e0b1bcd191e68e95b303ea1ccc3ae87a104321c1432343ff87fe2f52323c6572b765abc80587070e125ce45658b1318ae3044aef8bcf148218f453d834d0142382c4db8ee30e7e191c29a974580222512b9cc7090e0e56ecacf8c9d14f63594448839d06ea588ca2494b8a0175abcadd900b18ae317c6088c652bbe2f3c75a8a7b1c1615546f3500bad5e56ec8058c9d14f229a444c86852e33184c783500b977a415c80556af97aa191c3298bd719022d9268ec7051a39597642c86189a3b31e47de95b303ea1d743998d1d2bc6551435e96e91e0e29e43098a690d0a5622b24d559271210ca68ecd1d2cde56ec52b8a5514d23484aef9649193a59745e4566f912259b632695dd97460e945de55a3974a0e945df4d1dab762f9c5ea8be317c22e7c5dc87c9074a179c68e41f58e0a07d2a1ac0df2e79402e3298b628acf24c484b4401886e0d1c20843ff8c8e2f5a105c22b0acd07d6b9c95b30f2a218c3ae820b18d62fa40fa8c130f2a40241e8865316f907d662c8c6118262e6c6358b17159e2d6ca358bd10c3a0d341d7822d196a2244248848f08fa295c52e8a5513c2257c50e8cb10e824d141c2882b0a6a02b4a25807b122a23a44ba892b053224640fa80f5064a402a105d7392b661e543ae820b18d23044b37900907a2194c5bd420bae7256cc3ca88630e661c5c3ae820b07fe303c5f28c5518ba20a45cb8b53158e1d74804839d079a0f449c08bfb16f2028472b8431090629ec5408e0b11fa5c046ed84d70a6e14d40de8fc487ff1e543ae83ff11220e7480443ff8f2a1d7452e8a55143a34841ff8b9117262e1c4148de7116236b429886bd2e2e2e2a1ffc75d286a298447e8a551a42295c534879507fe314420090098e0e1c2439596af06e910061ce83cd07a22fd4b298b731cae10c491384d70386485c6b095a287ff50d452a8d2114ba287452b83ff1816100431e8c2c88031c1c3848a09020a51221ffca690cae20a46f38ddb231622c401d85310b7a125c35e971707fe227444d85950fae10046d686230a762aa459989e106aa3f12200cb3b15621a747c643ff8b7a00ec414891307fe10044f087b52012188c27c856f167656964e790baa86b29546908a5d143a2f545ef8be11052379c6d688b10a622f6435e9716841759b410588911eae415c1d78f52a0af2ef4323943484170d6452b8a5d14aa35945348993143a348465891f72bba5c645a38b03181231445e3834d075e124c0cd8c9d070242f489a82251296082cad29057113556966288a551a422f1c64e8b03168e0d34aee83af1962066c89a896f1062295c4c98a69092642f455d8a5d12be10c421d83252e8a24147a895a50d3e2dcc34291ff18355c66b8c95fe8e671ccc01055dd97222e4caee8b80ae8b2d1c5818abb18a22f1c3ea834d0336327489a8904ae731d74ad9879529f252d4990973915f62242b9cc25714ba28745ea8bdf17062f841dd88291bce2d446d685310d7a18a45ec52bb97222eb495d8bde9d0b3a5462a8c5d172e2ecc5e68be5074239bc11684931d095cae9d493f8ae233c8c21455b3ab66236ab82c8b511625ae440f968aaccf56ec45956318d7a318c6358c5d1bf229f451f9738ac5f28fc75255b391020feaad2ca5714ba29a450e88992aa13a7e74f8c6aaab34e2433e5535ab9245f2904d20918214d8e38487070f2a4d8c73386df2a69399e25e84b90976004c7335535810e054434192392b4252e29b1c7950eba45f436f86e111a21c1c9b1815121b2109423c8067030a515e2c1920ea6c71c2438380852e0a41a2904c69718014226aac8ccca0d3005c59492af20d2422497392ad1402010c68d95672c622932898c345174658bc5bf4e6788f612ec25e8e66a2435c446504e6796524abc834908928ae2c921fdc70507f6399c89094650d4e1f2a890c3fb1cce5d0ca324d9f896e12d400a43fbaa9a1cac38487071cce235c3ca875d22424e040a883fb22ca3564b11847b289254d21fdcc5d17f62e5c62a8bb30cf656a45e68d9f0d7a4ecc11183fb08f612dc25a95350db2004a6cfc151199a367c4bd953508f64362890ce6722425d0c89451218e121c1c73388d70f2a00843ae8f7122421af4ad9974311562214230845f00d616ac33b9363241244c425b972aa26310ac89883faa4133dc490496db2b494d8e504966713e944867b887090e0e5d148908ccd115619f4b819363141227d40208a4913f61074ad4839b23b5448690c86ab1ca25c348905745810e5d0c66655a9845a39bc1a28cd92205541669095052906462cad457438d4e3c1aba0d129043625eaad2d5a5175d5cfe3ae8a191476))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7a47cc81118d21af4b8d97272d5e23e466b93892ab2487c33c857900d6051c3898a3499af2f945d98c550576335c3888a67132251b421b8c0f0c9e2b348338ec1025a1c4c51a8da381a250b266bc6c917662f941a38b53161e2b1c35e95970d0a1a6c33e95b32a9604b46d18a7891f32ecc6348b53161e2b1c35e90c90fe20cd40108cd70e22469c5e6842d08a60d145fd8e9f29e623e40b456afae4e1af409c975d2712487c33c95d70af25ababaed7270fe25b7abadc69b0fc62262b9cc34520815c9e40887caae231fc4b88554b8d921b2c7cc95b3120a5c9c45951a785522cf41538a34a10f5ce434148118272548c7de8f07234e1af409c971b210e552cbad80210b4e2042aa5c1390d7a01a4aa586bd2eb71d74b909552ae871164b0750879102295c6b68e1b0eba421c52b875d2672295c5348be12e8610e63f2843911355d0e3ae8a551a42297450e8a5714d22d2c5838abf18a22f84899925d0d921b2c7cc8cbca10f29546908a5d143a295c534933916962c1c55f8c5122664974bad93892e862ebc3069086ae87186406e9742aeb7295c99c83352eb65d7299cca691ada1af43e78d0923ae20a44178b4716064ce4604575d857629546908a5d143a295c5348b4b160e2afc6288baf22664974843c6c90d96421abadc06914ae244c53486bd08b2085429682e301ba0a3cba187cf1d025cc43d957439816194c5ba565d810e160a8d3c881234e008435e8f072712556433c85792cb95afe3208bd6a34f04e4a918fbd0d7a469c78380212d7e19f4ba180b50c315d0e33e921f00ca57cc0a956bf8d7a469c78382bb0eba1a14b6f955314ae297452a8a69143a348444e88990fc61b2436597431c8210ec5d68b2315322b84b5f574395422e7c5748b2b2e862f7aaa9c8912aa659b2b6fc0212e41391610a8e45054e0214b6f42a7841a0a9c171575997be354c5fa575797aa354c5f556df934e020c043802b0082354c14183e12559469e78387130d7a43241548711234e5b7c59e57439e325afa99bd33700d55c4622c8335055208541715167831e1c02874d1f12e2127764ee974294b7315462e882916a62b1c7d588b11c1a5c02350c7cf1cde28646b68a6922ce3bc48748e810a261a8452d4cd799ae5cbcba95755a1b25562ba9c7132ea31c4451a4cd7896e12d4b89857d1082335c3e1574f82a25cbc6a7842b2e9b1b741568012ae9714f439f5749894a129cb895747896e12d4b895743992617a4b9fc1c10e015ce6389815114695cde85c8c8f2b395c6e09c879ea1934e2486456f981be1852b6cc65116e55abea1a806aac6347c494056278ca22d92affc093012a136a2d8c5b10e7d577e86e88aaab673e647c649db93b617a2940c425084605249405031a06222cc17582f504cd56763f284431135557e26688dcaa8b1b243658c9319761a74222889caa8708aca98c8350e81504e2ca871ca5030aa4035513394d235b43f19133271949ce01d80390e89170618c85c0a46311249184e1b8eba142c70d8020a49b0b4c93950e98a321f8c38e50bf99022dca856c5b9224d3eae4588a79122629a453d892d26162ce47788dcf19da1644165816f0b6e3eac89350579ada29a492646238b7a188c27c853e9eaf00843094f4f9382146a766c203167134264898a691d025cc4676473591020082201ca7908065c6a325c64b1d9917be9f6839487f70f041e18b5e866f2f7c4148be083eb035c30c4139aa9a1c141fd83370eba195cadd813906f617bc62a8c6317ca317468484cd03ea094c60785e70e6a29ec53c8a7d1c16244c51f97011bb6178c43b96390a6a14dc174832112de254c4e682350ade0a643da473587aa56ecb7488b328da11ec56a938083eb17bc0fa81391a121cd41fd94b48e6b0f3423383710e6a086c4bd88aa9d0b1a9c3094d1f9812377c6294d1398b63eb44374d09866e238209cc3372b760fec3ae85ef18aa318c5f2955f18ba2f341a6849304a632746078a7b14f229f44c38e0b1326244c51f97010e823b8c2f185350a6e08cc09c821918c62d4c5878ac70cae4e0405088ed13a215bc3d687cd0262104c216928111c104e61198be516a62c3c5638bb30326179c43b9639064225bc4b8891111ca32ec09c84352a7d064e1a6952d1ba6064c0558c96996b5bd4437464797c632745e545ef83ea5d0c399971887f70cdc0fa83fb1a96201c39a81490bde47ccace8d588bdf07d41fd8d4b08c21ab40a483370fe61f143ae86470bde2382323d5bb0c8e318c6078c5d0bce21bc51d8a39122634843d788b3051e5b62323c64714f63594b3746479e9e5ba2247ca2914f90cde382833703ea1ff41fd88d70f2a31545f28b9717f63174241918b14f6261c74d864717990cde0fa87fd07f6123c46b87950e661d7419b8647aa8a52e219bc6472e3a57fc4148d131eae0cdc82b4647a3ee3834b7c448f83ea1ff41fd88d70f2a1d74382848f04ae2f945ef8be11ee255044148a5d16a2287435e86c71bce2f642989716891f347c74241f58c8e31ac0fa9545215907d60fa86472b6631ac247870518261d748748c6d18ce31646309531102e32d410c83e1217e1eb42b2941314da29bc7058a3f1a11504e7848e53085a1a14afa8378a17f205c51389131c1628ec684d0bf1c5d32d66308c67102e31b4a98954314d25cfa247d5b30c8e) (ReplayFast.packedGroup 6 0x221c4408bfb18d22f94bbd9783176632045bc90b1073a0ea41df8bcd172e12fcb20837528be0ad4a62953d00961a0c141970f276d1cd609c8ac518ba20fc62a9781143222ec36d88c11d2630c4443875d181e14e43a28223061e0a8c9c48734917704e45628c5d1c9a2b146348bfb18ba2204bc095551432008462a977318ba22ec3898a35186200843ae8c0f0a7236b43a282f7190a2f945d9834708f631745878ac70d0a4e2445d95972af20aec3898a3514da077c05089b7053a17ecb8355559356008409c883f158a2f940d0847b0e265e0c5d9955519021c449c48b79146a42c406b839d06ea08545475783935626147e0834716f23f2c3158bcd01d2374abc0cbe518d22fec5348d530d0a1cd2562c13911a22b12bbfc3bb153d5df600a801713cd5c6625c917cae1720549e14ac58272572456256df999a573e979970a9b8f04243154ac591020084562971898eb5b9433c4b49ad86317a562cf071102008443e813911925b7c56294b90d4a4e24342879f027233540d093c308f612ec5a48c81042a4d4c2964b49a32a16b415d875d18ea224452b8a5514c235b45348cb111fa371c5a48e8117e635bc5d54b49979e2ed41a28b489b8f311c6288c5f175e2d2c5838abf17ee302c5e493fb23ba473c1198dc69bdf573c00b8deeaef71b6c99a56df82725724b6f576fab86595498496c30f9e489c9b38becadbf3c1cb6f976ea6e334a4abf93712ef302cc08556df91025b7abb7c139119222040108ac52aa6295c534976f0c26538cae1965526125d5c3e78baf22b23072bb7ca690d0a5dbaaa9c75d2aa52b164408ac4aeef1c4c0425757aaee226a562c13911a204e4ae48ac51e0e0084bab9773a43e5dcc33e57578eba04e4bab88c9158a1a14aa98a5714d25dbe326976eaeeb15f434194c50c2d5dceaf991efa98a1862562c1391e0e572441f90c923de0aa43e18e4d0afa12f48ca8ac4aee3313467d8c229cef054473b8b3caeaf2204b6f8f06a86b0194a1a520998224824bab576faeae3042bb6cc3317b242c45f7576b81f600fabb4d0f1021d204631780fb0c550ba650e8a3f10461d041748870827304e4408879aaecf37ac8c557658c2a184c5aa943caec70aa459e52238f8e5ba49d996d714f6088c188892d24460a0abb0c30303da0942bafce0d149d5d760a88086aea7382c6ed575185ba0b6c14157498af24e92791c1491e464cdab93cfcb25323ee436c86dd1aed368e0a88da29dfb29a444d835d1df95c6e9b69388ae035d0c9c456dd874a370a0bec17b02fa0dcab40cb6516ce5a045bb56c596ca2d9c6a98b7aad5f307c2a78c22ac8f30bc2a78c3290232044aa655e58152032aaeec2a504224ef2ad9c223289934963908d251c55182e1a28203074239bc3058a18ab4b0c14212554b8542108a861cf1f10863d9a305cd6d1ae2182c4f048119022430c35387358e6a184aa99c96321a94ce622f91a7855210a2887cd6d13c2443c390519d87aa49ac56a919ca1d310bc1db84d49f572f641a38ba69c8b1b1c6014a5b8e42164c3f4481182721d7432b88111c8a3eac6258a5b18d13eae09c95231f7a5c7432b875d102239147d590e914f624b470596eb1de215446f34fab95522ccc605882911623eaca9950e9916220a4b754e45a97243a48d38be50eba5c6c607881118d2315409c8c4b12d22d4c5878ac7218618143d186570c3a391499c8a7b14f224b453489932a96386c8ee84391f322434479896b2b4a55545d955a5926a0d1ca598401136e02c40a0860300ea003c14e555583ea5d4a99cc8b51302361423d933917f5552e6b68a6923ba23e2722cbe50d0a4e2435293070fe20cd45fd954b14f229a43889597042a5554722554b916a361423d9339979a1c4c1ea8ad52ea1469ea5c90e9234e5d3cba951a7a1d21c443898a3502a2353cba488dca1d304e4a91864d21862044b8d875d182243a499c8ba3234e29ec6b288912aa652e456683b72bba1b740808beb0e26442ca9051a797462f546048b3315e22aa43d18d9b116a36148d3847b2cc62ef4aa983d529722b3436c86dd2cca0904a0c533997aa552c53d88b51b0a11ecb318bbd07c24ce2aa5c92d1c365c82874d71b1822302486188110eba43a45d195a514ae295453491331a42183478c954aab4b2e8c44894b9159a0e741db95dd020236045f5554b95522ccc4828af11b3622c445a883508f6244424d848d177a2fac1ea9339a9723ee4566528189464ea494050e9ae224e2487487ef1ead43a69c49631266e01ac210943521d200828d3c347086e295c52a8a691ae2264c8998d211c8210e445a90bb1f1a25940b6816306d2335e0fe963491f310e4ad9481182725c6c3ae865710222c3c5a98c551896303c63488f918ba1f3c41486411842335c5d991a717ca591c94185150a1e29b45378a671c1628a469097010f5a22cc2de95a50add469e62e942d18aa20a46078b53161e2b1c1fe9339143229e4b808ddb116616f417a819d00f624444b591a6a85b216c647860ca34f1f3c86a8e4b0f5e11245138905125a477266bcc55105231a43e786bd19ae2f949898bfb07c2342450c8a791bb622cc64e822308f60e4c5e64cd798aa20a463486bd267229e4459847b2e5e335c9c495592e6a5b7433c8619029e28d46408859009615ccb624cd780d2116410a95e52c82)) (q (ReplayFast.packedGroup 6 0x56668c8968caa6f18847069344a7db4fb4af75191aa6e18aa85fc3d30e265a6c8fa87112c45221e10687990f261d7444388d9110200848c88bdf1722311462c8c511812315c5fa87cf086234e491396c1175a29cc28b88fd1836381485f5191841a2364443875d23222f9c6368c5f182254445fe8e5714f6382c6f38dad0a6218a461951919102008410688d9110e1e4c3cc875d2f0a184c34295991736304c5f48c4f1e7a2ffc8c88bb72f073204a6a5599af06570c5338d212be220a4acc57838c5214c4ae18a6d14e6382c47e8de72cd2302c7e59782af0f342450c5785841a1e4c4438a972f0a5dbc5338d210c82302cb31918aaf0b308c5f68bd7183a30646128ac50f9e4c4abc1cbe117262f249c08bf6af03006c08455edabda2f5aa9bc62924724d52a9acc35105230b2a37d333176d4ef66058829182545f6a378c4e958b30744148c24910f233410647a1930e382c6d6968e89c70e845d9420d82721d740988ac5110e138c6318c5d277a1e8460797812a6e08349ac917d2a695e066348c55102e30c4a588daca6ab19e49aa8682a77b2b1427188870e6604c460793bd26b25774b3953bd8262138c44393bd29711e8609887a0aef733a451c5773932a104ab92c4b109665c4aa0dc34d0862489c23e941aae430c5c41192b4ae33259c83a570797c62e0c6fd8bd2ad0b2fb45d08e1716cd2b16562813109c6221c399968526b2577478356df8b9a160ab50cc5317f22f2c74d8b94ad1331445fb8bc91d362e4aaedc01d2bb65c3ab42cac50262138c44393bd18f133266168cc916e9571e0e48b74a2032f7c5f18bd517c244045ec54a7843255fa9dec139277a529c33c53bd82721e8445486ab12f6232c10b95c70e1254749de55dd8d4e2212ae3c97b0342577445295c6a9eb022ca7a566f897e2312aeed77b034115ee045801b0af6054c341541382ee01aa681c4d509ae0b9c0c58d028b231644a0955c7ab6a130aad6c97b1152562610a9640aafb2fe42178bb09d3b3a74b505573902e1f248b98bd2a6b3022c044885ca2fb17449ac4e61816e3984341859d0cf92b16783917d0262138c562885d0112221c63c953582721ccc44286a52779529e91c95a0a77b1c1c90c858326ad2b168be81390ba217349ab8c7889c71c14443420d8e6604c409c81a111c6138c26f8ac509624e2410b8727041945f68be8fbca76f1cac1b8517d9e0e04c4471917d110e04e439988c5158a12cc25886a90d4a1c146f7517da2fa31e29b1d5892afa584a8bec13111c604e44438733011622149c48685011a1d740d087a1294e138c26f8217041a1f1444c8a6d1aca5c84b37420d8e0a083417150f59c6e1d02834c1a5035e04a2726d5731132227497887d908622fe245dc013002a43d44f348878f3604c609c95c90262221c7268139119241a409c88c911764d8a443c1392b92221a15ac2b518a9221e72687cb027223247268139110e45f45e68c5502622f946078795172e23449db8bfb186214e49c0517da77a45f42609712a77b12fc8be53b79c9a2f94634813911a22fec218887d110e315409887330e0a31743ca8b970eba068423d8ac52ef61a14b8984bf179a0d3474d8985131229a44c98a1d113e10443d38e14910f04e472681310e66221a9c0ce9b19b24d12443c8d1011a1c148be8ac50d4a221c44087090e564e0415c953d0c2d393609c88c9276e04c472693bd20d304e4b8c87950eba234438387092a6a555425d801320d14ef60988e4d0e0a4d8e9de81390e0e1c249b196df010d555625e972f01054ef609c88c902721c14b8c87950eba1c249b19535277a5c9425484bb097a41a2aa9c801101a0524aac53bd82721c14383870926c65c940434e4d827239349dbc6db18f14dc660d96892eb1393609c88c9027239348be51ef8b3a1a0a843cbd72de63da45df4e9396fe08b45d64e4d9e0e3ef40988733158a1a14b90813911a25a14aa94ac58cfa28d630c81ab298922168f7867c841b1c2415c41318272232409c95c90272234409c917d158a1f2c4408021027222145628131097612f4b89847b2e322f346348c4b18aa22ec62e8e4d186208341a28bb3286a28d438a8cdd271201ac2b9867899bb1164aee4a358a12141cad6420d897612f4b8988bb18ba1f3c2d6847b2e321d7451a8ccd0cfa19e48908149083a10842b9806b277a57741068bb32dfa2e5ca798a50946b1f3c5e68b53161e2b1c34286a51d024bf45368a730bf624b44be898711fa337451a8b39073a07cc8f94e4d8b5a2f3462a875d181e31d434286a51d0229b4539892d12fa261c47e8b391de207cc2878e4d17660d1451a4e4d8a5a32049a94a3597f62f345a98ac717665bf4a798e6d239e135c1b280a3031a325a45dc57d0e22421a098c139119204e446881308e6b51a4a724131958a04c43e542b59d362f32098c13910fa571c39a875d158a31a46258be517f610c46e78a6d125a2ce40f98a7311fa299c4c88e0b130e25f453496c10a161e8c62a813908f60ad40988b97150e2ecc6408b79077e42c2098cc310eba31a459c850b0f9e303c29c8dad0a2a143c3a2882d1056497c309847b03e62f94634843116a62c3c56393890d4a0aec45d8bcd069a064c209932b129e04c245dc22304a611ec5f28b53161e2b1c1bd84c1046a4dc44ab81312a7d0ad609c88c108f6) (ReplayFast.packedGroup 6 0x3144be88c089fe3120c72b8ff12a595b8e62c96e30ed62e6abedc5090e295f665fb97d117d552a65fc848329515f5e3198c34afab2fb45d292f7210d5f4e5be8bb71fee2ffa323cc670c8e314abe8c7c724155f3e0e4976689d30864b2084e905195f36be687710ed22e52be6cc0d0ed62e1abe5c2991b7d375e2fe8dd6af93261474157c7af6e0ea45b057c5819e0dcabe1c64513ed5f06a7a88c4af7f2d9c23e8b62af7758845df8bed16d60ea4bdd57bd8cfa1a0c2ce87070b055eee60a8bed177e2dac85897b9930637561a683a91ba95ede1cf83a316cd5ed6bc693aeaf6729cc47e92ea9c9f13d472757b1869a2eec8588b62ad5f5abc60c57afa15218aabd6c64516cd5eae4db816880fb01f40b457a9873e4102bd3c0e91cd95e967c08a78af470b7403557a1816a05d4071579f97363e5c5c0579d82a62252bcbc771171d054e0a995990d4e185433e861302ea008465296a6aeeb35d4b4f56df98522e9c5f78b8b285230b2b5ecbab0f8e2ebaab9cbab16fe3b0c5d054a9a952307aa6ec01b2dbe1a0aa5ec3d3252952c608291f4a95f22a49db546997ae2e945f6962116d63afc2178cf4a7c7307cb5c94a8a5632fcc5ee8bab189e30645b884831fed44ee7d290048c8f56ec323500998c21f1c7618f89a15e1c7a560c79707a640220a9c1531812464439ac637185514f696c8c1a841b2ec45d194af29622eba0a9d19120be083429e87332b32221c39a88cf0f2e054c3ae870515823e245f18b832ae62f827c4c75d23222b0421b8f8922762e1c5c58b932d7a4ac289dc437068e464430986170d0a02ecb3e8a6d12fa382c1b283b32a5d3e2621b8347172a2fe41d986130c2e1a1405d825d2cf92b065d891cd15813b6e76d94dc95832e7c5bf8baf27c62e82532ca65239d1cd68c8820d0a7a054ca61453da322417c8219797041a5664560860502a61d7432b87d90e6a3a5429e8bd915622be45d38bc1086e226c4678a6d17de24b44db941b1ab61c7427a80b11c9f07f4ba2453d9d2a1f643ae853d17722f545cf85e7119e2f4c1cf8e4f102a5dd2727c441118a3e2434294691c9e44ea7c4d4e129c914f674a87d90eba233cbab8a6d14de299c49689871c1626dc51f82e91322475c93985fb0bfa3e246d6873f0e823fbc5de8ba317d614f40c9c47d03253e26536892d1ab61f643ae91d714ce264440a8817118a11eca5e840103fa08147c44735af2e1f6410695991582221c3ce81530eba233c39a8bd918065d5c2f38a6d14de24b451f8e1b1d4a21bc6168815118a12fc260861727ba53146a64735919e0dec3ec875d2f362f542f387352eeb285c6d64735902a205c4628be1097e13049a587352ee95e6e3ec82532eae29b45378a67125a382c174899123ae356c93994bd068e07f410289b70bf617f447688e912ce255411a87450e8232e429c85bf053a2ccc5f5891509021002bcbc8870fcd2b0682f90432b32221c3ce825302a6237c702875d099a5e5c342938905761f9c3ec854f01022b045678b17176e30d4609850f14da29bc1a38e490bce26dc51f82e903fa21e42fe88e92f3325c41905797a9ca2d04312556faade2f9abcac01313cd59ae28b8c0cac335864aa7966b25ae153c9845791a43e19e491c87130c624fbc01f562facb6319ab0cd4d12a9e4b5c44c961914de3124603962f188d5d461848250addb319440f8c6cabdf312440f8c4e90c3022c430538197ce308c6368b7b17fa2ed4aea8ff6a40f16a44094aaba40e55841cd4153ab32054c3998613041a224cacc938902a61ccc38286a50e1250d455580d70e0e37ba3d0ce0b0f425bda9b6cbe3185e2e54606947517964e045fc4aab84360dd20a9d599041a221caf783e926da184c4439599155657bc10683e926da5e44b7694350d4a4e24640804b2f2637bcbc9960f0a125d4434182510112054a6f7c083010e02146f75793813207bcba85791841a1c4c1f496ed0e22020c020802b110a4e24ba8960ea6db2c84aeb80210cf21484409861126d95a76b4e8bdcaf1f5874627578bab76205c6304aab841a0f4c555879720112aae10683d32b32221c55591912f16202c7008021286a503438a81ef03d63414850837509820374085540d8af61424a0693551aa95e2e38987112bae185c06b962300823412555d78b101600843ce86130d4a4e2446f821515555e2e1e98713217e1c44aeb96b72ddb07d406b96ed271145de2f3831f22ee1d1abbece9d17c153365df96f51d69191e62d8b951796533432356b3ac462a3ab0cd54f0a9e4b6cb5755ef910e1e72a9bd35b113153765c493e117d938167028be8a24b004cbbe4e05ad662f8a443c20d0f261e640268887119a38145ef8b9118b256648c8948304ae42fc5e3913d2c32124c1a68b7314f60eb44c391ca9c0b221c10688cd0f3201343c9875d1c0a304c5f494dd232230d429c94f9186a2e6c85f8bd1227a2c341a6822d16fa287c1d680ef2249537610688cd152e3816443820d119a1e643c98e0517ce30448c88c330a722e6412b90bf2a6e2f3a702c887041a2334acc91912f161e643c994c1009a095c85f913d1c0a57bc5c38beb1c8a53745b44e0597162fbc5e08b6d1c0a5e364c18e9aabdf57bc31d8b5eabdf14e431f95eea27b03741f5913caf17236410657899c1e0e1abc2cfcd143157be5b3938116c5))) (q (q (ReplayFast.packedGroup 6 0x5d04393815118362fb45d28c25158a398435e86d90dba22c4bfd8a7b1502261c47e86ad237e60b2356c1511cc21b6436e97fb174a2dac3568bbf26ea12249078f310b0610b440388aa9a87085c39d46ad82a20f740828ad5017212d425b80e70d5a4222393c7090e0e0aac96a968d1e96054473086bd0db21b740098d43237e5d041fa889526ea51243ae872701d222ac21689f31c2e29ec540898711fa4b0ca49848915de135c1c181c9068a2d82ba0c7072d0b1c247a580fb289146fe0a89857020a12d405c84250302039a6a1d68d25aa1c1c3848f4b02a2398436c86dd00261af4155879714ea0e741ee83f326ea483c8df8d42a6eb25ec45482a11679350e0a8920f11563a3c21684610e76039c0f980b901d2562c70b8a7b1a864b0c1a28bad17422ebc5b084892f9d350e9ba8d429c2f5d0470b968aa6eb25f44c393752d09385eba08edf2db5350e5ce8bc9178e2d8c76f8d431c2d3986314862b1cc2172434156978c825a5c604586191fe53daa49cbf5170a524c5fb585f8c822ef2c2ec6290c561414ba6d0a90d054b56b46870525aa5d34ab452d5a5aa616e44b88deb0ab0c04145555585c211e247bc10111ed4b56382968d30aa5d34aaa92d530af3f2c08083df1f721b646cf91f4ae9b61640a898571a9e10a4ba68e76b0b31c4c3888f4ab0ab237cb4698550e221c4c7a5815130ae2cf473b8425055a1b74265585791524e942bc920eb0ab0f74388871330a22b540a88105096e353cc29cd77072d614601f8041072d613e7e581010db2613690c862c9c233844459584b84ba2272c24c57d0d0126ce2448f111b76324caa28cbb14e6071c22289b2b08f0ea407a56af98da5444b57531f8f9e4c7ac22d16d14ed48765fb95c7243948966228bf3171e3134623876b2449610e25c926ab07f60fc62457db883e5f6c340584186a223b2c1fcc45189a301c9068c46b07b0dbc214583b97da306460f8c25183a48fc5c458398eea3022bb1cc451892313c5c7876b299d5d06add88b8a3b7054473b91db0d055ad63cc8894ad5f315c5fe8c4d18da2e649228bcea453493410e82dd16793c8e22e8f232ec64ee40208085010600fc9144f2392f644a43fc8f22aad35abc60d5555ad6a31b28edc57923e1333e370955493eb1c2438391db003e282452089e5149227d440b87c9199d4cde9508beaa55f47c403581492e11333e3b594f711fe37ea155c45d118e1c1495782ab114a1aac356897b2e825a1c8f98151167a224c6ac82a12ad21cea155c45d2252352c403880902924cdc6ac90d30556333c26552af8e0a11741e9870906e25d046a5814921a5457e3b4915e9d0f481c8c19795255d2ca680792e71d0e2ca2956d20723065e549565837a1b20acac1ac4411f6560ce2f38cf710ed240629d873e83ff2404482804703fe09bac18c3dd14e960be1a289b6b05b2e241d98bbf2de60d14881582b90c6237ac14c871168a1372c13c7df0bca1a6c4378d91234142de85b8a22b04b0c5c4385823897a5e52a69d4d32f2a4494903d20702a24532bcac14f29366082a69c4bb29a612f400b9794b043022437096ff2aa95dde25d84bd25595bfe2bf96fea40f1c44bbb4ca18dbe460c2be885119421a0c979920708421f0a8a1ce0b130e0d148a189b70bf617f486f88ed0e7e208448a581f8e221c4c04352cf872a4b3c1cd581d872a0e6c1ee824caf570d14244839f2f55591eb238c28ac1b58345e756afad5e30927bec34d1ef9606e10c870930330a3414482fd04a1605e1f48a74b02b2e14a7b8bbab0271c1485f5811a5d62db2c07c223214160363af8ec311fe3852a02c3db2809602e5f98d6716e160264638c56aff7004c00b97fab00f231c5f357a5af4a59c2c02c60906c9600e40b97d0b0032ef45358b86afff004c00b801514015ff61da8b62aff700545254f8b873e38ac1b281fd1f155fe640b8c1c8187241448488e5129e030c1b2836907660822bfbc4812a595fd63ee90ee9dfb009c77e49079062241a201c7c908055aee45696baa3cf3ddc8f354cb915a532a9eac10727a948fe3e3923ea72f0d649cb415980320562a58c0192961548636e9520a84f12fc9fe53698366509a232c46526d15bee3b18daca9ef1daca7b55758e2255d2a1dc3e7287547f643196faa28f017c8a3445b88b647f2a93ca0f2a4d50461da9410a03f3fbc80f562d869a58b2ae6d4c5024d55e6ae686129e473c8c03551bb915a46ea274c3cd09d1083639e820c94cb0e7c5325397868e55e20acd39702b1294e8eb8a52ae431d7cb9053ed879a4fb2174c75f05d15c5604a9714ab530eccad44e99804e3a628c6c01723194f6697393d8a84f0224a1352bf8dc64afabe3c76124b94ade1ac92b69177005c45d55438eca550a774c0691dd15a9e30896a6a7eb4fd409253578db64d5a949c3472525374e1a28dd2af171aa4064572787a25c9a861c06521855bee39e978aac070d1cb01514785c2451a81cc24b207153ce1fe96faa7e31334be350ad8b1642b28dcc35929e5449e2c591269187230c9f845018a0246e202fc2e100bd5fce049809509b95fc6935823d097e4f4a117c823045e1d02bf7c82322d21d02bf6c82119255fae1198740afd31b1c76f57e786461362bf2c0a52c695f8e829967cafc32fac5d1900516d152a6a548be2afbf311460d97dd98a6) (ReplayFast.packedGroup 6 0x2d9c5b08a9116362b645ba8b6316d25efc709842f22ba40443b485e3046240740614d0383aa1c143d187272b32094c694968d0d7a187432b8d031a4e563476792d925b61d741ac8645103e2d94b408ad916c62dc45b497bf26a1340e6818e6997d240f4be98c249a074f8c6818c1b177e207ca344d03a56233ec974910e99f73fdc5fa472783aa56641298d290d7a5a3430e865707e6225453a875d1cd21c9c70b823b2b7629ecbef8e0b255e14c431680e91a060d6467d8c19183e30745eb87c7299933eeadd8e1714f6382c7719273125a29e479f8be31892303462d834d0a2e33ec4f0871d0fa63a6279fd5bb1c2e29ec7058ee324e624b453c958f069a32d48ad89130f8e33bc38f82931d322782681ce1714f6261cadd97df0476340c79f95ed20532fb46e18ba49e7f5f3c2448dc330c939a63ae82530c3a195c3d1910f06b21c4c54b875d1cd22f4c5f68bf515da2fe45dd8beb20522fcc75e8f3f26a3145c2f393511d6a29ec11887dd1efa24b474c87209cd314f4a5495ed1832307c73485310c5a1c4407d8a4aa9534b6cac7848322b639a4298862d244703ec388803ea2b71904603510f952e340e6e88d0318362ab457a95ed1832307c5df8ba517ae496440f97a504623fc473484f901625d12681d2d91d2a02ac5f18c492c5655f45a78b0b15862f2c6068bb11d7a0e7c28b896914f629e4540910f130e23f48e7901722d2324a055ce952b1e3af453d8a79150225f44c38e0b132623f49888483103e10bc7f8841130be36a46e98e2b1dc60e7c0e380ab22b6340a694cd2911bd46ce9118d049a5346cc0268d2903aa566435e968d2b5a52a4560c3d315825b563ce889495830f4c5608894a9535634b0c94a92b76573cb748a7d147e095cb54cbd522c22e0aad6d72702020f7ca5894aca44735dc6aa500fa01e4f4a8d9c3dd03aa34a4b4695990dba1af4a908a75112a0904393875d2b765f7cb748a7b1c161cfc298862d020a040491195ad2436083c38a91b30a121a02911c04b0e4e56ecbef92b12952488cb4bccb51839586612b8bd29a5307543828d29217e1e746af82571ab934a61ee968d03aa566436c86bd2a42225412096192d2e1c4c6948711020a6142b4bd58d29525b54b54969718355b56b4b8bf4ad535a5c7fbd65316e62eb47fb8bdead2f1d7440f88b114f6382c39f85310e2257e2b0cc101309907560ea88deab9f5f346298b910f063022ae2d6972dc15576b4695cf18e94bfe62f8bb518ae2e64ad48bcea5ab1a0c97f867ca013317c5da8bfd18ca50a45cc42abaad253b4c1f96192b765f720ead2d5055638040ea47278e4e309233acbed2fb22fe211dc23b177d078eadd8c4517e631245e28c0709121da433a41d5a5aa0aacb4681e303aa402435e86dd021218b429892e2a5bf56ec70b8a7b14fa382c51f92df17ea3a4c62852e3ab1a385c53d8e0b25c6306c60c8a4f183d4b8ea3192e3149e4b82957c75d0e7e5f7a804c62b30ba42a408486830cfa022c97f41d583c60aac96a86b72d1a4abcaae81d5201152f6b6a8c1ea01331645ff8c4f18ce2e6c63091fd0ebe50a48048bb703e652f21c7cc51175e316c85b8b9283ab56ecb469521096a1b6435e879d2432225431682a1071e546c4588a7912265714455845f03aa0c3c0f897daab8b1f1445393e4ab07283c6248c47180e2e3c6fc8b4d22c1557631485071e9607c4315879d18ea2254454838d08454abeb4682ab25aa0f7444a875d26c2548431485310a0e3d2c935847b255e306c6128eb118394abe9578726aa431b6436e80152a414d8625a92d2a55f56ec31485310a0e3d2c935847b0cea32d4bee8eb1aaba379a65ac641181519d66228c471d66379a0f1c2ab25aa5a340f18c1b17da306460f8c25183a2b143e3875f309e2efc244958314fa28fc65a41e3a5aa0aacb4681e330ae19d2749cc5317221f1c7614e6198a249145c9496d873e0e9c5bf46ad973a2f245dd8bcb28522e0233ad763141e1e7439388952b760e741f597cf0476122433a86bd1c2e29ec4c38e0b2fba5aa439f8d0b1b8519d6244862b01d219d46e18e93070d19d6add89871d6108eec318bc883c74b5415583fd2d1a195c1f988950eba613c39395bb2f9e08ec22e80992a16523c7a58f5f01b207cc10a84ef01d225ec95793612252161c35e87c51c2e1ab453d8a7914fa24b44c38913147e344c3d798630912078c38f8c4883c721c4437831d0b5e15bc4ea896d21aa33cc0f1838884774b54155968d07e6225439395bb2f9e613c3ae823b003a142428185071ebe18a407486bd2b8a027c70b8a7b14fa261c51f82a11cc21f1468998630912619a150c97b0cea22a415084289cc322ac2d593a484771c9cadd97cf0eba1adc38a81eb03e2398435e86d90dba385c00a921914f629f43168987147e03a4c16823b12f619d445488a52b6a436211dd7cf0eba1a04779814903a604ac140823b08f6107445587c51a26618cc33cdc3175a61965d88ba330062eaac31cbc5178e2f2cc018bbcb05b1af470b8a7b130e159433b86ad08564dd4b5e847b1b855f3e5fc97d917e55af6b5e8bb09b870e7c6e15375978a2f243e38bca9cc318a43158c750a5603fc454808d0996108a393cc59189e319c609980318c11ab6add8e1714f229f44898a3f0f5a344a155d2d52d1a0aac38387091e96)) (q (ReplayFast.packedGroup 6 0x481cb9789f49cef5a3403086db2b320aac3cb85eba4fa191a155c709118e1b6c25c972f2e2e1c1c021406180c2236493980610bd6235415545eb8bd649ccacc86bd00c2235473b91bf244539de03088d524e65a342f595990dba1b641ec8e77296254ac38393eca4e749cc6815295975a2edc5da931d175549ceb4685eb299a566274cc06700ca204a73bc3d914e9353eb6788988e6f139c4c645eb8e6e353c2f58e9900c239dc35e88d924452b165628c1aa447573caa796e914f629f47058a3f2aa25164ae294a2a4132afc5838b4b1979463655b8aff168632f273bc06111b2353cb468c7525e61cdc03082ab0e121c1c31781512e5e1a0c252859d05664ea459e473780c223646a7870500c25a3439b86d90dba1c4c8c647378e0a353c38987369a9f235403045eb80c223546a784510bd6523446c82ab1cee1cda6a7c06111aa0fbc6a788d91cee29d41554e77ad1a018446c86dd0db223543898e77231b4634252974f0e225ada8edcc4d18ca482c6084e77a37e01826a7c06111aa353c73b91bf87de29d26a7d68d00c2235474c83ef18ea4bcc38991bf0e0a012c39b879924e51cdeb4680610e6e5adcba78151094e12946a79194a37f5a34887c7130c5603ec39b803e9d33018425188d507b25a341c98ad51b025c0c0f798510e2239de46c82aa851704041ef98531f7102ae19882410515018603095990d7a02ac4698e7725623a62843ce0f1db13a6654b8ed914f629e44c38a692d1e3a649b88c569d333b6453d89870c8257b45f68b89177e0e9c8434e77815639dc469968d00c2566435e83d3246e3a648879727252a07cc44a875d237e4e8c54b51bf94f629e44968a692ede5dc4904510f87a639d274cc0ab246e604a73bc0612b321af40558e7711a63a647a394bb29f2095c990961917062ee48a58ed89e8f1e6493e4e99ab1a4e0476c8a79150229a447e967d0d2e3a6273bc0ab23ee0184b46804d2b5a53a2704c713008605448ed86dd1e8e004c05c836d131b569421447378a0e18a2350c98d180d181e38487072d1a5574021970c80c3340cb4692b100c2030c05588d307d622543ae87930c0e5abc54b94cf0e6e533c7048bf5154a2bb45978bbb170a1a845fb4e09a99e19044c6cc09277a2e1c9228bbc8c0f1c4c3889351151e033ca7e40c3b0ae0f4ca58929503d66144383969b249a5e84c1e4061952e340c03092b12d1a615c30380c3183630745c48bbf18022e943b895a88c0f2fd45dd8beb170a2fdc5d08829068a1dc41d0822d1c2a524c50f86bd1316181a061d2b10156234c030968d30ae263434b8e090d7a389c53d8a791c1629a4b778d6f01862eb45bf8ba30ee239ba704d2b10156234c030968d30ae263434b86290c5614c407d9703221e51a49718a67175a2dfc9bb8ba2931b315c5fe8b9918221dc497f4061a56202ac38288d3244656ac73b806118362ab459b8af517da30645b58bbf18022e949368cfb131a1224846816880c31c144698e772b565eb4577946325864c441a28645088201847048b689cef56acb4687130e2239dc60d8aad166e2bd45f68c1916d62e246008ba524da292c4c683bf211a5d3c23d81689cef5a3438887131cee191436e86d923a246fc4fb4e77ad1a1c4438997911e5e39dcbe15223ad1a1c4c91194cd8db21c4c3889219295f3d2ca54c0fb0c5951a634b8bc5177a2e045ce80c31392145c10191df14d9488eb4692230c554f8e3e78baea613041c9734b49913a226c5a487cf26114d46388871323b6607c042808323294ac695880aaa5c70d142208489073e41045348d7113c2601444e52bba21e2fca958c799255f49f468152738442606292cc62b07ba4d84a9051f787ba5ad2887c8991ade5bbc3e78baa9fef29b46b74e2783aa5a2c45a4d29888233d2681cd03180219145b44d038c82564a323c6290c5648e4ba641d59dbe00f2061cbcf1ade2e72055c1d51a52030c055864717d240f462c8bff18ce2f445cd97b516f9191e0618d291c4e02ac0ea95990d7a340c53d8a81130e23f47fb910f0c8e1904b474e27818634a40ea8e2718ce1c14b714e27818634a40ea95990d7a340c53d89871fee34a40ea95990d7a340c06180ab150223f4713910f97ea594c5c893af16e5389e055968d03aa34a406195990d7a340c53d898714fa28fc705881f2d1e573c38291f72d12457c6f39815063e14c45778e272f3d3fdeb508be28c8f57b460c96f324b113165e98b8317ba49145dc40ab818634a40ea80ab29f2319cb7183eb112a1c143ce40ab818634a40ea95990d7a195c262879d12ba340c53d89872b9e5644b1796191fee1e8c05592ba898b34a40ea80c32b321af46818a7b130e5a3c53e8a3f2b9e013404f968d098a1b7488783eb11be225439987090e0a52bc32386b72b76179c43788770f8a0c4445595df08de11b42d581d32bb604acb118128a21f34a40ea80c32b321af46818a7b130e5a3c3208ff7983657b4bea4f3f87063e5cb284e99abda2fb45b58ba51f822f5a734c94b0411340eb0d8ebd2c0e22e267dcbed16d60ea45df47278f2e0fa4c0d40c38e4e34a4b4681d52b321b7435e8d0301864b8c298862d1c020422061c71714ea0e741f493e31cd23cec54088fd01862fb45b58bbf174a2f5c0e48da881873cec54088fd14fa28fc53d95bb19f619144be8e9516ca) (ReplayFast.packedGroup 6 0x1c3c38582a1029e06ccb1742a18542236424782a111a601843c6870b0e1e1c3452686ad0db20a2c39b8013096a507a39bc70f0e1a46aa356c6ef0dd62c142e785c70ba60544844875b2c1a4bcc122833b228a017c444448f8542236415088d300c21e34385870f0e1a293435e848f02a2398c04688490dd6263435687370eb635dcb2347378c4e02e41b688948d5b3cb47979456891f1c0c387870d214650bc5158a4b13ce29245208697263d0a8615080610e061c2c52686bd0d5a1e4424786d92a3e0544009898d11aa10b4a6894ed25ae2d2453395271a4222c4b0d931d2842316c9308c0a8d5b0a84030870b0e1e1c34526848f0db2217c02193df02a21cdc44a448f85420184385870f0e1a29343758b0502a24224b0688d509be4bccae242a180c21c0c52682a10e9e4ef4247968d0db25cb2247c06105421c0c9de81510e161c3c5268e630dd6263421680610e064ef43a687910e16293435e875308ba123c23d983b0c5a03a407d958b30764b84ac1983b2f9e1ab445c951b14f6528c8f7c9871b85123e0308703277a364c147815121b21d343c8870b149a1af48f7920f0aca18b407d958d2b06123ca1092e1a5c2546a247d4bd2f9e1ab4a8d84891166123c3da558397e64c74ac151ef92f63cba731c4cb2c191d4ea6891ee85430184381870b0e1e1c3452686bd2b221d4c2e78043271e1bbc0a88627131a02e444a842d01760db40c088df05420e74073920f05160fcc2b28e63051e364c23d983b2b6e319c5ff8bb718c22e6c62787c721fd56de8dd8a7b2b6e411cb28931cab6f46ec53d969714f2244cbe787ad2b065944b5e4e63941e56dc823931d2ca228f453d91bb18ce2ffc6308c131cc62e6ab28c92d12fa0d94b689696ab6f52f4adb8c6718c2304cbe88c4eab6f46ec53c89130f6a5a5aac8c0610e161c3c3868a4d10be02342e9808702a25834ac884ca90bf56dc6bb885f0eb556deadb938f0eb60214b23c3031b2556deadb83071b260212b17c0892c1938ee71d88b0ac3722c46fc931d2cd65082b0ccbfd09122f3ab05cc67189e1dd460951efa3de582c44d560db06e10aab05ca6d14ce24b469091bb184a319c63095db989e239c60955c585662cf2741cc29178a3a0c5b855ad986a2edc5e88e8316f940268048c4cab4b5b7c6175421a842307aacccc1928d2602a815cb39205547be63691ef179d5426606881918154c768128c4ea3df2ff4244931c949b01848f7878d11a61c3c3858a4d02a23334728868325e602342b99598949b53a45264e5182a239446664f2d80ce3cb28f7c06123de0234386870f0e16021c0a88ccd0d061674a8495a1a5e6566635d82b3030a2cf2a84d1ef00c21c3c386808702a21a0c2e4808d0116542446a84cb27de5a32ac8c75b07162252aa7c8192ab9518e1528428a3df0184385954f28c60544728d1ef1ca1217e186885e8a4f149c356555d8f5a123c459530fa9d25a32526c70d0e1e1c0c8518a2b1496010452680431482279c34b86c7261e1d6aaa7c0612a3f1c0c9de546380c21c0ca31550980c25a34a84972f29d15426030968d2a12547ca95c5470c51547e355870b1ca253a2a84cccd29d31c34387862ea05740ac60554cd811a022cb878678a9472ec45d28ba3208e5f42a34cbab068a2f12a31c061199a4ef2a10c81918394b86ac5881925c14fb61ee8ec4a77b1c3c38690a31456007c52589e7272a2802905cbbf177a482c5e25381947a29b46fd8e5317254dde9f897fca44b4dc49125373a77a3022912d2e724494b8e97194e6a6e30f749b051dba3b62dea9a8d55508450dfe1bf92e2a63b31b46268c6517fa2e6491f8c5ea5c7582c5fa4f7b868a3dea4e4c9c925c6301a97fc28f061d4b8ebcb8c44a58722d407b889a8c172fd45c28ba117ee182c5dd52b19eaa5b6c24496e6a4e70cec16882db084549660778b668477328438381510476483a912c3dd1bea35dc1ca423b8b06436411d5223ac8e30aa063c345018d476e5b98b770a9e2dc26e3d68b2d7212242a78bf299431c24383970328410dfeadd837e8ceb2f44b068bc68c0f0d141cf984a8bd717ac0a7972f2936020a2f5c08901165bfa155c21b06ed08ee0338478818753449128c4880c3018446788cd2d1a018436d95990556231c061838f0cea32847009223047625746e3423bad1a018436d95990186231c33a8c750556328491185eb2b9e08ec303868523b5488e155968d00c21b6cacc88c70cea328430380c3047631d4342875d2b42191c93991db2472150c1f580990d061074b3d51db8db6568431585310a8603a4b3d847b2446476c5fa8bad1cda315a911cbed184639b45d251dba3b654243208345181a2fac605839f26e5476e6328c113006317a2f5c6db0bd519d6b4680610db65664463838f0556465425d92070342534430388152fbe4ba431485310e7e28647058a3d1a2634248ed8c22871f022c66a84bd2f2a4d62061d68d00c21b6cacc88c705564f0cc2788152446030cad5925919421734a6886072a1219e433a8f2f071e110472f828f1c95496690c95a0a4475a3403086db2b3212e41ee925924d64d8473bc1072a3d181ec1f8c1885575a3403086db2b321c241558e770e0a5a3403086db2b32231c63a92f324460acc4fa86071e5e2cf2939c6db2b42191c31585432ed5488e46386db0976)))) (q (q (q (ReplayFast.packedGroup 6 0x3b1a65fcb4f16162b0c5bb8c2f181a312462d92e9285a5b046e791370a2a29b40628e3d136e24140fe8dd69177233404f95bf1176329e5b4863b180522ee1f488c7119a534445d92a12a3122ee3b48c2d1d4a28ec82b8c288c7f2ef47a18bc0813f044c04f88cd118e22ec8648069067a1c4c9038711199e152c793863e960b2ef45ce8bc51702179c3ec90cf253d22ee90386df0dc218fe9ee91d10c7e5ffa04fc8cd118e233c700809f0cef2dcc615863f1811027ea6895bf0602205c04f92d686032dd4616863f1815027ea6895bf1182027ca8d88170cee46ac1478ea52ef61eba089c1132322233c71a83010226054c44a83f3119a233c46394a3239255bcae7844111762f645ef8be317722f545c18539063e08b4532847b118a20548bb48bb8602044c0a9889507e6233c46688c729464724ab78f2f22ea1104c0093bd14d618dc5c543018226464418047a18eee0202180c8c7060251e2194d55927121502180c8cf2d26012c0898153119a233c19488bb160a2314180870526b10c0608988cf02a6012c19488bb160a23143d088cd0e0a012c0a9820d08824ddc180808d0b9a19e497a8685271200646b7821704a229bc5398287147e23f41888dc928ed0c060a992c710ba5ef418094c5050e5cec30a4b05a9ea2c1438281ab2f792c16a7a84c31aee0bfc14382172ab24e24a8348bb8f42044c0a98e7a8f43233402588cf0e4e1c149b6933715de5df440b94a508621e82194c8cd26da012c08988cf263e375419488c5102a415445d93590e22575c5828bd917be2f5458ec769194d2c1674a84312eae29cc47e92ed26ee32fc89b48bb919e2334089804b20aa23140a988bb073a403c46288cf160a489c979934b0d0a214cb048884960b4b1c0258b1d160a02ec0f98617050e575c1808016a0ab23140a983e9117602249ac93d30e26094245dc8c502a622ec807d1830b9a380497a48bba01e4b1cc2a4329a63e4db40a9847b11763a5419481ab0cfa1a149798a6d14de29cc4be898711fa4bb4a55844126ee3cc41b18d0d1d065fcc5b18b6d15b207f43af82e922850ca674a94f508f6130c6bb832905fe0e7414381f3160a489c5ec8bb916ca2e7c07781c9228922ee0a983e9065202240d593d32ab25e4c1284329a9ea130c6bb92ca8227233446388cf0db61b7c37088bd0226417c45d8e3485470a8c194830e9177415438288bb29814d3631b8bd491772a34a0f94a31d2a10c43f388bb283652f40968ba7269a0e7c89b9205197d22ee3e288bb0fb21c4c7b3871113ce4e249c954bd951a506c096934d0c6e1c4c38892051402515e0688616a0ab528c1068441283e515c1cf9055251e5df4ae58a6d130e471c31b968ea0ab534482a8bd917be2f849508bd4a94747fc06e83eb2e36528a82ac34d08620444302865729a2202ca51820d244e506c1cf913714da02940af89870196374c82a891ca9470fac64080211129515e79783f3251e225440580212af2320430b8685041a02ec303541f977a4ef631b8bc09e872f2cacf92a11791044e46686db119e231c08987052d2651e47a1931fa6da4bc43ec8b7118524d9c5e24f43a94a3d0c5b6863716d13d0e98f8bbd0c7e2f026ead36d15de4cdcae7969d0fb25294913843114da29bcc008987147e179c8e38e7d1e8637545c041138db6233446388cf28f2044c815cbf917ee3a763e4902a8227233436d936d119e231c74e8e95294a08349bb81132b3e1f2423e8b75185a571c07791449d3b4ef474e908980961c9a74ed4a528f23cbc8448e9d102e4cdc5fa53bda9a251e481594a5244e29bc5398a3f11fa51649759476a6db2ddc5e58c2f17c64d9ebdc92eaa66f2dcc5c88c2b17be2f1cbdc9290a63f5ecc9134b059d2a29b4539897d11fa2c14976530f97a64a4c5d04b1d9d2a29b4539897d11fa2c74976472d96421cb43e152f3aeae46845cf52e187d25d0a96bd5cf25ae4b82815cbf920562fda96bd2d723554b86b7b8c292f0e30b296bcca72b7946ae6068bbd180e60345c348ff91fe45828a2c38313064fea736d69f17bd33263968020960b11041b141138db65294a3c88cf1d2a0834bab811314da29bc3428e0b147e54bca2c839f28364a4c09680bb228919deae7908928f227d4afd84230856202c582950f085a47c433b85ab0a165b04a8d4113a94a51e4abb820d2cfa29b45378a73130e382c51f88fd2a5e51646d4839f0c0e11f47368cc902263d228a2d63f0c3108361068bac9f273b1c6538f9322e62e1a844d4a528f23cbc74e87c9205610c457787a0a0572fd499b8bee9e5f4db462947a1ab9e3a743e487a116e62e445fa831f039260a23d0ce9d2b9e1e8451e8ea530022faa750c80b0041353636f8d4c960b51e4adf95cf2a1e53445828b9116932e4c5c392a117152c16582820d1692288c8579458960b2c146044b499c2a083450c8d6d14452c166288bad149b179c72a8a4ba15e21ba515cbd517c61e0c5c1484f9d422a3a2bdc6830cf205e42bd46ad80c20a8435686e1097a213c387814f097a58ba42fd4d11456539c42f8ccb14de4d9a515cf0914da24b44be885f2b322eaa42fc8e720562e1c1018ba28ea715243ad46ad85421ab439bc6db2d1905f60be81d28d5b018498780610542123c00c8151199a004c341857d0ae6231cad0448f89764cf2150c061149a) (ReplayFast.packedGroup 6 0xf7c194802b0e1e087c74286130c2e502c3528b5501660ae436f86e1002612fcaf442b98036233c96a808d119a0ae41a0880b2a790ca61e983df09723a14309940b2bf65cba061c02b0e0600ac06183290c7e5a9c7db889505223a8231fc02b01860ca401588950c2e1bcc31f86df0dc22c048d9940a818700ac80380c2841b083497a425f941e344c43788712ae6535c72a825e8de700ac44a8ad70c2e18fca05940d0e1e614231fc0b30e9e0e5a194c4b90e1e0e549e3919b2c19030e01588cf29463edc7948895118e534440580210c26185c34280bb01860ca45fe8c11173231345f38d3917690ca65078e35047652fc151c3b30de508eeb488b8a841b5c3c387965c818700ac25c95fb0e962312015c0c30db618a401591910972141cb3d40c3918e417c06187050056030c38988c7041a2334467823b05460e741ee83d32b9e087c23983290dbe1b8454696050d0a4e243528711240a18fc30b8013017602cc55587c5261e1bcc3dbcb610c9e2e8a379d29323422f74b0a8b82865300ac1e9871307ba087c11d83290e22575a194c329119e231c015820d08e6233430b8b550d061ef43db87c1118a0b8c25f83408547030c01588c7041a233415188948c7f007c4f289e713ee27ec4d38a49077e2ae2151c79d0c7e054a11dc8c70056083446683df112a1e740a986df0dc2230445e8a8d2cca581412082a3271108361bd84b9240e1c4c8c18f2e818700ac46388cf018608ec384820d07a61c1cc2880d706ea0dcc10d8731286a11da106c02b018608ec68f88cd119e40ac106844106f639ec1ce83dd2b9e1bccb5386150d0a4d8c5378a73147e23f46d1921c9cf7110453a88952b9e1ccc37983b51c030ecc5af4da38fce1f24ae78da3181236ae2f389f49b471104acd88171f262e2a379c6130c2e1a1405d9363309629b41a38e0b220108ee01588c7119e12e437981512e5e35fc36f95fb047650f40fa4d1f80560f7c44a87330c2e034437981530dbe1b8446096650e0e432c04246f389723282061c8cf119a40ac01588c729a2202c06194a307be2254106875d0f3a00843098685234229b45378e0b147e18fc0a993c32536205411187411a3d044e7528c028187233c466902b0056231c089820d01860f7431f86f3278612e4700935902160e52379c02b119e231c466902b0226083406183dd2f3a18fe36f86e111824b4cb3240c3a9a2030c64c95cf14da29bc8678a3f172a2e1c5c88ea51725044e01583d31c02044c0f780410a1218fc1208503286a1bcca0697010cf11bce36f86e1002d18fe126830b22f247d458088c482270f4c68286f3072500ae46688c7119e044c0158bfd1b4618fc36d86290a62319462b8c5f102e304432387690bce38bc7058a3d10de4584a68928f1731368e9038713201e3a1c966463f918e417c015c11300561b6c31588c7119a0e3c6d588cf0c8e31d4a518da30d0a5c0c31f4cc1979637545d8463f8c5218ac66086170176047c6b5863e9b57481c3898e8725cd18fea68863f17ea2fe45f58bf70bce205ca9b463f8c7e36ac5e38bad1bab11043034dab9b56375412ec44123420d141cf825c9bab2eac8e68ba3175e342451d8ea49b572ef45ce8bc90bce11046ea4cc189fe575a31fccc1176100ae01587050c7d333e31b97fe8c7f18fc8ba49f598a6573c73e8b908c7f233401589f5041a233c815863f251e1f9c6d58ccf1cf6300a667cccf1cf6302a667d2a1169318ec5b4463f919a00ac4fa820d0c7e233c81595cf199e2d246d5c7c92a052d265a4831f2b36302c93c8ddc999f0d141cf8441169e2c2c5618c2f181a51d45ca9345143229a46b889e1113a3c647da83630bfa17ec34d905a93eb044c38488cd118e233ca51804b0e0e1c9c66789f5021a36aa061d4e701853b1e31d8c2e964b24b46ad4a6596be18ec5c548bb9ada29a483f809f8d0a3a02015c113119a231c467802b20561c4c95688c1164a5dda015c113119a231c467809f1176481c389900f02f629941f9810f00563a1e36f8b258afa1a0c388975c94cb231c089809f2946233c46688bb0e262c942208ec70f3a573c44a8b05073a29946228e8717221f6423d90fe94cb0d1422088c7119a233c9648a650fb218dc5288b8694cb534ca6b8b8f230608b423d8a64964b1c445924ec7919e231c0898713201e05ec90394a3119a314c5e58c2f181a51d46248bb1073e4ba47638b9507e6043c01586df0afa1a0c0a88ad08057004c00b802a82f7074c0bd9384a01f022cc104ec7868a4d1410197849177528ca68820d088233047638c5118122f1c6228775073e0d1445d4ec7a9a2528c1068cc10c7e0e7c1a284411016534476383f3112a008430986170d0a02ec7a1c25d23413b1ea6892c9018629445c392a1172533062208c531796312462d839f068a4ba445dd6c1198244da04fc113119a231c467804b013e22ec903871304a23b1c9038e9127e235345b48c03174607240778345228a11ec8c197952ffd3536327863716d92c969038ccf13f62c940a88d4c9e5f60845944ec7a5c20fa49c493d31992184a45dc8bb197f2dcc3278c089177231c46694d10c7e22ec9f8820d08820d1465f8345088239ec5548af116662da46018c0b180e072407788170ebe451489b9827256a3b1c24380c50bbe33da73dc4410ed2179ca8c8dd5902e)) (q (ReplayFast.packedGroup 6 0xaca5c885d93ee04749038853011200ac0d084b111c61a9caee921f0e0a575a317d63b082d181e44584128ba31d9c3b68c0c871f347c628411d93ee167c015811d181e317462a838f18d217444688c630bce205c3b487c91d4a28ec4898f370aca19e434295368ba3160c4fb859f2322160c30e802b023a0e3c2cf8c5518ba303c4fb86050cae08ec098885d0d0a4e243528b290c5e312c15187630ba22f345fd8c69161e2b1c5d996fd1ade29b48dc892d12fa0d14303836325fa3bc40548e4e90bb167c63a438f93ee167c01586a718ea52e208ec9f70b3e160c08e9190865b179c40b886e823b04742c1832d0d4e1a949c489f70b3e47c46b98def09522344b6581a11dd2108c1c7885d054a54749a94def8b06047419686a50d4e4e244fb859f005608ec0988b290c5e17469028c810c8d04762c189f70b3e04748c8432b86663c9208ecdef00560cb43538583271227dc2cf84a908a623440d0838f159a18a4315967b0ba213fc8ca832b0c2e047c08e4def8b0627dc2cf919100560cb435385830d4a4e2434289f70b3e08ec0988b291bde31dc31796eb1ca229b4745cd651cf7224459eccc12e3918beaa98709167a1c1c3174e519d024aea6f7c32d0d4e3ef2594c4b9165134e619a821505192cf60a88e5129ba1a0c2e1888905a20b6c59e4b2986f64f0c86c884d1096053c5944d1f985a302cb7d8c4699831d843b68c06865b167c4fb8c750b050ae619682b8965b03741bc4a35866a0a3416f888893ef00acae448bb897e50122cfc70b0e06167a36dd77b10dd167e2c186db0b3e211459685830db633042cf8a350d4a234445d820d8db602342a389f727de083251ac59f1982160c42281a10db619e433e8b21146933062cf8583108a1b6c2478cd5198127ee6268bb51fd22e6231fc14d25a9167e2cf85830c7e1b6c42a88bb8c5215143a8c10f0c5518fe2cf85830db654ac36d8b2d00564f6445d86a713f5167e2c1859f0db618fc42a8e5129d118fe36d848f00563354745938f0d4e18fa2cfc5830db6167c3a886a70056160c36d88bb0342238c2598cc1aa564f623a8c7510c51167e2c186db0cf219f4590859f19821d44b2794e499831b6c33e8a350341167e36d867d0cf200ac2478ccd029e5c3c317859f002a215474547538efe301a261c70d118a130c4fb83090ea52cb60458a00960b1dd46254b0198ca1dcc6264a418e1a1c3c04149fb8cf202340448e8f1109269e6e78be091774cf425888e28f7b319462f91f918991d2e42b832984860ca43ad46f397d62ef45428b868dc3145465e459f8e1e1d2cb2e88c50b3e516a36fcbb11bba2e8a31fcccd0e1e44822c1c02b297115260e68b2c8573038444442a398ba312c3e78c6884bf1de43bd8b86847700ac47140c3af7e2d92020d43d0c2500ae01580410db618ac31485470a8a030c385810fa6aa160c96a806725dd030e01586db0c5215142a3870f018639447a5404180561c2c02040c38e1600aa020c02b0e06030c0208b210de50106061802b0c7e043c061889300561c3c59086df2a2a08ec90788bd0e1a01043ad423b8d4a4812061c8cd04be043c01588cf1d0a184c30b94d10d0a02ec06194a307e60344507870f0e1a4d945248a41054627ea061c6130d4a185c56b825f018600ac467823b13ee0ae4a058b5500364b5215cc0d70e1e1c346f7423b8c261a14742825f021e030c01588cf0dbe1b8411d879107d2502c45e801b00261524121875a84772794a688a0f0475097e466802b0e1e043c1ce80c3119e3a14309861729a21a1405d87bd29460fcc0688a0f04be31945fe8bcf18222e646268bb52ba2179c73e83451f9a28ea12fc25f17f20ae45f9425f941e3304582825f0e1a27ea3dec9a70c264e2415d861701761a144678e8529a2043c1ce80c300562c041f4940b16aa5cbc341847b0aca417c3de8d1f17de2eec5f98beb17ee2d9c5d0877511765f2268fcd1f1a723a843ba8e7a9d432f1412f8baa9cf7179ca9b881d07fa3a0445d80811c9229bc4d580290a2a28a4aff87b3051e076c14d8b3d12d610b44868da3838e135a69ccbc904be2eba68fcbbd04be2e8a580c70f07ea035c38691a8955714b422c82d30851043e0159007021e233444a88c71d41043e0158703021d2a4e3ba8dde821f23340874a01918a06ac38692d493ef2154be043298e1a1522087c8cf0056043c79483290186283c742861329a21a1411d89e598ca4db45fc423ba9b638d4ae18a6f14e628fc47e823b063e37745de929117a90ca601590070652269e30988c12bf5043e061802b119e043c7948ad70dc20134bb44329821e00ac7db8f29112a3a1430986850d4a0ca48f98a930e1a1c3c0f9801f1402290472489e68653185c05d86130d0a283c74288cf29a2030c015873d28165cbc23d83290f7a3192194c32917fa2e6462f8c4d16f62ed49d7945d1ca90ca61948b0515de1edc12fc34508823d0a087c0c300561cf446794a31f6e3ca444a8e850c26185ca68804d0d0a02ec0879069118a2054804825f0f7b33045fc425f84be0ca67f382b997d62e8489c8b8484bf283c9c0892d04be28ec53491a12b0d043e0bd810e818700ac385802b0e06030c15c8b2106521bce90286a52c0918fe38695d686532c84015870f06f61c3490295d70d4a1b7c370920f010a2ca215cc3d307ba) (ReplayFast.packedGroup 6 0x3184133822d1361413e9778c4f12fa24b45ad8b17159e3edc7948c672c162e6c02682032312413c63688d517fe477c285851521f602ec8cf836706d6466495650fb8256049c30d817f21f5413e496904ea48f1f6c92352ef8c823092553caa71c714b5e10d806aa5a7080c3bb87d91c794b3629a853719294b2e278853ea5931c7c438925f058a09549f352c79e0631043438c22a5772304a0352ad8696239421f890480fb110403e4ea987be43b406e9287112a09cc13f83931d5204ac834817ca5474c74bc746ef83621ba6374801f0ddd4a7e3718628a523318c62a8cb918b904e600f8138a4f317cc2f88c26a4ef3c0c44e520ba44630d2189c31308fe3522903c3bd06964a8a8f9c1f30e41479e947804d23a3037c1f59387025546ce8d58f2900c146ae1f9958ca35330943098733112946565db95ad16fa261c4d68f30a3233b6407b967ca307110418f915109a9452622084891ade05a4539897d130e23f41b19149220545fe1da8489244245de4c38168a2872f6c9418ba8a24b2ee49418b9ca1972f949498bb2831b063c0c68382a15f19346065055a24e3f9e14d87b28987130c6104edb8f8e519c6fc48bf917e307a68dc3a916f121560a096348e97214cb374737947621e236dccc1178d00ae5c283c516cd007e0158fe700c21c2c7f3802b00c21c0c00f420d98462f5c5df8c1f171210c4948916d113d043e3818060803f00ac7f380610e6e007c42a8d1b021e432c8a1802b1fce018439b801f021e2114a688815119e1ab436d802b1fce018439b801f10aa043c422914329a2205446786ad041a42bc3a5812d0a0928068928bdc917f3b6c6114751ab025a1a36dc6852caa19f4312812d0aca1b6c3a5d7cf29a21d2ca6887512836415462f420d9846307c60c8e5122ee3002087c08b00562804030401f80563f9c3568061021e1cdc00f88cf117e215410693d8a2ef1dd4a9b485580565a3200fcfe7005601840878737118a233440a8855003d450e4638fe68db7307460f8c191ca230043ba86db23f144967618b82a2430e8cc2548ff91fe3852880c14f25a920064008888841b022c2a3820d0ae64d5a87fcbf5181245845c85029a0522efa867c37b2845346e0d781ab1bde346a865d3c522fe346c75d934127fd42be5f08be317ba5f445ea469f9eee1a7c8f3507f90465faa82dc22d04d9415660897d1189940ce3878a8ea057444c98b500f85a60aca3e6c31d0f9a21c27dac1491a953e4e3e6831b10e13c965f0847d17913a869f98bc4960b3e4c5f04a099f6a2fda42fc77f0f022e1a00fc013003d215e3a98c6318921de460647538ea62c146074751a6ea482a261cc0f0a2e312a00fd7fb002e0054bff912514125f4400f410f80563f9c030870b1fce1cdc087802b00c21ab4386808d0ea1043e0158fe700c21c2c046802b1fce018439b86ad0e1a043c26192d48e973194a0d8bca89870224a62808d10ae4cf438188c7119a12fc258870f0e96130c750804d1126573454789e51e4a56ac42f956c8a0b1a0c28286289fcf00ac7f387caa01310c48194fe780563c1a3a9c7730ea53ed65f588e717e53e4e5ea88e717b931ee1d58c7a9e8710c493b4f2f8d2e59f2793c77918893c965eb97bb18453b8621789269d431d2c507473780561cda743d0af1bb93a0e72a8bf29ccf0f4c9e3474b8f221d2a728d6f5183d17462e88c090efe314a727d1e1112137be28286829b930acc72f4d93a41e5812123c4bf048e0e6a63fcb231dc22c7a198c33118fd35ce6248b71171e535c53b8bf29a5b2d946e48bd29a3f31348478b98823b04745d54cf18e7e315a675ce370e8931de8dc8c771765328e25f940e93ef587c9978b6090bb317c6328f3718ad17aeb5382908b3f085c14245058b92141496a4583a6b206ac462457b9a5a22421fbc7ad19d653aa16ac7c9252508ee6c9920f02a20a3c2b284250f6610b45148a6f1b9d068670f8cf1224d04c6aef90dd26fd04765e293f31d050216386870f010900ae08e8705005604c408e89f703422324634883f0af62f942cf8153189608ec0458e4f05aa1a1435493890d4a2eccacb8f1f01c229b4444897d11a20cd45fd82b9950e2e5a11dc02b026204744fb81a1119231a441f857b17ca167c0a983f70d0a1aa49c486a51e3e0ae42be823b0f862ecc14788d1230611ec9cb42b985725c4a1fbc11d13ee15ec1fb41a1823a1c142c1802b0262303c63185e70b3e31543b48c4b0bd61a143538c690fb254dc40a81a1297117ae2cf802b0b06022c4fb811d194652e22c1c57b0b0637bc2f54583805604c4607971310ba52da2bdc13113ee047401590c9240e35cc68f98232e250b6e5ea8bdd2df62f6216ac08b1c9e1aa49c486a51e3e1c4c070888905b60b643888e25010508ee389808d0afa15ec04387c301ae46c416a4131847604c46f785829c9f487caf9867c87ef487caeb88848263167c0158131023a27dc41f90c91ae64f0c03487f111a2038444482db05b20cd446283f71ccd12ce70a8b948343068425988e29bdf27dc2cf91909ae71c4c743423b93ee167c11d91910b05328e90f867d0a5606a468d4b29886619f22f5c9f7023a167c651857d0af61a942a5833d1e4d08ee59489f7023a432468f823b0952114c2f58edd1d0e1934bff423b823a27dc864823b1a3f1a9c3fd96d29653))) (q (q (ReplayFast.packedGroup 6 0x5c7c0fa532f9f6e0f4c1f5839d11b24cdc9978d5ca66f49fc38188d90e16570a997c8ad207a299c5398a691a4223f46be97b1265e2db48208b62a65f22b481e889721625db48208bbaa62f0a5c208408798da1b0c62040858e1e29040428087271d4c3e7a68c6c95bf2b7c619484f951e02cc42752f5a85e07d4590920ea4ff23344698fb707d649fca6d52d19a4248ea93fc68524f21a2c93f92d0810754a4a7e80832ab6545a968cfb707d64b4430a86130e1e035c386870b29fa556cb5352d1984e18ec5b7527f8d0a49e4386861501ae1c3c7a54a498e1e1c3452452798f1a47be4ae8d02a1f710a421181ab229d3b2e7659279182940f681e94f32c0d269e5ee89a717cd3d567aa8bce9e7b3cf463650e5986e31043e78c3aa0332f0c2448bf09d9749e4765489f8862227a7ecd56b0c2d3f0e509854d01163c827b2c3df1e7f3f2c7dc8101191a173c75b98529cb70d1480c4dd398da5bb44584d3da52658cc89b4a17a1b24b4421244d39b7612248f78a7a867f3a5426986bd0c5603a450b967d0d0a18547ec80bb067e228c4d8c6c317850cfe4d88d3d067d285e53690e514e5134e26980bb0c2a1a148c8402d805a23ae30a86170b4a14a400d84ff1eca04240d88628805b23ac35e86290c5602cca05802d09fe019c29448eb912a0fbc1ce81031ba623ac6368b7b179e2ed45fe81c90912285c26b48eb9e7e25f453689791a42040c44a839d07de374c58a889507de094c3db8e5b1a8618346dd8c991ade2a745938b630fc61a7447594109e7f22541f78f3f16ce22541f7907a9e7f040c44a839d01761edc50b8f3f06c9374e05d89ad135225f469089831ba62e846dd8b9c9ba7374c79fc3451d21374e05d89ad12fa0d9450b8d43a0f62d9a50bc44129b5260e5ff8bb717a248d463644d39d2a134c4d688a312fa2e745dd8fc31771134e76c8a7b12fa0cfcaea95c0867f3a549768365088210dc5e9410391a6231c46a8043112a49f4693839d07ba040c269833f0d5e1a9c454870b0e1a1c3c90286170176588cb00862b0a8e1af43768d2f1d2a2c544c191bb14f625f487d8b6116ce3f0c5b249839d22228e4d48d21135a261c76c8fe31e7d0cfe269804324fa231c44a83dd0206012c69388d511a6184c30a8b21209e260c45184ff0a8e14a40338069005a49fc3768089067e1d5c14348a38c5a18a40d888a2930748140338069005a006411044d38e06040e021889507ba0e74693927d11aa231c46984d31a86148c50981030c2a243c7904103a15203a445487090e0a3d2c0818983131a398a4c1ca1717fe2df45db8bd117d207246d489831ba5285eadd8a1714f62a04872c98711fa26c26a1c0430c263aac4528d42a03310bc80c8da889a7010c93e8d27112a0f742694ebf97c62f745278bde93633a544d84e17931a132a525c1b11e41285e75f9607116526c679f8b9d16c62eec8028bb889a71de44d88a128087235446388d30f2e224c3c880432876134c0808fcb191a284c2e78ad71d0a43c43768e391d6e09e41cc44d38eba23544638a171d56184c30a850b1426036c06880e900d6169c29080211e961c4c2698c67189e304c62c8c610bce47f43e38a4b1ce1134e70b84d3263d385eadd8989130e287453d8e170d7a18a4298873f2d1622ca269d5bb262e4bd451c8d211c2e1bc42694a17918e1d7446a8a170c5a18a407480fb0d7a616487295bb1c2e29ec53e8987147e4c5c98f92f5a5ea2fcc5d5930f17894c7eb5c8bf91762370c5e552f5a5ea377a98bcba317d62ef4987c4891b854bd6b5e87c726ea5b6c6e18bf6a1cb319c6278c1318b2179c63091fd0f8e21bc51e892d1c161c742a8873e942f01a4463875d11aa14c480994570c263a1434290e503c6319c6278c1318b231842f391fd0e7e1f1c50b50e58e2643920f1d5bb03c64bd4269c8b11166134c3618bf0a5eb29ec53e8e0b147e1cfc6298c0918a2179c3e3886e89a71224b5c96db17862ef49ba86c30bce5b5c2698d78a1cb141c7a54ea78e263d2a021c7911126010c3098ea70ef1010e3c888930f2e284c4d890e500863a9e75588a92c1d010e46388d50f2e224c3c88a13020a041c02186290c2a037c75390dd25e7583c0354ea78b4e1484010912930a21bb4935808d1d4d010e80984ff0a9a010c35785a7011a49ac89484c8a1cb1e5c3c88a1313624394977c615255b1abc90250fba1f6193cbf050fb8c9e2f52872c1052ac600b2841cfa51f81413e14886a721c9284e841862a9363228c487c08b0362153431448a39e42042430a801b0d5e14a23bcc617281602cc00d83618c56597c316425b8c7630d2097c37b06b2313c6b2812f18d61de4aab412f868a313c636897d136204bc1cf844106c6080cb5a8b9a825f2ffc12d8c6d13624bbc627892d0eea1f6409786130a163ff47388b9b1e523162097cc6d189e1f643ba834513624bbc705897d125a2d6c5678685025e413c62c8a232fea39c483f91dd0a16179c30b80bb06ca112477f8879147629a444c412f8d0a31b462787d90eea26c4705892d07422e6c7948c591ab65fd4738907f23ba07f41b0835f0a1e2d6c58b8acf114629bc53885e7147e21bc43c882106423bfc4b788e5122204bc0dd890e936325f462783f317360fc45ff820307be2f44715844118da0e745098d8f125a234c6338e55063e) (ReplayFast.packedGroup 6 0x547e7bd8dbaaa330f546c05517a3e20db49b555158b4a185a8abc4b522ad541e06d81850c2953a61f88894a3531a148d48f4ca9cb022c04684c8a5931d7cbfa87dd259153766068c11180e153c60454d38c823012a5ec429084606ac26554b787e63ca2a3ec64516dd51e625e84bb00254c8e3619322a8eb1aa403040d581aa46f2a39d3a90849333690f8ccd23794b8e22092e29ba7374c62b546787a647d404481af049a4282a2ec2af0851516e3459051a0a23baa642c529190a46f2a19cb7d10322dd2a17c2df0439192e32595e6a8471e441f08894a8231b0c609540f989e1b0c61b540da3ae2adaa05c4a70845501e2538012a80b206463153ff8f1e0ce414245a78b4e4ffa979c3e11eb247649795403809634e29ffc5a90c25050e0a18680a7e730843478c3ea7df21244238012a28753449b1868b22854f765ce8b7f1ede08b47514f5f8e125c0c7af53db803e309a9eccc691c7631aa9cecc3315be2db45d38b8b1ade45b4c1a5355986e1ddc5c6534787ba3ca204ec2d101394ba69a388c4a5cb0f447dc52139b0a3f8c7cb520f8c9a2faa7c2c6171e4716940c286b89dd307f4005919f06c605ac7c24e25879e5d0c9ce4d2f97fe007c5f84859936a299a404c6e50dc6004a397c0370072498c57246b591620be445a42d78f220022139c5e70d1654da0f1c86709b9038e2608012816f5fe460f406788ba019c00c801b016e038c06b91ad00d214a430b4131811a132a071c0b703c6019c46388d527b2117409897a10166263496080e3099634bc31540e388ba4f6403381f501c602dc09880b300325e8416b873d07a6341485f837104e6349a05bc8090e5e20240fa806700321c1416b80b728910b5e22e84292e12019416b40e3a7b2038c404870325c9038e071806703ea00649ec845d10b204c4bd080d308520b5cb84870b25c90b5e03482d70d6a44a2098c1f500ce006422e91ad00d2019435a813090b3078c03381f5118e235422e80d71c4a040c75b969b249a132c214808d016e484a071c06711a6231c46a93d908ba038c6178bef186a30ac42c81e3185211ec96080d706e61c2c1f48c2d247e2e2a6e8c3d306e5038e07188598e5e2026033845d01ae389410d87519d561852397d3d92581038e46381f500ce234c46a93d908ba37440f1847b01c651ca0fac0670036006446388d505424fcc666920f03ea3c8c7fa41e380ce006422e8d59016a3ba48d640e39ed64b0400d801901ae38941b991ad07d20f4c03482df05a62aac30a90fb025a052c34284cb011a16043e189e701c618ec5bb40e3a53a29e454089d911fa038c5c685f90cd5038e91f93af16e1019e46993d908ba078c89487510e5e019c1b980e32f423ae43dc842880cf1cbc3a881e3225211741f488092d0e019c032885890130b7c0f5821c8e5f1cbc0f1912910121fcc22e875127b25e84407c7092e111cbe0f191290e5e45923a8c1e322521d446a580df22ca1ce430d47518ea2078c89488d325d24f6c40752e9adf232928d7d2e90e811d460f1912900d2019416b88092756481474241e391a6231c46a93d908ba1a1445293f3235e1d4475586b125c20aa416982a506e24d548de83d311264f7439d8d2f1ba2141c38686292ec651f4a8d81e318ce30d460987c72541078ebb189c903c64c1429c86a08ea31d440f482d3237a4ffc38393eea7ff46f4071870723594fce35382a0a7df01940c191aca7b311741f5837301b2438c35680cf27560dc40f482d311aa231c9ec93dd01120acc38891bca7bb05544c684cb08494eae22e93aaa7b30fac22e90e311aa0dc4b46895d02fa09fc0264dd191aa11749ec83eb21c637429d5d3ab23f54f6e2d38612a7b323546a1512d9a4226d489653d38fb23baa9e3c95d02fa4a6413c804ca78b301c3e38c0a9deb3bd460c53938ef63b329c3c7d7088e226a9c2c7d5113144ae1b3836302d60b3c89553819b3620cc2de87469f8b0d241a588ed1f8a54c448a517f89460e6a7a5cd3304ad333e0e19264802f32944554015868a45fa009c013002a005c7a58ccf27b901f6244839f068a01f29bfc3e91f6d4dde1f98db39b6622529baca130c2d4db62e78646a5cf18a431686dd0db242a44c692e6a6d7185c2d28614807f03ec387803ea6cb50cca74535987ca4284699884f8492213a557c47b301d06961f591d101ba428c093812b11aa2aba0bec3eb1c723ee40d2817ca6af4fdc9ed4f5da6d63d7242cd1f10a5a2164214898d0f72500a9aac5a506ee560430886b4a68315ac41587ac9a8f351c448533d967e007c5ad53378d8e1afc5e8801f17854cbe30a86170a4a1ae297ac1c702c2137293fcbc717a2207c93ac6c31161018e0318daca1474744a518c8123fe37362d286b8962338f493a4085810a37344668b109b9b3edc1f58085119a2df211dc0650d7102163c688d90e0649fc7db83d307d249e4997808507d61c2c5238dcd16ce2dbc5b1823b16e937366e68a47214648a63278c04a147428c91d907aa14729e45348e811493193c6054a4796e2193c60349e78c762dd211dc7cf24790216387870d0476021453c8a69113a10b452390a31d02279a523d2291c4908ee386870f148e4bd406b92292e3d0216385870f112e021423d848925625b6c5f98a492e5e57ec11d40858e1a22d445986bd102a575c04280d72452)) (q (ReplayFast.packedGroup 6 0x403476d8a7b14f229f47058913147e16c442e4a4f8106319462b875f003e31b4a888c5f0c0a195c35e8d1d0c5214c45278cf91432382c4898a3d10bb217443785e7034134f635e8e3292f739ac2934847a7de1d6a31fd3f116c62e741da8bba86532e842448bb6829b4cdc5e0411d998a020c00f8f2907de047446f8849108e149c009897b029904763c88cc50c7e047404683288c7f3ca41ee91e9296e1e4400f802c823b331479483dd07de0e7404191e9296e007ca6d870d0a4e0534265811d164214a43528d92823b184c30b868501762d5450b967d1d2a29b45338a7312fa261c69088fd13060474af892ed0f9e34f20a6c5270e1e020c00f8f2907de237c1ee94b729b647a40a6863f0d7a06cc520960d2d4e184c342919117d2465461a4d3181fe465a662cd03296e018216cc403193908863c883dd0e1e012c84c8cc505b20882695c01f11bd25ee36e863f8036022c31f42a1803e46ca041c0831a06235415045eb8e1a46f2150cd310bd625ec0418061054211b4be28526960b300c6148d2b18590a8604182a1160a5a32695d395185d0a86469808300c2007c15094b71a5534c600f80830542234c1f883f307be0fac695d03d04ae3634a7c4c8398ce2f2c2698bb08bd717ac641808300c2007c15083df003e149c07c8395072e53841849564960b0f7c0308a09991a1d3444a45eb81060184381801f01060a8464188d511a60184a5b8f6525ba283c5828a091dea17ac5eb4b05941e40f45068d6d1a4228ec95187c7227e2ffc5cd8f911825282681e8b052bb628245078d2b1032239c6984f6581065a5a6c6cbe117c62f4c5c18bd5103244fc5a691609a634dfc5c74d2b97d6301c605923f170d320e0418d028bd7307c6128e51177e508475a45278e1a1c3c8de44cf87d2320a238cc13254231620fac18105ba0dbc2384083810617ac74240839d0a1a9c46a808317ee234c5fc801f17fe07d45f786c70a1650f40a495c117e63b6c3ba8bea83eb1a9c46a801f01062ffc5fb88d317f207d45d081030c2618545c28d8d0176036cae095c717e6149c1018d311ca9020e35388d503ea007c0418baf18c2430430982910176036cae08c47099e040c5c983b30406571c5e496db068a34ac82044cfaa06020e0fa8d8d0106234ca488c4903ea2ec435388970c260a4406895c902062e54ae286130a162d3c58583fd0e1e3d9462984cf1795572604188d32922312400f8c67185e5204ae4870f2dd2314cadd8a7b1c165bec60655c98d4e184c14880d12b8b140c8de54918d4e4304309829101b65702860c1f51b1b1a9cbb24083ab8a1a9c46a81f511a6007c30982910a1650f40a48b552b82020cae38d8d02062c8433c86bd2dd229ec4968e0b29221f1c76d8e7130713636bb187c70a4e43042448e711b1a599aae3c3df19922252041c6a70c2650f40a8801f0e1e1c3404155c583ea1a9c00f8bb70c2650f40a495c1189e570c5cd8e871825570e08189ecab8314946a593a69d0f1e0c18f87c71d0e3952adecc0b22c22e4aadbc64129b9412639e8ba116fe2edc8248489248556ae1a29149876645229ddc34509124eeaad0cc9b25a629b284fc493213d476e5d78ba1176248fc5d54e01a3b62df2429c85316ce38045b0485390a60ee41da8b8490a72e841df8b7e90a32144429801293a72ec44e98baaab3f30f436196e0a55f040c3cb92aea7e34fc4bdb8ba0a1131e5c93e9088ab331914acbc64116d156463618edeab1b1ebc60e4f2f97fa3cbc5f653a18ad64e82ac5c2571705561e3618c16ab0730e42f98c1aaaf330142f98c00aaef30dc2f98c18aae730d42fc8c42aadf57b4612556d931228744af89851ada08b49a28203289e154c8475083a07a2f645b68ba717de2f048418dbaa1cf2ea42f98ba49bd32e4c5c38de9171502e605c91bc9483439c520556397922fdc91d8c3aa0fb41f461b46df863e218c5d187830dbd4a7622e9165085202d40ba93aaa15b1ddc3e38dfb1476244c677828f147a35948458a4511fa28e4690942917662e7c91f847b09122e7418f8423085a4a7453b8ba716c22a8c7dc49d39746239c5d245b98b720a6c4b589d300f61b54856555797261f3c5c7555390323ad2a9ec4831bda3e946a45285819e4a12a98c22d1c213de65d38f790d8e007c5db552b8f064dfaa94c0f92e050cee19d8888a9fb03641e88372a9e71b0c6fc40d381a646f2a17cc0122c31e0c8b045d38ba61ba29f4cb4d1bf14f2e96b8370a6ff45845a68e56a32b23645ff94f326fe2edc217919507e63eda8cacbff0c3a4652762c2450f1e3b149df81af27d24f3c387875b020a03e49e5804b146a0884144540187b650029b6d16d09b94d4e3828c4e9087210442180128b631d7c41085b110dd04c604581309c1323a42888cba898f0d344468f68861b0c3438584c6861b0ab44c68423096a0c34854935306ee0dcc04687130c5a0874a1787111c1201a42c08f66a6a726341568423096a42a425d80b50e2218ac38994fc898f131c1b88373249a108c21481ab26a6004a263d36d07a654a492682af06ee1c448de9623016a1094a9584c7002554ae0459527099554a62118429297a06ac85480132a4f1b8c3155353816a05d40aa86d9217e4d4a9b6c5ed08a20f9492683730846502c21484a3094a004c05a817521520554316870b26d9) (q (ReplayFast.packedGroup 6 0x1dbe64588910ede2e525a6cb4d1bbd1d2e04680890dd21d2aa54c0432b7d374e0438dd2a2db45b4976549da32e524660194578c9e2db2a10cc052833193c5b753f18c9e2d8a9e7c8b12ce2551a9dbc04316ed4eaeb0c8c6c9f532fc42f98bec93eb2eb45fa8fa9234236444fa539598561dac5c54f9197023e445de4f619ec218a29c0c31f26bb36446ee533797fa07245bd52dd94da363c6fe52859bbe37ec5f551b38c762d828cbc6371691435e06d8122841b08345f6502f88fa4ec2577caef16ce2e141d68bba9fef31945f18b7717f258ac9d88c3c9ebf2f046198c2b17b22e2c86b8bee9ddb308c60b8bd716d64ec45f646cf8d9e2f042448bee99e71dac73e4c8398a62f7c61c8b9116e62fd418f953c949f293c7944ad195aa49ac8de43159fc20c547764147828e46f2155c61105564e22553c1831d561a9c06b82d3275517ae30e86bf205e5202267c39703de47d2148d52923e903e607c85ea81f704041ef804d296205f4a564043a5ba03ec0218c3d003e237c0218c3d0522020c0688ad08087320c2678bb100862f2c07d8bf9073e2a9c1a28c0d19e6314c31b8c2f1426225493e811f172a465c30a822d18ca1a147af8ff6990703ec5fc8aa70a16133c5d88c0d0eba320c63391b30f2e31244638c6508825b049ae8c5aa3672a9c67987290f393d7e606898724c618dc0748a13185d3a9e0749262990703ec55384cf008633cc5fc8bcb09122ec41a28c83230a30ba641c8ad142603a43618c8281f72a9c0218cf3181a0fc44678c67112a1d7499b87970a461cccacf8637185e03ec7534aa79ebe319446a8f5f18ca3a1461e84cf1762010c5e58aa7172a0e841a28cf3232f231c63386c3232d3d7e5538c8528ae30347af9698a27b02ec6ea4c85899e2ec40218bcb19e6314c5ca822d2f9a3034624933717f255b471891cf23664de2553c4cf1762184c947861701761a140218bcb068a321463281031d0a30bc5538c3ca05f007c61e4c85899e2ec40218bcb266e37545fc4aa791aa231c63396b92309133e06e861700861f9c55380dd07d64a1c87184cf042a46f4290950700d52a9e00c801b28ae4a148ff82190b4a32123f3c0dd07d601348e88c81034a44f429290e32f460dd2021c7e7008632045d840438fce0f7c679902f185e04047e58c8d15ae173c2958043119e4aec878804d1c71010e3f3902f185e2b5c7e583df112a2a9c87888df1c72010c0264aa798ce40bc617810107be22541bd8d81154e53245f1537f81ba55ea3f3ccf30fce4d8e0808a12a66f235499b94e8a407480c0105337919e319c6799337181a4d76b4c8cf315a203ee07d8a1328ad4cde6328f6529a256ec61e93238d164c8a553cbcb19e61e741f8902f185e04045538279072d4b8e1a283a10eca3f4a951c765045a256c4c28a1914f2099c0cd954327025c527fdc22d07421d947fd4d4182024a647dc8d4123e94a864b99264a367007c3458c3c9c630e9c7185177a2ee473a0b4c3a7068a05a265bc66b0cd2057c2798cb6a32f319c6298bcb2d725c147078cc6a0d304041ef804d20d146562378372a32301d403b8836a0d30e54094812720d2036c0e9503b81061a9c14880db002d05a61018168a01b0d14101903a9c6311041a28e3099e71f9c2938a09179625745d88345201a007c61e8703296e22544678c49172a0e745fc88c7040631943458cf2a18303ec9e7500da01a47a402681a525b94036806909987e242626c5cd8b06c540368069099912a149e293874d295140365048bcb17622fe41cf9379068a319c5a78b0b15860fcc5ca870b0e061c3c2938c4901f6080c315862d02d2151c63280832d764da43764f15836658320b4c16908823c52703cd6f203601f2679ce071add28261ef8a089943040c6c94941937627044b1891111ca017467986c50c0211a2059c061112a1d74041801f0f261ccc3098685016631846368c591826319c3e485e723fa54da059c061112a1ccc30986850c2e020c00f879311be29d4806875d128202cc0a994c30d7a54843bc84ab2832088c6509363293932863c996ce8167128c6c080b3194125063c995bb00c21ccc30993890576185c05d8685099a1d74041909918b62d2c55f8c5f18a22e4c7d68bc918162ebc31b83a1045a0d14616984b1c2254dc3bc8449093612643ef8111241223cc3648941039635e284cc7932b761a1404190990f261d7462b8c531f524d7284cc7932b761d740419099143a29f4b7488b30d7a11ec0a9972f0e121c1c8de5099803e56ec04195511bce14c484c96e10f92353a84cc6bd0d8e18a4b7b500d80c2225439986132712020c00f879311be118c9db4f65865a1e72735c01f162938ce06e90fc9a7b528ca6a4cc5803e04748be80832a221f3c414832d0f3223645fa8cc5185648dc44a9333073a0f7464c8bc72d1629a4b9c4cc5823a007c31b937290bb3d1c91b8778865b04746628083101638cc3ae8021003e020ca68885d08e2482c3098685113229b45378a671c1628fc6908d3d18c2319c62c832d182534f6a6895bb29ba344c6ef8c5316b33b7c69e8de688e3534423895bb29ba018c5ac8c529c67020c00f8d9290bb020ca68885c88e331842388c669b8f371c97192c29b272254527c3ef11bd21766268083003e31b4302865710ba293ca43485d98ca315c3af951118be) (ReplayFast.packedGroup 6 0x5304702801f17b6601c5e996791a3229cc47e8d2d09ba388e0db8e389c0b2f4c2278cfd05162fa485b88de99fb0a2c3c984c5112a0f7c6ae4a8d820a284a500c1052891131622784c517be113c5c18bb914022f8c5cf8a8d17d233e45e9893f9aba24fc1454cf9903e388a546c44f17062ee45cf83a114022f8c5ef822d003e2f6c46388cf17ce2f4cb3c831f0d1634646ea8a6d14e602ec4c388fd24c634b426e804d22812806466844f140213145cf4a0191a62f9c5ef844f17062ee411688d917d22ee45508b2b15d22f4c81e9176889f113c1f98d5c8dfb1a2cc03444f94ea0a2a19bd4a705b71c2438380d685170b6c4668337089e0a2c6ae444f85b6233419b8bd317060b6caa38bdf118e113c5f392fb098b1f9c6ae4337919e0b6ea6082db11a62f7c19b8bdb098a236437e8b830fbb0f746d946fd97ce2fa43618bd317ba1d94b9b86fd278e357237ec25317ce1a2c5e98bdd16562ba45cf92f92cf259f44d183b31b1629b453387e311160d2c1a4897d23be26d465b836a898b2f7416d88d317ce2fa4aa38bdf067e2e0c3b284c4867f234c7a3833e898b0cdc5ed8be90d862f7c5dc822d05b62fa426280e90c5a14c43a28a1d14fa236476c44c585b623645ef8bb9045a2fa45e9903d1db20e9cbc44337aa8e2f7416d88d317d22f7c19b8bb9098a2e0c3b2822d0dfa221c35e86d90dba4d2c9d98be1151a581486193888dfb22541ce88d9207a1bf43a285310c5218b435e80e92f123b6237eca1f143a262c53e83871fc63b62262c8d317ce2fa4a18833fa46e236431f833e866f0b6c8fb954717ba0b6c4698be717be2fa45c18765098a2f8419b87cf0dfa184c285871d19f2283469085310c521af476f46fd8f9e1a1444c930b14da1af472344c58e221c4cafc81050c561b6429542db97d2551c5ef8bdd17c638143af881f17ce0b6c5ed80830d4e13149a68bd90206184ca8e96050a164be42bf87212bf228342988cfd1d7d1316aa388d517be1314a18810329490b6e5ef8e0517ce23545f48bdf1c0a2f9c3618be3103e2f743af8aa116562ba45e98a0114f629e453e8e0b13b228fc75f90030a62357416d8b83098a5c1c18f9543191a1f743e3887717b2177c37e85f9120219a4335857113aa017409988f4927f2364aa38be307e204445ef84cd15422cac46792e917d22e0c5158bd5009a530440f85e711aa06945f38b9f2ada2f6c361868b04e622c46bc8e3b0fbe1f8453d81b702ce32ec4c38e39127e2ee474a81cb07420632ab6c70501654ba65ef88cf25d1559646a8be6aaa323346d9428b8516231c16d428ba8622f6c5f3868b051629b4aa8428ba8622f9c5f18bd317be24b49478bdd25e20a2c5cf8e7117aa142c3208c8117ad5546b3b87051c990b6e16d92af29810b6e5ef8be928622f6c4698a0114f6382c5f1881f05b6040caa3d6bf17a90b6e16d8bdea8630fcc5ef801f00c250c46d9953d81061a9c74296052a631c145905431803e4ba646a88d917ce4a3c7025117a946018285bd08b10cb2f6c5ef8be317061dac40f84cd1402219453e508b8e0a020a711c3b3068a1224a984a018d864f3a145cbdf0e2e2f9c9788be3193629b44968e710a1629bc51f8e050ebe2f547118bd717ce2f6c6ef8ea50d1618dc40a8be10c9e2f645b286130c2e2b5c35c80bb00d216a42ce8dd525d22ee437186e50515268eb0a8c98889f2f745f1875f04a60c7c22789a3173e42dc5f392f114023b2451e842d125a35946ad908b03e637845f250b7973e2f8c18f8253099a1d7c5508ae9118e2f9484583c1289a29745308223045628fc47e970710ee1f74815847b28620e4a4d1cbe304a62f743af90b725e22f9c4638be521162974432ca3f2d51113e00f8bdb115a0dec5f18bdd15422cac5748821104654f45f2908b14be298450388fd134610b4227843f08823fa49238be70f8a219448888ab0d0a1b14b9f444f97c62084411953d17ba2e7c5748b2b17c60dec4568be52116298447e89a3085a297c5038a5714d20f0440a831f003e2f6c2668aa111c64f4caa38df10f8a1f6c3ee88651156113c34281672226445c380554795d22cac1bd88ad2116298447e89a3085a07cc1b8943187a2589a4d1c3c1063e50c426e818f134554f640b8be104a61cf45ee88c717ce568485f8b9eaa3b42fc0415503817602e265ed1332f8e32f2a7cd2f11131532638f871d03fa3822a61c777063e36dc889902b1222491c73e4997a506265c2005317869a23b4474891528964c5aa58c70901a152b63e4881904e550ae6228c0918ae498460d53d58bce319265bc025196d4b2602d92c891470dec45140fb941203ea8bbc39f22ed420e456908287ef1e8c1fb46a1915a1a828a2c34522894eee1cf93baa54f1df4ab651838766460a72dc39f1cb5160e0d68582a37b1dacacd4f659eca04e283fc14b2c5d2b563af97f482a31d7c83f40d781ae46f20a2c1452379052e0a591bc820b04148de40cd819a46f2068c0d12379033e06791bc81cb05448de40b5816a46f2050c0a12379006e00d80e482ab006c0aa401980320552084c0190211042e00c810a917f306c5eb80b7117d130626086e50dc635dc1ca8ad52e05130695384c127aa0e52260c4c11aed4a9ea1592a72a3950ae9728101253212fca15862a96ef2ddc5b38b5f16622d92645c04b0505))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe340ea9085020e2bac42e8e4320d21de226fc3df07a61de2268c8951b2e0f7c3bc41d5820e01841c6861327120aec8758e432d92225c00f8f3d1bde13444d392b109be07548c588b314da2c1c5a588352a890e363e28637269a225c00f8f3d1c865b246f790eb251213444d38021112a0e741c68f552562137c8c588b3135a2c1c5a58835242e26ca1c6c1070f8a008444a8a13112e007c72187dd1b2e0e3412b84c50a0648140828f2d1cb143ae53d84df0c6e4d3408390eb23a34d8c9f150eb9c8618dc9a6810700c229ec26f8a7914d25b2430986851ade3afc842d72727c5137e0838061003e18dc9a68aeb005a390c44b801f1e7a4ac47aa8e0b130e37bc31b934d2aae137c11693451a160e1a016c799246e3d1c0164e4395d6225ca188e42a0730d1410192e325453c5e0db87009c8f1a4c78b4def820e4faa6a8c3451aa2031a083c89728620a8c0838f5515d6391c79e88d92d9237bc872868b247629e45348d6f010a3afa6f7caeb112e50c4151878d11b2041c6f78895023a02141fa4ebb81ca02e26f7c89728620a8c5758e471e7a041c46c92b12d923d543c694b7112a555c1f58ebf04ae452c26288fb247622d49a690e50d7a1c34314870f01ca37ba723caeb112e50c446682a29b3b0c8c26d4107820e47449a649a78fc61f546234107a5f62bac44b81071e7a2334329c64d05450a2e1bd9427257d041ea5285450516391c083839b048a555c75d92fb0ca628249f14653820e0e541ce88970546421452b8a690ca638149728d9d1d7e5b2422092b720fe269a723c28b294a40e4723839a851752942a3828b002606cc962428b896a4bec57588970c9a0a8c927828b21d63afaa60c78f048a1d6aa52c70f0c5a1c3408254318c9a4bea8e8c63725f53c9e6608f26a1d743ac8e853eb988a1f3c62851d1a5664bec8e893e38c9e38128e8cf4715d543064668256a0fb23645f94d6b911e2d0c55b8aff15d6225c83e8f551ad623643cc83f317e6430446680612aee3cf4bd5895d1d7d41f6575889707be43049a5806121ca1a3c87593e320fa539c91b91d0a7c72364575507d912e3cf48be8e3b0d7a3f2c83e4d6baaae225c1518c4515d63d546b5822d07e20fac75f90c317e6225c7aa8b43156e2bfc9589176a5e3533c86150eb919a2baa6b5c89705462bac6b590c3919a3cf26b5c89705462bac46c8897054635aca6750c195d63edc6228897112a233446c875d0f324bec79e917d299e018c8348c28a16f095c2624e478a8a1c3c0824d41a18218b201fc545007d31c619c88888faf1f5c3e7918c89bf391c875955725e242dc15183af1eaa137c97293e32699137e86190b725e2391c1ce84df21c631c48758e472aae42dc15183af1eaa430c6a0810127d618b26a0d2f121d6555c85b82a3075e3d548618e47073a3504875934d21d642dc15193e38c7a4bea9a6cc2d0f9e30a285bd0b721854bc68759557218653449788ebea69730743e78c18a5f7302c3e78c06a1d7430ca688b9921d62ed4978c3bb1c8543ae5cc90c329a243ac7aa83af1c8543ae8618e47073a534446c82a321d6137c87194e2a1d74b9487552e9895612b400950c39c8e0e748618b9917fa0f041d383b305463d545da804d18224504611817d2b09430e723839d29a2555c8618bf307820e9c1d982a31eaa3afc7db91d1809a27246038c4529a2233479e917d02fa454e0318c28a187555c723839d0f9e2fdc1e083a707660a8c7aa8ebf009a302c8618c1d228303748e890fca1871f3c0be95389c8f391caab8e05077e5b247238e052aae0f1415190b791b2534275fd3e31755391ea688b9916f60efc1e28bfd1c8723641514e0596ea1f3c5b841a99c0a06a400c4e05acae06a40aa4d9b815227fa6c6cd9b1066454a3c5c78b027135760fe872099fb0e941a2819a97b720cc68b4bb98f1e0ce42cc888897071b5424688b496cb35b453489e11ab60d7444d46e1a6ae0882262c6e12a8d0a2e145870311a62f9c14584c5010a2e7a262c8d905162f6c5b28bb917ba2f4c4698be7098a38c4a5b8b8297730a2c3c68d5f17712f6e370864517ad28ae1f78f288dc3357414586e114125302370cbd5051652dc5c18bdb173e2ee41d08e95098a2a845958ae919fa233c1f88be911b223548038be314562f9c5ee92f925e2179ca9b94f91b1620944138a6d14ce111c224892d130e34847fe819b0dc133f614594b717062f6c5cf8bb9098a2f4c67e8be71c621c0c5ee4cfd99fa234c5e98bb9051652dc244870b1b192f6e1458bdb1aba34b6a5b87e697b70a2c6ae8bd987a652dc06e90ed009a049c8e88e4301fa13ac0e94b198e1e1c3406b493f835e042a37ec71301ad13162628be311a62f9c3458bdb0516563c5eb86850c2a184c38596a6898b1bf42628be88dfb007c37e8bda90cb1e0c73e44c5898a2f4cab284c517a6563c5eb868505161a2c5ed8d5d07e218543099007164257d2262cbd5099a563c5eb828b163252dc0268637098a2f6450481a517723a544b688a2898b1334456958f17ae0a2c6ae86ff0c6e52dc5ec8b83009a28240d2831f177240f44b684da889f1dd42f38cf7306621e44138911248d0a2e5ea96bf127e2f4c262828b089e01348518d5c8517113c14588d30e0a020c4328cfd918e2fa2262c44f17a601342628b83173e0ecc67e8be3063e) (ReplayFast.packedGroup 6 0x3d3637b8f4d119e5b327a6c6f7119e3d3489ec8190d453d3605b8789263a1e443ae8c671736304c7a694ed2912392428582032f06411a37bc0b70f1253443c8875d0dee316c62f8c4718162e4c61d8bf727024f4a37bc0b70f1253443c8875d0d461bdc7c8d35d17322e345c38b8f170a2dfc3458eeb24c202045378b890a1628fc327863716be2e2c5048617227a3e429aed2f527c64d749f5c38d0d1630dc7438ba8a7c72fc43458bfca5eb4bd45f98bfd17d644e45d052f5863e4bd49aecc4d18223a1c5da52f5871a4d7472946f7816e1e243c8875d103a013437b8b99170e2e3c9308b8911ee40063278b5e8def534402686f71822190461188f729b51bde02686f71e061a2c47b94208def013437b8beb0c822fb447b8e338c9e2d9a37bc31f0dee38cc1df864f15e230145548c0727a629b45378a73125a28fc47e8b391cfa4ebc53b900103e608042168f5b1bc2121c7c84e3396e22dbc5b493d313eb179c6c888648def0c7c02688f7257a29b45378a6714e624b451f89b511fa50346ee8c05180e55e459c8201063e37745788e7d2d1a1bdc504866b1f220e9c6db92f51eb523de1f59140816f56ec97d86a3269a02dc3cb804d23fa007c47b93eb18a230e43e4868b0c9e27d49f18e3316e54fae026881717ee3d043278b751fce2ebc71991e78c8230727f3cb93063e35bc22083b314de29cc51f88fd09ba071c0e08fe69c670fac8f38e32a3fb47f462c48f78d4656ec47b53e38c82306a05bc6a32b761d743ce8f65016e23de47b88cf23f923de4678c58816f4d3497d864f27c6205c8fe8c4717ee2dd41f98f4124c2020405b850b0c6e30b430b8c81017647346ea88f717914f8eadd92fb269a53443278c59188a30e45fa8b7307e650ac775868b14de020451f850b0c6e30ac30b8c81017647346ea945911ef23dc0808fcb257603429a6cc09102e302a9a5c2db268b1ca430b52fb98ae319440b8c5e9a7b34f4041880b0042184c97d4d3d803e319c609931d065a2e6c0418c6d0d0a4bec72482031a7a411a97dc01f010653b2763cb192d3526ce1e9876513652c269db8ec70e221c2c38986eb820a5984afc42b18c261c2c389801f164214a4aeb8a8d00d22c2437582b0a58b1c4496252f1adda315a69fd1530e2611ec69f8ccc968f2fd45818b4715762f1cb458168a58b1c4c66680e522ae1a04879801329c200ca063c437018d1b8638186e099a333444c6867d0d02172c0094cd1829e334295fc81923f14ac65aa8a168d471a8c9db42d597ee2fe416a8ba0a44f1da47298e371c5d355e1ba821b1aae0dca90ac86f10f20b141768efe9a5f1afc3638d2ea3a3032c00597e4a37b20943698b50a2a758c438985790d4a43ae340871101c911be23787399d5611b4875446fa2a6352c06f846f0c321ce41bb51538c261494aef50eb9d56086c16d8376a1871a2cb94508597022ef48b08bba9cb32eb45bf88ad17621dac72c50498c8a4eda7f3cb930ed60c7c60595bd1bba208441187df0fc2482279ccc6d17fe313c63395a117353c3e1018367068a3ce21bfc37f134e29e275fc17503513a361a284892102326272ccbad20922e72721c693121138163e491bc9ad7208cbf64d518fb2489a67fd4252b952bae5368a7b1e22241a557c68b154717e497e4a4b988a45f46039153189d26ce82b8a1914f2376c557918a934f35b4534871d216a2262175c441039250b464c8a6d14de29cc496897d1c7a28a447e871d270607f4798926509ba25bc4b882eb12c62394a6484f31b6a3f9a42ece910ca7145c5e2811101da2ef432983f107e60fac5dd8b8115461c6e3be89a28ca7145c5de8bc501da3edc5e3876311b22eec7a387e71702268c5ce451781da0f7c46c8fb7112a23343ae8799009a45041c686530a2e2fd45fb8bff1052018c8348bee8ca70f7c44a875d28de2eb45db806320d22e9a28bc3df112a1d740768c9914da382c28b8c47188a313ca458f751bcd145e64c8a6d1c160f7c44a875d13462e445cd90691bd10e366038b8717d6268c5d140ed81da4bea0eac48d1e1d070e222869d1a8d03b644b80ed0ca504a63a282f70e7d041e1e890e281db390cb648aeb112e18dc9a681d521ca04a47aa838d1c0a0ea40768ebf08820d1428b85f32696041c0e14517912e3d5475f83451c865b242208e051aa226dc9a58a6d020e35ba076caeb246e03b20e1d0c3112e3d5472192b121022272076c637269a225c094838d0a2e041c7aa8e432d9238141d48aeb01da11140e188cd1e7a4ac436ad2151139041e08386850c9318543098fc31426292c31440ed912e04a47aa8def2aae08b472196c9071a38141d481d521ca269c5758649188e1f944668f3d248a4ac441a883324121b5407697891b75192608389c9112e04a47218aeb0f9e4bc228bc38d0c9238121c6c12915d6145c75f92370fce0e3228bcdef020e35ac3b18637269a225c0948f551c865b2457589b30a16145c38d934b254a217430b897f2aae02ec4af8cff0aa63fea4d9ce432d9211046f781071ad61d8c44b81291eaa2bac69282031e8e555a1c6c641269504a631b934d020e474431b934d1c862bac1c68f47024f3f2c1ef8101009a04a409381a71d190e361c68637269a041c70287790c9319249a5438d8c6e4d347218aeb246e01340be93e283ab18dc9a6810700c2)) (q (ReplayFast.packedGroup 6 0x4be58a812f14120f7c2a9c101099d04be5e8804d162a27cc61281a5176e304c5cd812f18da234c46a8c670a1a2ffc3c1831f0aa631649a9822d0742080c971903e8aa7234c385850c825f2c542a9812f21322ffa097c553009a2c544f98c25034a2edc60987030882133444b8bd1189e3ce40978a6d1b9e1c2c6304553809a2c544f98c25034a2edc5cd8bd1182631643b8825710ca313c7328c8504064b8c46c895b14322ffc7fd8b0d0882154c6924865809a2c544f98c25034a2e6c62c822d176e0e847ae8bff10ca1a148d486130c2a047e08f8a129ebb2364382850c90cb0d146ea8d6f017629b430b898710c93d367208bb69e4b0f9446f4ed7a5c628626d5ca4917a13536068861499ff06ac00c4b458e26545c06b8376955f108c25b84b5002529261a2897693eb03ecb46475ba72a5bda286c50d18c2319c63687c90eb629bc51f80b7182627d4752878318b2293c5cd49f59bbe319a286c9f30a19219676b8a128eb72c546308c6713e6143463687c9184a02dc3ad8b9b18261e0c6ef8a3d125a21946278e811caa1a148ff8bb690cb02dc63389f30a1a31b463087c90eb62e6c609878310ca0fc41f58bff22e62eda432c9f318c2319c2868c6d200e02cc4368c428eb727cc2868c6d184a3184a5b8c5918ce1f246098ea50ed228ec4d3928f189d1436612850d162a1d6cae18b9a8eb702dc4f68c6711aa2ffc62c876b04a6304c02688ff17a24d8c7e58e3915ae43c2286cc2511aa319c2868c130f12313c3c8804d173631845ff8e87176e23dca6a450d98c202dc46a850d194252dca3f450d98ce14344ae8b148a1b2e6c5ff8bb728521432313c8cf17ed0b564638c40816f0b54351862702461d6c463801f10ca1d6c463905d232e1a8c31381230eb602dc00f863718162ef460287c9155e0d14b4694b70fce2e8a432cc2d180630cc56f8bef0bce1f247298a6f147e21943278b8b296e2db205bc123016e357c65380b71abe048c6a6486d8f923baa3adc123201a27b216ac0b729d20b523abc0d706e50a2e387870d01ae40ca091d00d02461d5c1f8828a8dbf14c497342d5a01a0a2e4678b1482471d5c14581231a050a2e3ad86df003e048c1ce86270e1a1c0c38787ab017602d4b1180d70c5623041458a17098a0b544369337176a396c5e7486da9a24a4c8b6914285ab0b545fe47ab8c2a55c430b475b918e1b7e8068b1502471d6c31386a3201a0fcc1f58123118e2edc5ff8c1317363a1c286c703189d048e46f862707e60fac3ad86a3003e048c5fe8beb170a1f243c1870326b9048e31383f307d61d6c351812318222ed45cc8e870e063132091c75b0d461f2400f83eb07e6189c504881b073a048c262967910da1b7c54a8b1f15ba2e345c38b8116fe1a2c2f395cb272e507436a8f5d14de299c3d58299031604f409b8cf713224c5c28685968dbf1f2418f8cff09aa2d1436f41238eb61a8c3e4801f07d60fcc3138123180a2e34381878327d64bd2436c4c508fa2e0489289f517791d6e31386a3201a31845fb801f1876546c50483f307d62e4c5d788c718be3d040918f252305189e351900d23fa189c46392fa8c4f1a8c80691fd0c4e233c3ad46278d46205c80691fd003e189c05b88cf1f5a29248e6886d16ea22541f98fe694931a8c40b80b7149225745ba4a498d46205c524475b98a21d6c7a68dab07e61d5a7a6c0b712ba47326d5c6a318a21f247d6900d23fa007c3138d6f14de28fc6d58f4c8eb71a8c40b86a316e6193c9a64757816e2252313cf410d16205c61c438d9ade572c7a04123902a02dc38681230eb607bc1c6848f901218a21c6c4bb060610acb2b862c8247205405b8cd50e1a44f43458d6f14de28fc89d801f0d46151c009848f284e189c381870f0eae2254a6891b5296e0134507838d02463e448f351b596e22da402583f51c921dd46ee81f3236944f689d868b0d4647345b08baf267652dc5bf8ba30f061c0c97a513b8d1644ea436cbaf17ee35bc1da886ca2771a8c05b864f112a44ec1ce8baf17ee35bc436ca7114e6281c47e886ca2772e8c05b8895073a1a8c7298a7114e6281c47e8beb10db205422081c927f6137423d886d118a1af4380500da01a498289cd13b1bd9411e7668b94a04722b4c2d500d915a02dc8069023204b22541f888dea04722b4a19881914910c6e3c1831b0fc23772806d023115a4034a195023810622b4add80b711aa408c412882710322254a5b83df07d62e4c82391390e06409205bc0b7227a2064930d00d276d44f605b95bb2a12546c2939500a2730ecc101831f16962afc58384cd2ac62f24b6d8a7d15024eec51f88fd087a530a806c64f2a113eb65fc8bf7102e2fd27a6d34d18193c3e6068c05170e301c60193c5177a2e8c69ec5f92019048e0bd80d102451bde2fc83a3068a480205bc6f7118e02da37bcc6118ce47f43c4931d18261e445cd804d016e190461294d511aa2ffc47b8e87176d02de05b87890dee34f489e86f7003e02dc3c4931d18be1e44605880b00423c3c34286132d853c3e62d801f1e1e193ca194f0f98b6190460e8b93294644e45d746f7816e1e24a6887910dee3d3462f8a4916ea233c1f88c4718762e4c605804d18c23d047d688990d8629b45338a7112fa348450386410c6e1c0460e8c2d036e28240d2812b17922ebc05d83a11e1d) (ReplayFast.packedGroup 6 0x35c421b87991567225430a839d1ded20065348c99068e264c24190bd1ade165435d94b302c635c44008d0d121a3404200895103b64adc10448018cb60e741d988011cea2e3a400c65b073a5ad232dca691ade264c24194b302c632642ca8401068e42f435d8d71086e200401280a5121a2424482895112d624844978ab315a6326c32d8e89076a032c5a5c60913c1196e0ed865b04112b4e60f8d67276d196e6b7816309060d641fe82532cb6572c5989075135201d44138d210282196c45b4ab394d232646b785951326120ca598163068e42f435d84371ae2100480d880186ca0da41d983b5004e076c9db890d19363d3235dca690d762002544c7051695200628f933c8d7720045978391166e1aec5a980931ae229a444b88ad1ade1a145448b1f0c2a02ec72d87dd164d2a26241807100de01b40298093009e014421b8a8707662d0c382870324125d9c7ea48018d762d4c46c8b4f14d2200253ac54f14ea2d0a400c43725063c243ec8b4b0e0a2d0a35dcd71086e0d1c40080bb06ca0ef458d83b7165e0e945938053009e01bc038805100da1aec8c6836903fa07cc1ce977f163e223c1c88b3715a62a244c98a69250622746e780ed0fb22d3c4f0833915662cfc32f8fdf186b259cb1a4ab38e2240cc068823d0509230e32f89e090030e4459b8a69214d1aee4478391166e35c45348437068e0ff435d8b3f267a4a0c44e87c50d0a00243c586150edb02ec1b481f30e761c14b5346bb94d2147a1c8ca6922b1094627a89e081cf4a648bc8fb88037006c00f812f01ce0cb41288e6b0d4e319c62794b718b231b43ec8391125a39c4285859f8e220f0e3898eb28723007c00d8c4f01ce319c09782511cd652dc62c875f29461a9c63687d927120cb43428a3d14da399415487131826377c40a83338e221cb475940e7803e04bc150801f025e006c07382eb8e160472155d3892bf65ebc86c40e7803e006c6278c5918261d8c07341838f32528ca0140e7803e060c097801b005a30d49c488d318da218c5e882530cae4cf446c8bff05220e741f983e916fa2edc9b380ef039245145f4847b05561c4c38880e6855731b46278acf162e318479e82ea8523007cb5a812e8307007c09791f7003e006c09781830f220184352832d0e2214a430b801f025e006c19681830f2201843898c1301a25352138c71101ad060e0c18251803e0a8409741838036007c0978c6707ba313c34286a72712357c6368c130096237c199828d03e6392200dc01f0036060cc18812e842f1c0c19b80608307007caa6412181ca10a200dc01f0e0600c400d8ab318d9039e07290d88063007c09c8391025d006e381801f0e121c1400d812f00c214349c486a5251e085c19a804b050e0944046830b01c2200200dc01f0e06316400d8c6b006222443b68c128063295c07393890061039e5348685112e007c44e842d01ce1c0c62c8c6b0e121c1c5e8806900ca1aec0908bb71cca0d146b780e521b210a45ff847b2ea20b44aca84e11ff5048610d82ab0e75039e3e288988063007ca78401b803e0a445db83c300362f44a9283a3073e31ac5be8bff0f2e53a200dc70302420a440188183073a007c073926900c23bcc00d8c6b1186590c87c92e8824300c40c1801f05220e7438180e724d2018400d8c6b2c864ba4148801f0e06039c0308c6b2c860e74018818324d2006c2cf812081cf007c1488bb707860e4401881832712184410b8271101a1cea00dc0e70036402c1ca459f803e0a445db83c3072200c40c185c704e2203463843918f2e04e2138c01f05222edc1e18ab33062236a090c0310116128ca62801f05222edc1e1870303060e7434181530b3a15f42e185c900d60ccc2cf83910c622004286946a8063007c0188705024231ac286880d0e0651d2090c0310f8a007c1488bb7073a590ca9283bd16fa1c1c384900b01720e549e0812d028e11ec5f48d4b283a31b2018c01f05222edc1e1839d006229d463540318e06007c1488bb7073a223cb219525077a04e45be9529072a0e5c090873b156600c2090c01f05222edc1e1839d04e2139409043c3825e2e6c1dd8c6a85230e7400f83c327920dd410c812f173631ac1d783c517a22df438182908787007c1e18c6b302e04ba1e1c01f0786084c10c8b9b078a3f9c5be43c3873a0dc4447801f00be1c0c38387090272033c39d8b7d0b4a0f0c8ec8bfe8d3318446ab40318e660e7400f8359077a0eecb21952516fa2e6c0188c252712148c308821706660a140f7900b072a13949fa4031911e18142d2801f11b61aec19c818502fe13b497497d702021b6434c80309567007c3538c250e060184559503faab63fd434050338f1e04e221ac4352c694036bb580b89ff7167c5cd4fe78e0e033a7d6c73924e116f629f85b70b7a19a27c8c6171ebb1c442944f4d92a2082279cd30f113a31b20a1c1850302050c2bf80b89d67034430b4e659e9a2fa2692c0e50d025d2466846cf91621b3c4594b25aa8620d42458eb28f4319ac3ec889914ce348445888b50d6a20940ca8c93139e1e842c585130ae1021ea078b250d86021c2a78c38990b11ec9ac4b258d8630f258ace952d551b3e3679018944b289460a4b0d9d56117c154871108521c4c05a861695e74f4c5928a6c93e7185430980db194a48ba097cc13025e2bca432c0dd1aad))) (q (q (ReplayFast.packedGroup 6 0x28ec4da8ddd054e1334327816c854f0b1490a832112de2734488857102661b143364033806604bc3cc91ab112900ce09788d911a64ddc019429187e6037487191ff2946185ca838dcc80670a440198bb7054e006cbb242a7825e2df48fb8bd1068a234c63688d917fe11041da81c9006631844318253159e2c5c5ad8c43261e0ac41538f390daa362c0628a7114e6121424388fd09ba371430b83232742142c4b78971122232ec2ec87d5127500ce09788d917fe234c636886304a62b3c58b803318864c3c1c88b7d052207245db83b523ee11046b786d517a2299c5398485068a23f46c584dd1b8a0c8c9a9897303fa3f7c6d5439191a604bc46c9376856302ec153c8d3261e04bc46c8bff18da0a445db91f71baa2f42148d237025d00ce09788d917fe006c30a80bb00662fa4b0285790afe0a9c5be81c905620a445db42b1825e47dc72d8bd085230fa414842a791b2234ca51978b01a211cc78f806b066a0a9a019c12f11b2234c019816da6ee2df2019c01b258a18545e8812f11b22ffc1d481110176006c4698c6d246e1c4c5db8b55199a110434089831ae226ac70c803280e749e446f400786b20ac412b839104a605b401386bb132629a421b83471a324a0c44e82cd0b2a23cc49a89e100e6001c00581db0c5d0e465348f9880e729a421b889d02da264c20094b303b6197c003400594d210dc44e869d14d24a0c21b889d0b2a05b416680270d76264c1a388f31212243449a894f12d6002412989e1000a0e44003800b03b6104420b84970281001e0b68a6925060b3421b889d0b2a1aec013890d12d624244a788f3126a264c1a382091b9e58d4058814100ea065437a4005800a01cc00382091a32373c42a439182da29a494182cd086e22742ca80270d760e4472142c3acae18c20b6c34713c235c41a3843706d229a444e816d0d0a4a0c05d8e8900621aec4c986090152196c16190bd082e065432f8141126624841de465b815218240b686850b2a02ec01288f312460ef606583bd20c9058e08280b882331aec4c98d7114d210dc1a39283113a3c2479a85950d3e18140b186930cb63a241b4802511e62434491896b0232474232dc163132629a421b8f091e6a227494185950d761a4c013890d12d6196c32f8f8082c70ac41ac92b90eda230c53492830fb210dc44e8f351e12264c0b1476d87fa0d64534803105624a0c3e287d9086e2274342869f0c0a35c41a38c3f189652d43c5876d20c91a7e53480310d3e0ac4610923118d6200421b889d1ae20d1c95b895116960da234fc80114d20ac494187d91e6a10dc784889d1326230c34f8c25256e058e4a881632c06196c0ed915512cd25460138a6925061f6421b889d0b2a3cd478486bb13260d1c479890d126a25444b589e10412196c0588c708d3f230c0138a6925061f6421b889d0b2a3cd478486bb132635c41a392310d3e2434497896312a2196c5848365077608240058c7183b658f2584ca69086e22741a38b4a918729a421b889d2506165479a8f090d76264c6b883471d120da41de802502da23cc486892312d62d2c8e8480194d210dc018889d2506165479a8f090d76264c6b883470cae458c34993f3155a2bd4479890d1212248c4b583911d120da41de91d0872329a421b889d13260d1c1c889e08deb41d4200465b886e0d1c209960305e241d228fcb0f158e32521c8c65f1fbe076cb0142b194d210dc68c8897003e29a421b889d00623d8c158839d074a0edc1de8bc327c62dbc2578fb90c722b7a158c01f14d210dc44e8d71068e196c1b2403185620a840188a69250623341c887d90a3e30da158c2a1056229a421b88971e710a86158801f025e0a84158801f025e1bd43c8801b1ae210dc1a38ab28deb00c4158801f189e006c6b88d6d086e0d1c03086131c362aca1c8c51f187900c601882b1306204bc00f8a69086e2334351889d1e121c147a040319ae229a421b8897068e00c444a839d113a0d9434280bb0e06185403092c680630e441588d7114d210dc44b83470f2e1e24018889d0dea0d9497b93e28deb227432dc89720364b1a1c8c2b1237e233c09742b185620e4435d899314d210dc44b83471e324a0c44e87c50b2a1a1440087170cb607cc01382cd1d2e1c1448689510012094c46c820927c6076c37a943c8cb729a421b889d0d0a196c6b8834720dd2006158839120fa29a494180ed086e2274342865b1ae20d1c8378a69250610dc44e87110c1a1e8c2ca8f191a321aec4c98347004e07f448688f312d624d4b1a87130142050403a8497053a1002158c6bb132635c45348437250622742ca82b10e2e544c3068dcf29d64edc5618d190d3a24344798b0912d624d45e58ec109260e8c2008d01212641d403a8140856320041588897115a00243cb8d92856329a421b88ad113a1a741fe8d190d0a4a0c3e2865b0d76264c61b8c45156e3124a7595ef1e123cd47e78711125e258c15888c295a718dc90548c3886e0ff45e2961d1d82124c53d90970802261c992823104660a72400c897115a0b5c6c980088cb729a48ac88010cb629a446195131da9230e7fc806090030e44534889706b20ff4797465b94d210dc93b4391932629a41a38c99090635bca5988010e2e03b41c8870b0cb601844618c168cb720046b88a87115a0d641fe958b14d20d1c6b786850cb6) (ReplayFast.packedGroup 6 0x30fa037cc9d029a22c2036c9d50ae1014e31d8c2680a32024a1b404f809e41ac59d404fa0c22d4c03f8b1f009e0fcc58d805116ae040c0ae405180fe2c7c8308b53009e0fa459183dd164e0d141f98b1b073a024c597844101ce26b44d5897d14d20d946b380bb166e1854342889c809f024c8308b5300fe2c7c04a807100de01b4029804f00a209a444a81030eba1e5c3cc8b571b662ccc8c68b4f115a1f6499e863d1bb909a61348b36812741845a983af07822d5c03f8b1f20c22d4c1f7809311b22d3a049d06116a601b4037805100e2013c02980931faa01fc53a8b1e8783418446a8b52812741845a9807f163e024c5158b2e84d31904599409384d20f045ab807f163e41845a9879101264d1c6938b2716460d14244839f01ce11044d686d512fa1a1434b8ab3166d0f0603f8b1f20c22d4c794826900fe2c7c8308b53012a024c1ce83e907e60fbc1ee8b2316362cbc5938489068a136c4d6898724422cec0818d0284d341845a98b5b04d2231c5ab426984d22cbc99e868b078241845a9807f163e0e741f48b2322a2039a1e0d06116a601fc7948b1e84d32d6c83088cf16a5025e3878eb28123173c974407fa0c601fc5ab86bb00fe2d5c4698b4f04d202440308b3f00da01bc0288071009e014c7ea876b103e3fbc51c8d2124e90246599807f16ae094c04b809102f7013446a88f6812f2c8c1e08253009a2ccc036806f00a201c4027805304d23f5403f8b5711a62d3c31b8b3b11aa2cbc04b811b9f9638e40d3817a812f2c9c67c86ba8123193c58d407f80fe2c8c44b865a80ff01fc5a7806d00de0144038804f00a609a47ea876b012a025c0488a3d14da21dc40f8b5b267a1a2c6b788cf165d024659980910c6e2cea048c06d00de0144038804f00a609a47ea807f169e1dac6c78091164e0f041ef82530aa5039e22097f280ff01fc317409180da01bc0288071009e014c1348fd5012a02441d0905a80ff09a41298095012613341e28b2300fe0e741df83a716362c9c599804d22822cdc0308b3f01ce458c53988fd09b211ec97283c681cf0e9c59383bf16360e741348253085a378431a8b3b01ce079c94c407f878a2c8c134825300fe5fccaff842d086211ec595811b164e12244668b5a8237378485081e7049a02341818aae80ff0f14591806d00de0144038804f00a609a47ea89ad1352348403f875d0eca2d0c4668b5b00da01bc0288071009e014c1348fd50e0a48246cb8db9164d01fe6c7807f164601b4037805100e2013c02982691faa02540488093206a09b40f98223045a2c9c1e98d0506ea03a405d811b1636037494c85d8878f18d459d43c580da01bc0288071009e014c1348fd504a60d641d984412fe626b46c783c5231a1d9463f43c5951211041d997f3135a272c6c7806d00de0144038804f00a609a47ea80950122025c34f87c50fae2ccc3b8903504da07cc1168e97164e1c1c384850b0ac614e45008b3a87832c6c3278b32875f233c5ad426980a201c4029806f009e01b43859209012a025c28681f30e0646341e38b530ef609a45a787c7195e35b439b426984d22d5c38183c716a614340f9805100a601b40378071009e46343bd86090782235c597426980a2014c036806f00e2013c381918d078e2d4c3bd850d03e61c2c90480950122165459c8b23142a258481a8269075e0f141118b2716364a6424b43c78e160144029806d00de01c40278703231a14340f99209078e1bd43bb8b4f11a62d5c3eb88d316ae23640428b2f0d3e2c8a37ac05100e2014c037804f00da482404a8097206a256c6c78d6d147a2ce45ab88d3169e02dc3e38872878f0144038805300de013c036870b24121c0c8c6850d03e6025404b83c70eba1e345a780b70f8e3e24439462f91b22cba2cac3bb04061dec9c98d7b20691436831859516ae234c5a7870b0a1a2c8c028807100a601bc027806d241218bc37a46bb918e2d6a2cac70b0a1a2c8c028807100a601bc027806d2412165434f8b2f11b21c2c028807100a601bc027806d2412025404b8b4f016e21d4317ca3d125a3954317469f88820ecc8b797f28b2b01c4037806d00a6013c38187d68a1b1c2c8308b530a1a0dd41bb839d07ca0fac2168b2f16365fcc2ca89af16ae28fc04286f5169d14368308b5304a61aec58d80490b2a14345994595a0c22d4c38588d300ce1db45a78b2b165e1bd41df8a4511fa57fc34f85948edb119cae946f580a201c4029806f009e01b49048863016e025404b88750f8e18ba35dc70b20c22d4c028807100a601bc027806d2412025404b83eb01ba3edc5998b37169e02dc3c18877147a24b4473862e8d3f10b423397f3165d196e1298b33009a143231ed3cd147518be3818b428c13224468a90348b2b11f42ca45d9966e18cc59d45959bc22c9a286c6410c9e2cdc8518b1a892f2cec31e8b3288e747ac19043bd98da544467843918c32142c8f942b181ae185212dc01b2a9905b61f08da4825f04bc3498691121904be44e8899088a1f8c4864033941a299c38f889b03e610b4a47401b825e00cc54b801b296e1e445be8ca104b5006e4f68c59152e00cc0978ca10f2e05b400d92030c2505b60198c67025e2a5c6508c130bce1e5c627810318da1f643ae850d0f46094c5678b1716b6310c98793d315e609cc04089a714ce208c41085150a1e)) (q (ReplayFast.packedGroup 6 0x4e6216845d274a115c09c88a917662fec0f9801f18d61c14381870703d6317462a80e510521a0433e85650ae61af44588a7b14f225f44898e2b0f6a2f341479747085504e645488a70e0a1c0c38387090272039481f873a96971c4c8f882a902412d1e24b8976968730c4a3686bf003e30fa59fc6710cda23cc34686f489c73dbc5cb84e317992cee971898489ef276453492c71ca6226444e866b0cd21f843ef816109ee16dc02e806c966f10fc6d14b15962a1312599c79729b92cbe3ea869e965731244698c4c964f1dfc34f45638ac63112591cab1186601f45d34b1f9722153c5c7412f845a4d3c458409381de0eb41c34035806a024a027c04f025d0a9e01a804f054d147e027851e963700d481c4b17806a013c6b54aeb806a013c5754941806a013c4a04b13806a013c98b4b0f809e00d49d0444f806a013c2274b0b809e00d4a644b09806a4a8a583c035009e36ba581c04f006a32f257fc035009e32da0b4c04f006a05a257ec035009e45da57cc035009e381a2dcc035009e16e257ac04f25912bc6027924695db013c01a8e0895d3013c7744ae5806a013c9664ae1809e00d47e2407d806a013c03e4add806a013c8a44ad9809e44aa00ac04f006a005254bc04f27cd2a2601a902a94eb00d46eb4a63806a3e2a522c04f1dfd27760278fdc83ff013c0ff49cb806a013c67b48f9809e00d447c4983809e448a4adc04f1df9254601a97148327013c0c9493f806a013c4ee4915809e58b2488c04f006a358a486c04f006a4ed2485c04f006a512a484c035009e3e1a483c035009e44d2482c035009e4c0a47ac035009e3dca479c0351fbd23c601a804f211923be02790de8beb00d42fa48ed806a407a474c035009e42ea473c04f006a3e32472c0351eb5230e01a804f1efd221e01a88f0802300d40084873806a23ba42ac03511d1200601a804f1f611f5e01a88ec8fab00d447247a1806a013c649478b806a013c48a477f809e00d4488476d806a013c47a4747806a013c485407b806a013c03d4737809e23ca397c04f12190176027805c8deb013c48446bb809e32ea34fc04f12091a3e0278035120d196e0278c968c7b34bc5f746359a2631443b48c0a8c5f3834b7d46098ee236b22ecc04f006a2e8c6088aa9170e2facad58bbc8b2b013c01a8bab178a51a455b8bf3171e45246264563975a2e445a38c568aa71144a054357806a0d5a12fc25f1fa22e3a286cc7b1a8913461cb893f0725125eb148be4878b31ac5f28f7d17990f065df8bd72b0e361217dc1cd01fe049204ec2fb01390bae2338465002d09a6208841902c2425a01dc04f006a1a3c2f987d920a222645338d21136a37e43d0403595e200d43268b0e806f1dfc6ef403595e2412c01d8b03006e00d457e80398e16020a01acaf1006e235457688c7162e234c585826915fe00ec5818039006a1dd43278ad9141252dc5728add074e48ec6718dfc806f09a4589803b16060f0458588cd11b2021458b8aed15c200dc57e83c505d62b721e2c26915fe0f1446c8aed04d22bfc01d8b03010a2b844d1870b1bdd00de1348aff00762c0c01c8035006e1a2c3618d6f09a629b45728d8f268e2b74a2783c58efa2bc21e0c03b1606218c1e08add078a2bf45788b1300762c0c1348aff0fb2218c3ba82730e16048a1e2c01f149d0f0658983c115da233c58b8af1078a09a457f87770fb2218c58381231fae5f4451d89a715e90f1601d870b16050f061348aff0eee2c4c3ec8863099a0c7c46f801f15fa3bac5378a3f1bba2bc2134c03b0e062c0a073c3e10f2a086419c828d0e121c1c1ba80cf009500ee01d8b0f0c9a2bc201dc0e715f200e401a826915fe0f0458b83c500762c2c2a7875f1b062c4c50f88d512c22bb4a278add0206298a01dc3c5078209a457f88d311b22bb458b8039006a00ec2868745143e25844c5944f24f62b743ee8ae4878b0f0458b826915fe00e401d8ae1078a2c2c46c8aed092e20a458384d10e8a14363b18af089a3234c58b873d007200dc50f8a1d131629f42688ae9130237b499286bd15fa2b944438d9689a3039c57c873d0e261c442688afd0d8648ec45a8ae508f604146aa44d180c234fc07280d70d4a2aac9c4449791a62c4c39e803900761d2450c8a1d14fa395c45988b1098a11ec35e86c315fa01846849153160d0f161e08b1704d22bfc01c854f103e360c5898a1d11aa019c53e8aed1cae2ba21e0c26915fe00e401d801f118e233457e8b1316161d7c67593d2875f173c95d852a84d300e401a83af15ba09a457083c1162e007c46388cd119e2bf45898b0b15da1a2c3b583b325ba35ba1e0c269075e2b740738af90e7a00e401d83c516260f0446c8b0b103e1dac3a38a1d14fa22c435e86c315fa31d45788685244e13421e0cae115ba00e401d8aed07660f0458584971ad213463828b06892f039c57c879315ba2b8457683b316261cf450c8a1f14d2262c6b7872f0d0a1a5c57a84d120b20f1e3848a8c878300e401a803b103e1dac1e043c584d22b841d78add007200d401d88d311aa2c2c576881f0ed60ecc1e0c74719ca37f2134c269075e039c57c8af1009a06943208af4875f1e5c93e8269a18a2b620aec79724fa42241f48219066e130490d40e78c6e2bc204ac7090e0e3aca049c34f308101fe044808b155e52f2038cc3d11a6) (ReplayFast.packedGroup 6 0x32943fc8f5901be4bcc2709165249a47ea61bc64f16f1309e3538017029233425f8c8d5159a2ea638287110e262dbe06892ef1d652c261698eaa95f30d241a5872100223d3a4f8c6b1100515ee3588eb302b31abc75586a7274a0564a3143bb877615ea3bdcc33185230bc90593d327b515ee3bd82030af50c3640b8f370f5e400c43889411c3d0b5687986e880a72c5c868401580e20b5403888cf1c0e27c45c68015186e2fc457c8c3d2b422ea469f89f1171a005461b8af9187a56845d4831f16121f645b78c27085a10c4262830d00a5309ec22889a96132be461e8015186e1f6458489f1171a02dc6138bf11bf628ec53489a72579309e4678070980b5e349754b09802a27c49aa8c3d15f323340384315904e0c5255ac17722ad2a0e101834507420d8c5288d710fca2c22508c7d9063e45c24d9c37306e24934214807f2f4205d400c8155019d01c65088c3d11b2006c4478a1100e2310400a8c3713e22e345f889b317522ad454190e513461df46024ab597e2005461b89f1171a2ad45e1901902d12a0e4d994d3182e1c444f88c050e161c4c31b8c2720d22a343bc49b397e2006c4478a1100e2310400a8c3d13e2021461c89b3187642fca698c1713e248a43f38b6e936727c45c68015186e20a44d992451785284600a8c3700362844620854f1872534c60b8c050e16005461b87d913e24d544318b8d1c12269c51d4a1191aa28445e1942129a6305c4f890691f3928464f8801b06f62e345f88af9002a30dc244923f0e1630ea4f8cc051bfa48a45b7927d0f3230f4a5b8c39180a005461b89f1003618dc2a78c27020631024f8d22916de49f43cc8c3d002a30dc3ae8c0513e21a144638c410fb22a0c6ef8a3d1422184a541d22916de49f43cc89f1180a52dc34280b715062bf630986151426140cb1249f193e22ea457e88d30f3223644668c4117e2006c2208d6f14e623f493e8b6f1e621f7480c4afda9a6305c57e8c4102063e7257ecafd187252dca104afd987a005461b87d913e22ea4a698c170a9e006c4678bf1234229b4537892d147e39c42858c05187a3a943278c3b0b3e2dba500c7111d6527c6a698c17002a30dc1f48c051f3a040c91b8895188230f47948c390a9e006c467864f16de23dc64080dd23fe09fc2d286b9030a0de237fc835116513a624c8fda85fb0f943cb927d009613a4a11981a802b1c1400a8bf111b223544678c4105fa1e247ce8c390f2e2e343ae8c05003630ec6d38e0885fb00545f88c0529d2506200acc05002a2ea46fe8d572831005600a801b118e23349148b6f13e2309c17e8bc3188230f41cf928f171a0c7c37f8dd5017611046b78a7311fa13740db8e07251e185c9978709009a148cbb590d68dff110437f936d0e0a0e3217ec9f1184e1334a108127b062049a00ac70315fa30f43c99421002a2e345008c41187225746af82fd17512bf650088ad099a60aa57ccc39103e2e343b58bc32032490a17ec4cd156a2f0c80c822d15f90a2610c879707d20a2414682fd0e0646dc6f09818802b4a3c00a947d182d0056c18928f009628046208015175247a4393401596de2f0c1d484cd20322ad41a28015184e420457c4a019402605c5008067098a223c0388b8d180a383ca954a01911e01c45d48f9d255e2e343848703187233e45e187071401383e4698e0d8e0a02da704cc3b187a02dc3c187c91bbd381e6028dfd8c82305a526c7830f8e29326fbc08d01121ba26f7c78b12ae08d26ebc3ad198d373609b813b1b8b0a5c1498b0e9b731afc5b74daf977a2da4601936717d536ae79290069b4f28f451c8e0b1a422d626d2c42b060658326d1c4df30621c1c6bdc10523e935ae06b9467267d243e4878a129acf233c00d4d63975a2ebc8e698612bf9355e1f588649a7f013447b438f8f8e0e3a697c98d11f5137e697852309bd34be1e384de9a3b42145e54d15838e07045874cf789022c3a678cb4d2b2133ae06e8eab1152338a19dc08d10960cea11dc06904753396107957e99c70f9ca1c4cbd820632f444a40c9914a032465245eb8bd630ba65ec8d507e932ee484866a996f56d4aa54c97a3662e9a5bbc4c5090640145bb4c7198e22e1264ac6bd0d8637dc61f4a9b992a1ddc54d4c95972a1d946294c9381ba0f9c9af4acf8a4a2b3a2c4cf450b1216bc32786bb127d31fe6018783185d31d6adf8783194d31c65f5878317f1319e91d8e0f2205313e96b94a081c712fc0714c4381b6061a612c1c11395304e40f8d1d116229ec53c8e0b12261cfc2db8f3697af039481f4b53816e2d4a5adc7070e12033a5abc7032b752c8e04683d525d2369a47dc8fb00252b3e3ff873a957f2b3c55d8829157d05b6107816c80832c8c020801d029e022478a814f008214243414505aa421412591c711008123ee25b960c8c4b31745d783a51791050e07688988083053c0a1867d0d4e556400f90d9094e010446e445998d6313ca268c588083053c0a1867d0d4e556400f90d9094e0104154807f08b210b425b81af08f61a1400d8eb70e2602e405d80d129b622745338d21116a053431e88fb1645050e02081b3036257ec0a186248083022c88081b32bf6053c0204b53a80a31725a7cc691b9e312a0a1c14f084a43642bc949b028601aa45dc7090e0a41fa090c7070e120482453c10111764df20f5c8233049)))) (q (q (q (ReplayFast.packedGroup 6 0x924b5981751ca217c458241698bd6153ca4188ad1ed6047461d8777184e02dc3ec80930d7a095c18a816908060f9404f8d09029a44fc1888a3b08f606742d990a11aaa1db412489d52d665a340bac4ef0bd616cc04983e5115a3dac32b94a3267e39140d185e309da15bc21683f682d317ac61380b705b1027e2f586bd184e02dc4388d091475024e0498a6d013e3dac46685eb002a4f4c7c1886d0e0a309a049c1750e0a027c7b5863d015630ec46685eb063e1af47c195a10fb21ddc7bc8093113229bc5398a3f11fa3b0c73e8815118a11ec37d84d909b605a41d3814c830725943d04093815630ec04f80151ed623342f5863d1f0656847bc87770fb224b48eb8987112e1af47818adf0d221a4c0c18815118a11ec0498a11073a0e9c1df814d1b722f64b6a4093813e005436686d1015630ec7b5863d085a110c0b4869f029a1dfc87682f70125060e04f8015112e2b7c36686d10d261a4478180ab18763dac46685eb0c7a56847bc8777063e4ad4216844302d21a7c0a6877f21da08a42428093812636e20bac09f1ed623342f5809f002a1a2c613863d015630ec18f809f1ed6233405b8e5314de28fcafe86c718fd02ae04f80150d7e02aa090c1770351044e3e481131dd502ae04f8f6b119a30bc0908f830e0a309c3e4809f1ed602ac0908f830e0a309c466889715be30bc61e8899022729bc51f8112824302ac61e8253013e00547b588cd0c7a0484a548f790fb21d7c64d844114da29bc5339721125a382c51f8e711ab620142d981fd0d8a1e2c3d088f302ea60bc61e8def0e8905d62788855069625da090c0ab187a027c00a8f6b119a04840f986bf15e630ba0b4c42d0862374426284b91afe3afc6aa4121813e005435f8359015630f438b8253013e00547b588cd0c7a225c35e8c2f15be1b14360877b0fb21d7c5798a6d14de299c4968e0b147e26444da81eb0f16253c4e28121029a3784abf842d030205a4103800f03ba497c0ed8175102a09cc3a186230b7905d69e188c5098a11ec2084169912e0aec916970b08ed048604f80150d821b147b588cd185e1f640558c3d0c7a1d7c38b88970ef629bc51f81eb0f16253c4958a7311fa29b47058987125a2bcc12986bd02422054462847b02d2110c16288790df613620b4c20714a64cac0058389308e0e02090c741245a4caa086d70906e6108c0ba80b5097a0552055d1e9013e3dac9a3814d0e16309c46680b70c7a52a47bc87c908820e345378a29068a1eb4613809f1ed6233405b80150cb2198a04fc897003e237c00d809f098a02ac0868121010a3de40188a7900de1c2c3818cc5184d048644b801f11be04343cc80ab029a027c262863d24fa04847bc803113561b1cc084121821a225c00f88df0f32018493e80ab013e131431e86bd07d2060c02593890e4e0484389921f2ab2575cb0888848243007c00d8c2701da3314989410d813e1314055814d069a007c31e801b112e237c61d8257010a520c74d898514d2264c24186bd201102ae00f801b013e131444b88df01560484613810d003e604c12b4121815630ec31e801f0036027c262848308621af409081532906357c414918b14f629e47058a69000e373c7bc948507a61c2472291f528ce1dc4304933f1d622d74a208ab101421b2c57241218156007c00d809f098a225c46f810da49e00247bc40ab8c7a007c00d809f098a120c05580610e160432055c3dd112e007c46f87990c7a006c04f84c509061af493e804b0156043438987050e22575c0908f791a7250d406b8477235904863cc927d0096131400f801b06b200c4b248a790fe20cd4459828d102a46c451a85990f850436613801f003604346669482821b007c00d86bd1052462c53c80071a123de410b9484813f007c00d889711be18f435e86ad00822d2c613810d013e21f49f78d5f02d204846fa83dd244a07bc1ca85cd08f61a0c33c950501ca1a1453387071d025212090c6bd0c7a225c00f88df0d5a2d2c04f810d10fa357c0b4804127de048426741698d5a01048cd933f0d06173496a409f8d5a043431e8897003e237c5a58041013e05a4449888100421e343c98617099e145cbbc4169912e007c46f863d0d5a2d2c086809f1abe2254090c39d07a63de42208c3b184e007c00d8e450e361c0c69f86c703922db204fc6ad184e010400f801b0d7a1e641ee927d244a012c0b4919b1bea4efc1ca81ef08f6107421080e52a0a0484a668a67013e52120b4c6832ab2170c51a410d8c7a225c00f88df00361ab45a5814d021a520c0428169199b1c0c08e41699ef2006c31e8c3b0e060e7c1a28441091252140768169004a44da086c01f003618f40a68489112e237c3568b4b184e010435e8829231629e468494850f261c246668d57021a1c1c16d8eba999b053431e8f7919a2452c44a83f318752d2e02086bd2192210c38980690fe20aa43888ccd0f862d2c07286850afa3de486c8d6f002611ec5369157130e05346e18dd501d2540a69fc01f0d7a520c12b9767098a11ec694c70919f31c1c07297548e375214076871a99a3053431e84890d8e3de46948b6c987b1b1c6154c3b8d8e2e2a613cc2d0d8f1b1c35f801b003e0052596d35b113d2a9e9428ddf170d25661f18b2c8ff3119c46588d511ae309c3fc94651d560aa49dc929d09c22a9c4ac47f98fe6) (ReplayFast.packedGroup 6 0x1ab438584c5059e03b405b803b00361a5c30296832f9e32141e440c7818e00ec44b959911be45ec85b42cf912e173446f40c78076225c00d959914124a3cadb403b8c0a00ec06394d300c21e2435684c51a064a3c4ae8256818f00ec44b8605018e1e2428e90251a05031e34b801b089629e453488990d8617cc4ec86690b1e2274167866b02c200ec38b80c70a3a112c53d8e0b13d629e400d86c30be6195c01d88970c0a1a5c30786411a0600949478bbd181230345c395cf103e13dc848451d8076006c34b8605112e1e4c3208d03251e53a44ae85d8818f00a4279805d1382031a225c01b0d86112c45886410d26302440f88d91819112e01d801b0c0a1e243208d0329d21a4a063c6410a3901ce052815f027d00ee03980c7002a00ecc2f801b0d8617cc26686970cc629ec53c8a6913b2226444e86690cd6163c0b082cf0c822aa4397899d136e3df41a2844a8cc7006c36188b111b24b6440f92da8077031c00a807311b2006c361860525b61904603803b1a062e1c1f88f288cb302dc7168142818f006c30280610d5a131432c80c724f217c405b8c9d30bd031e039860500c21ab4262931100360b5cc2f915914da25f406394e92b2d1966302869714f229a42f8814280e7006c30286970cb21afca6986ad0cc640f45348d7d0c821ab481e84c500c2006c44b8bbd17d6300c1a69041073e01cc5d14141828224c43d046bf8cb2006c3208693977a48ec5f546598d2e29e453486630cb20052331c605113a0184356967924f2393232cc6050d2e006c53c8a69113a1b0c8ad864127a62fac6068441260e2e8c2629279112e181434b801b14f229a432b889d085a1904a6e8beb088219145d18b691e8e0fac4d94623973a35bc5dd46098c0a4b022f8c70b00c117ae69580148bc71814b4645cd87b2401a2e1cbaf1b2a274a2dec56d0ad20a4c597414b829610922dac70b016d149e5c186b50f41051e95984c4823b304408e814688ef4b14020871128ea4e2442187131e3e0aa407287c322ae15f400943f78ef21c4454641b18b6a1dfc4ed41098c5218b40d88108823b0474a6d43c38a361c821c6ced71c2907461968ca10fba1c4c1c68a8d0042243c2909013228e3a640e88b232b4d0e3630987790d4a4bca08ec38d023a0fdc129927d296e30443ae879908ee2f3c46f84cd05222ed4293832d0e2233241e14527868a0e346268c57023a4bc46328acb00e2374c53d8a7d125a382c4db8a3f15aa054477188f322be25cc190447787ee52dc08e927d0f324bc46328c57071a3134636905f08a73f2c64686bd0a625d7c45843f787ee0f7c79f905e8807173c1cb81b31aed0fde5cc838d189a04746368bcf07ee315c116840311b231946c18a19143a29f46e994a325c62ed2201c3f70fce2ff45cc8bcf18ae08b408e8c6d071a31345da927b254e30421fbc3f71822149c7d143f7979e2e641c68c4d023a53a444a93ab073a0fac5da95d107ee30cc608877d068a04746369041071a3f3462643f7979e22541f58bb5068a0e341ce811d29d24eac5cc8c4d07ee315c59d8cc687ef22541f5811d18da2f3ca74825717ce2ff49d58bb5068a4614620861d290e1c3c269870d01d2034475d438da0be1c0c1fb8b99071a1e4c608811d18da315c3b894db12ba225446c8bb507be2ff45e795a90e0a317a1fbc38d18223d1ca6c438d9822051c608838d07ee53a4a6c43f78e0e1c24a24962326890e3608e88de8657529c8fa43158b021f0a17bc75f143228ec39f8ee30b6221547d042d98ebe27844a4904d1372271c50c8a3b14520ba427889d71dc616c43e6830c83cf079c126411d919a0472084c1092f025aca0bac17529a108a605b817595fa05d42d287790c2e0676389827082eb007c9028ada823b3044a6c81751822051c6088fa3033a315c11480b7182231943b484cd27aa0b6408e8127173223fc5e742d998be02dc632801f002a2b2c62694d110de28f451d8a43125a382c4898a070f7a33bc57b871f0a160afc309868505b21af4404870105ca345216cd7330c5108a638282178f56068e388871301a1067663284cd182232cca5b87031732013462688f7176a3a1c3858c5e82eb233c5fe41478c82308a08ecc110f2e49f4a6c411982322dfc9f08ba08233046451d8aa6821f37dc462406f823a051c7b5810f02ea024c0378d6682eb2364049411d8126236408e80930d7a051c7b5801b00de0f940a6889482d30f9416d95b906ea118c398973c829b1e240a9872b0bd901be04f806e828f233c049411d812604744678f6a823b024c08e83ef013e23641968797251e012c19586bd2c925564291852500d61c240a3411d803e006c04f8093023a30ec7bc801f04ae13140b4814d07420d1404f801b184e1af4a418829045a384423d81751a5252120bacd090eca436a0b4c01f0036024c35e83d909464e6c0f78169049a0c0c215842301ca114c9c4973482d3027c049811d91b21c0c037c06f2909027e04988cf00361c14a4288ad01261c2ca41854f11b25202037c5eb0a9e520c3ec88ad1ed6024c35e8c27023a30ec03784c50d5a027c7bc8e55141a332c6748a6f257e5cc444c409f87ca0a2a037c5eb0a9e520c4568f6b023a30ec3bb8c27016e1f6404986bd04ae05a41f2809f1a120c4451d8a790b6641cc037913f11d211ec4e790a11aaa)) (q (ReplayFast.packedGroup 6 0x9664638bd11362223c1f58b9d07e22eec1f98b8111a62f144e988ab1d561c4c10f8259098a0aa465b94bc93a72f2c5e48b53285126ce4638bd1136209945e583f107e6223c3828b53210a28e469091ba933b4164a58861490bb0fc400f86150346237c199905929610cce1998bc4834718540d1808284b3234c5e5895d118e2e7412c8bd08c47234c5e58bc3115a49fc72a870b179101ce6b78d8700e509964698bcf1e8e2e045e18a9d11b222544668bbb073a0fac5e88b9d13621a2c3118a6d14ce25f469089b500e609941018bc484cb1c143818e2680e711046c5826506d6222c1a4866b0cd238ec0af85bb00e50cce5de88d3179e23645dd889507d62e7422088cd17a20e747a38b8104061df458887e50fc60ccc5e189b10d16188c6c58a6d14ce222c1a4834b12fa477c4da8aff06d50cce4698bcf00762efc466889507d62ef47a3871710ba18dc12b8bc1098a34c4389884306660ab41549521219117ae38b8bbd00762efc44b88630fb21dd42f58675003e2f0c13980b70c9e085c5b145eb977a218c44b85eb0eea1f6443185b504e5253e79b9341127b15b4186492b8a4a3eb2200cac7176610dc4508a6d14ce26dc4c885ff0c02104c200813b05322c4a1fdd36924560e6a015c3fb0055243e5c6801f173523c668388f2890b08cc242838090cf219c58b818f89aa063c26e40238046009c13748859aae14f2440c3ab068a295c6b8836514c223f452a8cb122ba5b7479886f5014624f243ec87d183600ecc04487d997e231c5fa8d57175a4a3c5c88c53003e30e462b868b1ade29bc51f8c091c1a4582427cce11721162600d889706b21b3412b84c5116a11ec1fb41fb8a4e247c4988d6f14e2281c53389b514da25f445a848d0d6a1104039800b069204fc1b283630cda032c0fd858880e735bc53389b5116a123435a84410a4e1e2c49888f30cd601cc42743f7a56218541fb8616909f612c3dec34b027d1b3600d889700c611041ac803b1b661f741ce87bd109e1af403786290c561de432484ff01d216943428ce70a5226c43cb86cd1b25213e01d80630882006c3de884f14f629e44be8a691ade1a143248615017648d4a0f484f80c6006c6dd8e908f7b01845b58bbf2b0e4a2a3acc0130dda18ac79090a90c2a185c791898c87ef169435c817919a50f1e34d938480c7048c4668beb1ffe1d645fa801b17d601341e3801500c62e143b8803b17da0d643de87131776046c1fb40638d862fd45c2877100762fb45fb949310522eec0318bef023638ca1e3c75917ea006c00484c517d62e143b8804d024600ec5f683590f7a2eec23b8bf71052018c5f787cd023635b43bc8ecd0a060f1c5f947cd943229e45ac47bd97ea006c5c2812310c600ec5f687cd0e0a2fcc54184470f791f365c28bf5045a0e8400d8bf7292639bc35e806f143e18ac4c58ea68f7b0e8458d475997d6048c3cc927d1c651b363cc927d0096006c19f864914261c149c490a905561cc419a850506120a1a091cbf5154a225c5fc902317fe007c00a93e302462fcc36693d30fb21d7c040820314de299c51f89b517d6179c1398ddd0a2a143c752882310420a9a091ce3520462ffc00f801517f22fd45f587690e0a2fdc09186628e5711041ac88971ade17642ca8a6d14d224b428c8dbd1702080c39547438c2a3f2c83b862a837b06f4246976680fb3e6c03e472b876629b4533892d12fa382c690918906c636345c18ae08c131104536897d27060ed44968a2314e623f43b1871d11e24774287820503fa1f544b78ccf0d3d0e0e05183828b9b2e9c6148b8b2b422fba28cc34509125ea201dc5cd00764122071c0b721ea050a01dc5e30c3a146430480e30076007c00a874302ba19043958c068e871d0c2e685190c121814382879d23dd1d0e65a85cd0c12038c9088a6f147e516496c86970076007c00a85f3242229b44f587431c16178c30e85190c12038c90694f705ee301c8448b868e8700a4012860e8e572aa496c82f717791c6e67f84288b5f16bc2dd95368df72ef46048b872232302a024c04923ca4d7a370cb5f205e2e1228cd3110076233c01d801f002a146434b86e11ade3f92370c3450be6414a28cc0e330bd144e49486c10d8a1e8407a909a85ef17cc34b93d30c821f643af8af314da29bc53492fd010207747058a3f05d20d442898519002221542d882f713aa1e8440b86c50ae2516a35fcbeb18e2198c5fb4609ab32182493e803b119a010c46786970e1602dc3818a0f1fca050c6c886308c1300ec4668043119e1a5c38586088c632a9c3ec8c0722c22e3a304c7910f1202dc0a18d910eba1e240768aa681c71afc0718a090bc5038e35f803b0c12038c260d4271011038e01d86bf0eb21822063ce671012038c1e980c71aaa4284260884e81c7038c2a393f70c611b464678bea8d7f1afc2f146cd97f22fcc5798bf48d7f566401d88cf02020f7c30280fb075f32341d78fca8cc71f2413945cd919a00ea063ca090dc100ee06388d90076225c30286410c8a1f744fa8b688a3b22c43829332889734844da88b5089622c227bc6c31a4226d445a86b5251219ac0ca8b0688971ad4334866b032a16ec58342cfa37e095a063c5e30076006c44b80c7059e2b04c0b95b6859f112c01d801b0d2e1c2c1678658889700ec5048605018e4d5c00d86c329a6) (ReplayFast.packedGroup 6 0x3acc30983f70ef2168c2ce84b7096a1b9c2a5884790861754009458983ee225c56d8711071614a228ec38b03ee1c4437e87aa8717225c46f80150d161e4c6af80731b2e0e2c53c8a690f6e116e6b7806287171e4c6cb801b002a1b0c0fb8d5f00e6162428e40738e06005403988d90e1604d600d868b0d861962039c70b002a006c293845b112e3bac5338a6d12fa07dcc2d878d1abe0884302837b07fa0e2c04989b51a42214c345807317de17e42254073992e1a2c220836b00e6211c5c78c29188e17e409a4847840629921c5c1f70f1a357c1fb878d112a12dc25a838b108e004a22dc897249e116c46f45e3934e1f32293c70b01d907ee4668afe83ef178c0fb81fb099a2d2a0fdcb59023a07dc01d8bed22f600ec76741f796b2047401d8ed2826b3c146b784410766299c71d8d21136a20bc0fd866b0cd201cc29381350ada07dc42a4b818116022447d4b5996b25a325b1d049183d2d6e38887b9028a10a25acc5e311aa2d2e07d8d028bc72d2c9a388c70d5a178cb4686eb8e261c443754b4b823a00ec50d8b4b07ba55425a5c11d007660c460c8c1f0fb2286c35692c7113229b470588df023a00ecc188c1909724fb460d875f07ba12e49f68c1b2536088c9b88741102a4f0c404968c8bc760c446980b711aa005400d86c30bc630645f68aad183e307460d8ef50ebe3b7c67893b32dae3b6c53d8a7914fa0ba418e892d13b2244c51f925f129d178e00d88d3016e4b6482486410bc6566459dc453180d2cbe1a3813b136e5dca591cab70ebe2012582c1c1091a135a1b5c025004e0daa38dc8d3016e020c45587c50e360a3c3d7863518b51c6e38d84228a13020c4638f6b11a6223c57f96e914f2244c4ec88d50dce1adc05b868511521ac435781590e2a141c2848b05131a552447d4b05802a04b40aa866b00fe17e41478c2f185a33bc614474381960da22ebc8d30d46195c46988d500ce2cbc45584610bae1d0c59145d7915611849d288d3016e223c57f88d500ce29ec53c8a7d1636382c4898a3f0206344c4378f6b0bae2c14a5b948b0f5a3b6c2b2850b0b552c164478aff04422c14a45939f1db52c8e32b8f6b016e223c57f91c12dd25b7ca5b8b22965f184c902852123852c8e05b888f15fe3dacb7482212dbd2c6e53e8a3f154d2c1694b925b0e2904e65828aff0d86005484586bd027222ac7da867c960b232c4638bfa960713145f24aff803631aa57ec56d0ad22cba434c8690c292b861db9106866b0cd417147b192c6273414d91270f61063e40e982480a70c7c3b397ef09ba063c0e388e500a52abe45593d12749023e35d808e954b1d9c410932c953b02b44614a83846a077c0078dbe87071c2c387870d20fe04149eb839a814f029c1c143d187a24374a7e93ca86570b6c39896c6853b1c243818b5b20160f441954269853a09a2529c0dd2a1529363e29026948700444a24a3586961f5a4f5c9eb0d921e824f9c6cb232222c24f5ca5714aa29a4690868f1161276e8d28268801b179400649d388a20ddc1b983e104390b0e38987110f82172c2e482c30851211e2a388469367397c9e182ad1011056635881588de31bc444c49b182ee00622eec5dd104221ba477c223231d21a64f980d090cf2abc090c121085521761a291048eef348c643472b894a501a33ac7e30d75116e2518d3308b606a464f462399520ac21b7c36f0c2917ae6c68b028ba71c7c1afc35f1135128607888ee87f7497c11b433390e221a452241418242108a052c42f068e26b44d5897d13260d94208952d05e6065c052815f0281005600a90a5187d0c6e25c884b0ba61bbc0d683fa84cb29b453389871a4222d4ad642598d4e1c4469241e380f612820d1c745025237ba064c50f0e3901c65de93f10192224c0d18b9d03c62eec46a88cf11b201c43cb8f290ce901c612c80c900e21e245e281a3173a078c5dd8bbd170223645e58bc9016e293212cc1a3173a078c5dd88d9179623545e788cf23c62f42038c1a3173a078c5dd88d9119e235433a87050192224c0d18b9d03c62eec46788d911aa19d45de8bcb17a22f3c3ae8bc9016652b403841a383461f9c0d18d57178a0374064875d0f322f2c8ff86170d0a33ac2858081179d078e26680c90346078c3cb8799178a2f2c5de85eb179e040c9de41e3899a032444981a304b21e4c8038bcb178e078c4638bd1103e421451c8d2124fe00543998e8483c72f2c5de85e725ee2e042668a9d179e237c220801f17861a2c6b78a6f14e628fc47e8d1d063633cc0f188670fbe071c35d425997021334064875d03462f141328bcf134656843e28f55179623343c68bd1178e09645de40c98346032444a42659702234c5e282650e161e72132cbcb179202dca1442598c6e2f043898259002a008450042598eba1a2c39541a3b0be2efa064c3f101922f3c0d1801f11be2174342833307e22eec1f58b9d088222745338d2114d2007c5e883f317022ef4382870317922f1c71387710f9a01ba0d1c3f317020fac5ce83f1177603245e78265179656845e28bc308821a2c44e8a6f147e2f2c70690848193068c4d980c883471a9c0d140c991a6223c1f58b9d07e22eec1f98b81118e2f445e289d301920964454842d11a62f2c1f98b810eee0fac5ce8203118e2f441ce86150c2602ec285836b23be25fc53d8ccb0c45))) (q (q (ReplayFast.packedGroup 6 0x114437e95b8821f1c4403987130e0a1bf405c81af021e05640fb82a9083646b20fbc4290f864dec8f8415990a2453a087c7c1085247c42ce859b0c31017e02f872b30921a949c493a9234d017e3898041003e11ec03981310996453c02f867d0d0215fc6a6870b008201cc32486e880bf007c00d871304b204743429389131a1c2c216805f113a3d9c53386731a4222d4b72806e80e707dc039801f021e4b1438586a70d4a11dc94088de821f01cc04181f702b2043c1ec83df07a60b8c95887aa85c7043c1e9807302b20f7c0fb804108f612d400982e316aa1eaa171c083023a007c00d850521e61a14037834082b3043c1ec83d300e6020c08e81f7003e006c02087090e061c1c26f80e502b211ec25a9505002652fc53390f32326018a0acc7070e120394b068df719f1043e087807303ee056444a8cc90c26185c56b938905c60e2c283874d2432173c6bd8f651f96337494b438b83ee01cc02095a70c5212d4afd42e38e121c0c6d1415980e6056438180b282b301cc041811d00de07dc00f801b00820564387870d01ca0b8c23d84b5002643cc3428341a13a050a171d6b12c1905660878073010604740fb8041099e056423d839303de1c5499f8d5f0a2e3d920acc0730106047400f810f1392292c07681f7003654145068a670e3a42d40a1410f80e60f7444a87970f321e447b2407380e612e408783dd26e2610c1ca81592c1a06a40e9c06502ee37220acc15900e612e408783dd072a07dcc2187112cae588c6bf8f850c2905664638072821f01cc4638159021e01cc25c88cf0476074c0c2822b214235540d4842b06060934385960c83a712e472f8d7f02f206a41cd8303049a1c2c1594159821e01cc46688cf03ee056411d87130e1e074c1158d7f0b0605e400c422b830a11e20e9c073097242840e98d54821f043c38981f700e6043c38888c70972233c6a6870b0e0a42fc1fb410f80e612e40fb822b05c6043ca0a8104821f043ca0a9656821f10ac86c960d1d5e043a171c07303ee231c25c88cf1aaa0e541ef83f6845701cc46684b90e1e08ac1cd82471dde4b3c0bb8583003108ae03988c70972233c0fb81d3253642841ef92b10c29074e0f681211ddd01ce0fb8073023a019c1c7822b05c61c3411081d31a9a0d02110d4b70441074e039811d03ee1ac4342838b1ed6234c11582e30e1602dc1c7870d11aa019c00a801b2b4a17e48e08a7913b219ac0968b8103a60d041ef900b01a204921c5c38f05c61c34385838a86830ff400d8073023a234c03388d504560b8c38580b704420d041c7870d0c7656941c5c1050c5618b49b48ac886832d9c5af93b716ea42b45b8433d925e1a7a171c22b00e604740fb838f05c6040c19e87150a12505219ec1f705c601cc08e838f0456006c38883410c2a034419e43418d5e4814586433d83ee1c441ee88950eba4dc408188d500ce234c30a861301aa588c00b981d1bea10b423d841b0446532c3968a7b102a382c3a087b717ea30ac7d38b7285c701cc08e838f045607dc46a806711a6006c10f879d1abe214c19e871105c61bac755861501762d5406a962322ae005cc0e842d08f6532c53d8a8112fa23f43db8d731bfe2e145c58fa716bd0cf60fb80670e2a140c3bc85090c250b8e22f87fb05520b8c65b8340845707dc1c787031b4660c4039811d03ee0e3c38188d30e0a1adc05b870711aa019c00a801b1ed61b9c2a596e914f629e453e8e0b13b228fca97838b044616242fc822b0d0a22a4357866b0b0a0cf409685d51a5d16265c58c0322c230ba1c7c709071d08ae08e88d3016e52fc469801b2dd229ec705952f150223f453e8a3f2b9e1a8c1c590ff0b1237a41ef916107660c7c115839318162aa443b847b1f262a222c4d0ff154e37a43e29161063e22ac5b4842d14ed0e3e38781ef03ee01cc08e815911a6005400d858902060f747b586e709a2194c6af804314f61d747058713023a234c00d81f7016e175c1c7948a8b1301cc08e88d500ce006c00a83fd0e261b0c2c48bf5188a2e4408e88d318a602dc8568c508b1301cc08e88d500ce234c00d865314f235b4389858917e62e145fc8ba11caa2fda2c4c1ef00e60474033801b002a234c32985890e261c6c53c8d6d14fa28fc48989d90896075c0fb86050bc62dfc5ca8b8f152a207c56a8b930f8e47e4609818f19e224f476d458994fa28fc53c89130e26162238dc461083a06a41cd46538e265ba22f1c71300e6047446a806711a6006cb748a7914fa2a044898a3f11fa162421681f1085611ec8ed8f3107663efc9db458983ee056446988ab1d721c6a225c11d11a62a6c5958c450ed62e3a1c5d5cf28f61d0487f4073871601cc38283d91b024e6c251844b0e0e595c6d2444b83da3bbc215945308aa0062039c38b11b20e2c1ec8d8100e6225c00a801b010e1a2c22584b701da353a25bc7112bed112e1ec8d810946133444b801b06f60ff491186590bf21c442258a67113a10b476e965727f10e2e44b88df0716006c039801503ee0dec25b86530d86005400d80ed279a29e4458917d0b122dd432793728b130054345801b1d02299c6908edf197d14763b285e2896f0e2c03988970e22147438985891e5a2d6459085a1151a1b9c2a584b7084610941569657303912de25b84b5108d2d662c481f70a3a225c389871100e6) (ReplayFast.packedGroup 6 0x20c405804100e642644758b551e42141431690f70a8a4e245eb8612862b017c05b8115005a0c5446388cf023a3bac5368a6f125a28fc1fbca0f154e344c5d8904718910c5602f8315068304d408e431580e601c400d805f016e04540168a0f11aa1b0c4588a7b15022c6c496898711fa316c56193b717f24de45d88c49172a303438e885b263e4e641d48b370a1e145437a80eb0fad0c0613982ef976230bc6248d3d172909765c28e8317ed045604f811508a20f944bd411580ce047408a808511bd04560168073013e1f9c033811d003e0054466811503bf017c05b95bf03be1f2418041dfab7e4f3451d8a6518ea2a9a08ac703163223aa016d1e90059024e5f98beb17f21dd4139402d9456077c0498115013e01cc46f87030059045604f809303be0474a5b807300be01c400f8015119a02dc38180ed1dd629bc51f87b711d602ec3458dd517e62fac5498bf881372e9c5f7928d16d9024e02f8ccd296e1c0c64b807300e2077c08e805f002a03b47758a6d068a40dc02f94b700e601c40ef811d002a03b47758a6d12fa18fc1a28d0d14e623f408a8a71140e261c0498adf18522fbc5b68f4525fa1104952923d1e1a55cc8b4809b040a233447295be822b017c0398071023a00540768eeb14da18fc64b898724c60d1407680150d1640dc5f78b6d022a09720efc09f296e040c381808780e601c431f88c70036017c46980b701061b3c53d8987192e0d140438a8111fa29e4489897d002a543c81b83451a1a30b46178bef16da33bc95f848922ba2cdc89782ef161d027e0ef803b023a231c0ef803b023a23540ef8fe503be00ec08e88d3062a01cc038801b00be02dc03386ad002a17cc24488b314fa28fc5b186c32a3e027a18ac01b03be00ec08e841d03be00ec08e88d500be234c05b97cf0f22077c356803b023a019c0398071002a17cc36186452a3e49f45b041df8d5a005402f807300e22ab460e831517da0d0408e88d300ce02dc60f8ba5068a0e7c1fb801b0912561c91d8c6714f629e453e8a8112fa244c51f88fd22ba2cdc20d841d18323bd4aa78cef2a3e15a40ef88f10de91076957968c8837307c05b8bed285e2e221fbc3410717231c08e434180be3074356801506820e2c46680b7183e1f241c7c27318010e2e44b831517da017c60e86ad002a01cc038801b258e561c91d8f0514f2307c53492791ade2e921a0c3411712300432794b716d50d061a08ba5010a307c3c18c008683094c18a8bed00be3074039807106b23fe43e7926d254a25f45369454862b2364467801b1802286c5c48c1f0f06017c60e86ad002a52b4182c8d502390b8e46a82df84e60472132caed0f4107de5f68ba5073e40a459b80a71e62032c0c6d34901e9026e0c684870da9017e02f809b0e261c443858d0302b35daca23410f918e2bfa04dc05f2d19021e881838524b22fba02fc08700be1c4c04d8711028a388204dc713010e017c04d806b26d6388438880b481371c4c02f82a90136043c30a409b80be3c7422f82a900d21c4c0ac86b8810f017c389808703ee0ab403987110e0a1c2c3e08265084a0b7c6a682b10c26185490285a12c4619242a5809b1e5a233c27586e705c5026e02f87130e1601cc16f87111a9a021c324854b0c2a588c06a87050c2648142d082650f8207dc15688c711aa1b9c04d82e38baa06d400942df80be099421280870552061403585a50c2e021c02f871305523aac08e8265084a1a14216870b0e0a1c44039807101761bf40688a17119e236494a8e01068a4482132c0870e261c441548145016a01aca8a87130e2202d430a41f7855a0aa402090c92712004c2e590ea810f017c389808702b31c44072842a810f017c3898087021f1c4405a842a810f185404385a90b3a1f0a043c05f0c2a471402f806b27721ae430a405f80e6017c21081ab0e221c4c07280b5028a043c0ac8615010e231c65286af02620c52043c05f08421c4c38880b500e606ac08781590c2a051407280870d7215d49bd87c2810f043c039805f08421c4438980e5016a05140d5815903ee04743858705083a01c4a3c801b04b21f0c3e2937b00d60b7c1bb9295010e371a0fbcf1f0f8607dc12cc5810a02167430c41f7919a04c2087c05f0e261c440728145016a235430a936b0d71017e389805e813f2e845d1916116fd017e38881f7021e017c00a847b00e61c1438582590f8210a404f82e3023a3cb42c085cb04c90b8e216870b00e601c446988c7274a22a400d859b1a9a532c30c863f14f602ec64b897d2465027e12c87c10852027c9d288a90b36184a04fc2590f8210a40fb810f00be027c79684bb10124d0c31442598e161c140fb810f00be00540398259118e047446082658d16047403887ab0176588c06882650c56325a132cdd500c5096612c81f700e604c404f93391d56099400981af2aea0354652801708361f0a132c305131a330c3e1409f83ee01cc098870b021e017c23d811d05c6027c75b8758813f005404f82650d16116c64b42e380e603446a680b9047606bc1158e1684b31c2c0fb805f08f601cc40a87bf02b210a425e8861085a006c469811d002a1a2c92b41f78e2201cc03884a900be2354395810f0e0a1c2c0fb936b0a522b6a0fbc01508f6588c06881f70b9e580437341f78c56236494a8e010dee482a087c711021e)) (q (ReplayFast.packedGroup 6 0x43402f80410042234c08e80ed119a006c043812b04c22fdc28e8b8484c304ac01088d3023a043402f804101da00b403988cd0036021c0388489248a39841e488b32aba2a543428a7b14f21634309807d125a29a4489850b113656743d7872302de076c54b412b8042234c08e8115021a017c02080ed005a01cc466801b010e2fd42b18b912d160f24459868514f629e4540861323fe24b44d388fd0a162dcc39182611a91045646c8020821b017c020802111a60474076803b005a233400d86ad158a4c8c60b4021821a008402f80b7010e0104016807300e2045408e844b00ce04ac13c8bf517420e345c242798256017c0438021022a04740338083002a00b4039807104f2006c3618e5925be342c2694279822a0e2a095c04100be021c0108115023a00b403988c72ec5045602f8087008200b403980710256007c00a8279188e31245c78115188909e602f802d008204340438a9b01da269c51d8a190256007c00a8021016e01cc0388a9b01da024c5538d1309663a4a095c05f008203b40868021010e00b4039807100365d8c54d837e821b008402f80b7010e0104016807300e204ac01d810d023904ae60f8c1b171230645f68ef53019043646386ad002a17cc01680870082225c22580670042017c039807100365d8c72c86c32a3e182a010c8d5008200b408e803b0042233cab44021805a010446780730036017ca68880b023a02dc043807102fe0054086804329d25b2c18a8b1f0eba008494a868527120e8430b83450792226415d80bb093629b45379137125a28fc224940d11d9043601680730c92191c15586d90e55021e020805f05de040c043832d002a0434467817e821b01041778103010e017c1968015023a02dc09580ed021a49f4021875d04e60a445d1410d85de040c08e80870082017c1968015016e04ac0768605005a01cc0388eeb14da29bc533892d1c1628fc51489b5021a2a645d78bab175a2ec45d081511ce23a943af922d1dc6253a086ca7311fa29bc5148a3f00820bbc081802d010e017c1968015023a05fc05b80ed00e601c49708d27012623ac3ae8d130f5e3d2414783a90392043421684d708f610ac2c191d2821b0fa402f948d021905fe02f8340810f04ac016804105de017c081811d01da01cc03888d91e8e48dc466863f175e51bc00d8329010e0f24aae80150d0a1594785412b85de040c08e802d025623647a388cd0d9904ae1778103023a010402f80ed016e0cb400a812b119e4c8c00d412b8082017c1968015016e0bbc081811d00e601c41a28359005a03b40318eeb073e11045378087226e28fc51480bb26d6185c30a86b902fe23ac294927d07e6010c27f812b0c6a18a47b0827905021ebc45e88c125fd0bbe1778a1b17da0104356801508360fde02f8c1f1dea02dc60c802d18361ab400a8c010ec60fdc5d2827300ce047220dc04100be01cc03888d3119a047400d80ed24790fde0398071068a30640168c1b18021d8c02f8aad0d5a00541fe80b7183e394477a886f147a28ec4968e0b136e244c7e38ad5235e3b8c300958d110e25ac86a43018c824f12177c03b023a010412ec8c700e601c401d811d11aa017c46980b700ce1ab400a85f3005a006cbe784890b863decb33418580760c1209ac86d183d0106ba080411a0504564368e3729ed027e60d8b8917da23fc60040418e0e1c240204087805a01cc00d805f00e2021c7468062810f51bc99140418082017c04396230c2a027c03281852e11027e043962326d601acb9180872c464dac035809f0c2e5dac0398729197a4cba04fc0872ed6588c02586150c2e4dac020802d00be01cc39980b305561414555975109c20bfc398828707e9021e0168360808300b438480b52cae4dd2016c70300820454016805f00e601c4076811d11a6020c46a80b72d7a0054463801b0d8622c453d892d013e569404385f90086547c12e409f813e017c02080ed023a1eac04f870f026a01043e288ab022a01cc308870d0af60c0465e41358082027c02f870301da04749d286af026a0bbc309936b0e1e1484180c74d2c010bbe0168135009a017c020870301da0474449807300e2231c00d88d3016e020c00a811511aa1b0c4588a7b12fa24b4b5e834508c210b4043804321fa097405d896d06c904d602f80410e0603b408e809f274a1abc03988c70036234c05b8083002a045436188b114f625f4b5e842d0269087e3e38b92826b01c41a28ab280831c0c09a821f002a1e3444a81350e1a01cc01688d9022a0fd404f804100be233438782ef0026234c072898d1d663cb490242ef811a1c340728e62843f04d446c8073022a04d410f878d005a39e210fc05f022a04d4469811d043e22645338d2114da24b432b878d005a01cc03894e9119a006cab1859524762e145d08ecd0efa176210fc13511a61a2c08e4135826a231c10f42d5868a298a10fc05f026a020c10f80b7022a00b4039807100363dac4588a7d147e00545078f0f1bbe0bba09ac115023a087c02f80b7005a01cc0388a0f026a007c00a83011e1d04d6016821f023a01bc02f880b022a02dc00d865911621a1453d8a7d125a28fc1fb82d5026a005216ac115013e017c020870f062a106c30c8b2916aa0b5220dc70d17ad0c567ab94e8843f017c18a8015003e020c46f8115005a027c387821f00be) (ReplayFast.packedGroup 6 0x2dc467801b2dd229ec70581150eb6000408e8067119e017c010802d003601bcb748a7914d200f478c8a7d147e026c342869b0d160054024863b28ee0fc405940498002047402f8021005a019c467801b00de5ba453c8a69007a3cd40248a7b130e25f403e807300e20d144058b1f136e0c541d085fd0bf6380468680ef0dea0e1411287d68137000408e805f0042019c467801b00de18dc7828c0a80fb01f408e800180be020c00a8001004223545f785f9005a2fd45fb863d00e601c401e8345118e3e5400d407d807a0004010802d00be225c03183ef237e2364467889524161d74238403d807a2364033c001004238d201ec001004200b402f803d17f22fdc5d080671d3a047201ec8d5119e017c03e85ed007a08640bf832d002900f608e805f004200b403788cf00365ba453c8a69007a012601d805f0d5a307409a8c16807b008408e806f119e006cb65805f016e0084016807300e2299433b95cf025d00ce0f4900e800300f401d811d0066000438b825c807b00cc0108c150092234c01e4049804200cc60a803d00be000408e8033005a30743568021119a006c5628a25258e4c2a01ec03300021c5c31983f6806700042668021005a017c039888f0092038c019930503f500ce07580e3004201247a388d3023a01bc02f80010e2e03b401e802d099a01cc0388763119a006c244809b2a0a00ca071c05f0002012401e807300e2038c7a381830ec614e4466801b09123ac44f3418381c603ae0248f470042329a071c04900be000438b802d00e618dc46686a10035021e07693cc80930124000805f016e00f401081150ebe021c6018ddf147201cc01080e300021c5c02f80eb065a02dc266888f1a421b3c08740e38042021c558805f185a000401e871701d60cb408a875f0092005405b8605005a04743bd8adf279a29b45378a6704e6038c0408a3b125a28a417489b524be48b44a74087800200f438b805f01d60cb408a8049002a02dc302807300e2021c08e81830522465a0c1c5f90ebe3bac5368a6f14ce24b47058637136e28fc51482e9136a201473889011dc60d1491685b1061a2eba095c1830535021e03380010e2e017c075832d002a17e408a8049016e00f4302807300e22c746058ba31552021a08ac0212951044e087811c80930084a5480010e2e017ca688021111e1f1c6168049021d03ae02f80b7007a00b40008717099a01cc0108071153603aca68808300ce0054ad296bd0bf20d1469b821f172903ae01680011536017c05b8021295200f4302805f000201cc0108071301a30ec5c58b93152a2c74075811d0a9e243c2fc93d3279a516c34582d914de299c51d856b0ada02041a78a2905d226d4916830c81d7017c000803d004201cc038980d17162c7454a8b930c0a020c033801516fe17e4043c34505b100f6016802122e90006266802d111e000457f803d188a233443e403d911e000457f88cd111e000457f801f002a008402f88c7023a00f46168113185d00f6447800115fe231c08e8087007a4a3c8cb403d911e000457f801f002a1334463811d004218ec9db8637170e077c18f876b00e601c4447800115fe00f4463811d010e00b402f8d571ac6381460540878042017c05b8c2901da312458e8c06807b0084b464001804200b402f803d00e601c4244811d11a6532c54088fd14f6382c4c38083295222b47b58015016e223c0438345239e370c000839f022a30ac6148c2d0eb612141188b37251e2db4798912f039203ac216843d15fa2394aae8a4d1af10456039807100be00f408e8083002a00b4010848911a6532c53c85f9010e04361a289e0810f019c03ec021297d01260338021297e017c04180150bf200840398071115a3daca8f403d80e601c4266808714f629e44be89871c1629a401e810d009204541a28d6f073e3434342807c822b017c076807300e21224010802d175a2e9c64b928f16fe25b48988cc6809301cc02f803d01da00b40868d5700961c9c0108ca7099a021c53d802d007a043402f80ed1aae008433b8e0b00be355c4568021022a18dca9a8048822b1dc4532410d80760084769403d899a00f40434049805a01cc0108d5705b6012439396f70c762d246d68b72810f00b4039802100be01bc7134041988e355c5ba403d94f229a401d807300e21224456802d0042017c44c889b02de110c01e86ad158a305c5568c1d182a5574348856d230a00d437a403d94f229a444d8443113205bc21686851932244c53d8e0b00e601c4244803d115a00b4010805f07fa51bc5d68baf174e2a643d7955d1746163429c869f2a6635a201ed0ed007a416438482b0807b543c010c02d00be01cc0388041010e008446988cd023a006c076810d022a00f45f9917d299e2e3c6228489074e1d7411683c911663a3444a868514f62eac1f58ae30c2a382c1b686df0e9100f60208087005a2724043805f0042233400d802d02565bc40398071022a00f45fa83a718a220bc418968b11a601042b18abf023a043407689a7130a26ac53c90412732170471383510d7a18ac31480e9070e09546658a6f11321a1430a861323fe3f0a12ac71f0e3a095426d91132302099201ec08700be0084466801b005a04acb788115021a0104469811d01da01cc0388829045a1d945fb96db134e0e9c4c28a79070e3f8c01e412b822a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc60a895d00e61d743cc98170086394460c8d5b2e4241cc3ec808123ba20544108ddd0a1e021438086bd0d8a23143d089cb08f6259409b9075121902160e38c2480db1c1400084c500361e8c01c8085222e0054361817b00e23b6453d8a7914fa382c4ec8a3f0476234c021943b12ba1d747be85ff0c0217ccabc95772b062ab4728881f02a23b8c4b4963920062004008806d02f908ee1f58db282f74f1c754968c810b00e485f80850002131400d803902f6047401d806f1db229e453487e700c22fb49638d5282f700040388039010a131400d817b00c23b2c7b58f7c810b00e44ae802d0f3900e604288d30b6a00e20fdc0d9232900e6381803882fb2cfc344866c8073021446986a30072021400084c502fa07ec4ae94b714121d7446380710036327453e8a3f154e1c2c106c3011de907ee681817d8e1600042628085118e006c01c810311a607a404180150d8605f451c8d21116e350a0beca0f154e4f142f3887729ae1f1ca8d4039810a223c01c810e818f1ebc6e287ac807307ec8f48b8b17de02144698c2f000213144568483018e2db401c93af1ed626a469085b5116d031e0f4968c810b07ec08e803b010a300c60a81e928ad021611d87910f120134106817d010a3b1c0634085810a237a106c08511be08ec3c8804d0f12021408e803b0002007c00a868b049e23dc0218c190fb20832127c23b112608ec3c8878902131d34084423b9b2e349c4ae8085023a237c00f80150476038e38580e317f108ee08e868b15de01c400084c51fee1b847a18d52844b047401d8001098a5884776421f803e40bc00a41fb83f63b4210bc6371b5d07ee8cb81e997b234b2042c0850239077e5478d6b23e9060e0818db282ff001c53c415d800242da01ec03d1f3d04d600f9197119a30bc463939c823f214c077861d00920074038802d00621a8a08dc00707150456016839d10a6049cb6a4031809a2d2c08d88c70f6e0004262811d086200b4ae78031135628ec08a8705045218c208ac001098a02dc08c87c9243903be5d08063071503ae1e9804d02fa00b4681889526961e72071c0b70d7d01f68008b86809300b40268c531812012407180eb00fa2eb2075cb9117ea0004262842f07663eccb1b8e2316e5038e0168c532b9e00044d689af12fa28fc87f80b701c61c1473640e380923024026807d82fa019e3278b72809300b46298b9117ea0004262888f2d2a012457f887d0f3a311403389ab14d235441c54067863e00042628b311a922eb44ae8b7280932e445fa8071074e00042629695005a314c18f80491f3e35245d68b73110a1e744ae4049800213141a688a2805b013400084c511a6047401d80670f2600b45fa8c1b17222aec44a88cd073a006cb29807d00e201241a6868511462b749758bad21462dca03ec001098a049c6cb8bad2956001c4d5402d91a6047403980670f26000426288cd112a095c1e9802c80e700ec00084c517da2e240308f031aa629b44c38e9b169601c2033c8d3023a00ec0268001098a019c5f68b8900c2306c6008c191e06354c536897d130e2a1c74d8ba500e205f4ac9406791a6013403390a3197e234c02680672146272400088cd003601cc03e89ab0f9a604cb34407d8036272400084c5023a35b4534807d2bb2598c40291dd11f2026e364896880fb006c02690a31392047485f8001098a03b44d38bf3171e2dc4a6f8c4680e72334016c02d00e1019e00090c10989017e00084c500e20d348e58f97202a471a01ec81f2ce900b61bd8001098a00b401e8aee805b0004262801b06f600b401ec7e704ad00b64698001098a0d34249904114d20dec32486852d8a41ec469811d0002354c262401d919a233c00e870506f600740108c2f17de300c3b48ab10002131400f80151852231c08e8adf0ef61f640408a6f28360b7c28a8a3f027604dc41089cb1bb900864678021005a192438288eb0c2206743bc402da51e085a00ec01d0002131400f8015069a00f446680b7005a2e1c6058aa9181a040c08e868b0f92233c5f5847d0862227c5378a671452264479b87af1b9a104a016c8cf118e00b2024c6150c26047c324402d919a007c00a811d00820474345802c808302dc00f801517ee2fe40318b850f922e840ae8092805b047405b8001098a00b402f889f009229cc3b488fd0081017e00084c508fa04741bd94d121124a3c3bc933b2f4e284a024c001098a227c5378a73147e23f46ef8041a5d64eda016cb932b9e2e542f3802c807b300c4668c2d003e000426280b7185e1da42f388cf17de231c08e8adf005b1f24596401d84a60dec000801d119e23340108c2f118e3d7a010c705119a1e7444a821711d606741fa401d871600042628021005a301400e87710da100b6016803d119a03b400f8015016e233c049403d805a007c00a8717119a4edc01e8a1929ee189a01ed3b70002131400393cd26761f24020402d800213142188a6b119a4eda00ec001098a04441d68c050da2011400e88cd016d007644b801f06f6192411d822d04a6005400084c5069a1d0450f8961131609b41c28cc7062203a423d862b06c2202400e824f056e233c1878707109a03b4049402184a60dec6018021174e1f9ca2b402184a60004262837b000e0e844c288cf238d000603388d90042000408e806f00ce01f4016807300be) (ReplayFast.packedGroup 6 0x11f401c802100761a2c60f8ba523062e22018c0310c0a00f45a5803d0062017c01d811d00724abc042804301d6006c96c881f0c822cea042c0310076047401e83dd118e067202fc03d14125664018c03d0062017c60d8a091a05017e01e805f219e017c04280310072008400084c5175a2fd443e842f013e2dcc0e483b501de0f7444a8c090eba0452077d6371aea39b204fc03d0072357c075879c80bf00c401e80390002006c02f96530106357c09383df03061e72041c021175a000426294ab1356001c08e81030091017e01c88df007a00e4504805f0042020c38580b70f6e006c00a86c31a86006c01c8001098a2ddc7d288b681070084041904f2a623a12042c0390d4500c601e803900420004262873d010a00c404f801f002a03ac0778bf9276e2ec4abe8ac3183e040cc18811d02ea31243048d1881df027c01880850e7a1da40778115807a03ac00f80150072040cc18811d02ea08a413940ef810a00f439e8031013e564c075c3dd02020eba04fc03107ba00f4010873d00720004262801b0306307c5d28bed00c2207c00a913916d6049c2298c188063008400084c504ae1cf401e8021022a00e407780310086047c60f40858e7a00e40108001098a3004042811d2cf2027c07583dd1b6622545d18beb181a2aa4603801f002a1d741a3800719365c8457987d90d165f8c50c8a3b14de299c04081fd040a16c44798a29132226d4400894f186903ae01080850e7a027c000811d0072531c01e803900422fac60681150061027e01e802100021314c188127023e095a042c03d0206027a01ed68d004252fc01c803d295101062418fa6807b00042628347008200f402f8039293a49f4947875d010a006c46f953d002a3db4b388a7b14fa24b47058a3f164603ac31b9663230903ae40f8bef180630a47f88bdb200604ec09b844e810b00f4a4e927d0eba4a3c020805f06f600e40108001098a007c00a88c7023a01bc3458123000e39045028a3b14da410c496979b100a1f640408c031bba177428a85e7010a1c02020c03d0082527202fc02100bd0106a5b9174807b010401e80eb005a007c00a88c7023a1a2c01080012cf2131401c804307be354c53988fd02323eac5d38b8b0b9a0c7c1d984dd309606dc05d945082331a2c00084c51aa629b42fc863702320d1c4db411980422e8a07dc90902f903ae01080ea807b0104010803d01d72e84031811d013f231c016403d807a00848d9803d0d8e010404f80390002131400d96711f4a2dda04fc021026900f6020803900420004262888f18562e9c5f78b8b185e00f409a8afe80830104016407d8042095a020c0410f121c2c3ae88c7007202dc00084c500420474a5494d10231010600f80390042357c46394a91a86465c9ce4039919a0004262802104ae006c469811d00760004262802100722e945f68007090626ac53c9005130235f435e80ab0a3232aa01cc0390042010402fc7030441010601c94b700360004469811d067e010201cc00111a6047401088cd003600e47a387dd00e23a5431f804111461b34976404180420004262806f192e05fc75e4039919a00b60ae80218072010401088d3023a017c01d8c010c6e30547a3802c804301044ae803900fa017c03080210082010c00084c5013e55e44fa86fa813f00e403e875d00be008405b8041008603ac07d80710c82027a075c05f2d1901f63ae87970082010c07585e70042017c01c8061002a01f405b8001098a231c00d817b00e2083475a40eb80420104021805f0072018400a807d118e00e402f80612af200540208001098a006c0bd94111efa01c203ec0b7023a534401d838e80bf010447b804d28760a42020c02100720004262805f04a60fa4a4e80eb016e01f41968015033a340c3028103112a04740ba875d00821a2c44f8a6d14de299c4968a3f145226d4a0694771a261ebc1498299052e193c6048c0d180e253c7384217aef6031a0efd3c5181906760c18d0281d748dc02f407d80be012c384828880e7007c00a405f81d6233403e811d007203ac016806f0042000400d805f274601cc53d8a791502382c47e96691b2e1d743c99057291503ae03e88df007232fc03e811d0072000401d80212b9e22fc0ce8039232e03aca48419d823a00042628071003a187410b407d918e0004262819d00e20d345778021010600e446980b7003640f47088c83045a01f20cec0210106234c01c8001118e006c6418021010600544638d030072234cae7846f004202dc1e986570072000400d86c3279e29ec70587410e7e088c2988d05214253940d786ed0c52042c0ef406d823a089401d8cfa804300840368d0280bf01bc02f402180da00e4010819d02061c1438990bf04e223aa0cec06d2939008608e806d0072008446f8073033a060c016419d823a008446f806d033a01cc6d9419d823a01bc01c806d3026017e00d8001207a2bbc02f40738036000401c839d07d20f4c016903d00de017e843805e80430474036803900021314466807307d20f4c0108daf13ca18dc7af4073919a00e403988950e0a1e7410782710f5501ce0ce837480db00041f5806d00e623dc44a80dd1aae231c026827f06f2517c7c8407380da1e8c4638001098a007c00a8039023a4b1c01d8c1b17da2ab460084311aa629b45378a6714e224b451f8991140e)) (q (ReplayFast.packedGroup 6 0x53a444a8ca107b22c52012c01d111e009402f800d003a235446c8637115a0074000920b237e54ea02fc01d00be235446c80210002131403182cf001a193c700406382025114646405f8042006c00a801d0002131403888d5023a427c9989320801b007400681851801012608e803b2ad100b646a801c801b0074467801d003600b446c88d5001a00f4a6e40418d1627645348001098a3ddc7cc86f51a3223cc33584051f8e242201ec01d07ca4d2c44a4031803a1af4361814d002900360068c03003a006c01683e5112a236446a8dab0f2200c401ccec7021100b600e8ba311aa236401688950002131400482d7166500b600084c51746007446a811d000e29e44c2800d180613341ce92131f5d003600e88d5005a00349a3800d232e00c600e8001098a233c0f48256801b007400688d90061003600e88cf023a007446c8c0d0072573c5c38c0915520004262801b103e00246f28ba314f629e453e8e0b13b228fc4808b5d001a433401e8169002900f63638001098a17e43458cba8073302408e801d005a000426288d9181a00c4467833700362e8c40f800714f23792018c01d111e5374012402d8d8e007400084c500e2465c46788d50036047446c8493116a29e40038ba303d21f9c64994dc804b233c57f4021919e007600e8beb004a3ffc00ec02d004a00c4038888f00722bfc010803d118e047401d8c15296e0074615403d8042009400084c50062223c01c8aff007a10bc038847d16da017c79840218082223c01c8aff003e00542fc80310042000474a89b680830004262888f00722bfc00f8015007a10bc5368d19071500e601880710002131423e80250072010453d94cb0b6a395a020c03d006201c41cf8001098a10bc23e80250082018c36186c900da2db47988cf5009101b6012802d00c602ac08e88ad1ed61b2c36486c3008200c40388001098a11f44c3803d073e008474a842f12fa0d940538f97022254f44618695182a3fc449490110acd018e0128041006201c401e839f0042000474a8987098a3e5c074842f12fa0d9405d802d1b0a420c54083f311fa36a40db8124808300f4031803100e20e7c00084c5085e25f423e898700423a541b280a706d60094020862114f22a0447e8b3700da4b043028a630bf63e02036c03100e200f41cf8001098a10bc3108a8111fa36a40db897d130e008474a8f9701d20d9405d96ad0059018e03180252085018e0188071000213140368d8500c629ea036c025115a00b40558f6b21160472031c03100e200f41cf802100023a544c39103044625f403684c5085e11f401680251b0a420c540806311fa461a036c03100e200f41cf8001098a10bc23e802d00423a54363862114f62a04709897d11fa088c26a8311232e018e3cb8001098a0fcc14281f31d1100f60108025297d00b6016803d0e06000426280390042009401894a900e2018c5d08b8517e60e8455c838a80c700e40108025006252a4038896d00c62eac5bf80850715018e01c8021004a00042628031003e52a403880151d2a10bc0318a85171617e4463811d0d165f8a031c001098a017e08d89aa807b00f401c8021004a0004262803129522eb45fa969517222cc443e9774807b00e401080250002131401894a90e7a231c08e91c91ebe59e4003863713561bca012c02100021314012803d04ad0096031802500be1cf403080310f2e4abc93e806c80c7018c4638001098a009402f873d00c200c4038861d00420474963803b2cf249dcb108ba517da29b4539839f1baa261c47e901703ed018e00084c5004a017c39e8061002a00c403880211d2a00e400d8d0304ae1b0c0218ed9103e29ec53c927d125a261c70589931f8e1d743a089b70e7e55e4abb8fa921ce14dc402819280bf009429e805f005a017c01ec025003e0054463811d007600f45f6405f804a52dc6814049814a395a012c039004a2fe40248bf500be040c3c894b7023a328400f80150e1602dca8d87c90e06024a02fc02500922fd401c805f003e005403180e30239018e463805f804200945d08001028d012601280211742187401880710002131439e801d00c604740818256804b187401880710072009439e801d0092040c46f4049800213140188071004a187439e801d00f9009601880710002131423e802500be0124947808280bf1c0c012c03100e200e40108001098a00945d6805f02061e44a5b811d194218fc10f8b6080bf00845d58ba300722ec401880710002131423e896d0f6e2dfc18f8085023a017c5428db7222610b481d80150e160004262802100722ec454c80b7175e5af410b916080bf00c40388001098a223c4d689a9130e348402f4085806201c400084c508fa0084b3c8a10804b008400080311d2a01c4262842f073e021404f8025171e03ac1b280bb0f5503ae018807100021314447897912fa34846588a6d242635440894025806201c41cf8001098a10bc23e860500423a544478103023a001c4d5904121622cdc57f801f002a1a2c68c8dd514da299c01280bb12fa26449b5861711d652cc29494b7027a13bc5318c44813f00c403880390002027c2624085806201c401c8001098a021404fc043276e23ac0e480bb1cb502160188071073e0004262847d111e2cc44d689ab1352261c0038d21023a017e909810e807b00c40388001098a) (ReplayFast.packedGroup 6 0x4c049e6865113562f949758bcc81ab133403e80d515ce525c7758a6d1aca22443b096d881ab00046348be527622de2069c83f010a133405287130e22035406986e3118a53d4082862a81ab4ca4372862a81a7000444187b90e221c4c05287f11e3e1f1446480850e0a20fc00f8015002603ac6348be7189a315c3b080d3179e0d34ab38a571ada27849c685f30a16308c06a861681a7000463484bf020a0cc4187924901a627ea075c0010026220c3dc87110e2602943f887ef1e3e1f1446480850e0a20fc00f801510c63bac5368d6501d612fc0828331072a0c3c924839d1c9e312c62a8b970eca268c5d980d381a60ddc0bb80b881d7000400f80150f8a3bac53988fd14da25f453387110e26056c0758c4b17ca2d1c7b18bcd01c6506c97580d3025a40345bc40eb803e3c1c3dc872d15b5029678f883f014a3354075947900261c4c1568711028a10aa075c0010dc618a43158acd0a861c4cbb540b787561d844488a571ada4e3438f8a6111fa295465889d9068a3fa40fe820513c23f1c242860111e6215449989730dea0c8c34486510b1636dc28980b3827e19b2052cc7900021c146258863107e23240428f1f0fde31a400f8f63002a1f147758a6d12fa29cc47e80b70002056c00f80150bf230c405280eb0165038e0008bcd0bfe18042f9888b158e1334b7e80e281d700045e685ff0c0217cc4458ac7099a10b48f880e3976631dc71892a514c607f410281c911e64a8205bc001119231a400f87c51ec61fbc78f883f25fa01c40528bcd068a2ecc8f880b38e262d6a055c80911823be2052d3c313662ad4404408580020214b3f409f8aca19b2049c01d23fd0216468920e81070114701407d80020ec45e68d1b17f501c6000907080db000400f8015186217e45a18c691ec619a2033c001297204043168fcb09821b8c90c406180022b32024c001003e29a47b1889c807b00047058d6511224a4201cc0670972007c01c8089007a0e6c12383030496108c215871502ee055201ec001007a0404566403d8072007c04684b910ce0c1c03e4039803e12e401c803d03e2012201ed60d00c2050201cc0670972007c1cd803d048a08f4b0680390b061c540e98154807312e40338395079e54641cd823d00da09d413b803926d2202418d80830dd101b68708f1b26a100e6000951909720e541ed83cf073609141ce806707fa0dec00f8015278620544258013031200e40768eeb14da359403896fd00d901c64488ae700df1d84b8e4039989a00e462b406d8002007c00a88ad18d2317462582a318aa2fec7b18b791136392c0e48a6f0daa28a4178934103c500f625c839b00ce007c036880b00de07b401e842b035a21ec9e1406f80ce01b440590e109720e541cd824d1e3621144688423278655544048e7280db000425c839b03de09343a7870d0eaa41fc9e1938f1012171c036802d27822af2036c8d124e62222033c4b900ce0e6c0368eef1cbe0c0c038806709720e6c0368eef1cbe0c0c78d82b305a201bc25c839b00e209dc38388bb0026212c9e180838b8e2222036c4b900ce0e6c03681ed0606107cb06406faa3200b2036c4b90856019c037808300da019c0bb84b90736007c046808904960554b51408389720e6c3848071061601f66fb93c280e31c0c126406f800212e41ca8ca307b62af4036c8090c55019e25c801f00ce048421140678e1212e400f8061060e4f0c6fb870702090186b0682b300ca06a2024d4530079010e00094b88083007c00a8c23258e41e201ec423136210aa01dc34b15f900e6000881518d20e541cd839d2b6500c606680b8805b00044714025855a12d4198402180022b1c5f28c5d027a04dc57e401d990216945299287287647c49b7401b83de367c1cd400d869a22346f14001804a000400681e9003a5272006c01b001a1cd400ec01b00420094000800d003a3204033401d803a009400083e5005a1a6430887aa805b0094000801b004200348ff806680430074012800107ca22540f4900723d200e200dc00d0c9e007401283e5005a2254036800d0076094c39e879d0042006c9db802500862a4440f8771023a00f401880151162010499140438076094c39e806d0002009400e94e91aae1e7201dc73d003a009400083e50086008402488d5112a00ec03080dd034a4dac026827f23b22562030c06d004a00745af82fd1c0100f60368001004a528c01e8e00809318dc00640438c9e003201dc06d004a00745c582fd2415000600e88d9003a2354b468d0300860474030803b18321f6400687751ca2007400084c5119e006c0248a0900e23ad405b85f1257a03dc1e040619a06010c012800d003a0004016811d00762ab4467801b12ba0bf43ae87891712018460d8ac1002a561c40f83c105c6010653d8a790fbe382c5ae804080db236400e405f9f12377a012c01d060a00744678897004a00042628257003a23645274025803a2364037870500fa0094000801f0036018402f81532a4201b400e88d5023a131494a815d054229e4b2581d10202442a03ec02500de007c00e88d5001a1c14569406f803a009446a811d003e006c00084c500da01bcb7494bf054229e2037c02500c2007402f8f6501661ccc1f8877880bf009400f801b003a0184000805e80db009400f801b003a235408e806100021af4037815300bf))) (q (q (ReplayFast.packedGroup 6 0x4241db8bfc844b04041ed839684431c1c3848104843f1d9c3a04031aed600c2002cd85000a29e2000c00120d9085e0008400841b000431241f7800231da0f8c00109c507be000845883db00045a141e9800232520f1c001169d074e0008b4683a3000445341ad8002125a0d5c0010a3d06a600083c4834b00049ec419d8002215a0c9c0012521061600090ca83070004261417f80021d4a0bdc001054505de000974682eb000415a416980025c920aec0011d3d055e00096fc82a700048dc414d800214ba0a3c0012a7d0516000950c82830004a32413f80024aaa09ac0010cf5049e0009066824b00041fc412380022e5a090c001158d047e0008bfa823b0004470411b8002317208cc001179904560008c628227000446d410f80022372084c00118d1040e0008c0e81d7000461840e38002308206ac0011765030e0008b78816b000462a40a580021e6a042c001189501be0008c7280cf0a1c1f6804a809f442c2558f4a8093000400e955e808319a43378197263100d63458bb4803b0074021401f81ae013a00ec001006a00740818acc803b20fc052804901aa0074385808511921c1400f871100cd007e00f92c719aa51e400988c5229a1af409680ab008231344fc8d6501c5019e37180670b8a18a2033c83f014a012401a80b5003e232435986e30e261c1494f862b0b92588c1a185ab23e214b41b9827d04f62222027cfd9056100d6000804901aa0ff400e80b504a6187438588c9010a1334382801f002a1e8c4318c7700ce00d452b889119821c2cb8e801c806b00042668c77003e0054534804f006a37045d6404f9b822e7201ac01f002a29a47758d1914d235b4266801f002a22b43d1844129ce11142218a990fc61d8402786f5146e01bc1a78035152e46245d1406f8ec2224452a8cb114ba28744f0848511e608c47718ea30b7e20e2033c001099a31dc5658c4d18ae2f3c5da8761068a224452b8a5514c235b46b889d913c23f1c65888fd272218042428067087e02dc4ee86510b1e164c39081fd11e6215449989730a260c8c0be8db7027d019e30085f3068a3ab40fe88f312e649940e381c914c50126000801d016a1c2c4648085099a1c1400f80150f46218c024806f1d2a31dc0338acb17ce313462b8bcf26022ed4217876111223ab452b8a5503fa264c4f08cb111e61044242971880cf007c00a868b0c9a302400084cd18ee59e4033406f82121c144648085099a1c2c05a801d10c6012400f801500de038c52b8d6d14d203ac3b08db114c223f452a8cb104a62f9c5e79301069a0eac1c089e1090a08c42f988f3184625cc08180c3266e485c6ce41098e0a2324042870b016a00744318049003e005403780e314ae29a43458d5307fe1c1446480850e1602d400e88630092007c00a806f01c6295c534868b1aa6589c081c70501df47fcab88c8081d7315c345975881c75c743b095672b6101be6268bdd188a2f1457184310756019a024c7a3009203ac783404984a6007c00a804915962f9c6268c57176a0d1c2178761076e337c4488a5714c235b46b8899313c23f1c47e9391192217cc30081fd11e61f544b38973123a58d493281c920590126266801f002a59e43458049188a2eac1db80679982351a024c64d17460edc0378d46803b000405a8253119202142668705003e00544318c6918963d8c00e96fd009226ac071806700c1038e00084cd2dfa2274536897d17662b1c5e68c77068a38ac4db81fd040a038c47981c72541035605a883f27860094404401d8002007c4648c691ec61c1405a8085107e00745f28d530862299c539899111fa303c3208c2101d6125c5e6847d25d6104406a8b7881d71c4c00f83cf0e22041437e80b9072a0dcc0d58156803b000460780012ce600044648c69010a007c05a8f63107e007435e93c3118a11ec075842d14a630da075c001099a03ac081807c803b000441f80a5003e23246348f63016a021426680ab278603bc00e807c820719040498c2081df000441f88c9010a0294634801f1ec602ac462847b01de02d207bc0010f9503be000801f1ec603ac21687cb0002294c56640eb8002133436a81c916f200761f38c0f0c823084943801d06de438a055c01f002a202405582ad229a10b43e1812d113a159442c866c816b000438580a5119202142668705107e007c00a80eb011a1c4c07788c50d7a03dc15684230f8610b438885650b0245340348f2d025a02d410e825906ea4b1c1ce866d13f2275c6b28a711c9e227463440f7800203bc00f80150e0a2324042870b01ee040c08492e51599042600084cd02122ecc5da8b9f23c23dc46a2410980021334084967d14da25f46b2810f18960ae45f2410fa3c25502084c00118d22f9c6268ee11731040e000801f002a1c14464808502061a2c6348be7189a2e647708bb48207232400f92c70d0a1c4c38882b081ef00042668c6f0d1603dc0008be5172e098c15a40f7a3c21434af140ef800203ac04680a50e26007c25d95610e2214042c0859d118218ac309976b0c9503ae41f8809118a123c0759335002503ae000870b014a02142668705107e17242e2879f0f862224168833a81a70cf409f40a58e1600040698abd003e005446487c5014a034c0338c79000231a47b18c31092e2a8a06acc81051e1cb2061c001099a007c00a80d50186) (ReplayFast.packedGroup 6 0x37dc17e40fd816a0004b7d810281f7048408180d3016a00043b187410e7e45ac57240d387061c3c9fe870d0572039447d408b81aa044416f8aff1e6226a469088b500771af40f482fd0b3610ca010c71702f6046c19e832d0fa61f443e2802101f6034c045829505ca004c57f86c3023e122c45c8a7913b2038c11d8a8111fa244c53d897d1606030c01d8341225211749378eab05a601fa01dc0c305ca004c581811f01c6046c0908177068603f406a803b073a04d47dc8399024603ac11e85f91c5223ea045caff0d86047c24588b914f2276454088fd122629ec705897d1606038c090808b052a030c098834301aa00ec1ce81350246096405a81032df61d8c07587410446089201dc97d00062cdc39b86f5126a23cc01d819e8687117408341318186038c57f8131068244a422e926f161247ea1a0c1190d86047c09080d503ee547c0018b37067f23cc37a42958222018211dcaff0d86122c45c8a791226276453d8b0302360484342868d22521cdc37a80d5126a1a340cf865d138600ee01d89b6833f01d43da829511e605f43de89b681a703ec38b817b00422c0c19e8aff0d86047c08d87d30fa204843e2819f0ad622c453d8a7912fa244c3da80d30d0a1a3445591290e6e1cbc21680d5124625ac14d800b0692076c1b18369076a032a069c11b0d8622c453c89d90ad601dc09086690cda08ec30081c701a508ee3618d790bb6040a0cfc0fb01c60084581833d15fe1b0c08f871702f6046c3e987d10f8e1f140cf80b51dbe2a0447e823b0d863b7c09081c11af229ec705833f020507060e381c1164d0cfe3b185550e7d08ee08f81210d0a1a3445591290e5e1aec21680d512ea1e8424681c1160a136409a8322833f1c5c0bd802116060cf457f86c3023e046c19687d30fa21f1c3e2833f0686071c0cf847b091a05743b689df04762bfc07586370bd235e20cfc11f038e2bfc36188b914f629e453f8a81125a276450388fd0e02067c03d876d12ea277c2f485590abe018439081f306c2035421f82032fcd067e57f86c3031204cc0cf866b01d217e4075862b068218b21a1c7c5067e1b0c08f81210e5e1aec4ba87a1031212340e093ef117229ec53f8a81125a281c47e893f0e02193c2ac855f01861c840f9834306c311749374343823e03540a982031b390cfe361811f02421a1434688ab22521aec21687a1031212340e093ef1172054c6f540fb8e2e05ec0108b03067a2bfc361811f02360cb43e987d102421f1440a882f000220c43d280fb067e0d0c33686850d1a22d445591290d762a0421681530f4223f458243438d862764a7d433f88f60574021823b80c2075e6468101191103ee08d87a5067a2bfc4188001105e205438b817b00422c0c361811f065a1f4c3e887c7024204b407d847b091a05746ac89070f1603540a9896f0d3e1a340e3843f02be075c33489f913fa25f447e8dff24c9075e09085f911e603ac0eb93fd2c1903ee0968aff0d86038c3e288b514f629e453f8a8112fa276450388fd01f644a4755828101ba018207dc6c3023e048406a8153166e03ec35d8f31085a22ac3278685127d054e06a839d02a604d411d812281f71b0c0018b370d761bd43d088f3160a37cc3344021867a2bfc08f833f067a2bfc08f848307fa1b0c38b817b02361f4c3e881210f8a264c4ec836101f61ea41b580210d0a1984455842d082903ee19e8aff023e120c361812102361f443e98361117229ec48989d913261ed407d82990d1a05f420784070686040a1b0c9d913261b0c41788310f4e1e941b0868d0d761e8409d867111161062010c66b00424c321b5c88b0cce106207dc7b50cd20a642ff80fa86c320bc41887a50cda04ec09b8b2686a304ec3d0434f93b2264c23481370c0d0d0e3e887d30dea1aec20884130f520a5c14c813b121223cc3d0850f0a6613f21a0c54706050cfe53c8dec867b1c5c19688c902f50086581835300410cee42f8b950f0a3032198c70301090cb608d81150f8e021218dc689063506e6326851a8323120409d84150826135426b82bd0532222c1aa81b903222bf43384329a2d250fa193c82b1a2d0c6e34689ca862b2e8c32680d4861f17cc8299162861b31ec08c83a702450c2694c830925c9009e013887883ff0b9c0ff430b88e60c9a02ac05700a9000e1a480028083222c02043078e222d1213cc27915ed025e3868096853b1c1c14e43058cae1ae2181c6570dd9006632b801882ab195c0aa40158d020052180c67900290bf633e801481cb039400a42ef8d4a0052171c6a9002905260a48014829f053c00a42df8d4e005216cc57700290b5e355801485a31b7400a42cf8afa005215cc6d900290ade2b98014856b15fc00a42b38af20052153c76910c6225c40b866300e6044a013c027054d07fe15e894080ab015457a4023804607fa158c81719e1000e0018ae885570e9442e42a3a3ae2c2a150d75b11f103ce07984a085234f7406a428b93f60422144c7690bb901fea05807e805300a45764287804e2a5a140c069155509fe255931a84fb0f342f7427b8e060a2a12ac3db04a909e6580810884ef56bc0424275ab46038a132d6eb0235098ea928afe84c3578c581425d9ea6048a12cd3ef0475095608093be849f42cc1db920e849719fc00a42478d06005211dd4c10e06141c7624229976a)) (q (ReplayFast.packedGroup 6 0x2c8430d418383ee07c40c3805111ae098c0c18109073a023419c810301aa048413b87c50756083402181b7141a332c4968d2114de2bac37888b0836f1c74391875d0ec607cc05a82851a8208fc121854527be034417d4197954603aa01fcd41007e18aa0c1c18700a2142c046839d03e207dc19c8183032e04243e283ab036e00743f78f1f04c6073c06d83b70c361a1417188990d8642720dbc50b030e014404681f70206060c2ae855111a2061c02881970212023410680d504ee1f1413181491432379c04b80b4832f27c43094187875627dc19880d480a3023413b87c5075659b406a8115020606740288263030e08345a981970bce06da0c3c051011a59b40c381831752044a0c3c05104c602340ce966d0206045406a82770f8a0eac0f8825303ee13342f3864101c62ea4084827509d23c441048a3b1bbe07fc43c882514da1dfc496896f030e1c92104cd6d041109d653d8a79125a0826534835f0e4907fe08a80d5024213342f3864110f2038c5d481090c1a5d6c78c8a44836f554c6ef805f147a28ec51c81fd040a24b44898d210e3a1ebc95f85b91bf1065e3e28827169a13a20c3c20506150306090877f0356030434f4051808602340ce966d020609dc0fb839d00a205a6320827480a3232c0848073022a03543e285e727a61a2c1398a6d14de29c440a892d147e281c6ee831102d2061c23d84a909622c0c028941d132e04dc05a813d02760af41518b16830f231427686bd1e2d05a617085a71025056e0fe85b8829335b453485d2819b29ec53c8a7d125a27644898a3f1b9632bc32192bf19de21c4437900309e60b1470f82e703b6177c4dd81ff0f6102c60a4945d030e033415a8014811b59b40468717075607c40fb839d01aa0d141d180c302d2098c0db83390ffa20343ff87eb0212073c1db820d02b6030c09087c504a60cbc3958b03000e10dc941941d132e29e49618a6d032e0a4c14c82971ac225f43bf87a1123a252c4db82090bea02c43a1432f839e0ce43e284ed085a115443d889b25862c0c53386bd03da265c69083a5051e22cc009910d000106de0b481130fe605a40db847b04c62d4c08a87c5116629f451f83c1020506de0b482630fe608340fb83ab01aa0e8c0618d4b039e2d4c2358115073a13b418881b70bce040a09ccff3116204e458141b78f8a21d41d88f2a82d307dc46581f711a204240fb808d02d201cc1d580d50746030c3e281f1073a04543458eeb14e2281c038837f0d7a20241978703016a040c2f382a70c821c0408d80e3036e1fdca8384ec86ff1f1408a81f7011a05a408480731dd629bc51f837f0622040c2f38ee710e90dfe08a81f703e202341d580d50746030c0b4807102120dfc1d280130e0602d48f6820d075f0a9c08143a5839a152407f82e1282606d21bfc11502121fd41068103054e0dfa046c3af07560c541d283a301860234081863701d6202494f862b0a861c24bb543afacda040c1d783c50fe6044a1e2c3af2cda0eac06a83a304c607dc1ce820d16a6044c08a85e701861f146a581cf076222cc53e8a3f0783377c3b4837e8763201c3e284cd09260edc5818311114a21d409c93e8875f1f140fb87fd101a1ffc3f588d104c608340f881f706720eacb36839d01aa04241d180c3039e0ebc1db83b105721c0c05a800123160f2453c955d0d0a001c2b2824b02922c0a1dbc47b092613b49d48b02876307b407588b5258629e4216843714d218cc581889901c605243428c42875f4c8c3818000875759b408c4369a05a0da21d4c8cb03ed0e9e0a4801487431dac3b38122873f2f3c01c8be6872b285c05c438f81ca0bf2136c045075a09b2172c2e505350dae24c877e86630e8c06142138f2a0daa0e8c09500c105660e88fca804301c4010833102b100c66408523190247fc2d283052b0205e4109803082b302141c187070e1205621c6cc8d2cbe3f2a033c33900ce4ffa1c5c76d03562754be540cf8e12033c4c682252e2e48e4123438791ae0422178c221166904ae178812a8707030c327810286ff1c0c05a436f8c6e03aa198c02106610db6088811f00fa0efc19b812286d70864195873a86c32c0c0d68347066e03521a1c2190e7259049e890dc867b01c40809448865b24ac1e842d7868a2c0c01c8118853b06b45818347053a0352169c3cd1eb24f4462742a58aca0c02108c4a305de0b8c9d4972b00d6108c15280cf8e0e039200cc1790032084416b806a8113055400c80ce80ff3f2cb464033811200cc03f42958ec6040a11dc2990355089616882b900250086010817b8c82040a01dc6450185008638b832d02f6235c38b817b01c6046c19e87d30fa21f1401082df007607060e08614833f0b7c0cf81c183d2070430941e9860257ac00a41c19fea3a3cb5282fc833f0b7c30a403b85be22ac2168aff023644a49d2803b0186022c075810301a61854098c70f0e1a034207dc0d5023207dc91940d3823602d4000862f2fd1022e16f811f15fe1c5c09086150c26040c5908521060207a406882b905a2004c172870f016a153476f8763191a2a044b4815d03ee23f40e084d68077047c57f8111011611ec246848b02ba00ec07d8a7a80770b7c08d80fd01a602d401d8ede81fb046c07597e9026202d207dc0d5076a0b7c4be8e0b270603ec07580fd02631c3c38680e52c1a) (ReplayFast.packedGroup 6 0x23241ce804b293a433c14480a501be5fc415840b1847a1342026c11f073a094c1df804d018603740fd90fc8133047c139839d050a03ac04c80b1024609ec26783bf0202030a058c2df04e60e74a1d804b0162117486e80d70c3233945908521020a0c041cb82410449035e0fa81e9035e0b6406b40b1873a0dcca0a80b0813309cc08f839d0512037c06e80c300960efc09182831d56083c22e8e2501320dc400b80b121a600ce0198154850711b4ac4420f823e09cc14480dd01860efc09180df073a0a0c1b89589041e0ac6311806a8507047c139828901ba030c1df8123073a43740fa82830c2506be11e81af24d50a0e290862315a208f40d7c397050606bc17f84c885130e741ba837305ba1d42142c61d008509ce03e943b04e509de2368ce284eb483c08f4273861a11d408f42639e7a3264636424b8d862d42053c0a70195083636287a08413302460381df271907de1a6811f022a046c05a847d102e336a0c0c06b1d5618540c088aa839f222c205866a836f1e8c01081210f5a16f43d741938ed20ac2048cfcb1f720244646418b85be061e5a0830082d322b408e410b859e0c02070c4a304920e4c1cd83d7021502e63d987af105e15ba058d3ad01ad02ae38987110ead0146388871301c900be02181f701562344b36839d03ee07c40c38051015602c438580b511ae04243d1826302060ce406a812107560384017875d0f2a09dc04d818b01fe064c0d280b91e221e8435d860d0fca081470e40b98e2259b40fb80ab11ae042408180d5030e29e40038b030e265dac07280b901a205a20dac73f1dc614d43ea87110141069624c8835046649020c9cf1914ce34840c984990dfd064e78c8a671a423c445368e0b125a026c3c581930d7a443a0c9c121116a0df438987450e2214d42a880a11aba1f5a07fc09b02120d14090868b0d86427c07f80570892391c0d28a6d14ce20d44db8d210c0217fc78881ab0f42196c0fe891912ca0a7a07fc6c30316026c07f8a6d14f6430c78886b5164d03fe0c5892d01fe1f9487740ff868a26dc84f872f0dea03fc4b588f3106a0a7c0fe8231126d062ebad8c8f23b9060e11881e481ff1b0c99188b101fe29ea017c339005e222207fce0b0ec61f8c4db8ee3067d038646b8109102a210c420817b039a03fc581872b09da10b407081b5029e1a2c36181a481c3042435e82d10d160692017c3390b3221fc3e19761050a1c1401740b184c602acb368051030e07c40fb80210162062c46b81090326038440a93ef10924c8c07f84a7044a073a070c1f703e2061c02880ab016259b43c78103067222240c180e10b46168430981688307151c0c141938f1e0ce40e693ef11121c3427584e5007e171c387830301ca10920c5c1f703e2061c02880ab016259b4010826307562c0c249878f0672035446b810902f610dca0e909f2586205409686bd11122ee49b2824b0b463e3a058c2632cda0eac06a800101622c0c0bd80ab03ee59b41c340b1acda02ac0fb838704c659b400080b50042083408180d5075602c404283fd0c3a0d140909323032629ec53c89b714d2244c9c38f19078e226492a87af0e6e1cbc0c5856112d60b941124193a64622cc76f837d0d7a062c44c8a6914321d042ab8d6883171a1404640b18ec6052450c8a7901621d020bdc007264d050638880e5085102ae0c582632cda02ac028817b01c6064c0a08b03022a040c2f383ab030e2ea410680212aa626740ce4193815659b40bd80e3022a040c0c582630326061c16f87030d8609dc0bf8e5d1752046a0bdd66d02f5064e0c58263015659b4081811503ee064c5818457036e05a20ffc2cf0e5506deb368103016a1da402881f717e222ac106802105620b7a0c9d66d0206179c05a881f0ed20eac0fb8eb500422fc40b4418b875202ae089966d0212045402881f7032612a40ff827702fe1f640c580730212040c08a80430d1609cc40a88c50d7a02aa0c5d66d021204540ff82770fb205fc089819303ee12a4039810301aa04840f88253099a0834a1681491476179c34593d31c9209cc6ee808114ce07f440a881d10360c8428a89b5118a25bc4b98a450d7a1dfc47981b7031619aa0ffd66d0212040c08a8703016a1c14153820c832759b40ff80850e0659b40ff808503261c140104193acda045408180b50ed2042406a8b03000e28ec21b811300e60eac1a28121030e0444941828914da064c4cb941d04120bcc1738ec8841304ec4be84370f421e2c48f820903b60c3c1b44193acda03545818109022a001c08180b50ed207fc0428a1907560df43828192841323cc4db41ffacda042406a8b03000e28ec50c811300e6040c08a812107561f643ba928314da299c49681ff016a05442d8871f1ce2074c0fe850f0c0220040d58491283907feb368109022a1f640818775022601cc139966d01aa2c0c08481150fb24a0c533899114da24b40818775086e044c039812107561c2c1068b390e3a50b440d91dd03fa143c484941d0922282c3008b12839f053c0da41b79e321a7451641838b8e4d92058c37d116502363838709071d0146b36818700a2023446881f6811b040c0b481f703e2061c02888d704c6042406a839d011a0ce43e283ab03061fbc78f81cf01b60edc0db92c3116a10b421b8a7916064f3417180b0836f1af436182e30602)))) (q (q (q (ReplayFast.packedGroup 6 0x21402f8b03068e047c2178d7106c607f410288c9022a264c00f8009062a00dc08f805f160610bc0398347023211f40a38d71010a048430289e1007f04dc09e847d085e17fc332865f12120b542f28fc1115e3d1201bc05f003e002418a80730c0a093c01f803717e62f746228347014e00740378c491122295c52e8a611ae23f1c51f8a1d11fa32440a29017085e2adc88f97ef0c0205a447980530f160b3455241698bf230a40ec81690e89014e42a87d500a639a20a2cbf317ba2adc7508144814f007c0048037007e31141278c4718f2029c464806f1892224452e8a1d1c5e05a62988c8d148d029e0048605003e01cc18a805f049e00dc01f8bf317ba2adc75080a7028b10bc1a38d7113263f1c4f08c9106ca54b42088601026e076c32888731246579201bc037241d04c61a388f31212259c21a86f4806f00fc00f824f00be002401b801d00de224452b8d6d1b6204c402f95e2814b193429f4037862a029452b8d711a1e00dc098c315085e249c1a380730c0a35c44f08ae119220d9430085ff03fa23cc4398923019202944b980bb085e297c5308a0711fa405c93284d708fe1e2c2ef86c1212a1c0201bc0730c0a2f845ef87611122295c52e8d6d13b2244c51f8a1d10b623245f180370f8e497c65c40378ec22f845f181450f8e205c0f58037129d03ee30088011229036e47989668193071c6cd40a794ae029644888c900dd017e004804300be1c4c38580610b3e02942a684ff0dc62042052c503295d027e0a88cd90909017e04f8103001223240ce8115010a047c090804307fa007c18a80730042046c7438123014a02d41c1881702b2377c02f802f023228f451d8a3f040a07f41a28949130e244c47984850f5e259c14d40a580c21c343878b6e813f007c127800911920c540398605033a224452b8a5d1ada27644898a3f007e36c4a918061013e099442d864d241e30340ef8c09041232bc0c780a383fa253a04fc71310d21abc9028a00807f548c00f824f00121c2c03088c904ca193460691d50a16025a015c7db1bb1006e0b583628013096c00d8043003e00ac004811f020603540428b03007e0e7401783b3076a048c0618255191a04047e580b50a62173c1818ded0ec606cc53d8e7f073100fe00f80d516060d1c08f842f0c3a181401f8061191a04047e585cf0606069c9fa80bb06ca25e46908dec807f1b0c08f8b03090603542178ed90232027c89c8a7b14f22a042698987069e23f405180a7202e0632004c2750c0a007c00d802b007e093c021864d17462f5400491391bda2da453d82551d1500fe12786c31d2a40f476c8a7b14f22a044be89871aca264c47e82750ca22244130864d02fe097c5d18c07177a094c570842f2a5a43a41b2902d1df62494191402b80360b7c30a8613164207a200dc25b0086006c030802b0e161c441c6402b803e00ac00d803f010a018408880d50206047c08e87ed005e04640ae923b068a29e40528587274a0604154870b01921d8c05a40c99fa63f3409181f306690296017811f01aa046491d8a8111fa0d1453d897d22ba18141a0408b9e4e032200dc02b0086007c302803f02060214010811b00c204440458fcb191a04042e785070606006c0bb907e8117035408f802f0232057491d834514f629f4540897d11fa45741a085150ad217843448596807f00ac021801f049e01840458a7b1aca22443268cc1181200fc6a08547060604c4520408b8086018404588b508f602947e58c8d03ae510a052c02b0c9a1a4a045c6c30057096c02182df030e0b4411280a50d7a03ec0428021023605a453d892d00c2007c06a82df0c2a184c06d850b00561c8c21693a5040a161c0454169916222d4000847b27fa0572052c2df055a047405287ed05664e9a07dc01f049e010c16f81870d7a42cc03086150c26036c05d802b085a4e9429080d10e1e0e347138a7b12fa35941b28891068a1b6a04fc11f01f604649688978809b0acc0288014803f007c86e86af013d00ce00a8ff505f900ae02688aa803f027c00f87390d5e01847ae8c80803f027c39c86af1d56007c01580331192018406e82771902142c294870d1c9e295c6b6864d041100ce04f87390d5e1ac475582df003e00ac03080dd020e09dc12f8c810a5200cc448903d14aa348469a8fc8806714b40198280813f47fc030401f803e05a4755846d020e018200fc09f003e11bc08e806123fe3aac35788a502060dbc6408b210a5213fcb0b8f6081af1c4437e8376813f007c08c811f11922bfc03080dd23fe1a1416f8eab115233ac91d86c3024629ec53c898713b2027c581870b02e9027e154828121f604b404f938a803f035c57f88c90042046c237811f02d23aac1c180dd04ee0454091831f141e04640818ddd147a382ca7b80b50e1e1c3400f4169a3fe0e0a06bc16901ae0b7c08c811f247629ec496846f004202140308c812876142c091871d02ab1df408140d78086055408f802b23fe046424480d724765ebc17e41558232047c24486bd116a00ac06bca8111fa47fc06181c909ae10b445596f9100500ae0158060814b210c9c5404d90060472015c02b0d5e47fa015c04d04e60e7486e810706e60dc406f806b042a00aa04cc04b014a0a32026c273023e013419680c3077e0d0c091404d809a048ca1d82730132013409182831d56) (ReplayFast.packedGroup 6 0x3c1c0118053002d008e78390af00c2017c06780190012095c02d8afb00462e7a02dc33b00b6092a02fc061002e00640678b57018e49d453d8e0b0c9a302c02f8c7918125ccc64640cf805e005c00c805b0496031e38185d080b720641324017a15e002402d8467002e031c03040cd8612079c94c40c7820e3c1a02dd5230252018400b805b04ae017cadd8c790c9a114c604405b8252018400b800900b6008cb2c8b9f25f21f1c57d8df080b71dcc094801700c2017cadd805b17c22a843e3864d019a22c435e8fcb2c89017e12a8c7880b7018400b8009004745ec63c4017a15e548c03080171e0e00242339494802f005c0178c8714aa34840118f3b0d86067c32180ce804700648638019002e53bc00b802f190e3a5400c802304a6321c52b8a55196234844c9911109d2066c3d0878b1262255c07d9546804729546908d350c8655ba00ccba900c1005e8579523002e018408880090032016c3b980092932295c6b680230c86036a011c773005e526452b8d6d100a2954690891307fa1814085805f05be031c5e48baf2222008a02fc02f0ee6017c8de8e5500462f2200cc0610012006402dd6cb1e0d006600b802f190e295c4898a551a42002400c8c7d05be031cb754019990e295469086c31bf25baa00bc01700c22ea4a384017801204f409d8061190e29546908019002e2ea486340198012115c17590ab249a446c2a9842908f6006469a8140802f018409d83fd0222051400b8c8714aa34848888643190e295c3b98d6d100a016a0a2cc8714ae1dcc6b6880507fa04448de86431752016e5c48ba50047321c52a8d2109d232c452e895f147e295c6b687730012133444b834519fa080c1dd877f1d5a05ac4cc844d058e2bc402d826f10f23ff42ad8022827b00bc3fc8f068277018400486431752286a079c22501e504a60308ba91e0d04762f986872259042e6438a551a42295c4898b931bf24afc8ea91110d8619340d0401785be005a07dcfed25523e5c1a6849313b5033e0678c1e81e7042c17e814f0025005e00484571156005c1d382cf0f761cac88e40f18bfa215206dc0db1831033e60c8777019d03a65e5810d1761036e60e8ba514365182067cc1d2ade44fa063cdf9257e1af415240c184620a7c0f240a78d82083204fccad0bd101d638487070442039403a838f044a12d4a0b40759152033a004c00901ee0024783405fa9e62eba01ec6d30b6e19a201bc4db24a2135a00fc1e104690036157814a80130024382805f020600dc464811500e6007c06a811f0042046c01e8b03085e003405a8769102e377c51d89931226027c9a08f370f5e01d42b68569052e0a4c14c81c70d1a04dc0608170807b00dc039805f0236008408180091192045400f80d502420ff400680b50ed2205c1c18ddf147a28ec489899d0f5e3aac19e82bb005e046401e83450462435406d89e0806f0024382805f15fe007c06a811f0042046c01b8b03068e120c00680011cae3fc4aae8a7b136e04b42b2866705be005201bc05f0206007c06a811f001200341b780370e0e00bc1da838d018500de02f8aff0012047400680010042046c05a81030ffa00dcac88a7912261eb41b7801f01aa1c1c38480a1014e0e3403040a795fe564454088fd14f6261c4be811f0242057408c91cf166e0d14118915d15f900de01b800880c7258c34f405f801231e4ba0806080a70b7c4ce8060807f0d2451a403785be2aba006c70300130024464800d006e021402980b5003e002418a811f00be2c0c217834700e60484037811500c60ecc1da81230186056407581ed0bf227844dc89b71292286451d89d7132a332c234809f15aa00fc23f8129104608bc0a3853b2006242201fc5f913c2286401f40758242008408d8817018d018e01b811500a601bc006801f00120c5408f805f16060214039807500c6018204fc13b2fed01d605a842f068e048407581ed0bf227844dc8949135628644eb8ccb202e01d42348ad5007f239401f87db15e21aec3bf8b172e9500fe4dc89d713c228ec50c89c70b6221e418d89cb0b1619a2006c03700a602d400f8009062a047c02f8b03010a01cc302802f023223240378115014e00340758711007e26146f180e90c5a549c295403f960611f42178347024235b46b8899313c22b541b1814703fa00fa006c0b502322c0c1a3809f08fa10bc09085f92402074c26389e1001a2cbc4d489790462286407980f1166e0d9439f80cb123e2c5a053c11b0042047c23e8085016a10bc1a3812100de04540fb809f102e08c405389ab143228ec80b84d5166e16c480189ca814f264c4898fc713c24d0407d4053803e002402980a7005d014e00488c9006e002408a8053014f433c021407588fe4082029c037003e002418a811f00be2c0c02989ab202e10bc039811908fa135459b870b062e0c74581811908fa10bc04281210042046c03a897f12f2332c5148991018e051c40d886b027a0a8c3d04075960610bc1a3836501761854956861680a7007c0048315006e047c02f8b03085e0d1c0428d6d1ae2264c4ec891306c608140fe8053219e2324385807301d617e40f68469022a021408f81210042046c03a817f014d01d603a881d018d029e08d84690242029c09e952d19ee05f2053c11b004204840db8afd0546206c1a8867080a7007c0048315006e)) (q (ReplayFast.packedGroup 6 0x18148998d8d2f8e3c642f586f50e5e017439b869f0d963c444908957138a25ac4ea88b51dbe0a7c0ca8c790c3a007c04f80db0ac208d475184f90149036e2ff868b0ae219b204fc88b0776027caf2401f80be1d8444880d114ae35b46d88a6902e2001c8998a551a42297450e8d8d2f8e3c642f586cb1e2222d463c861d08f61bd44e28957099a278401f84ef01ea036c129801f1d4614c429a92cb271a03b409495f91d29036e02f88b508f6036c086812980a20134a39410d81da3fa442740f58d1613da06dce951f76589a067c3d50e222b4204fc203044e423c90384f50fa900d6050800f0ec2224452b8d6d14d205c40688db114be281c52a8cb11a42297450e89d9099a218c02f8605176e44cc6c697c7019e222ca5f861d006a3e6434e8b9f1d02050c44e842d02c2059c04f805127f22e740cd87a10e8e036c4a689bd0ac2094c103872109ea06e206dcb9d11162dfc148822d070a13e40568602813f1a7436185ff0cda1c042b8864d013d033e5db800f0ec203444488a571ada36c452a8a6901421334a5f80351f321a745cf8143113a10b489680b380a210944c6872b044a022e1678246806b2edc3b0889114ae35b4534817114aa348452e8a1d0bd61b2c88a8b51173e51bc00491330ec217ac4c18f111a8e2e74342803501e601448ab400f8142034462c800f14ae39ea007c00f00be18140688bad18f22cf40038bdf0c3a1334431889114aa3484658808b05562f1c8bd96d8811729a43068abb2eb63c6439b89d9000e1aec519869f125e02cc2b0889114aa34844e68963122635b414d80cf13e61f3c7788b390172022c4ad40cf94d2183455d975b1e321cdc4ec80070d7628cc34f892f016615844aa86f51242033c11b889114aa32c469089a11252222c4f58911093a0e14056865101e902ce4488a551a421b0c125924b0c021a2c35a88370b76464405940cf911606041dd400f80be18140688bad18f22cf455d84cd10c6224452b8a69000e5d6c78c860d17be1bd40078b9113c22aec1a2803f178e13bc1ea84a315a1003e4488a5714d25d6c3068f190dea26fc35d897112aa29546908a5d12be35c46b6810d001d028600484cd10c6034402f8605176a315c63687611122295c52e8a551ada35c44898a1d1a4232c46c6925d01b631e430e812911164e440bb83fd019e05a45e7819b0e8e1db403d856113aa25ac14d817f0f4601440c3938d09ea180c05480ad19be5b74216847b28ba109c05082ad056a089412341878ec2224452a8d2114ba28746c6925d1962222c0cd876d145e1d1c4cd892314ae35b46b893910fd20164226836503031944af2417f801231b462f9511077a13e46df416987aa128c9b08d8124d6089473b40cf80121d844488a5714ba287452a8d2124ba3634ac881691e22033a0bbc00918ae1d844488a571ada35c4094888b2722297450e8a551a4249746c68cb113262f9c88a874700f624d44b58177179e57849548f97231634d4118826882ef002462b8761112229546908a5d143a363492e91150e8e295c094861d04a6244c431860506f605dc3d181690ac2068c2988c8d29b505a62ff816882ef002462b8d8d0f16255c3b689d518be5444ac88a831bb504a60048c570ec2224452b8f8113c22f9c1a28bcf07aa128c568939b04465134388951081b7002463680d118ae1d844488a5d143a2954690925d1b1a257c52b89d91ae235b45da8acb099a218c02f86051732574414582572976347c2c98ad9068a2f3c63c812901b605d6028972b009b0bbc02640db80122b2c266859315b20d2c44586c31a6a23d427980db15f103a607487d916c905c63f2889b05961c7a0b4c0091ae235b43b08acb0eda1e2c517803f13c24e4447981fd14b61c7a0a7c8f312e504a60048c5f18ae288c3e8908f1596257c50e83bd09e204a457c40db80122f9c2668acb0252036a0a5c22300cd006e1a2801b1b31051e004802c828b00240a240d180be025e387870d00c2034404b956b0c29051652b8a5513c2282c1a2839e827b066424f413b8fbe1a4471f4139844602b4931410f8012043a067c0cf179d04a60048acb099a0d1401f8bcf12e645ec5bd80451ea20b24701410b83fa0d7453a89e081f700247de40db95b2164c390400f840640c419282670472003c0018f510785033e8bd94da818f32743d782c11305026e02a897680ff081471e40758012044a02fcf0701ed00ee1ea803a809745ec061403b8076012c1228259095a500202dc3651b0e228202ac009068e0b5a01dc3390f1e3442011c5ff0c0221544008afd014e05f200ccd0300fe323408083d708063eea00bc05506661c72004c0430012235c00488cb00b6005c57f801916a6046c01081150012017c38180b50046038c01d917b02062c0c14e819300e900ee00b803a80eb1da404d8ddf147a28ec51c901d136e244c69085f71fc244541c54023802e016c00c8703016a2bfc08d8021022a040c0c982df0045017e00b80f7002e046402d8aff00322d4c08d8021022a0024266810300be02d43b481931bbe0b7c51c8d210271017e381805b802e04540428aff00322d4c08d805b01c65f44081405b802e2bfc00c811b002e021408a8103033a397435e86c30315014e6c7826a8033006407b80178012232c00b402380ea070200bcfc9002e008c2378f068047) (ReplayFast.packedGroup 6 0x1fc38f871d03fa00fc0168034807f00240848eeb14ce26d4090858b0a22516c0be8601032a06aa01ac0090212048437a86bb11e61e8478880f4804b002457f86c307fa1e8c431861d099a042409087e3004a29b45338a7114e6382c6908a071b1a497445a8029005b00b43bf8b0713de03fc00486c302121a2c0d88701038a1952016c0090212112434581bb02663c4448b8119018a012a014c6c31a4222d44da87e30fca1a2c02e801713aa1e84788819501b613da012c00902121f8c3f2868b07fa1e8c57f873d10c6048478c889d002e10b400f80ff0232128c8bd93f91dba108c0b982ad29fe09341cd80238e22041200fc737126a1bd4361801f140a286453c8d8d24ba22d404791670f41007e4df8d6d003e3f1c4f0851b1aba23ca00fc9d91ada01041ae8e1f0e41006e09480510e560ae4045400f80120354084812116060d1c0038437143229e46c6925d222a1e2c03d87a1124225ac007801b113606145888a6d14ce41d44db89912c06057caf2401b886e0d1c3f280171e321a74533984b1b1626440af8cd6801f002408480d5160610dc090800f002e226c0c28b1114da02fc102892d0545005e3f28674801f10dc1a3869d018a612a001c0032a45002e028812903fe0052001c00901a2002c039800318ae1a2c52c8c53003a03b459e8e3e80070024007802d001e008c068800b062a017c63c80090c0a01cc00f87a30ec2224452b8d6d18ca2b546d889931ae2005c02c801b17ce0d1c6da89e11f8e000c098401f80121d844488a571ada319456a8db114ba28fc48989d929a209e462f82e91be21934051401b801201cc34680590ec2224452b8d6d15aa297c5038a5d143a27646b887a3003e2f3c1a28151003627847e381fd0c0223cc42a89d1014e009466f816102ce05f47f58700804b1a3402c816502be1c0403c817c802f002426687611122295c6b68c6515aa36c452e8a1d147e01cc30280170f4600941a389e10c0200d42f287db05d200a201ac7611122295c1a38fc713c235b456a89930dea04c44df81fd03721c8200bc00918ca1d846d88a1d147e534497d82e91fd2005c10f402580122f9c2668d6d15aa1d8403987a3003e2f3c1a2815113c2180401285e50fb600a67f482a32f3221e2012c3450dea1cbc479896b03fa030200fc761003e139c25b8d8080471d84007889114ae35b46d8800b00e6021c3d1831500e61d844488a5714d2391c6b68171000e29546588a5d143a1a2c05293d32c26227437a872f0c7210b44b58c2f003e03a45e5888b11e607f41188ee30702079417c829e803f26cc40a885111de1d02007c009001600744318761062a01cc4488a5714ba29846b68d71143a23f46d8808718be051442d888b001e2ff400f843f038e0ca41b184dd040607f40a78322803f00240398761112200740a285f91116295c6b68c5f10b6298447e8a5d143a244c4ec8d7114aa218c00f8be700722f3c05b87d10dea23cc0fe82311dc61e9c48c401f8ec210bc648832903fa008c47993410fa21bd2007c8d10017002408980d12e3a0024007805f0c0a1d844488a571ada29a46d8800b18da2edc5ff80071e3202946b7826317d21a143458051002a0bf415a82cf003e089400986ef0366526c1ca401f8012295c636800717d211048ab82ad17a210ac23d8880801700243b0889114aa348452e8a1d14ae29a46b6800b176a2e840b881d5038617aa005c00910c6007c5fe8025001631e2012c761112229546908a5d143a49746c681d50efe25bc3d089e30f16298447e8a571ae235b402b8059087e071c93282031446423c1b187e9007e13c46f3400b8ec2224452a8d2114ba287492e8d8d03aa1e8448f8a6111fa295c6b88d6d0c0a002c10293912332499c1a589ff24a5002e3b0889114aa348452e8a1d24ba36340ea87a1123e295c6b886050ca2009400580cb233d00960048b7b0c3a1d844488a551a42297450e925d1b1a1e8448f878b1962297c52b8605004a222caf283bb005212244598a9d2db900a60048bcf1eea068a012c0090d7635b44f08345069600fc5e782a3005232342c785311271007e63c80250c0a007a012c7611122295c5348f18803f00243b0889114ae29a46b68171226601744ea872f12d61bd44908a551962348452e8a1d0bd633f434f800724ba36344ec8d710d9607545a888b51dbe2fdc5e98bbb102a11ec0ca829f0e26007c04f80db170a0144012842521b208ac079401f8012001c5e98bbb13c203d401f805109de285c0b1400f81a2017c050800f006a007c4f687611122295c0038be91ada36c452a8cb114ba28744af810d02d205dc5cd817f17a2128c0678a8b18c2088c416944c82ff3c4c11981ee82ef080c8d1416980121d844488a5713c235b453481711e32029402e89d50e5e28dc4d2896b0dea26fc34f800714ba2874489860502d23cf46308f330e3e3bac27a851b03fa0c9c82a41698ec2224452b89e10c3a24845f48a551962297450e8d711ada218c30287a3053e027c5cd80cf17a205a423d872b07025b742d68231015a20e478087d682d31d842668169093e0e0411888f3025105a63d189c510c601dc41c87130e7e13e40da853e819f128c067410d868a2f44328917b16f902963f1869b1c7d007e3b0889114ae001c6b68a6902e236c452a8d2114ba28744ec8d7100be))) (q (q (ReplayFast.packedGroup 6 0x7e9c3869e8037128c17840118946108a007c7d927a629b4496871f14ce26d45378a3f0d1602046ef8ddd05da0042005c00f033a003c0a38003007e021406a800f022a1f64005807327a629b403f8a6f147e24b45338121099a006c08d809b1caa2ce430085ff03fa1f544b781031bbe377440e83208037000c02f808501aa002c00781150036010c05a87a3099a00fc04281150fb201cc9e98a6d00fe22b48678119068a040c96993d314de28fc3ec8ddd1bbe0bb42f38a71140e299c4da8a6d130e24b4345832112de25d44a9899f1462250c1fd883b070201dc2d985af093e193c3368701026e072a00dc03f0fb201cc9e98a6d00fe299c4da8a6f145228fc49681210c0a0ba46ad8e7103fa006c08d82a7129d006e039803f0d161f649e98a6d125a29bc51f8a67136a13341748d5b1ce2288c70585b10f46040c008c5e70056143c013400f800600fc00580730d160354042812100be1814431801d004201540a192fd14e618042ff88fd11a2047c0ab91371b16080c10281fd11e61f544b9891d01924992005c10f001e06740078003002203ac0f68aff01aa021401f812100be181400d873d000a2c0c018800b0236007c53d8a79125a25f4534891300961834bad8f19085a017439b869f1382248c0858723004a04641a289e1006a0d9a012c08500be181401d84a30246108c3be828f1c3e1eca00fc00300be00fc57f801103da03ac06a800f00361cf40028b030062002c08d80850242181435a88b1105e007c536897d004a04641a286d7136e027c3c585fb0bfa24743eb81fd233e0d8c22480358c765792012c0850076019a00fcaff03da017c01f80eb0e7a001458180310016046c45a847b010a3a04775868501f9006e04282950169003e03a8003002203ac0f68aff01aa021401f812100be003c39e8005160600c4005811b003629b4533892d1a422ce476686b5116207f4091882f007604641a286d712ee1e842fd80f08037021406a803f00be03ac39e80310016046ca16812100965d6c78c869f003629ec53c892d02162ce200dc03f010a5d6c06a805f01d61cf4018800b023650b40908f190d3e2734775804b085a22d4458808b08f61a3c08c818900764fe4070812308460394766828f09de283467480b88017218c3d1800b14ce348445a847b02521a2c2fc8078800b2bfc06a803f000a095c01d8118801f035401f81210c0a02d400783fd0036007c08d80012fd229e45348034803f0ff4266800b14ce348445a847b02521a2c2fc92fd068a13da005c8991dd61a14005401b87fa133401f81210042007c5338d21116a11ec00d81290d3a17e452484f6803f00fc3f187e50f9e00841fe81211e321a7c4b1801f02320d140d2829f004a29ec53c89b714ea07f40c14025a5121b5c3bf401f9e32005c3f187e507fa218c30281750d1618dc00f889c80371f3c1fe8863099a04a431b801a801f035401f8b03001e1f3c4148024802301d400180850022016c033c1550245016e001805f010a004414a80b515fe1d74018808316061c2c08d80d5007e00ec08c83450206016c3458eeb26464bf49e68a6d106220bc30085ff130a29e4496819b035607f42ae872280b7040c1a2803f024201ec5368a6714e224b44be8987136e34840cd808700b6023c223910880b700fc224869d1e1a016c6c580c3017607cc1f6806705f63504121823f27bd023e047869f0d92027a043c69b0a2a1784391893b03e607f427d8086813f241c3bf84991165023e45a88b108f6241c386870f0d3e03942c3947280f70d1430e803f02421814306975b1d023c64342869f00f6022c53d8a79125a25f44db872306ce02a4128894681173c4434788b111661b241b5408380060354042803f000e26149418a6d12fa340454f81f3024600ec08c814b255100c6293803e805301dc0df808f0e01006e00b86c30d161f8c3f292890d6a023c01487a11406460438040118c3a000c57f808500be006c05a80310042046c008800301aa021401f812100be020c5368a67125a261c6908ecd16721c7409181f303fa00ec08c8345033625dc27a80870d864c8c30086b5105e06aa043c78f0c3a1814521813900cd020e001808501aa00fca1681212eb63a0478c8eeb0e5e0174342897513aa01ec59c8a0d142a24b46908ce912c2040c0418119068a2bac4bb88b119da1b2427d856e8107218c2668003007645ec0918083018501ee0f9820302461e3c0338243047e0894386838e8023000c57f80d5010a00fc090805f0c0a2c0c0c28347086e4a0c5888a6d03fa24b44db82570e3a02a427a803b0022251484f811880f326d448281950cd500c6001805f010a006c38580b480130024018406d80120c1202cc00904510126004804880af00240364039801200e2025c00903c50106004814c807f0024084401b80122bfc06a810902421cf400d802102360004a168025006a29b45378a67125a382c5148d211de21c7c67687af24ba056c4584035a64650b4bad8e811e321a1439786bb12d600b435e86c90d960c043d085652aba33b417a9753144d00b676f93b314f24354b264025868e001c21b817b14a2286453c8b111b1a376c92e911503fa37ba00dc00915fe218c30e84cd01aa042430287a3001e0ff400d86c3004a4f347759323140a29e45368a6714e620cc41a88b5125a) (ReplayFast.packedGroup 6 0x464581808501520bbc159801500160094096842d141a26447604019809e5a3400c804f806a2bfc027810300c200d4042809b000e02b403d80eb043a1c4c069404f811e02a4177803b009e09fc1128041056e0c0204fc035024100fe01a803e80ef01dc3ca80dd159e2034045809e80d7035405b806b0c31031e23d8d7c817707e44798976814f033405380a8813301fc06b924d018d013600b87a0806301340288099131a10a407982a90061003603f80bb094e0032008c07f0022493405f40d1894a0ab406540a785de0342051ca69113605bc6b6871f02e2164405387370ac207744f040938146033406c80ce80f305cc049406b85de0b8c04f807900d5031e3898140800b0014063400386da000a06ec2130005035e06b8002815702ac00140dba3fe000a004c00900050366138800281ab0cac00140d18c46000a067c9d3000503360b680028197446c00140c9866e000a062c0e7000503060028356817f527c00140bb8aa6000a05ccc9f000502de16d800281670c1c00140b1820e000a056d37f000502a69798002814f001414340a5800a260a051d71100050286b658002813f14b4001409d9902000a04dd495000502668f88002812b119400140939236000a048cd890005023e1e680028117037c0014089800a0f2a043c3730005020e1ba800280ff1144001407b88c6000a03cc21b000501de10c800280cf0f840014065879e000a019c00301ba041c67291f1009a0bbc30c80330a42039202ec00307c611440398d3b0952446c926809d06f213b406c81cd0111016e001845101650166049800280ab4114645404f80064bcc17780b10c45011e001802b23fe32041779204807700ec001404180064c2413e403ba3fe32042d292f2806b3c1c0018035007601ca01ac035021d00ee01d8061001231e201acf07006a00ee783806101de000a017c003079a00ba01ac02b00c100be7ac8c4f05de0b4a015c00307c62192012c00305de0acc0f4839106e9002e00183e10155001e00180cd26fd00161ac8003800a051c00180070086002c867802e800700d4001803f005601cc05a80050016045406a808500de1f649e98af30292299c1ad8a3b004a03ac2fc8976804b000c06a8085000a0454039803f016a2bcc101812303e61f64037800b005e0e740128103008e0262015c003016a001401d80408017002c381802a808f0c446ee4035800602d400280348057000c01f8005001602d40158114807700140018035822a00fc015c705075e046a001c003004f1c0c068400380c203ec013802b000e01cc0f880030d1600d401d8b910f0238fc3e4870518a100ee0028027005607c43b78a55196229744af8a571ae213340888007062a01cc34580350742351c21b84491c7e1f8409d88ad0c9a2ef41a28d0d0e5e1bd44d28903008e2e1c1169595041604f41c2402b804e001c01583d7007245ec94d874b0e260932015c027000e001418a80730d162bec015402781f6001c013803500e61a2c0178003000a174471f87c90e0a099201ac005215d00ae32685d117aa10dc6a34027800e31e4012c4af28124672003c075000b009439e8007005e00141278059023e055c0a980d507660ed441e884527de048c09f80c300422bfca00825508f607b4961400591a2009c57f8007004a00bc01d825d01aa0ee4061837b073a049c0028b0327364f0412480f8804f0094003802f00762bec18a4025800e00bc0128315004e093c09a811f02460ed406181030c6e0564075402791a20096021802501aa001c017805f00c20e747e58c8d0b9e009c18181b31f71009e7e58c8d0b9e0dec57f8111024e00fc1ce8225004e04d408f812326c215343098b030d0a4c1a013c10122f6013c581402580c2001c127802f073a0242003c00b0e0600ac01f802702ae001c00e8021062a0154039802501d617e44bb8a67113500960308007003a00ac08d803f004e055c010831500aa01cc005830f226e1a2c07180bb0c2a185c292852300da0e34032950702f2203c012402b98f20184783800b012a148cb42402791a2001a012c03f1142299c4c88a6f14522c0c08c8121016a4d040e982170c0217fc4858855003f0a6420b86670f65006e534891311321eb434282a4800f002c381800701ee3c1c003c10f004a002c06a800704ae2bfc0388123016a0354090803f02061dc4013811b0042000400d8a7b14f2382c53489130e824e1c00f95330f5d006e581803f2646187406a81210016181401a802b0231001e0878253016a2bfc090803f0e2e218c00383fd003603ac0f687050236008400097e914f629e47058a6912263c641e39387003e1ebc35d8963144243540168d690a721e1a00dc00707fa02d4090803f0c0a187400d81190e0a0d1408d802100024c8c01a8a7b14f2261c4db8a6912263c641e39387003e1ebc3d6805d12c613ec86a8945015a0e1201ad323068a4a24788918b013e12643a3801f14da29bc4be89b7145215843d7812b057e111c1b1401f9e320f1c00f400780862c0c01f800714f2445405a9289086e0d84302861d0e0a046c01080011dbe56448c5928302f611ec24a8a6d0232049c3b6897d136e467484984ef128900c6171806a805745ec251870904221c1c110838f0a8245fc7728224804f1c14005402598f2002c01285232d0a0182012c1d10015)) (q (ReplayFast.packedGroup 6 0x4641d080730c3a1a2c17b80810016038a004c705000200d405a808500de094c002803f000600d43ec87a300e613349e98a6d14de382c51f85b1001e040a003c7050006000401a803f013e0014039868b01220dec05a808500de2bcc3ec93d314ce02044da8007024608040fc800901d6015c2fc8da10b1613cc97e8909015e0302004c03502020e0a003c005012212bc047926b0046010a002c00100e9000e00080350229000601a80f700021c0c04b8001806a01c401a80f7006a00fc000800700e61a2c002811f003a008405a80090186000c006811900222c0c03b8123024a02dc1168083010e07cc216810311421dc4022805314d9004601f97b3113d003601a803f013e001408f81c9000e000c00080730d1602d400e811b004200e40648b030246227c2188a6f14ce29cc5148991136a23f49a090b1062629dc0c8878b06320034445801f11e5003604f8035001a00442b68b0f026e245c20b80bd04750046337840d0f65003601a835506a6102c0d5856d0cdd001e01a80f7007e00d40008073003a046c01080b50d162264536892d010a001c09187651de2002e285809d00c1001e002805900c100164688001807e00d40028aff001600840009322800b001cb46800500d600340874007821e00d40038aff001a01fc02d811b0042000401a803f01c61a5c92a80190791003601a800715fe02d4581800b023600840008035013e00fc071869724aa0f245378a67145234843d792890532102447485f525f9002e3828004800f00d4002802b018600d401f8005005e2bfc05a80070e0a046c010800100160f2444c847b14de032c5149314801700fc04f83fd099a1a1434e869b001629e4534891311361ebc16080a480173b7c35e808c800f00fc01a8005018a048c08c83ad016a08b42668aff10c62c0c0d684931ed238444c28989130e20cc41a8a691326257c53d90bd222a2544081877104d900160218035007e001408f8085000e1a2c0068afe800f00fc01a80070186001408f801102460efc0428aff016a2c94b9b876500160ff40248035007e027c05a8aff023600840008013091a06f436583c902de00b434d8062802700d401f8aff0002008408d80b5010a004c0a1802514da29bc364892d14521e8477887ad139e449a009c03f013e1a7434d872f0d7625ac3d086c90059004601a803f000a047c0428aff002200d41298005023e001c06181c910c6004c03e815d009200d401f809f15fe02d408d802100025d9c8c583c902de110c53c8a810d361cbc48988fd12ea1ebc26d82e7006d004e005800700ca4d841128d03006a00fc00580b5010a2bfc018811b00420004081801b0ec6286453c8ddb0c3e22ca003c03f006a001408f808515fe001c008c68b001b1b0c0248024800f00fc01a800b000a047c0428aff016a0034091800701c6012434b8001004a491435e8fcb0231001e01a8123016a001c018811900024912006c035007e002c002811f15fe00340ae805901c6012434b802100020f22006c035006603da005c035000a047c5818049006a00fc57f802100024c4a002c03f013e00d400284cd010a2bfc05a88630d161b0c012800b07fa01fc00680e30be6190408e89e914ce280c92a975b22c61f94052816702d60584681968d0e02183c83c917b0e32276408c81a514f23c440d8400d806a1b0c04280a10022046404981230eca04bc40a949d001a3c7c3f8808b0e26033a006c09300fe034438880ab01660034926801305861f0a005c05f006a2c0c57f8005016a218c0058123002e04640d680150186027406d80950b4a01b200bc035007e048c5818aff0d861a2c05a80170186001c05880eb085a17e468c8a6d14ce26dc69089b5039e35f200bc035007e027c042876516061b0c3458029264622c471d87e50fc629ec53c842d087624b470589d9017e1bd4aa18b5d0e7e07cc479803d211e154400b4029806a00fc58186c30d1620cc41a80290c9e005a014c035007e027c41a8833010a1d94361868b1dd64f345368a6714f224b44da9115116a1c7c0e780bb0f15005e01a803f013e02143f287e3002e29e453f8a69140e3e64014804c802f00fc04f87e30fca445445a81b10542239c53881c50df1002e01f809f006a2c0c04280050d162bfc3618025099a02d4129800b023206b40d484931b0a18042ff8a7b14f2261c53493cd2eb63e6421c80170d3e263c3ea82311ed20e2408b80888017002c0214025806a00fc57f811b00024c2a005c0a90fde01a40338339007609fc02088410aea1f0c8d88054800b00d401f8aff001600140718697004a29e43198a6901d6016c0a14025806a01fc012805100b602e406380ea804b00d401f80b502360084000814323160066537847b14524f92002c035001613340428aff016a004408c801902461d9404c811b1cde382c53d8035013e00fc0428a6d2eb6289c08d80210002050c025869d00090066053800a8023028403f84a327f201e4008400b80be00d400c81ad02322c0c57f80b50016048c00a80470185005601a803f013e02143b281a5045a124c1d68dd71c2226144c388331ada29a453d90b92eb63e6488a8b26801700640218035007e027c129860515fe2c0c08c8493016a021430e81030ec6002c08d80210002462c1e480a314f1002e01a80b5010a040c3b1803500ce) (q (ReplayFast.packedGroup 1 0x1408d83af016900163828035000a02d40038009010a002c001803f006a000407580850fb201cc345863b032e030c02e81ac801700d401f8003013e) (ReplayFast.packedGroup 0 0x270002051c01f8003006a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476769 : (runProg 6 (evenMask 217) (s2476769,get4 s2476769 0) p2476769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h100 h105 h112 h113 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476769 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3756,Z858,Z858⟩,⟨Z1430,(R Z4102 u100 100),Z1430,Z1430⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z303 71),(R u128 Z2896 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,Z3886,Z996,Z996⟩,Z1537,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z510,Z3351,Z510,Z510⟩,⟨(R u71 Z1146 71),Z3966,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1673 65),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3570,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1344 u59 59),Z4033,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1900 u69 69),Z2665⟩⟩,⟨⟨⟨Z35,Z2812,Z35,Z35⟩,⟨Z896,Z3794,Z896,Z896⟩,⟨Z1468,Z4120,Z1468,Z1468⟩,(R u44 Z2179 44)⟩,⟨⟨Z368,(R (R Z3183 u58 58) u61 61),Z368,Z368⟩,⟨Z1032,Z3911,Z1032,Z1032⟩,Z1560,Z2348⟩,⟨⟨Z574,Z3415,Z574,Z574⟩,⟨Z1184,Z3982,Z1184,Z1184⟩,Z1724,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3608,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1377,Z4050,Z1377,Z1377⟩,(R u70 Z1944 70),(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3830,Z929,Z929⟩,⟨Z1494,Z4138,Z1494,Z1494⟩,(R u48 (R u44 Z2234 44) 48)⟩,⟨⟨Z427,(R u128 Z3247 128),Z427,Z427⟩,⟨(R u6 Z1065 6),Z3930,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1579,(R u48 Z2384 48)⟩,⟨⟨(R Z602 u5 5),Z3472,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1214,Z3998,Z1214,Z1214⟩,Z1769,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u48 Z749 48),Z3641,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1393,Z4067,Z1393,Z1393⟩,(R u7 Z1978 7),(R u113 Z2745 113)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2857,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,Z3864,Z964,Z964⟩,⟨Z1517,Z4161,Z1517,Z1517⟩,Z2285⟩,⟨⟨Z468,(R u128 (R Z3315 u112 112) 128),Z468,Z468⟩,⟨(R u70 Z1103 70),Z3947,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u128 Z1620 128),Z2424⟩,⟨⟨(R u6 Z641 6),Z3515,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1283,Z4016,Z1283,Z1283⟩,(R u44 Z1819 44),Z2649⟩,⟨⟨(R u1 Z806 1),Z3697,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1412,Z4085,Z1412,Z1412⟩,(R u48 Z2022 48),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2797,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z868,Z3763,Z868,Z868⟩,⟨Z1439,(R Z4107 u100 100),Z1439,Z1439⟩,Z2124⟩,⟨⟨(R u71 Z311 71),Z2908,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z3899,Z1001,Z1001⟩,Z1541,(R u48 Z2331 48)⟩,⟨⟨Z521,Z3375,Z521,Z521⟩,⟨(R u71 Z1153 71),Z3970,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u113 (R u65 Z1685 65) 113),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z686,Z3577,Z686,Z686⟩,⟨(R Z1348 u59 59),Z4037,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1909 6),Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z3806,Z903,Z903⟩,⟨(R (R Z1479 u89 89) u125 125),Z4125,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z377 1),(R u128 Z3200 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,(R Z3915 u100 100),Z1039,Z1039⟩,Z1564,Z2362⟩,⟨⟨(R Z578 u108 108),Z3424,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1190,Z3986,Z1190,Z1190⟩,(R Z1742 u100 100),(R u113 Z2570 113)⟩,⟨⟨(R u71 Z723 71),Z3614,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1381,Z4054,Z1381,Z1381⟩,(R u70 Z1951 70),Z2710⟩⟩,⟨⟨⟨Z188,Z2839,Z188,Z188⟩,⟨Z939,Z3835,Z939,Z939⟩,⟨Z1500,Z4149,Z1500,Z1500⟩,(R u44 Z2238 44)⟩,⟨⟨Z440,(R u128 Z3292 128),Z440,Z440⟩,⟨(R u6 Z1073 6),Z3934,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1584,(R u48 Z2390 48)⟩,⟨⟨Z616,Z3481,Z616,Z616⟩,⟨(R u57 Z1225 57),Z4004,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1794 u100 100),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u48 Z758 48),Z3653,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1399,Z4072,Z1399,Z1399⟩,(R u71 Z1997 71),Z2755⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2865,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z974,Z3874,Z974,Z974⟩,⟨Z1522,Z4165,Z1522,Z1522⟩,(R Z2297 u61 61)⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨(R u7 Z1116 7),Z3951,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u128 Z1628 128),(R Z2430 u112 112)⟩,⟨⟨(R u6 Z648 6),Z3522,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1294 u58 58),(R Z4020 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1860,Z2653⟩,⟨⟨(R u65 Z824 65),Z3707,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1416,Z4089,Z1416,Z1416⟩,Z2034,Z2777⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2804,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3778,Z876,Z876⟩,⟨(R Z1450 u61 61),(R Z4111 u100 100),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1009,Z3903,Z1009,Z1009⟩,Z1546,Z2337⟩,⟨⟨Z527,Z3382,Z527,Z527⟩,⟨Z1163,Z3974,Z1163,Z1163⟩,Z1699,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u7 Z695 7),Z3589,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,Z4042,Z1365,Z1365⟩,(R u6 Z1923 6),Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2821,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3818,Z913,Z913⟩,⟨Z1485,Z4129,Z1485,Z1485⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z3919,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1569,Z2374⟩,⟨⟨Z583,Z3443,Z583,Z583⟩,⟨Z1196,Z3990,Z1196,Z1196⟩,Z1746,(R u113 Z2577 113)⟩,⟨⟨(R u71 Z730 71),Z3618,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1385,Z4059,Z1385,Z1385⟩,(R u7 Z1965 7),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2846,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z3841,Z950,Z950⟩,⟨Z1508,Z4153,Z1508,Z1508⟩,(R u48 (R u44 Z2242 44) 48)⟩,⟨⟨Z451,(R u128 Z3299 128),Z451,Z451⟩,⟨(R u70 Z1086 70),Z3938,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1592,Z2395⟩,⟨⟨Z625,Z3495,Z625,Z625⟩,⟨(R u57 Z1232 57),Z4008,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u44 Z1801 44),Z2626⟩,⟨⟨(R Z787 u112 112),Z3665,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1404,Z4076,Z1404,Z1404⟩,(R u71 Z2003 71),Z2759⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2881 u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3878,Z980,Z980⟩,Z1528,(R Z2302 u61 61)⟩,⟨⟨Z490,Z3325,Z490,Z490⟩,⟨(R u7 Z1124 7),(R Z3955 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1644 1),(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨Z656,Z3546,Z656,Z656⟩,⟨(R (R Z1317 u89 89) u122 122),Z4025,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1875 u5 5),Z2657⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3729,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,⟨Z1420,Z4093,Z1420,Z1420⟩,(R u57 Z2067 57),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3786,Z886,Z886⟩,⟨(R Z1454 u61 61),Z4116,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1022,Z3907,Z1022,Z1022⟩,Z1552,(R u48 Z2342 48)⟩,⟨⟨(R u44 Z543 44),Z3388,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1174,Z3978,Z1174,Z1174⟩,Z1710,Z2553⟩,⟨⟨(R u7 Z703 7),Z3598,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1373 u123 123),Z4046,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1935 70),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z3826,Z924,Z924⟩,⟨Z1490,Z4134,Z1490,Z1490⟩,(R u48 (R u44 Z2229 44) 48)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3236 u59 59) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1056 u69 69),Z3926,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1573,(R Z2379 u112 112)⟩,⟨⟨Z592,Z3456,Z592,Z592⟩,⟨Z1207,Z3994,Z1207,Z1207⟩,Z1754,Z2586⟩,⟨⟨Z742,Z3629,Z742,Z742⟩,⟨Z1389,Z4063,Z1389,Z1389⟩,(R u7 Z1973 7),(R u113 Z2733 113)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2853,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z3860,Z954,Z954⟩,⟨Z1512,Z4157,Z1512,Z1512⟩,Z2278⟩,⟨⟨Z459,(R u128 Z3308 128),Z459,Z459⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1611 u64 64),Z2419⟩,⟨⟨(R Z631 u69 69),Z3508,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1269,Z4012,Z1269,Z1269⟩,(R u44 Z1810 44),Z2639⟩,⟨⟨(R u1 Z795 1),Z3677,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1408,Z4080,Z1408,Z1408⟩,(R u48 Z2013 48),Z2764⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2885 u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3882,Z987,Z987⟩,Z1533,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z503,Z3333,Z503,Z503⟩,⟨(R u7 Z1130 7),Z3959,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1655 1),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R u70 Z668 70),Z3563,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1321 u122 122),Z4029,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1886,Z2661⟩,⟨⟨Z849,Z3737,Z849,Z849⟩,⟨Z1426,Z4098,Z1426,Z1426⟩,(R u57 Z2076 57),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3758,Z860,Z860⟩,⟨Z1433,(R Z4103 u100 100),Z1433,Z1433⟩,Z2086⟩,⟨⟨(R u71 Z308 71),(R u128 Z2900 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3895,Z998,Z998⟩,Z1538,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z513,Z3353,Z513,Z513⟩,⟨(R u71 Z1148 71),Z3967,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u113 (R u65 Z1676 65) 113),(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R u70 Z677 70),Z3572,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1345 u59 59),Z4034,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1901 u69 69),Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2813,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3801,Z898,Z898⟩,⟨(R (R Z1476 u89 89) u125 125),Z4121,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2181⟩,⟨⟨(R u1 Z370 1),(R (R Z3184 u58 58) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3912,Z1034,Z1034⟩,Z1561,Z2354⟩,⟨⟨(R Z575 u108 108),Z3417,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1186,Z3983,Z1186,Z1186⟩,Z1727,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3610,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1378,(R Z4051 u100 100),Z1378,Z1378⟩,(R u70 Z1946 70),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2836,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3831,Z931,Z931⟩,⟨Z1496,Z4139,Z1496,Z1496⟩,(R u48 (R u44 Z2235 44) 48)⟩,⟨⟨Z431,Z3257,Z431,Z431⟩,⟨(R u6 Z1067 6),Z3931,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1581,(R u48 Z2385 48)⟩,⟨⟨Z610,Z3473,Z610,Z610⟩,⟨Z1215,Z4001,Z1215,Z1215⟩,Z1783,(R Z2617 u49 49)⟩,⟨⟨Z751,Z3644,Z751,Z751⟩,⟨Z1394,Z4068,Z1394,Z1394⟩,(R u71 Z1988 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2859,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z966,Z3866,Z966,Z966⟩,⟨Z1518,Z4162,Z1518,Z1518⟩,Z2287⟩,⟨⟨Z469,(R u128 (R Z3316 u112 112) 128),Z469,Z469⟩,⟨Z1105,Z3948,Z1105,Z1105⟩,(R u128 Z1622 128),Z2425⟩,⟨⟨(R u6 Z642 6),Z3517,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1291 u58 58),Z4017,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1822,Z2650⟩,⟨⟨(R u1 Z809 1),Z3701,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1413,Z4086,Z1413,Z1413⟩,Z2023,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z870,Z3764,Z870,Z870⟩,⟨Z1440,(R Z4108 u100 100),Z1440,Z1440⟩,Z2126⟩,⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3900,Z1002,Z1002⟩,Z1543,(R u48 Z2332 48)⟩,⟨⟨Z522,Z3376,Z522,Z522⟩,⟨(R u71 Z1155 71),Z3971,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1693,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u7 Z688 7),Z3579,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1353,Z4038,Z1353,Z1353⟩,(R u6 Z1912 6),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2818,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3811,Z905,Z905⟩,⟨(R (R Z1480 u89 89) u125 125),Z4126,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z379 1),(R (R Z3209 u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,(R Z3916 u100 100),Z1041,Z1041⟩,Z1565,Z2363⟩,⟨⟨(R Z579 u108 108),Z3425,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1191,Z3987,Z1191,Z1191⟩,(R Z1743 u100 100),(R u113 Z2571 113)⟩,⟨⟨(R u71 Z726 71),Z3615,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1382,Z4056,Z1382,Z1382⟩,Z1952,Z2716⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2840,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z942,Z3837,Z942,Z942⟩,⟨Z1502,Z4150,Z1502,Z1502⟩,(R u44 Z2239 44)⟩,⟨⟨Z443,(R u128 Z3294 128),Z443,Z443⟩,⟨(R u6 Z1074 6),Z3935,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1585,(R u48 Z2392 48)⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,⟨(R u57 Z1226 57),Z4005,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1795 u100 100),(R u113 Z2621 113)⟩,⟨⟨Z760,Z3654,Z760,Z760⟩,⟨Z1401,Z4073,Z1401,Z1401⟩,(R u71 Z1999 71),Z2756⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z975,Z3875,Z975,Z975⟩,⟨Z1523,Z4166,Z1523,Z1523⟩,(R Z2299 u61 61)⟩,⟨⟨Z477,Z3320,Z477,Z477⟩,⟨(R u7 Z1118 7),Z3952,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u128 Z1629 128),(R Z2431 u112 112)⟩,⟨⟨(R u6 Z650 6),Z3524,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1295 u58 58),Z4021,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,Z2654⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3710,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,⟨Z1417,(R Z4090 u100 100),Z1417,Z1417⟩,(R (R Z2059 u100 100) u112 112),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3780,Z880,Z880⟩,⟨(R Z1451 u61 61),(R Z4112 u100 100),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3096 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3904,Z1013,Z1013⟩,Z1547,Z2339⟩,⟨⟨Z528,Z3384,Z528,Z528⟩,⟨Z1168,Z3975,Z1168,Z1168⟩,Z1701,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u7 Z697 7),Z3591,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4043,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1924 6),Z2684⟩⟩,⟨⟨⟨Z88,Z2823,Z88,Z88⟩,⟨Z916,Z3820,Z916,Z916⟩,⟨Z1486,Z4130,Z1486,Z1486⟩,(R u48 (R u44 Z2224 44) 48)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3920,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1570,(R Z2376 u112 112)⟩,⟨⟨Z584,Z3445,Z584,Z584⟩,⟨Z1200,(R Z3991 u100 100),Z1200,Z1200⟩,Z1747,Z2579⟩,⟨⟨(R u71 Z732 71),Z3619,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1386,Z4060,Z1386,Z1386⟩,(R u7 Z1967 7),(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2847,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3854,Z951,Z951⟩,⟨Z1509,Z4154,Z1509,Z1509⟩,(R u44 Z2243 44)⟩,⟨⟨Z453,(R u128 Z3301 128),Z453,Z453⟩,⟨(R u70 Z1089 70),Z3939,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1595,Z2396⟩,⟨⟨(R Z627 u69 69),Z3498,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1234 57),Z4009,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1803,(R u113 Z2632 113)⟩,⟨⟨(R Z789 u112 112),Z3668,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1405,Z4077,Z1405,Z1405⟩,(R u71 Z2004 71),Z2760⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2882,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,Z3879,Z981,Z981⟩,Z1529,Z2304⟩,⟨⟨Z493,Z3327,Z493,Z493⟩,⟨(R u7 Z1126 7),(R Z3956 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1647 1),(R u48 Z2437 48)⟩,⟨⟨(R u70 Z661 70),Z3547,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4026,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1880,Z2658⟩,⟨⟨Z845,Z3732,Z845,Z845⟩,⟨Z1421,Z4095,Z1421,Z1421⟩,(R u57 Z2070 57),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3787,Z889,Z889⟩,⟨Z1456,Z4117,Z1456,Z1456⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z3908,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1553,(R u48 Z2343 48)⟩,⟨⟨Z548,Z3390,Z548,Z548⟩,⟨Z1176,Z3979,Z1176,Z1176⟩,Z1715,Z2560⟩,⟨⟨(R u7 Z704 7),Z3602,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4047,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1938 70),(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2832,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3827,Z925,Z925⟩,⟨Z1491,Z4135,Z1491,Z1491⟩,(R u48 (R u44 Z2230 44) 48)⟩,⟨⟨Z421,(R (R Z3237 u59 59) u61 61),Z421,Z421⟩,⟨Z1057,Z3927,Z1057,Z1057⟩,Z1575,(R Z2381 u112 112)⟩,⟨⟨Z596,Z3458,Z596,Z596⟩,⟨Z1210,Z3995,Z1210,Z1210⟩,Z1760,(R Z2593 u122 122)⟩,⟨⟨(R u48 Z743 48),Z3632,(R u48 Z743 48),(R u48 Z743 48)⟩,⟨Z1390,Z4064,Z1390,Z1390⟩,(R u7 Z1974 7),Z2736⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2854,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z955,Z3861,Z955,Z955⟩,⟨Z1513,Z4158,Z1513,Z1513⟩,Z2280⟩,⟨⟨Z460,(R u128 (R Z3311 u112 112) 128),Z460,Z460⟩,⟨(R u70 Z1097 70),Z3944,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1612 u64 64),Z2420⟩,⟨⟨Z633,Z3509,Z633,Z633⟩,⟨Z1271,Z4013,Z1271,Z1271⟩,Z1812,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3689,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1409,Z4081,Z1409,Z1409⟩,(R u48 Z2016 48),Z2765⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z2887 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z3883,Z988,Z988⟩,Z1534,(R Z2324 u105 105)⟩,⟨⟨Z504,Z3335,Z504,Z504⟩,⟨(R u71 Z1139 71),Z3960,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1658 1),(R u48 Z2444 48)⟩,⟨⟨(R u70 Z670 70),Z3564,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1322,Z4030,Z1322,Z1322⟩,Z1889,Z2662⟩,⟨⟨Z850,Z3739,Z850,Z850⟩,⟨Z1427,Z4099,Z1427,Z1427⟩,(R u57 Z2078 57),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z863,Z3759,Z863,Z863⟩,⟨Z1434,(R Z4104 u100 100),Z1434,Z1434⟩,Z2117⟩,⟨⟨(R u71 Z309 71),(R u128 Z2902 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3896,Z999,Z999⟩,Z1539,Z2329⟩,⟨⟨Z516,Z3372,Z516,Z516⟩,⟨(R u71 Z1150 71),Z3968,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1679 65),(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨(R u70 Z679 70),Z3574,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1346 u59 59),Z4035,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1903 u69 69),Z2667⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2814,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z3803,Z900,Z900⟩,⟨(R (R Z1477 u89 89) u125 125),Z4122,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z373 1),(R u128 Z3198 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3913,Z1035,Z1035⟩,Z1562,Z2360⟩,⟨⟨(R Z576 u108 108),Z3418,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1187,Z3984,Z1187,Z1187⟩,Z1736,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3611,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1379,Z4052,Z1379,Z1379⟩,(R u70 Z1949 70),Z2703⟩⟩,⟨⟨⟨Z161,Z2837,Z161,Z161⟩,⟨Z933,Z3832,Z933,Z933⟩,⟨Z1497,Z4147,Z1497,Z1497⟩,(R u48 (R u44 Z2236 44) 48)⟩,⟨⟨Z433,(R (R Z3263 u123 123) u125 125),Z433,Z433⟩,⟨(R u6 Z1069 6),Z3932,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1582,(R u48 Z2386 48)⟩,⟨⟨Z612,Z3477,Z612,Z612⟩,⟨(R u57 Z1220 57),Z4002,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1786,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u48 Z752 48),Z3645,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1395,Z4070,Z1395,Z1395⟩,(R u71 Z1991 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2862,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z972,Z3868,Z972,Z972⟩,⟨Z1519,Z4163,Z1519,Z1519⟩,Z2289⟩,⟨⟨Z472,Z3317,Z472,Z472⟩,⟨Z1110,Z3949,Z1110,Z1110⟩,(R u128 Z1623 128),Z2427⟩,⟨⟨(R u6 Z644 6),Z3519,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1292 u58 58),Z4018,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1852,Z2651⟩,⟨⟨(R Z814 u49 49),Z3703,(R Z814 u49 49),(R Z814 u49 49)⟩,⟨Z1414,Z4087,Z1414,Z1414⟩,(R u48 Z2025 48),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3775,Z872,Z872⟩,⟨Z1442,(R Z4109 u100 100),Z1442,Z1442⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 Z313 71),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3901,Z1003,Z1003⟩,Z1544,(R u48 Z2333 48)⟩,⟨⟨Z525,Z3378,Z525,Z525⟩,⟨(R u71 Z1156 71),Z3972,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1694,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u7 Z691 7),Z3581,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1354,Z4039,Z1354,Z1354⟩,(R u6 Z1914 6),Z2678⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2819,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3816,Z907,Z907⟩,⟨Z1481,Z4127,Z1481,Z1481⟩,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z383 1),Z3211,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z3917,Z1045,Z1045⟩,Z1566,Z2365⟩,⟨⟨Z580,Z3434,Z580,Z580⟩,⟨Z1193,Z3988,Z1193,Z1193⟩,Z1744,(R u113 Z2573 113)⟩,⟨⟨(R u71 Z727 71),Z3616,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1383,Z4057,Z1383,Z1383⟩,Z1958,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2841,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z947,Z3839,Z947,Z947⟩,⟨Z1505,Z4151,Z1505,Z1505⟩,(R u48 (R u44 Z2240 44) 48)⟩,⟨⟨Z448,(R u128 Z3295 128),Z448,Z448⟩,⟨(R u6 Z1076 6),Z3936,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1587,Z2393⟩,⟨⟨Z619,Z3489,Z619,Z619⟩,⟨(R u57 Z1229 57),Z4006,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1796 u100 100),(R u113 Z2623 113)⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,⟨Z1402,Z4074,Z1402,Z1402⟩,(R u71 Z2000 71),Z2757⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2869,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z976,Z3876,Z976,Z976⟩,⟨Z1525,Z4167,Z1525,Z1525⟩,(R Z2300 u61 61)⟩,⟨⟨Z480,Z3321,Z480,Z480⟩,⟨(R u7 Z1120 7),Z3953,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1634,(R Z2432 u112 112)⟩,⟨⟨(R u6 Z651 6),Z3525,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1307,Z4022,Z1307,Z1307⟩,Z1869,Z2655⟩,⟨⟨(R u65 Z830 65),Z3719,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1418,Z4091,Z1418,Z1418⟩,(R (R Z2062 u100 100) u112 112),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3783,Z882,Z882⟩,⟨(R Z1452 u61 61),Z4113,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1017,Z3905,Z1017,Z1017⟩,Z1549,(R u48 Z2340 48)⟩,⟨⟨(R u44 Z531 44),Z3385,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1170,Z3976,Z1170,Z1170⟩,Z1705,(R u113 Z2537 113)⟩,⟨⟨(R u7 Z700 7),Z3593,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4044,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1925 6),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3823,Z919,Z919⟩,⟨Z1487,Z4131,Z1487,Z1487⟩,(R u44 Z2225 44)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3921,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1571,(R Z2377 u112 112)⟩,⟨⟨Z587,Z3446,Z587,Z587⟩,⟨Z1202,(R Z3992 u100 100),Z1202,Z1202⟩,Z1749,Z2580⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,⟨Z1387,Z4061,Z1387,Z1387⟩,(R u7 Z1968 7),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2849,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z3858,Z952,Z952⟩,⟨Z1510,Z4155,Z1510,Z1510⟩,(R u44 Z2247 44)⟩,⟨⟨Z454,(R u128 Z3303 128),Z454,Z454⟩,⟨(R u70 Z1091 70),Z3941,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1609 u64 64),Z2398⟩,⟨⟨(R Z628 u69 69),Z3500,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1235 57),Z4010,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u44 Z1804 44),(R u113 Z2633 113)⟩,⟨⟨(R Z791 u112 112),Z3670,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1406,(R Z4078 u100 100),Z1406,Z1406⟩,Z2005,Z2761⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2883 u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z3880,Z982,Z982⟩,Z1530,Z2306⟩,⟨⟨Z496,Z3328,Z496,Z496⟩,⟨(R u7 Z1127 7),Z3957,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1649 1),(R u48 Z2439 48)⟩,⟨⟨(R u70 Z664 70),Z3550,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4027,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1881,Z2659⟩,⟨⟨Z846,Z3733,Z846,Z846⟩,⟨Z1422,Z4096,Z1422,Z1422⟩,(R u57 Z2072 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2810,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3789,Z894,Z894⟩,⟨Z1457,Z4118,Z1457,Z1457⟩,Z2170⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z3909,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1555,(R u48 Z2345 48)⟩,⟨⟨Z554,Z3412,Z554,Z554⟩,⟨Z1178,Z3980,Z1178,Z1178⟩,Z1716,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u7 Z706 7),Z3603,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,Z4048,Z1375,Z1375⟩,(R u70 Z1940 70),(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z3828,Z926,Z926⟩,⟨Z1492,Z4136,Z1492,Z1492⟩,(R u44 Z2231 44)⟩,⟨⟨Z422,(R u128 Z3245 128),Z422,Z422⟩,⟨(R u6 Z1060 6),Z3928,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1576,Z2382⟩,⟨⟨Z599,Z3467,Z599,Z599⟩,⟨Z1212,Z3996,Z1212,Z1212⟩,Z1763,Z2594⟩,⟨⟨Z745,Z3633,Z745,Z745⟩,⟨Z1391,(R Z4065 u100 100),Z1391,Z1391⟩,(R u7 Z1976 7),(R u113 Z2738 113)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2855,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z956,Z3862,Z956,Z956⟩,⟨Z1514,Z4159,Z1514,Z1514⟩,Z2281⟩,⟨⟨Z463,(R u128 (R Z3313 u112 112) 128),Z463,Z463⟩,⟨(R u70 Z1100 70),Z3945,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1613 u64 64),Z2421⟩,⟨⟨(R u6 Z635 6),Z3510,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1274,Z4014,Z1274,Z1274⟩,(R u44 Z1813 44),Z2647⟩,⟨⟨(R u1 Z800 1),Z3690,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1410,Z4083,Z1410,Z1410⟩,Z2017,Z2766⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 Z2890 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z3884,Z992,Z992⟩,Z1535,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z506,Z3339,Z506,Z506⟩,⟨(R u71 Z1142 71),Z3961,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1661 u49 49),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u70 Z673 70),Z3566,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1327,Z4031,Z1327,Z1327⟩,Z1892,Z2663⟩,⟨⟨Z854,Z3741,Z854,Z854⟩,⟨Z1428,Z4100,Z1428,Z1428⟩,(R u57 Z2080 57),Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2796,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z3762,Z866,Z866⟩,⟨Z1436,(R Z4106 u100 100),Z1436,Z1436⟩,(R u44 Z2121 44)⟩,⟨⟨(R u71 Z310 71),(R u128 Z2903 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3897,Z1000,Z1000⟩,Z1540,(R u48 Z2330 48)⟩,⟨⟨Z519,Z3373,Z519,Z519⟩,⟨(R u71 Z1152 71),Z3969,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u113 (R u65 Z1682 65) 113),(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z682,Z3575,Z682,Z682⟩,⟨(R Z1347 u59 59),(R Z4036 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1905,Z2673⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2815,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3805,Z902,Z902⟩,⟨(R Z1478 u125 125),Z4123,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2214⟩,⟨⟨(R u1 Z376 1),(R u128 Z3199 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3914,Z1037,Z1037⟩,Z1563,Z2361⟩,⟨⟨(R Z577 u108 108),Z3422,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1189,Z3985,Z1189,Z1189⟩,(R Z1741 u100 100),(R u113 Z2568 113)⟩,⟨⟨(R u71 Z721 71),Z3613,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1380,Z4053,Z1380,Z1380⟩,(R u70 Z1950 70),Z2704⟩⟩,⟨⟨⟨Z163,Z2838,Z163,Z163⟩,⟨Z935,Z3833,Z935,Z935⟩,⟨Z1499,Z4148,Z1499,Z1499⟩,(R u44 Z2237 44)⟩,⟨⟨Z437,(R u128 Z3291 128),Z437,Z437⟩,⟨(R u6 Z1071 6),Z3933,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1583,(R u48 Z2388 48)⟩,⟨⟨Z613,Z3479,Z613,Z613⟩,⟨(R u57 Z1223 57),Z4003,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1789,(R Z2619 u59 59)⟩,⟨⟨(R u48 Z755 48),Z3651,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1398,Z4071,Z1398,Z1398⟩,(R u71 Z1993 71),Z2754⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2863,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z973,Z3873,Z973,Z973⟩,⟨Z1520,Z4164,Z1520,Z1520⟩,Z2294⟩,⟨⟨Z473,Z3318,Z473,Z473⟩,⟨(R u7 Z1113 7),Z3950,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u128 Z1626 128),(R Z2429 u112 112)⟩,⟨⟨(R u6 Z647 6),Z3521,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1293 u58 58),Z4019,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1858,Z2652⟩,⟨⟨(R u65 Z821 65),Z3706,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1415,Z4088,Z1415,Z1415⟩,(R u48 Z2028 48),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2802,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3776,Z873,Z873⟩,⟨Z1445,(R Z4110 u100 100),Z1445,Z1445⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3052,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3902,Z1004,Z1004⟩,Z1545,Z2335⟩,⟨⟨Z526,Z3380,Z526,Z526⟩,⟨Z1158,Z3973,Z1158,Z1158⟩,Z1696,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u7 Z694 7),Z3582,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,Z4041,Z1356,Z1356⟩,(R u6 Z1915 6),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2820,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3817,Z911,Z911⟩,⟨Z1482,Z4128,Z1482,Z1482⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u1 Z385 1),Z3231,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z3918,Z1048,Z1048⟩,Z1567,Z2372⟩,⟨⟨Z581,Z3441,Z581,Z581⟩,⟨Z1194,Z3989,Z1194,Z1194⟩,(R Z1745 u100 100),(R u113 Z2574 113)⟩,⟨⟨(R u71 Z729 71),Z3617,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1384,Z4058,Z1384,Z1384⟩,(R u7 Z1962 7),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2843,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z948,Z3840,Z948,Z948⟩,⟨Z1506,Z4152,Z1506,Z1506⟩,(R u48 (R u44 Z2241 44) 48)⟩,⟨⟨Z450,(R u128 Z3297 128),Z450,Z450⟩,⟨(R u6 Z1077 6),Z3937,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1589,Z2394⟩,⟨⟨Z622,Z3491,Z622,Z622⟩,⟨(R u57 Z1231 57),Z4007,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1800,(R u113 Z2624 113)⟩,⟨⟨Z777,Z3663,Z777,Z777⟩,⟨Z1403,Z4075,Z1403,Z1403⟩,(R u71 Z2002 71),Z2758⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2880 u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,Z3877,Z977,Z977⟩,Z1526,(R Z2301 u61 61)⟩,⟨⟨Z484,Z3323,Z484,Z484⟩,⟨(R u7 Z1122 7),Z3954,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1640,(R Z2433 u112 112)⟩,⟨⟨(R u6 Z653 6),Z3545,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1312,Z4023,Z1312,Z1312⟩,(R Z1874 u5 5),Z2656⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3725,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,⟨Z1419,Z4092,Z1419,Z1419⟩,(R (R Z2063 u100 100) u112 112),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2807,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3784,Z884,Z884⟩,⟨(R Z1453 u61 61),Z4114,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1019,Z3906,Z1019,Z1019⟩,Z1550,(R u48 Z2341 48)⟩,⟨⟨(R u44 Z537 44),Z3386,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1172,Z3977,Z1172,Z1172⟩,Z1707,Z2541⟩,⟨⟨(R u7 Z701 7),Z3596,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4045,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1926,Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3824,Z921,Z921⟩,⟨Z1488,Z4133,Z1488,Z1488⟩,(R u48 (R u44 Z2228 44) 48)⟩,⟨⟨(R u65 Z405 65),(R (R Z3235 u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3925,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1572,(R Z2378 u112 112)⟩,⟨⟨Z590,Z3452,Z590,Z590⟩,⟨Z1204,Z3993,Z1204,Z1204⟩,Z1752,Z2583⟩,⟨⟨Z739,Z3625,Z739,Z739⟩,⟨Z1388,Z4062,Z1388,Z1388⟩,(R u7 Z1971 7),(R u113 Z2732 113)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2850,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z953,Z3859,Z953,Z953⟩,⟨Z1511,Z4156,Z1511,Z1511⟩,Z2276⟩,⟨⟨Z457,(R u128 Z3305 128),Z457,Z457⟩,⟨(R u70 Z1093 70),Z3942,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1610 u64 64),Z2401⟩,⟨⟨(R Z630 u69 69),Z3501,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1237,Z4011,Z1237,Z1237⟩,(R u44 Z1807 44),(R u113 Z2636 113)⟩,⟨⟨Z792,Z3675,Z792,Z792⟩,⟨Z1407,Z4079,Z1407,Z1407⟩,Z2011,Z2762⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2884 u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3881,Z986,Z986⟩,Z1531,Z2317⟩,⟨⟨Z498,Z3331,Z498,Z498⟩,⟨(R u7 Z1129 7),Z3958,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1653 1),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨(R u70 Z667 70),Z3559,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4028,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1883,Z2660⟩,⟨⟨Z847,Z3735,Z847,Z847⟩,⟨Z1423,Z4097,Z1423,Z1423⟩,(R u57 Z2074 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2811,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3792,Z895,Z895⟩,⟨Z1462,Z4119,Z1462,Z1462⟩,(R u44 Z2175 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1028 u5 5),Z3910,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1558,Z2346⟩,⟨⟨Z556,Z3413,Z556,Z556⟩,⟨Z1181,Z3981,Z1181,Z1181⟩,Z1718,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z709,Z3606,Z709,Z709⟩,⟨Z1376,Z4049,Z1376,Z1376⟩,(R u70 Z1941 70),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2834,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z3829,Z928,Z928⟩,⟨Z1493,Z4137,Z1493,Z1493⟩,(R u44 Z2232 44)⟩,⟨⟨Z424,(R u128 Z3246 128),Z424,Z424⟩,⟨(R u6 Z1063 6),Z3929,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1578,(R u48 Z2383 48)⟩,⟨⟨(R Z601 u5 5),Z3470,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1213,Z3997,Z1213,Z1213⟩,Z1768,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u48 Z746 48),Z3635,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1392,Z4066,Z1392,Z1392⟩,(R u7 Z1977 7),(R u113 Z2739 113)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2856,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z3863,Z962,Z962⟩,⟨Z1516,Z4160,Z1516,Z1516⟩,Z2283⟩,⟨⟨Z466,(R u128 (R Z3314 u112 112) 128),Z466,Z466⟩,⟨(R u70 Z1102 70),Z3946,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u128 Z1617 128),Z2422⟩,⟨⟨(R u6 Z638 6),Z3512,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1280,Z4015,Z1280,Z1280⟩,(R u44 Z1816 44),Z2648⟩,⟨⟨(R u1 Z804 1),Z3696,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1411,Z4084,Z1411,Z1411⟩,(R u48 Z2019 48),Z2767⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 Z2893 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z993,Z3885,Z993,Z993⟩,Z1536,(R Z2326 u125 125)⟩,⟨⟨Z507,Z3341,Z507,Z507⟩,⟨(R u71 Z1144 71),Z3965,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1670 65),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R u70 Z674 70),Z3568,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1339,Z4032,Z1339,Z1339⟩,Z1895,Z2664⟩,⟨⟨Z856,Z3749,Z856,Z856⟩,⟨Z1429,Z4101,Z1429,Z1429⟩,(R u57 Z2081 57),Z2791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476769 ok2476769)
