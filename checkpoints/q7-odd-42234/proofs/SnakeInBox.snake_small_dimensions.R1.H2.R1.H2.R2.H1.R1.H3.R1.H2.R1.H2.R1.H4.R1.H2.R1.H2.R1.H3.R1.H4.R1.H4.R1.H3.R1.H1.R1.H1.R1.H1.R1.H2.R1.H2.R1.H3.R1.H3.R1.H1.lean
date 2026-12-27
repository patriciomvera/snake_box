import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2438653 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (lf 12685025453) (lf 118211393167559) (lf 1135037413930401964)) (node (lf 954848893111279762) (lf 252230719546621972) (lf 7449731143) (lf 1153058409375531192)) (node (lf 12684861589) (lf 105015911211163) (lf 119311307448473) (lf 3178773)) (node (lf 3154452519) (lf 140200686117023) (lf 6174670880) (lf 138548666662936))) (node (node (node (lf 630813) (lf 2031736) (lf 630813) (lf 630813)) (lf 7449600047) (lf 128107668906181) (lf 8523735087)) (node (lf 18143619768341) (lf 30789681332246) (lf 7583965261) (lf 8523726910)) (node (lf 14966595743) (lf 68723839311925) (lf 122060489179290) (lf 3309861)) (node (lf 101716705222823) (lf 141300197744801) (lf 8121098345) (lf 105565196386356))) (node (node (lf 1543675923) (lf 62126769446957) (lf 120410282221763) (lf 141303419363561)) (node (lf 7969822190145161576596) (lf 66524816023605) (lf 6107586579) (lf 141304224751857)) (node (lf 106113677910169) (lf 106115557138589) (lf 1826911) (lf 3211591)) (node (lf 58827831894059) (lf 5033746499) (lf 61030211084331) (lf 1523770))) (node (node (lf 29139004497941) (lf 1080961229026328744) (lf 7315497029) (lf 9445818463007429755056)) (node (lf 120409073868947) (lf 136902151184537) (lf 47834326425623) (lf 3350935)) (node (lf 93469629776035) (lf 4362592303) (lf 122610245099727) (lf 3342701)) (node (lf 1417261) (lf 117111747322053) (lf 68727060930667) (lf 116561655005256)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 117661570228418) (lf 69826572574827)) (node (lf 2080579607) (lf 103915996881045) (lf 16040730831) (lf 8389492796)) (node (lf 2214846487) (lf 104466155389082) (lf 1117012018962530456) (lf 3326229)) (node (lf 385063) (lf 1144019871287591070) (lf 7181459523) (lf 105564391079976))) (node (node (node (lf 1679517) (lf 136355146301546) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 128107668906121) (lf 140203907735759)) (node (lf 88520954929301) (lf 4362543157) (lf 132505178595529) (lf 17249067247)) (node (lf 12819095703) (lf 68723570810909) (lf 6241869853) (lf 3260715)) (node (lf 128104447402121) (lf 141300197728417) (lf 8121032745) (lf 119858847760436))) (node (node (lf 1812127763) (lf 11216124835161333678124) (lf 129206509461699) (lf 132507057856721)) (node (lf 1269787) (lf 35737953443865) (lf 50583239802948) (lf 1157564759124410608)) (node (lf 105563922088088) (lf 139100905971885) (lf 6376087583) (lf 3195211)) (node (lf 102816082665643) (lf 13624713411) (lf 495455339820105802) (lf 138550948364346))) (node (node (lf 10182836931263069331474) (lf 3959857203) (lf 15906480331) (lf 6577340466)) (node (lf 4093878299) (lf 1116994424494424216) (lf 47834259308566) (lf 3178765)) (node (lf 1315075283132653602) (lf 69823350956063) (lf 140202699612319) (lf 3219847)) (node (lf 7315234859) (lf 116561924391109) (lf 68727060930605) (lf 128656283091016)))) (node (node (node (node (lf 40134926082057) (lf 1785946) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 468418346611163144) (lf 69826572574799)) (node (lf 5838725143) (lf 103366241058964) (lf 14966972615) (lf 140754468831420)) (node (lf 4228112411) (lf 68723839311931) (lf 423388948615282762) (lf 3195163)) (node (lf 11678310562) (lf 292768064666533936) (lf 6644359207) (lf 119858042454056))) (node (node (node (lf 647199) (lf 138554572243056) (lf 647199) (lf 647199)) (lf 12819226791) (lf 8560262138234951729288) (lf 1080995317913600174)) (node (lf 119307817394327) (lf 4362543145) (lf 5839167571) (lf 141304358756543)) (node (lf 1318945) (lf 106115557187741) (lf 68725718605853) (lf 3309873)) (node (lf 6789194545579406164104) (lf 9445602264933595480224) (lf 136905372803273) (lf 136351522422836))) (node (node (lf 3025491222364862709779) (lf 106114751783081) (lf 1053962173398221003) (lf 141303419314353)) (node (lf 102815008792731) (lf 106115288703145) (lf 119311307415701) (lf 3162371)) (node (lf 2885984291) (lf 9298023808194401697948) (lf 8523604047) (lf 3342673)) (node (lf 129205167038635) (lf 46734143692867) (lf 130307900137643) (lf 117660629778496))) (node (node (lf 99516339626131) (lf 417827) (lf 1062963875027697860) (lf 17047683286)) (node (lf 6241394717) (lf 2287666513556575436826) (lf 14564384919) (lf 3293453)) (node (lf 99517413531813) (lf 69823216705583) (lf 1144036915530023070) (lf 105563317338136)) (node (lf 4094009381) (lf 47834058006599) (lf 132507057873069) (lf 139651399532616)))) (node (node (node (node (lf 110512261243017) (lf 138553095848026) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 128106595147913) (lf 7449960495)) (node (lf 118208171548823) (lf 3422871575) (lf 1712209) (lf 140754468831420)) (node (lf 6375858207) (lf 68723570860077) (lf 14899962058) (lf 3211553)) (node (lf 3837174995301750325284) (lf 106115691421873) (lf 57181181886502) (lf 136350717116456))) (node (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 12175256455500821782594) (lf 508967238281003088)) (node (lf 119307280490633) (lf 8120639529) (lf 6107619411) (lf 1153061708313116862)) (node (lf 2214830105) (lf 139100906021045) (lf 8389369933) (lf 3178821)) (node (lf 8560118009301034107016) (lf 4765294659) (lf 136355549880520) (lf 109963645616186))) (node (node (lf 84672462880915) (lf 132503030833321) (lf 5436448837) (lf 9445818464107210014896)) (node (lf 120409073885339) (lf 136901614280873) (lf 118761551593620) (lf 3227907)) (node (lf 6644129827) (lf 1564735) (lf 52232909938719) (lf 3342687)) (node (lf 129205167022243) (lf 1459212463857246274) (lf 1071986469458493610) (lf 131954281152576))) (node (node (lf 117108525703317) (lf 1482805) (lf 6376005711) (lf 17249018041)) (node (lf 10805813403) (lf 270248416591036442) (lf 119311441764553) (lf 3244303)) (node (lf 98967590600869) (lf 106115691405487) (lf 6241787937) (lf 1245208)) (node (lf 11611234469) (lf 5839118407) (lf 139104396091565) (lf 128657088397396))))) (node (node (node (node (node (lf 548883) (lf 119861129461846) (lf 548883) (lf 548883)) (lf 15906250925) (lf 118211393151171) (lf 1135039063399170220)) (node (lf 954862087519248530) (lf 270245118056103956) (lf 7449862223) (lf 2072701)) (node (lf 846764701413228692) (lf 104466222637226) (lf 136903762026649) (lf 3195157)) (node (lf 335911) (lf 140200551866543) (lf 876643) (lf 139648178307096))) (node (node (node (lf 630829) (lf 2064508) (lf 630829) (lf 630829)) (lf 11879702699) (lf 119310502109321) (lf 140203907735787)) (node (lf 18143619768329) (lf 34088618868758) (lf 7583965257) (lf 8523595838)) (node (lf 10671579287) (lf 68723839311917) (lf 6241869909) (lf 3162411)) (node (lf 128104984289447) (lf 106115557171377) (lf 7584161865) (lf 109963242962996))) (node (node (lf 1812111379) (lf 62126769446953) (lf 129206375243971) (lf 132507192074449)) (node (lf 7969822186296669536392) (lf 31339638497305) (lf 102157552558725185994768402) (lf 141304224751809)) (node (lf 106113677893785) (lf 139101174472885) (lf 6376087639) (lf 3227975)) (node (lf 58827831861283) (lf 5570617411) (lf 59930565173323) (lf 128655343566906))) (node (node (lf 46731190542357) (lf 1080969475564880044) (lf 7315628109) (lf 811091)) (node (lf 837756402579759250) (lf 136901614182553) (lf 52232641372183) (lf 3178761)) (node (lf 1351717) (lf 4362592287) (lf 140202699612375) (lf 3285391)) (node (lf 3288703019) (lf 112163609419970) (lf 68726792478797) (lf 117661166649416)))) (node (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 1646665) (lf 8523751535)) (node (lf 47830836387863) (lf 103366442524836) (lf 13893198023) (lf 8389361724)) (node (lf 4228128799) (lf 1548349) (lf 1117012018962432152) (lf 3162391)) (node (lf 96218610196643) (lf 1144019321196232862) (lf 7181459491) (lf 109962437656616))) (node (node (node (lf 1679533) (lf 138554169589866) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 8560262142083443769540) (lf 140203907735727)) (node (lf 84122774184073) (lf 3825639465) (lf 132505178579145) (lf 17249067231)) (node (lf 14966579351) (lf 95507501207548606221221916) (lf 51133398294605) (lf 3309867)) (node (lf 128104984289445) (lf 7121298999747529801888) (lf 7047028777) (lf 1474612))) (node (node (lf 3422740499) (lf 97318524526761) (lf 129207314800843) (lf 132507057856689)) (node (lf 50031738724379) (lf 66524816023593) (lf 50583239802900) (lf 1157564759124410560)) (node (lf 105563922071704) (lf 139100905971869) (lf 6376054863) (lf 3342667)) (node (lf 129204361732267) (lf 13624729795) (lf 495455339820105770) (lf 139650460008506))) (node (node (lf 10182981046451145187346) (lf 3557187619) (lf 14027432133) (lf 2089209)) (node (lf 6241361947) (lf 1116998273120665752) (lf 51682885550102) (lf 3195149)) (node (lf 95119098552483) (lf 4228341807) (lf 1144036915530088654) (lf 92369177608216)) (node (lf 3288703013) (lf 1630279) (lf 13429734148749316948012) (lf 131954818023496)))) (node (node (node (node (lf 145138219417609) (lf 128657491050586) (lf 145138219417609) (lf 145138219417609)) (lf 4228259887) (lf 468418346611146760) (lf 69826572574767)) (node (lf 10256777031044749778962) (lf 846777897163456660) (lf 16040714439) (lf 17181941948)) (node (lf 6375596059) (lf 33539064504365) (lf 423388948615282714) (lf 3244315)) (node (lf 1384489) (lf 292768064666533920) (lf 7449665575) (lf 1376296))) (node (node (node (lf 647215) (lf 139654083887216) (lf 647215) (lf 647215)) (lf 16040452263) (lf 8560262142083443769480) (lf 1144046262788145326)) (node (lf 88520954912905) (lf 4362543129) (lf 6107603027) (lf 17114718431)) (node (lf 2214846489) (lf 139101174472891) (lf 6241820749) (lf 3178813)) (node (lf 8560081976655523119240) (lf 9445602264933327044768) (lf 136905372803241) (lf 138550545711156))) (node (node (lf 10134659219) (lf 132503030849705) (lf 1679437) (lf 132506789224625)) (node (lf 120407194837147) (lf 106115288703129) (lf 14497259716) (lf 3187075)) (node (lf 6644080675) (lf 9298023808194401632412) (lf 8523603999) (lf 3195219)) (node (lf 102816082649251) (lf 46734412128323) (lf 131407411765419) (lf 119859653066816))) (node (node (lf 117108525670547) (lf 417811) (lf 1695823) (lf 2039929)) (node (lf 4093878293) (lf 279256166205636650) (lf 14967038151) (lf 3326221)) (node (lf 94569275629730) (lf 69823216705567) (lf 1144036915261587614) (lf 116558433779736)) (node (lf 7315234853) (lf 5302198343) (lf 139104127639757) (lf 117661971955796)))) (node (node (node (node (lf 11275534473) (lf 139652607492186) (lf 11275534473) (lf 11275534473)) (lf 7449468971) (lf 119311039013061) (lf 69826438324303)) (node (lf 117658348617879) (lf 4228177943) (lf 5436465225) (lf 2089087)) (node (lf 10805829787) (lf 68723570860061) (lf 122060489179290) (lf 3277089)) (node (lf 3837174995301750325256) (lf 106115691421857) (lf 60480119423014) (lf 138549740404776))) (node (node (lf 1695919) (lf 35737416622121) (lf 12175328513094859710530) (lf 508967238281003056)) (node (lf 119309428007061) (lf 8120639513) (lf 5839151171) (lf 141304359002353)) (node (lf 4362346525) (lf 139100906021037) (lf 8389369885) (lf 3195205)) (node (lf 1400875) (lf 5033730115) (lf 136355549880488) (lf 116560715481146))) (node (node (lf 1220629) (lf 132504104607917) (lf 6241787981) (lf 8892402629997261095088)) (node (lf 102815008776339) (lf 136901614280857) (lf 14295793812) (lf 3260675)) (node (lf 11208532131) (lf 4362592315) (lf 69825364451407) (lf 3178861)) (node (lf 837765199746654370) (lf 112713432342723) (lf 129758144315562) (lf 136352327729216))) (node (node (lf 117110136316053) (lf 33538661834773) (lf 7449747535) (lf 16712016089)) (node (lf 10537361557) (lf 279255615845777434) (lf 119311441764505) (lf 3260687)) (node (lf 1368103) (lf 106115691405471) (lf 6308986960) (lf 128653061865496)) (node (lf 12684992683) (lf 12027664488512367419458) (lf 1135039063399416012) (lf 131955623329876))))) (node (node (node (node (node (lf 548899) (lf 1753174) (lf 548899) (lf 548899)) (lf 12684992677) (lf 117661167575234) (lf 1957999)) (node (lf 1237015) (lf 270246767524872212) (lf 14027448523) (lf 68726792364093)) (node (lf 1302559) (lf 104466222637210) (lf 136903761928345) (lf 3227925)) (node (lf 3154436131) (lf 140200551866527) (lf 811075) (lf 98967321215016))) (node (node (node (lf 147339658756124) (lf 2080894) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 128106595131529) (lf 132507192090831)) (node (lf 252219172996694036) (lf 34088216215574) (lf 12396716465226540220488) (lf 69826371108926)) (node (lf 12819095707) (lf 68723839311901) (lf 6241869901) (lf 3195179)) (node (lf 101716168335497) (lf 106115557105825) (lf 7584161833) (lf 116560312827956))) (node (node (lf 3422724115) (lf 11215908654132681343016) (lf 129207314784459) (lf 132507191877809)) (node (lf 7969822190145161576584) (lf 66524279119913) (lf 1744981) (lf 141304224686273)) (node (lf 88521290514584) (lf 139101174472877) (lf 6376087631) (lf 3342663)) (node (lf 10994520702001000833058) (lf 6644359235) (lf 59930565173291) (lf 131953878499386))) (node (node (lf 46732801155093) (lf 1080969475564880040) (lf 14027432139) (lf 811059)) (node (lf 981871590655615122) (lf 1116998273120764072) (lf 51682885648454) (lf 3211529)) (node (lf 29139809902627) (lf 8523358271) (lf 122610245099679) (lf 3252619)) (node (lf 3020251173) (lf 116561655931074) (lf 68726792478765) (lf 119860189937736)))) (node (node (node (node (lf 1597603) (lf 138552827412566) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 44535120453701) (lf 7584211023)) (node (lf 5838675991) (lf 103366442524820) (lf 14966972619) (lf 68726725247036)) (node (lf 6375612447) (lf 35738222026805) (lf 1794139) (lf 3227927)) (node (lf 11275657378) (lf 1581121) (lf 7047241767) (lf 116559507521576))) (node (node (node (lf 13691617436) (lf 139653681234026) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 7969930299079227113608) (lf 140203773485263)) (node (lf 119307280507029) (lf 3825639449) (lf 114912791199944) (lf 17249067199)) (node (lf 14966841503) (lf 106115557187765) (lf 68725718605909) (lf 3178801)) (node (lf 128105521160357) (lf 9445602264933595545776) (lf 66528037642313) (lf 128654940913716))) (node (node (lf 5570224147) (lf 106114751783085) (lf 129207314768067) (lf 141303419347153)) (node (lf 10404224882845128286226) (lf 66524816023577) (lf 46734747664404) (lf 1157564758855909568)) (node (lf 1335331) (lf 7084401006900703232156) (lf 8523604055) (lf 3178833)) (node (lf 102815948431523) (lf 111063963566275) (lf 495455339819909162) (lf 109964048269376))) (node (node (lf 99516071190675) (lf 3557187603) (lf 15906513101) (lf 2040023)) (node (lf 2214830101) (lf 1531963) (lf 14967054551) (lf 3244301)) (node (lf 99517145063587) (lf 4228341791) (lf 1004422578034032798) (lf 98966247473176)) (node (lf 4094042157) (lf 47833655337027) (lf 139104396091627) (lf 136352864600136)))) (node (node (node (node (lf 145140366901257) (lf 131956025983066) (lf 145140366901257) (lf 145140366901257)) (lf 7449485359) (lf 128106595147973) (lf 8523735147)) (node (lf 87421443301523) (lf 4228325399) (lf 16040845519) (lf 140754468831420)) (node (lf 4228112407) (lf 33539064504349) (lf 414381199000682522) (lf 3277083)) (node (lf 26940786663433) (lf 292768064398032928) (lf 60480119652422) (lf 128654135607336))) (node (node (node (lf 148439304618014) (lf 138555109113976) (lf 148439304618014) (lf 148439304618014)) (lf 16040583343) (lf 8560262142083443753096) (lf 1974385)) (node (lf 101715631349909) (lf 8120705081) (lf 5704933443) (lf 17114718399)) (node (lf 4362346527) (lf 103916399665325) (lf 8389369941) (lf 3277117)) (node (lf 8560118005452542083208) (lf 9445602263833815416992) (lf 132506789159081) (lf 139650057355316))) (node (node (lf 10403094675) (lf 132504104607919) (lf 6241755211) (lf 141303419117745)) (node (lf 102814874558611) (lf 136902151184565) (lf 118761551593620) (lf 3195139)) (node (lf 2886000675) (lf 9298010295745849426076) (lf 52232909938767) (lf 3277139)) (node (lf 129204361715875) (lf 46734412161093) (lf 130857723322570) (lf 1572928))) (node (node (lf 117110136283283) (lf 3959840803) (lf 5436465227) (lf 17249018089)) (node (lf 6241361941) (lf 279256166205636634) (lf 14430036119) (lf 3162383)) (node (lf 98967322140834) (lf 8523341871) (lf 6376104017) (lf 117657945423896)) (node (lf 7315365933) (lf 5839069255) (lf 139104127639725) (lf 119860995244116)))) (node (node (node (node (lf 13423018121) (lf 1917034) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 128107132035269) (lf 69826438324271)) (node (lf 117658348609682) (lf 34088618967078) (lf 7583965263) (lf 69826438225983)) (node (lf 10805829783) (lf 35738221977645) (lf 14899962010) (lf 3195173)) (node (lf 97318121824421) (lf 106115691389105) (lf 60479716769830) (lf 139649252048936))) (node (node (lf 13825851550) (lf 62126769446959) (lf 120410416455883) (lf 508967238012370992)) (node (lf 6789122479188201341064) (lf 35737953542185) (lf 5839151123) (lf 141304359002305)) (node (lf 4362346521) (lf 139100906021021) (lf 68725718556749) (lf 3227973)) (node (lf 32438613270563) (lf 5570601027) (lf 136355079848104) (lf 117660227125306))) (node (node (lf 46730922074131) (lf 132504104607913) (lf 7315529805) (lf 9445818464107209818288)) (node (lf 120407194820755) (lf 106115288604825) (lf 1761367) (lf 3293443)) (node (lf 11476967587) (lf 35738356244511) (lf 69825364418591) (lf 3195245)) (node (lf 1053937981860438178) (lf 117111478853827) (lf 130857655943338) (lf 138551351017536))) (node (node (lf 117110136348821) (lf 270246767524986916) (lf 6375989323) (lf 16712016057)) (node (lf 12684861595) (lf 105016045559963) (lf 119311441666201) (lf 3293455)) (node (lf 2751782947) (lf 140200686117051) (lf 6308986912) (lf 131951596797976)) (node (lf 15906218155) (lf 113812943986883) (lf 1135039063399415980) (lf 136353669906516))))) (node (node (node (node (node (lf 141841429446674) (lf 128657222615126) (lf 141841429446674) (lf 141841429446674)) (lf 15906218149) (lf 117661570236615) (lf 7584211051)) (node (lf 1677910035) (lf 103916265447573) (lf 14966989007) (lf 8389492828)) (node (lf 2214846491) (lf 103366643761306) (lf 1117012018962530504) (lf 3277077)) (node (lf 319523) (lf 864796144299262110) (lf 811043) (lf 102265856147496))) (node (node (node (lf 1417373) (lf 131957099724906) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 128107668971721) (lf 132507192090799)) (node (lf 252219172996677640) (lf 1515577) (lf 114912858317001) (lf 69826371108926)) (node (lf 14966579355) (lf 68723570810925) (lf 8389369947) (lf 3244331)) (node (lf 128105521160359) (lf 141300197728433) (lf 8121032777) (lf 117659824472116))) (node (node (lf 5570207763) (lf 11216124826914795126824) (lf 120410416439491) (lf 141303419347177)) (node (lf 7969822190145161560200) (lf 66524279119897) (lf 51132995624981) (lf 141303956250817)) (node (lf 105563922088092) (lf 139101174472861) (lf 8523604059) (lf 3162443)) (node (lf 10994736874783114616866) (lf 13356277955) (lf 61030076801067) (lf 136351925076026))) (node (node (lf 46732801187861) (lf 434227) (lf 13758980293) (lf 679987)) (node (lf 2214830107) (lf 1116998273120764056) (lf 51682885648406) (lf 3227913)) (node (lf 29140078370853) (lf 69823350956079) (lf 140202699612367) (lf 3187075)) (node (lf 4094009387) (lf 116561924366530) (lf 68727060930637) (lf 1638472)))) (node (node (node (node (lf 13020446866) (lf 139652339056726) (lf 13020446866) (lf 13020446866)) (lf 3288719403) (lf 468418346611163204) (lf 7584210991)) (node (lf 5838659603) (lf 101167217803412) (lf 16040714443) (lf 17181941996)) (node (lf 2080595991) (lf 35738222026797) (lf 51133398278171) (lf 3162395)) (node (lf 11678318759) (lf 35738221944865) (lf 7449894951) (lf 117659019165736))) (node (node (node (lf 385055) (lf 136355548954736) (lf 385055) (lf 385055)) (lf 16040452267) (lf 8560226109437932765320) (lf 140203773485231)) (node (lf 88520954929289) (lf 8120639541) (lf 131955422773452) (lf 141304358887647)) (node (lf 8191210140627843104918) (lf 106115557187757) (lf 68725718605901) (lf 3211569)) (node (lf 128105521225897) (lf 9445602264933595545760) (lf 66527500509225) (lf 131953475846196))) (node (node (lf 5570256915) (lf 132503030849709) (lf 1053955576194228418) (lf 141303419314385)) (node (lf 10404368998033204142098) (lf 66524279021593) (lf 50583239688212) (lf 1157563659344281792)) (node (lf 2617548835) (lf 9298023808194401697964) (lf 6376054815) (lf 3211601)) (node (lf 129204227498147) (lf 1613893) (lf 495454789460115498) (lf 116561118134336))) (node (node (lf 117108257235091) (lf 483379) (lf 15906480325) (lf 2089175)) (node (lf 4093911069) (lf 33539064487963) (lf 14564384967) (lf 3260685)) (node (lf 99517413499043) (lf 8523341883) (lf 1144036915530088606) (lf 102264782405656)) (node (lf 7315267629) (lf 4899528771) (lf 132507057873101) (lf 138551887888456)))) (node (node (node (node (lf 145140367032329) (lf 136354072559706) (lf 145140367032329) (lf 145140367032329)) (lf 3154468903) (lf 119311039013063) (lf 7449960527)) (node (lf 118207768879251) (lf 4228276263) (lf 8781650092566125297862) (lf 16980476092)) (node (lf 6375596055) (lf 68723570860085) (lf 122610245001371) (lf 3178785)) (node (lf 2066251531580122365960) (lf 292766964886405152) (lf 60480119652390) (lf 131952670539816))) (node (node (node (lf 1433759) (lf 139654620758136) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 1663051) (lf 62129856946257)) (node (lf 119307817394325) (lf 3825541145) (lf 5704933395) (lf 17114587327)) (node (lf 35736342732825) (lf 103916399665309) (lf 6241820701) (lf 3350935)) (node (lf 8560118009301034123400) (lf 1597507) (lf 136904835670185) (lf 105565599039546))) (node (node (lf 10403111059) (lf 106114751766697) (lf 7315497035) (lf 9445818464107210014928)) (node (lf 120407060603027) (lf 101716973658265) (lf 14497259668) (lf 3219847)) (node (lf 3422871587) (lf 9298023808193998979228) (lf 69825364451415) (lf 3318163)) (node (lf 129205167055019) (lf 1459208065542299714) (lf 130857723322538) (lf 128655746220096))) (node (node (lf 99516339658901) (lf 3959840787) (lf 5436465223) (lf 17249018073)) (node (lf 6241624093) (lf 279256166205571098) (lf 999917878962077846) (lf 3211535)) (node (lf 98967590576290) (lf 8523341855) (lf 6376103969) (lf 119856968712216)) (node (lf 11879686315) (lf 5839052867) (lf 139104396091597) (lf 1736788)))) (node (node (node (node (lf 13423149193) (lf 1966192) (lf 13423149193) (lf 13423149193)) (lf 7449468967) (lf 114912455598217) (lf 8523735119)) (node (lf 1253401) (lf 34088618967062) (lf 5436448841) (lf 8523726942)) (node (lf 12819112095) (lf 35738221977629) (lf 14698496154) (lf 3227941)) (node (lf 128104447402149) (lf 106115691323553) (lf 1908841) (lf 102266661453876))) (node (node (lf 1204243) (lf 35737416605737) (lf 129206509478091) (lf 508966138500743216)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 6107586627) (lf 141304358904001)) (node (lf 10625612834976808796184) (lf 106115557138605) (lf 68725718556701) (lf 3342661)) (node (lf 58827831877675) (lf 6644342851) (lf 1925227) (lf 119859250413626))) (node (node (lf 46732801122323) (lf 864788446912544936) (lf 6241755205) (lf 9445818464106941382832)) (node (lf 120409073901723) (lf 136902151184553) (lf 52232641470535) (lf 3326211)) (node (lf 11476983971) (lf 69823350956091) (lf 105785658223678075989245982) (lf 3309933)) (node (lf 1053944578930204834) (lf 117111747289283) (lf 1941613) (lf 139650862661696))) (node (node (lf 810733705035423890) (lf 270246767524986900) (lf 6375989319) (lf 16711884985)) (node (lf 10805813397) (lf 103916399583387) (lf 136903762026697) (lf 3326223)) (node (lf 2751782947) (lf 140200686117039) (lf 6308888608) (lf 136349643374616)) (node (lf 11879686309) (lf 118210990497987) (lf 1080994218401956012) (lf 138552693194836))))))
set_option maxRecDepth 524288 in
private def p2438653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e4af87aa8ecb060c3b1c6690b32138627082a08ebb17540fe86028eaf01d43aac28f051a08140b94753889a11141f184d28e9311341e641fd8baa07f42ee42c9827a0b241cb473784de0d6c158886e804b1cdc01240078e6e001a384c7370e1100d63ab80348dbb1d5c36e46ef8ec61bba36fc7630dbd1b6e3b186da8db31d9436c471f8eca1c7a386c7650e191c163b287048dcf1d9437346f38ed21bca392c7690eb91c8e3b487488e3b1da4392470b8ed21c72381c7690e051bf63b387228df71d9c38544c38eaa130a379c753098500d637e80348ddf1bec01a40258de60092376c6ed00491b7e3778024800f1b7c00346dd8dba001a36dc6db000d1b6636c800691af181c46b48bb8b0622ea4dec2e3137927de16a88d2930f119c4c349f582da05c40ee42bf827a0afc1c949f380560d5a4f8c019018927be30486a093db112c28c49eb894e10b24f4c44b0ba9279e225849693cb0ab443849e386ea1a824f0c019018d27462e8851e8def03e41d746eb93aa186c01a86f70ed21bac4e885e50bc600924efc127060927762f785f10059276e0e883028deb1bd401a495587ea25524ecc6230bde11142ea49d783e609f24eac53b13a70ca434549d18d121a1c19483270a7200924e7c221043e0a724e6c3771397154c35149c981ea09fa378c0250eae1bc24e3c5e10d11271629387f493871964236865e8e5f0f3c20746d58daa001a36bc245004a1b5c397473d8eca1cf24e0c21304220a724dfc30b06051cee3b4873a937b16dc28286809377015407d80829373006405e49b78a4e1a1a4dac1870b0e165a4d9c1d9060526c62a0869e935f0cb41d749ad823603e40a249a787ea269c2ca49ab88920f324d4c4b90fe9269e33184e88bfb0c2418180fd10c917ee2fd802b0bf92696137836f05e9268e01480270bfd2686349899f8a3a1464104899d81fa21fc016499b87ea13aa4ccc08d09d5265e29d868b01de15f24cac5830cd1264e3e183110fad264623684ac931f09bc4c6c35b0539262e100834c931303f428f46f58ece1bd24c3c3c9089d261608088bc930709a413e49818b061854440497f86b21a824bec6050d4125ee2a388da92f312e42a184e492ef182c4b8497587ea128c20749738a86253a4b8c5470d3d25be1af86a085370a6c2cd496d853e21f414e46f98df200d24b5c08d12d30fd427449678972150c47b49658972150c49f49638972139a4b0c4b90a86139a4afc3170d15257635985d492b7060c15049598c6617524abc60712ab160c2ca495380ea0a424a8c2e500f60baa4a7c4a30af525361ac86a292970c3417a4949896223da4a3c4b1127d251609e857c92870c2c34549418962139a49fc08d09cd24f6121863a9277181432d49398962132249bc6090d3d24d62a6892c8e8f12c426546e9804a10e43a386e8926709bc498c4b10cd124be2a3892d8c2a1a7a348c6bb0d2124ae1af8929827a0e4a493c6bb0d1d249630a85949247153434f4921896214d4265491f84de0a7a48ec4a30c7d246e30a8596923301ec148491789761b4248ac35b053d244e13b8668922314d4343490f8a8215f2486c6c10d1d242e13786688dab1da436a486390c600d2484c08d09d1241e2518638920b099c14f49038b9e172c22b84389203185446f48ff826a0d8c1ca406180c209fa47ec2c104d20c3413e48fb8dd2009247cc5e10d0d1b4e03284ca8da31b4c36848f787ea139247ac3210d1523ce032827e8e8f1d9c3a343518792119c1f3434f86a2009c1a748f18d8a23c21a2c347068923c634785f90bee00b41a3869291df123c242865e91db18a4254865e91d70d0c14648e98a821a8a473c233036d23960c581b491c7150c2be48e186de22ca46fc3650d4123762a688db86ca1a8a46cc07b09ad235e2c185a111ab0fd42ca48bf88f222fa44dc2d11135234e196828a8dff0b4412e83aa8dc300d437086fe91a30c5c17a48cf894615fa466c4b90a86144a465c6670999232630f869e918f0ce434b48c586661a4a45ec5f71179230e118803c918315442bf88bf88f61a7a45ec5f9005922ee30a859c91730f84269470f8ece1c3a45bc12d071122d635184830d411c463b487109167153435148b18a9a22be305869e915b0d0c34948ab8c221a7a454c5830b2d229e188868a914b1584225852091470f7c26948a184ce0a0244fc37d10a522762a386a2913709741da489985a20a2a44bc6f70c4200d21a2c3450059225630586a09127149c345489187e61652447c6bd0d1d22361fc84e5090616523a1c7650e85222e30a86a08aab12e42aa83f909c91ca638a87630e5122260ec85dc910f10f401e488588d207f4016488388d2147a440c1830b2d21fe234868e90fb0244047887b830e0624425c84b000d21e6180852090ef016c2654875860a04b428e487381c21472438c08d053d21be0c1829c90db1aa4348486b870a0c12434c3830611219e19e885890cb175c2ee820908d200b2431c6f710c3009436bc6d70dd5217e30385968da31b44003485d889a176a42dc1fd060521662fa85f30059215e22588558ace1462429c32d060921461b786a0909f0c84344484d888e0f32425c0350daa1da437b48498dee00d2423c3c90ba921160b6828e908701ec26c48418b421fea41fc2a7051620f615782b50f4120ee41085a1103d) (q (ReplayFast.packedGroup 6 0x273c362808702fa21243fd87110e3a182406781c705f506f62868897106a0dbc0de8850912f15442a9805d06e2225a54fca9f0ffa2a8e1628ac8953f15342a885530a1a1c6441a836f0556214454c830d15461f6a38cc36f002b0b1438c801480c309a418a8060837b0afc3ed86c5105e184c2a085530aa221240de8a9e95a72b4c1794a9f8586019442482690502059454f489780ca0b0c1348897050106f613483130da6147454e80c90379017603282c304d229dc140816500b92b1e3ff87cf0d8a2b1a38bc69f0d460d7c38b8ad5906a2a863ed86c515412b4e0dd85d68e2f1a8c1af837106e629dc0338196802b0b1438b801480cf0b140334ad186321a240f482f2955b0dcc1b88848934326843da8aad15a129361378a4c95a32684565cacb0f692b3e351837106e61a2c343857b152e0c6422e886285ef0bcc17b8277019d2b360c18a2695971ec43c28a2b159309bc5294abb88ca12b2537c311125126864d08a6f1576285650a895e957729bc4d08ac905562aea4e2c53513892aee53789a115762b265628790957726845598ac515752b1e30587fa958b149c4af410f821e01240674a6f94de2092561c1190a962122537c9a106de2b0c54a86a30a9a1e3c5158a6e952b1a8c2a8855313aa0c5c4af86890a7209a44c182f30d4207cc54a4ac385562ada559c6a313aa2aca55bc50d156d2ace2a8855312be14e453088611566212255bc269062e257c4ea82f50d4614e42a98ab694cb14e45324ac1808212f427348bf90c221242a88a97117e2afe29c8a3b0afd17162e281c6957b11142564abb92be14e44ea837106e609a418b898314c22adc0b288610de20be4424872b0aa2071c375869e957312f402484e6956f09a4530827f0dbe010c38a80ce956b000400284c295671a84134831704360bca2e3c5c7038d120624084e4956314d44af4a978aa22a5a553c6f5154e2122382c68f0d261c144cf4aad86de2ab2557c60b0f5d2ab63518aab8a9a19b43d34aa9953a132202ec6f5109229e402e8063953a132a02ec06300ba2a9e47d83d30da92a962a68940953f29e43698a9d896a12dc36a4a2f8dea212437c86d911f629e41e9415f82be076a38cc89711f91c5e530806702ca225c54f837306e21a740cb42bf861a0afa389c4b1101d1b8e1ad87de832f1c6409f8a2e802b09a4140806500be298403386a10d46154c2a88713153a1bd442486e30e2e1cb447d871114f204fc067858105f6127c2508155002a09240cb4713842a086c10f819705f6066406785af0e261b9c00a41bd837a0be2551c8f11543182c4174a958436218a44bc6a30aa2154c350806702ca09a454a816714f2225a54aca9b152a12d426483bf877e19a254ac6db0db21c5437c80cf04360bea34aca950d292a7e033869f0d42154c2a88371153b1bd437c884911f629e41e986d9153712dc02f84ca87a712d41e984c8953309a413f805f147b0a7c4e78a3d01251c6638b87190dea29e454bc8bf0af52a5618582f501921472394c0cf0e52071a549c66d10112a4640f860910392a3e33687d0951b1534545c66d0f1d2a260e785d6950f0c34536c1350725019e134831500ce09fa4d0ca6d1342208a542c26910a21a743cd8835058a21ba379c6f30cd12a0e2e584570b9d26864d0882494ff128431c40e784d20d7c18680e693431a3c53f8541134129fe351835f0faa2904478887f903a24dc40f4705868e0d1443f846f0a3e29fc26d423b94021534336880c81cf09fc17a8391057e0e4c02180e7047601ac38286f8933f1a4c4cf868e950312344c349898d261a3c10489a113120404016887f0a3e29fe02a8a049313082426b84db09fe11bc1f1802d079226224d8c605136129f62c28a7b8b0e212a53cc5370a66218253bc2c514c309a45304a31946229d629184b30da529ce25a84b70da1130626086d894e329543c44a6f8cda1e62536c825140229ae2a3881094d304ec2be4a6789f2134a532c49f0af5298e09883b08487090c1c84a618626297e0b3827c94bb209c25187e894b712c44ca470987ae01a4384873e94b3148c2654a5784de265252ac35f0d45294e1b7886e94a3090c15e8390949f0b843404a4d86de0a7a525c37306e2218a524c4b90cd11ce61af88b2881b1c14376400787ae001c39f43c5878a132c264805f081a116439c4a4784d219a2522c6a31049290e084804901ce0332520c68f0d260d1c42c473987ae1ce42c386d0947f10342bd4a3d8e1a1be251dc13f14731b7c38d4a378f52150c3d34a35902228ce2a18804946312cc291857b0afa22fc377871b027e039c2894a2f8afa23042998862945b28b416582c10f0928b63c482c50f4128ae15c82af0f0928a651485470a9a200a514c80f0a86206a513c26f053928960e585d89447149c40b4a21890e12442194a1f83b217f250ec4a1093a218a50dc41b0842196a50cc07d06820a3250bc2bb05721daa50ac5271035284e0908144942308bc1198160941f27742ea4a0d807612342ee81fd03b5282e248848d0799026e095809a94131244204491b8b06246a501ca011405281e30385c8940b049c0714a0391b61eda4fdc9fb103d28061b786a28adf125431980370ae515ae2b780390ad527fe32086470ba927f6095809c93f7178440e49f98a4e20423b4c3c907be1d723abc0090ead) (ReplayFast.packedGroup 6 0x8441c84b2b84e612dc33444798b0211e42524b2986720a42593c52d0d152c96259852d0995297e251863c863b0c7452f4b2387060c0a0f5c31d04fa07ac1c8405180be014218fc31f164304ec1c94b1f89f6136258ec71f02d12c6e11a838890d3075c4344b1986c2062414e4b1784ce0aa41b18091053d047608e809c962b0ccc361869296271b1c2d8868086ef186c37a411786ee0a7c08b86a29623010c0664b0f864e2722044c37701120a7a586c6c50d252c2e2a386a31613144c1ac80c906092c1e29e8686960b024427347358dbe1cd41954b038ad21462580c0df0a392bfe1be833306052bf61968302950f0d745434afb86e6272a4e0c9c10c792be657b839301e203b43a34af781ee03cc3a34af5862e1a22579c375139e1a82578c1d70bad04e625281390b012bbe1fa895695db123428f41218242051a575c1830b0a0a8404786d895d301ec1464ae78052009c3004ae587ea16ac2cc484b87ee0fe4425434986920d2c0164ae381b2147a570c3c708112b7e2a5899895bb0c1418481fb06ad085e18281fb0611071610b8155038904de1928137072d2b6e4308ad495b319a414f829d0b0a021c044887a95af0b4c4694ad588fe04644244acb853e08741504ac9803210c242fc58310bd2b1e1f08a66956f12ec36a455b8ab61a7a559c25b07612ab625985129557014c03f4aa384b61972550c4bb0cd107960a881e5038d054e0a98168953f017c36c4a9d8e1e043a54cc20906992a561fa87e095270dc45424a8f8b062072546c0250ea114ae1ea852b09912a2e4578a550fb129461fa89a18b2a198c2724011934200443da8aab14a12a1630986a094eb28c453088fb14e314e42f3868694c314ec18d868a94a3004450087b48627128c4a78a650afe14ec1894a39932e299447d4a31863227262f486889343004456548b389a6225e1e4879188ce0f8a38dc51d002a136a008c01110491c662bd810d0b01128625084610c71162e2c586688e2f12cc26443ed87da0c52379c13b01ea15f2369c05b09b518fe02080928c1313ec26b45c58a0213622d7c4bf0b0a19a2292c36d109108ee27c84d682b305642e24011847600441b788b3151508ee11d836f05562aca18ac4bb09c908ee008823b151a08ec4d080110f361b0c538423b8022268418a823a893f12c4272445b915e20c218ac6c30d82116c457854d151e0d7c18a445b8fb20d7c4598a92862b0c3452843138266218a0cbc1970a310b0e0fd85d680230c4c008879905561e641618ac5102d0c4e157801106de2a52161c36f156d0afe37e81c6819714a4065413f8afa15ec084813f094228e2124c4a3129e03c42bf40cb8196144a008c0111401065e093851e81cf04fc377871a80c315fc22d857c802b03ec02a807e8023005413489a105da00443cc883506de1a8403082bf154101862a388170a9a202c2a0877f055613ec1614011950a065c16380610a9a15442a985470a82005413489a105da00443c8878f0586147427c80c90f16039c35082fb05ea079c10d830b061a212401a86970f12218439885df0d8a127c12287970b5a18fa073c5510aa60dc41af869d006a1e2439886c50f2e128c2d686390c7a07bc1224011832e0b1c2a885530a8e005426289a114ee0dbc350801101ce1f4c362860b10290046163854104d20bb4161851d01920bec17a830b061a1a5c10d85410a3214742a685510aa6004442480670e3a20243048807038e113442c814d0337035c0074011843615342a885530a8e131427c80110c12212438e81c7000200140ac86f280230c4c00885af058e15442a980350e6209240c1819a86271f3436287ea8587134c26b851d0a32016c07d805501c60f24233827f00720c2c22781bd90b21a5a0cbc01504d2065c0de879a832f151c13481970f2206f61628a52832f2a8c2a0851d019214642a682ed0f1e1dac27d84d309ae26941e4846700f201bc18580e30d2e00e442c844e82fb09a418a40678d8a1f5202ec5870cd100564d0817d002a1a8c1b9837106be01743c88a310f190176351835f06e20dcc34f8067058601743ff87fd0fea1f3c3628a770ff618440308aad10c22874292857a80bb29d402e881680cf1a8c1af87170ffe1f3c36288af0ff500562a385530aa21e4440c87f5102e225c53b8067002a0dc41af8aad0dde1f4c53c871b0d8a04fc40a8a1d0b0105f64d081bd02fa1a8c1af81970f361e2436288af0f2d065e0cb87f705861a8c1af837106e61a7c02e88350fb61b14417861106250176351837106e6232402e41978d460d7c34f8197158d0c5618a89c8832f1a7c351835f0a6e2b54351835f06e20dcc53b819682fb09a42a0817d0f1a147406485510aa60dbc35082fb05ea079c10d8a79109105f60be87f7058615442a9850d112e20d436986a1057e1f6c362882f0c260c4e18988488da70b0c2a88aad0627298453c417d8aa2154c2a0826906261ffc3fe82c514ee039c28e87cf01921b143fd836f10a2289c4e782fb0c1205f4424871d038d0c4e286854d0aa2154c38c883506de0aac4288a99061a0c4c3ed8a790d8a2124309882e837b268450082690aa615442a681bd0f321e34515836f10a22a6c51e8a27139e019436988490502053c54e41bd8aa2154c2868269153e0b0c0de87ff0ffa29dc1b7885101ce1f3c030829f144e))) (q (ReplayFast.packedGroup 6 0xbf4006835918de16c41f1846710aa1464649c541148931ee40e88050fce0fd44924c6f98de324c17e8c7b18f1324e17e8c6f18f614642258359104a32463508c8d8c2a207263dcaed01b200e40068855087a0f8c21084250b6a19bc016837d028e135c4a88b77002a05bc5b74c6f85fa003463785b107c931be1a885190ac2159c33842fd98de0bf42a08c7a990b1fbc642883098f731ec40f46a585b20a2a17ec2fd18de0d6428c844b0cda323463d8833104e18543524c8f907215344064c8d904a322e2a68804991320cc2a68808990f0fd44034c85901a2bbc4154c8387ea1faa63fc03b16fb063c0b04ad9905e20a45be87fc85fb2bb418082fd18fe10f406c8ad9005932062a6880a98ff31bc63ecc790a312b6656c85ba98f722bc4124c798a8231de1ac8a4498eb1a5c34783330d9931ce145829105ae0202637c66b18dd31c6618869698df31bc17e8aec98df159c2dd85b917be2bb41f0830101b200b456cc16b0416068c0b04a7d867a00b21bacad90cd20dd453e4c6d81be00f2635c02d088a283a634c5d70bde2774588cb6d1621319e0918057013914961b585248303060430c859698cb2bb44c3851e98c72bb428f898709b531861ed842f18bf11941e64c43805a30fc6214c5d89f6236262dc171052503b607680e684870b2c1214b1f80f62c7a62cc351085d315e35d8c3498ab1c3c0664c5384a206c238fc71f0dd931461858892989f11346064c4d86160a32625cb5109b5312600f85070185311e20084f6988b189c129865a86ef18741bb4c4380ee0a3228ac52d0a2931063288647041530fe1a0833f005930f628e851901b211140164929859a24a261dc33b13b530e615d82b50ee12fae2918bea986f05b41454c358d261a3c308c5f70691156e308855a84fb0d6c13e41d583aa00f2619c331065e00b2618c33d067600b2617c6bb16cd30b61458951052130ae0e6830298531894613c627007930960378bbe984716a43c94c2183ea1cd260fc4b5096e21ea60ec5ed0bb1306e10382909833159c2b4803c982f20cc1b287d884fb0ad413e4c1580ee0b4c14646f38af61bcc5464c1390b2175a608c02d088214624efc12d13bd303e5ad86ec981b176c2ea822f03b5302e35a85d498130d6c603c2b512d9301611681da96cb2d943474c038d862902340c2df0d8e1a02224c00d089207725f3c12317cd30060968bfc97ff03cc4304bfd824a1472588c0d9060d0afe2da8bd684830c8c120839084fb0c4413788a7171228c451382f505e6118c07585e111f609f40aa82be8a13006428441138a2a14440898b1097f70e045fcc37f00792fde17189e097eb121455d4bf3812a003a5f8c1f704bd2fbe102830297db09bc3cf4beb8a8615ea48ac2a912292fa61e5840897cf015c0714be58f421db43cf8a6f856629ba5a9cb530f5d2f8e28c8be1890a11942574bdf86a214625eec40917b710c4219846b07cd2f6600c81b897af00640db4bd5846600f25e9c9c50d0d0f1633183c4863b064c18e48f3858e23ca5e8c0fb00592d6e3328b5a863b1a6c00842bd857a0c72506c495141924962c18924845719ac412415983d205620afc22b02bd2d1e0ae8b46979f0dbc5134bcd8616016c1464bcb827a02925e4c5470a4e15ea5e3c26d00d52bbe2d18aee978b002403f48ab8aa222aa0f8c2d7051d06660f881ed0331293e3638a4e978705740b94bc183b2175a5dfc50109ad247e1ad891e977b0b5c280807b13c129be1ad8a6e95bf1bd41fc8ade915b1af44564bbb84d21b4a5dcc00d07cd2ede13382a0976b15444644bb3893a184431c4bb185a62ba24f2c26713c92ebe005807e975b07bc0fa83969757118c22e8580975307b41234ba782b605ca5d2c5ed0d2d2e8e2f6868e974306440d840f181e20e4a5cfc26704fd1b4e369827e973b00240714b9b864a2e6629f868a972f0c8c34481ef072d2e5629e83d509912e4e2f482410c752e4643d8598971f144434384370bbe17525c6c66507ee2d6a309c61313c51206241848097170d9c31086a097130c443444b8781020a425c2c44d0a31232e16388f300ca232a52cc4b314b104ce099857c970703841834b8180de142a546ca8d09492dfe296868696fb14d447c4b7b81c2147a5bcc19103652dde06380c500a60272570c43315c210d25bac3650d49211e19c830289c3199c2704791908e1e425b9c7cb13021f0a5b8c1d90bb52dae147828b02022daa5b7c28b16db0cd419b802c96d708240164a8583ae0c0c11a85d68427084c54244c18d0e1a2c2f3831b11f512fe25f84c096d309d43344b678d261a3c19e88bc96cb21641a5869296c729942bd857d093603bc4314b618d162d7e2bb839296bb1a8445a810d042a21225adcb2b04e21b625acc0250ec217aa576caed0a392d5e13382a9053914de09d85370af92d56080807e96a7181c3d643b9959a1ef218ac3b906292d4623783e2969f140403f4b4d8a0202fa131c20104c52d2e07e80e2969318144284b4783f2076a5a2c0ff0761029604680a48d0316cc3404b43875e0eac32886c8967b12e459e4b41893208e432d4b3f893210ba59ec55709cd2cee2ab86a29673124c35c4b378a6a24e259ac5350d152cce25884e8966316142c386d8965f1464596c4950ba90436085810d0d4509f610e8b2c82af055c0a7827c965b) (q (ReplayFast.packedGroup 6 0x1f620d1c1a317ce34bc01c8197130e111434b83450d1e1b340d18d2f032e0d4444b842109ae1a3c01c8987088a15a43548d2c9abf023c4254d15901634543fe4d59901e20044a387829a5f35640d18be70b7234bc1f0868f19ce326c35586cc80a7014c0074d5d86b61f3a6adc2eb0ea935660d18d170a822f9c67d8d5790fe209268ac9470efd33ee355868e882b0b44147422f8baa08bc2ed422990a21f020d1c1a3082a33ec5f38d1503461054114856f13d215ca114cbe71a2a16e40d1841510421b241144bdf8c1628043e2422988422f7c1f082fd09ae158401e82290a82072c2eb8d558c0a353e34f88248503072c6aa800e845300b403c807d020201cc07f805b007a2fb40078cd3045228441d8816318720a043d5441597ce34542dc8421082a10744f381a30ad22f7c1f084d71a9e354c0164d55831605826a9cd37007935463d582af04fd353e039803d0c5e3446669800e97bf0f9c1a88029005634420d1cbe71a2a068c2dc8bdf07c210846a54d4d82d605825a6cb4d01860b740a34d4b8a32112c26b8ce71a5a00dc3194d498f8a257c3d74d378c5e072c2eb41a39a2a147428c8d3717ce16e42108bdf07c20bf426b8ce71a5a2f4402a811b0ba6003c0b586a902c2069c0d183b31a8f20844118d458f82207c13e87d49a872a240164d3d997232de65b88229a470f3c683cd231a0d34565f38d3b1a7a34526a0c171051506b614681ad052134fe4118535192534f621085b89a77324c691cc97104534566918d149a73123c4c34d3797ce16ea69ac3650f6d340618b82f899a707542eb4c27825601625f3ccd317ce34042da80290056119c6888cd497e3034c06e8d2b00592f9e5f885bd082a1084613819706a2135c5f38cfb8aca19c25f3c51d01f62f9c67d4c2799a616f42108d2f09ae34c422583e1184e175c0ea8d33039600f2699c02d00e6003a698c5191a42147a697c3e706a200a401585191a23147c502800918192fc6669862305fa215c688841d17e21afc35c865d0ad2095401e4bf19a2216d420e842119a6188c2ea85d7088a0d4426b8d2d0d5619741118bf09a5b14745e880551a572a240074d29997a0a42693c80d11ee1fba692c6d114712fb61338bec9a47319426b8d21824e32f2669cd1719a6347268cc6151a3134762a08d1c9a3f133425888049a3b2094522836f0f8104760638757023a030a68dc7c106be1f5268cc7c306be1f5a669c9271a22108420e866f0b6a334c35f8d17183218ac689c2550cb9334e68b856919a62b341e78d129a2f34545ef4acd8f9220d43cd87dd05720d6c5664d158a32339c01c89869a271fdc4028c9712712cd659a87f89a23225c1f185bd08d621545818519007a18ac1298d0f8d5619725f2c82317ca343668687c097cb2f9446887c09a1b0d6c3ea4d0b8b620f8a684c22d044e082a683c7f712722012682c2af0f55340e3ea88f50f5534062da83e293cf159c31689e699ff074431185d699fb32bc0e885d70bb6112c319493d8c0e24f267dc4f70ce121be15c886e99f3257c3d788f90f5933de3ff89391019339601c8ce499eb23e43e14cf3987e0a2a678c161001d33be18b83110f412b363e48acd0f3533ae3e088a70fa933a661f828c992732e46494ce580760e2a655ccb90d0d324e34388228f232db414842fd99d630043c88cef19ca338464982fd19d2225c6554cef8f22324c17e8b8519db21cc0074ceb8f22324c1a88cab8bb60c0428f4aed93da00f23c8cce505fa324c6558c0119ce00f45768495197a329c3c84ce987ba003a3c8c7910ba9339e28c851d112e32f46534ce5995e324a671c2bb0ef132ae1a88cab046a00f45068518846b08d42ea4ce1807a12345bd4cdf90e6331c28c4981905626043cd4b738d1614d43fc89c70ff51e1e5b9878699bb182c3e243b987721e3a66dcc3f052133663e887cd15de1f624a5c2691295335e18688f2997f222c3eb4c9399260bf463280e1198e32fa572c18315c93326365865d0b71331e1e4800e99830abc3da4c93999233041ac8c93198d335644b851899a7135c65e8c6499a30c2c6374ccf8c2a20aa664c6b71991333616b828c9997107423584ac99933304663cc65024a32f428c84670792329c1f14cc5907a0aa43ed4cc384d224c2660c351197f14642a083590d6e291265ec05519292b6656c883498df27ec34443e9883a11ac1f44353805200ac1a942fd85fa300401e8caf18dd32ee3ea83210f5531f62d8865d08d60f8a637cc6f05fa300401e8383130e31f2637c2fd180231bc01e4cad905e1fb44148aef101531be6578037195a0024637842109ae32546324c6f85fa261c0068c6f07c532e64fd8822996f1a243e083170f5532d61188cb383a60582658c383070a00f2656ccad05fa0d641a88519025a00f41c18c9299131a8c350860b191132be11a822d0bad32b600683e706a231be0148c6f195704b4092851a98df00246374ca980221f0264ac0fb01c50bf601c82fd007632541c54ca399461eba652c16d02c1325664a82fd007200242b3851915da10f407180fb194a329e21084d691a309a44684ca5801a0f8a651c7a70f5a2bbc3d14ca18ff612c44044c9f8b061fe264ec7b90f7a326447b4c9b868a1a5a64cc7bd09621eea64bc5350fed325617e803906a2002400683e7005231be071851e85fb) (ReplayFast.packedGroup 6 0x1a643578b8693b7020c1e488cb0346343c19989da9a1f1a5c465c0831196158c6878d239a460f742dc4d0f81060f2428f80d91196158c0cb8567007a332c6874bb7811a2eda687c3cf1a0e18ac1ee83df0b7a00b41258d0e9b3f1fec33e89391011355e1b287da9aab236c3ea49db8a82276a68ac18d046d342e3f38c7f900a25243fb4c2b8fd21fe44a48806970f072463e820a965f0ad415c87889197020c1e481a31195125624384950cb9276e41281af8d3e18546d341a3832e2cbc117803c8107020c0d189db185606bc28c851d19be36944c382ff040a00ec66a85b716f906be0418d9f010619ac4ed85411aae276c0d181af010630ac6d48a810a3e0bfc06c81970b66342c015846b06ae05e463f86c7170d30ae4ed808303460bf46138cdf18563692613c66b11952f564118a11992e1a1a4edc1a313b6284443985190a3a30f406f820508962f540074a118106367c4ed81a31a260bf40d181af08ce145c1a888971866108456e810109ad276e0d182fd1422276c61e4a11810619ac50882fd034634544ac4a1185fa068c4d98083034616c444b8d548107020c0d182fd142236ac6898467184d36ae04181a305fa26cc50881a305fa36aa613cd130a2e0f9418481d103ae00b4080800f184e33826d5cd551a2b145c1824d138a3e0bfc2ed4c918ad203844348ce09423020c0d18c3d03a2147406f851908960bf41818873040a003c50f8a1100792c0e0c5823695ff266c1f6887c817f31ec4124083810602fc465c825083b15046a540bf8106068c6d582fd0b3e36940e68303040a20946a580bf02f632ca05fca8f104a324434e8596810736ac0d182fd1af6037c04180bf0b6a225c42a803d0c56074c0c58253046d02fe04181a31b5606bc17e85bd083a02fc4938d7b01b2306431581d3060610941ab824f1a1d109631586bf1a2502fe0d182fd1b4a07345f78b028107068c6bd80d901be36ac00481af05fa0f3c2dd85b9084210943378dad0a82159c01e81d306060c2c6d7833b15fe00b40a383e10106319c3d580bf1a2a1fdc46587789b5f35ec06f8dad0ace00f40c580d91a460f84016816b196536b66d281cd06060c2c19d8c6f104536ae0d18cdf1b532a046aa4b0383462c0c6d485670d56332c5c34da98a3236944c381cd18fd369628c851d08ce366606c802c9aab2dec0074ab7909212f455b4d1f86761a5a659c1cd02c125ae3f8880f12d61e0a63ec19f046d19f66c887fa8cf700b41978c2a87cb076418441af835e19ec1f284d700ea06bc336800f035e068c1f288d905fa135c6598cd50a82225c3358b711aae01f450983e30056065c2b9803b092a19f24d7c7d506ca324233ec5b30cea19f463e89af04bd32ce03a807d1b3106be0d188c707ca32cc21084d1112e0f8c66a8b7b08d606ba20ac32d176106be2de81af02da003a0d7c5bd0a820a3c20a81f1035e142c2b18d55199132ce1f284d700ea003c0d183e505fa236426b807d00ea347c23385190a820f8400e85bd032e36946598b7110aa352c4124da791b61f5a6d2c5b91b330f8468fc00f16da30ac0164cb382da00f40e9818b04a60c0c14381b0966b0a4405d828a8abb14d43fc43e58346231c1f282fd06a22dec2cf8cb30b6a003c5b88d1f0aba14640cb85410ac200f40e98303061620944968b349a97323434f455d879e2dec0078b710ab92e1e01e8b871422089432e4d1f83460f3c463866f1a0d32ce0d188c706a22dec0078b711a7515765bd8a8f0fee1e4c412800f100a20746598c8d029a1a7c498855d008a060442589249967347c3fb4b87996600f256bc32d15ae2e1a4c0c62318d518ce2ea822f0c65068e0d18d9f034626046a585b11b31368e64682289a97068c4c08d4b1b33225c33d8d979a62135a6a5c1a30b6e365c65484211302135c6ce898107c2068c21084d700fa00b403a8d971a9619b4007856f151126066cb81a307ca16dc65481a307ca16dc2d883e71b2e167c1a88d9905aa20944c08d31051936861b78c9093030c2c4ac8cb90d1226026ccc02b06a636640b9815d0bb620944c08c9119560dbc6c04d9f8cea1a3a6cecd3118ca261c6cdc039197925661178b2f12b1366669882909b2f19ac0d14d958f26364e39b87d49ac7358c4064d918a6a20c26c7c7370f1936363458d6d99de35b43cf4d8b9056201c59b87f8966b2cd44154d898a82346634f8d190d450e8e14783a30521361e4288d350d41226661f88989b0b1edc427879e9b071504501405780ae003a371c6e30f9536063e485350f7535fe0958d7e9903320441b4d7f8246146a389c71310012f7e5ef869e96872d0c0d783b0965f112c5974d7d839609341054a5384de0ae45294bd583aa2f52596c44b165933c62a687bc86ab08041aa4c878ade14625eac5d717aa33c252ec7e914ba321c2074d7b8a3a147c2b389869af30be46bbc2f31aeb04440674d7380820fcc1f7887a83df18f40f78638838f0be417a8219038d35c6069802c92eb20c440689750fdd2c0e2b480391606147423389870c462fc26b7c03d01ae34dc0164d6d86421eda6b5c6230d711bde07e86f69ad31ef43e8835b0771359e3f988f70fc12d160808b4492b7256c3c64d6580e2336a6b1c5350fe525764ae85189ac30eb41d882dd135934be4c38d390ace1ae2696c7c70f321cdc3ed4be786b6)))) (q (q (ReplayFast.packedGroup 6 0x19c34e822880cf09a428e80c90d2a252c03348c991e21f520f0c30d05820e4208ac11503c2352a392cccf0d3d045608a8820847f142c269411583c237a441181e1000a16d43f38bc70d460d6434f86210c0a232457187250f5608fc4028bd511ee1f5408a866706420b044eb884e847f287c11f4c4f90fa16625eac5b504ba2f54269850b05ba30cc1d580b709b5045651c86f506d204544cd87d097ab17bc222851f08e2176417f864f1ac12b8e041889715c627725e3c1e1000a37a42da87e70fee1a7c351860506b2287c4a48805047f08fc007844d03fa17740eb8b8718791c9600282bd03c21a7c351860506b21c946ec42bd8be20af20f0c0050b6a167c28681e1151e32343f3881d1046246c492888b043a11fc56a83ef0e3a1c8c481836f038a17940f38688975b0cd46a04ba19b5a003a0f0c541000a16d40f085df13ba2f5428e851901f60b2644b84da83c30b240f08b1f0a82147428c8445005a034c06b8b71801e25f66d5897d00792c7e0068c4e92fb189c66941e181060b242df8541000a16d431a81e104b2208c3e08c8b0aa229845d6897d0f56257c57a853916b125f63e0802b03c22c7c00e8b710a7232546ee897c96e305c44a18ceb16e235f41688ba0975b1f044118c970ece2e140028259005616d40b88bad0a3a146406e844b18522bb425681cb1a3a33225d6cbad1b02003c5a48a88975b250c0078b7182d6073c1054b118f72229c3e64a7d80aa0a42164c541059217c461e42c98a8214741648518914b11145b842c981be112c1644725805231aa2bbc439088a176a21ccb1100590b26578803c857b0cd412c81d102e2082a142c3490d2508fe0708873114a0c242b281d700790016002882082cf0de41bd803c800b16f46e9800509be059c2ef85ed13ba208c65387ab109e2bd43ea8dbd0f81059e2de8dd3000a137c0b38bff174a32a20b3c793000a13146e985bf0b7a18d44118de70f56004416287c113aa10e434f8de111921a8c31087d506d22124427832111ea1c0c39285390bd6059c11f82bd050a0b245e344399bce374c00280110f8216f426f85410aee10e430286a106b2332a2bbc7931bce1eac16280110f82208c3ea8a7d109e23d41b385770a722eb45544de79ba6001404185bd09be379c35183591bb237a650087c09bcf299c6454dbd81b236f2653cdc300fa329a6f2c0ff09ad3786351835909be36c66198d9289bf17bc22284ab07c211c214bc4df052e19a264ac51d170a372426d8bf1192929f66e986a10c0a10e62a08db0800b00146e985bd087217b40418de114f92e966188ba494fb1a8c478835914fa346a6f1c4770b2937862f68ddf888a12ac2384a7d9b2630ec53e4439800a16f420586350fee208c64b899712221a2c34f88c90af607d4310845d087137765308a4a9997332c61e4ddb84461762691c9dd1a4526ce61f89b310a537665b68d93860a26ce18180d913652ffe1a4869682731d3409c4b99894a1602554c5510aa6212443089e38a760c9434549b383a200b2078c32501e21a2a002c5411ba616f43c9800510ba1f044788d9290bb17b461e81d1067621745c1800f136636ac5788307024a00f2002c8230fee0014331875f192e15442a989110d161324265884903ea11845ff475f8c42278a002c7f70b7e102c31a859f192e15342a8855312221a2c0fa88810c4200d437c88490ebe1d0c2f5800508c22aa2541c44508e10ca61948b9888730094430875110921294086857e82ff07e45e14005800a05fc1fd859887832a0c1e083fb08721c8c3a044df88fe137c1e183fa9baf099c3344dd589a6136c28080149ba7167c40e8a8f0c2a374644087929b9f0ffc0074dcd8882003a166c2cb059a1daa6e5c6150f85372603a84da9937111464d4dc78f7625bc3e74dc58dea29d24d3c53f0a7a23ea421c501108518f62c28594848b091431e429b87ea0a6c4d34dc380fa136a6e0c31704d20bca575c6f90b0e2baa6dfc3650fb936f6619851f0ba20c1a60bc6a30d3e182c60b485b865e216a6ddc3ad0762050c1744db980ee0baa6abcd57106d36d66da87ee9b6f03641ab4db58a6a1f82670cce110e521563158255046d111e22388549b670c2411b8c6c9b63175c0e88c3c9b5f0ffc1e64dad8a3a146406c844100592d3e26d8b4f09a5310e1698c4296032c0401e4969896225a2578c62715e136ae22586250ba936a6193868a9b4f134c26d807b0a15111e223800e9b3f111c01e4d29860a0c1c11681dc9a472a8c0164d1d987e082a687c03d01be1482683c17118e533de1b786e295672acc0164cd983163532665cc3303a226cc0ba825b1866082a613c7b90f161cdc3e643c990fe20ca0cfccf71b3e23e46c5408381060f240cf851897cb1f2440689330ffd2e1e2b085650079276e66c87d685fb0804181424b8606088c1d6419f833e020c1e481a3184d077e2a081ae833f020c1e4819f0a3106a65a58d28833f020c1e4800b0496067c28f819716961a5a0cfc08313b6158c69189db0ace332c04183c9032e00f42b1800d0346092c005851f140a009c0ef80f9169634c417e83cf084a067c1ee8d06833f18ac06485bd04a608dc0cf81a703520a4c63380bd17c9276e1258d1c919714d4453424b81060f2428f80d91196065c17e89db0ace00f461785b90b760f6c016833b0496) (q (ReplayFast.packedGroup 6 0x188c041864912fa0d3c0d1800f0ca613544c046498b7a12b432e825300790c06002830102eb066c04181ad000a188c35d864f03b60d3c0ba85bd0c92159c2b486b112fa068c541803d001e1a44016807309b51a463288855039631f2324c1db0c9e066c04180050c462e1428e8a830c9105d600286bb035a076c1a7819b010616d434885670ad225f40ba81a3007a137c0078855005a135606b807309aa040c280814890ab072c62046918336137c0ed8083000a188c5c2851d0c932fc4161ccbd09b5066e0028623033616d416186bf04ba19744ec83318662159c25643318c461ae46058dab15790b0e00286230586066c2da83010ace15a401e82530cba29cc25681cb00522602180c6230d72302c2eb8caf088a113418042c3800a1aac16141a3889a068a161c6231b561754222844d0a3a2fc46b78b7083b700143118cff0bae075c60c8c3c833706b400285bd0c920b0c47883310d7e260458f862314fa25f433785d7180a076c0cd86b9084a0954007854109322d1402c808517da28ac2bd8d631282256a198c6230d7e29f455184a91aa50b0e002862306fa0b0c2ea8981088a0cc46c94649800a249c0d68649159a325c6c68acc8c9306b43248005130203646d58af1199119260028649004e188c60981fb0d21192600286490ca7188c015895d1b56175c69b844d060226cc01e4649800a0b0c1a78623151205d40158c410396188c3558dab170a14745f8803c858733fc00241ad800a06b416189dd0cde01f46e18ca709ae225c2de851f01fa347428542c3835a020c1618dc30b6a020c002864900562602324c623005a0af46d3856319290b0e04181ad000a188c2de84df1086192401382c30d7e29f461f825b154605142548bf907611926653802c858700140d686230586175c0fc8c2c835b001432986470c9627742f885ef035a0d0432482d1113603fc14646498c4629f43248ba717861774225803d06fe2152324ccdb01f62d1435b851c835b001463186230ca619bc2f785f113ba192432585df152a16d463a88230d120c2c0d6800d080a279c0b6829116d634c407d81a70ba2332a0d6c1ad00e2326c6984b118fde36d45884d1d80ee333263acdd90d6e30f254ac00518c6194c2ef8a9518e9332e28e85690d6e08dc01e4c75959a325c3438acc952b17bc2f889dd066e10e45e18b6b1b720a42329c0050c462a5435f8a7d12fa194c2da825d0cba332c0148857095929f61c089b38ad21ae2329c005152a020c2de8ddf0ca626cc0138b1f02e635940074653952a020c2de8ddf187e001435f86231a46194c2548c75005a30fc31185d71a6e07e453e808119b531d616983b5075a05045fc49b386fa26cc222895c952b0014631862318ea34740148027163e363c2da8dbd001e01c40cd800f0a3a01642a08563010a35f44a08a9509d535f66be880c9b1f00143118c751a3a009c58f80291b1e36f400780711ab5363e68e8027000a188c63a8b1f0052318c6c78dbd92fa15a45f8851c9b1f01dc0cd800f0a3a15042b18059010a2b346be89410f9e363c3dd4d7d9ac61f4445387bc9a3b001468e8ccb9302188c54481711b56175c2ea8d3703f6332a68ec0050c46020c2de8ddf005a2a246d585d70baa34dc0fd81f9199711340078a7d94fa332601e85690a390c0635b830098eb00143118c750052009c06c8dd9087221a41c285d503b2338464dc44d001d31d60028623130207446344c638d762d92629cb110fdd0e1e04b800e860314745f88301070d0016002882497ab01e45df47198c1e18dc38c88488e8b1a4c3478339069211bc23480639a62136a002c0050b72102c2cf881f00c62a3c40e892510be24b444588ab052f154c10e86e10e8a0a5a031c00500c6207c3058bd50bea1a7c2a08c3d04512f56002806317aa207c305869f0a82326c28c4bd5903e182c36687d512de1f0463a886790ce1a4a5e3c01509ad2e961fb887c9687140426949d181b2274421c4a71887a110420449b58d2e333403b88588e6305c4016406380c62092122c1fd1879018e53880050b76018c3d58823103e182c1c681930b3e2c3c4ea869f1156154c3098035143a1cc412240639046001440f860b0d9229c42dc85bb0b3e1a7c350855306b2018c114832d060a26b45a14063915609e4305838d12261fdc64b89110d16184c4da88510bce3084079806310912e666a0802c9727062c6294905855e2412538c0050b3e207c3ea860b0d3e182c4118b930d420d9c5388aa895c714e43434abb830e1b42539c65d157617623a7c3210da51b164a2813d0a7214ec2bf88610e9e129423d8de28d331b1434c83b5028622f252ac33f1a81244e28088d8920729cc48986d0914b17bc452457782e605742bb4005800a2092464c8fb10c21bd43a781351731217634986470d2d1c8e0e6816f18811c7617982f906ba033a321c9dd12f911fe0b38304845b08b4182441d8d262e8c34788bd130a03f463141c598660de41d8406785a205c40d8400580ce107403380050b6a368c2cf82ed103a1f9c6468a8f0a1a246c492892d1116087423f83ef15aa1c743918519120610dc0e281e90b91045638e8723038a240a033c067022a21742f68083174a00a40158a830c8631aa42ec7c114aa2322033c06702291a56064894a80cf150442e87c10bda14642228bff0f56) (ReplayFast.packedGroup 6 0xc2c144828704c606c40bd885f0fb22f9c494877c876f10dc2ef84690b92113c1db8a41091e1f6430b89809483181c4044a2b8f6e1ef45e5876e8e5305944a58a8f0b72046c0028d17133e147435e80c91baa2fb433787290f8228ac18687cf12621f42394c7c117da1ca2515c7a512621e9a4a5c165129616ea394cd0d05e9083e1c88393041e041c394494b823600144a58a118d7a29024a5c005023628443e08d0d0a3a03243d5894b0fa9284628e8b8510ae14642228bff10b2174406980d7001e00f4503c18b194927a601c80370c61279e3e287b90f7a235c3e149d98c5a27a2493c00f10ab037428e47678b0a161c36a884b15861392247c583140d0e8e67c8cf51a91069e24785188237208c49381650b760014337811b034e1ad46a287c1192e1a2c4af830b100a1fdc3d5874710aa016c0d583a2834f059408d8005124e16ec35c851d024a32f43b38d44823705944ec89e7023618c401b819a823700140b289e703361ad449385bb14222e1428e851901ba034c08d84450ba6003c01682571a9a069c1d94a1182ca35124f3c005124e1ae45fe819a93b300e40cd49bb88961d724c0c26f1811249e41181651302249c65c8a109303260441149b385a233a24c0c1650d9e249c2dd851d0a3211143b389bb12d32f441688a548ecf1f0464b868b0ece0c2c168828c9267201449987f69217328448549279046059436789270bf6020c2dc85bb000a066c1c08c6f0616147426d84d30236140400a82d1075606ac1454927800a05942dd89270d9e25a44c0499384ae0eaa4c0c6a903362e1428e8197023603740698445001e00b45f881cf1a9a095c10481a7075525a65fd86ce92bb0e0401e495b8d12264c2e486070f8a2e243ec4927924e05944f68d3a924f05944f685fb010600e40ed48d58d76107244dc62b06fe1ae242ec11b007921561d883ad05a626b428e476387720ae43c747238a3a136c0928cbc848b112c122464f887a1462270c3350e450c862f6892682cb0594410418193ba36aa0bac12503b505960028175151e0594337881d100a1afc2cf864f0f820df419087e70b6a1e4c3b1854103020ae40c184e08ec71ae43028dd086431afc190464f8b3e193c3f385b50f261b1615c818304de1d8a327c95507ea185c2cc826f0cd212ec25e887d10f6153c4cd432192aa0fd430286170b321ae42a08afe833312ec25e8aba82cb193c19085b5081606642cf800502ca05d45478635185e1e4c3fb87d51ba2208c0c085350c2e1a2c3438b9b03ea2152190c1990b3e00143378175151e1b120ccc0050cde05d4547859f0c9e06642a083210b6a1e4c4028b2f03060604270c59909c22654273877b84e209cc3bd43218b3e1f9c402895507ea266c1f68617189d0666327800503320c843378175151e167c35885b50f261f5440282cb0302060c44085990c0a138435c899506b209c413982a30ef7024442546b199aa369a327c17510390c860028165185e208c3278199083a208c3ea87ab0642213c16085df0106099c369464f992e109a240c00b089d066600286bb02ea2a3c31a859f0c9e102c2da86b10ef619bc40e879310461fdc3ea8805192e37441658181030612c43458687090206645cd88558bc623223bdc5b50c8e020c4218a170cde136c3b2c05b0c911ac632785b5000a05d42cf8a2d151e19bc3c988050f56099c3b2464f800a191c0418175151e167c32786b10cde1b163f387f7100a0fd425889690b320a6433446b1800a19bc6d346918aba20aa327c0050d76167c0ba8a8f0cde20743f388230faa20143d588d5162e23d442789d50c32185c37a85390bca23ea324c7d5100a2f2c3bc46118c9e201a213cd0310450596002842702ca10740ba8a8f0d2216d432485630c2228b45f68d6912621fda348c005084e059420e8175151e19bc3248541193a184463f87e10fc6330c3d14611924e184442e464b8c5600f2324c427133e059626a81651045055e13482c1061a2a1c3348157156d0596348840b0c961504002866f02ea2a3c31a859f02ca244c32446918c961504002866f02ea05946d380830bbe1f545c487c08c97001433786910a32225c6d381ac8c931f543e0881d0ef22e242f286c482cb33ac547859f0c9216d451687930faa1f0440287ab14ee0c3447e89d50a7209a413f816511f619a456089168c9333ac16184630fce1f543e088050f5620741608a8713aa29442f288610c2e1864424442782ea001435d8a8f0c92109c3e487ff0c9624cc6be46498c920014323808309b6134c03d866f0a161a462da86539b2a1f02327c7d717961dea325c66f0009192600286bb0c8e020c0d684d59046109e64b8cea835b06b41a7c7dd0f921ecc180c30d05822eea0d6cceb09b6016c1618bed0d0a35420bac0050c4606b40ba86470c9617b44ee8301000a29f42ef834f0ace00f41bf842706161a244114427875a0ec46dd80f9034e147c2e88236869f29f435c837f10ae00f2180c17513ba0c0406c80050c4617c461e88570a3e15a4648844d007a0cc61c18a1f001d0c060ba85ed0bbe06b441182c39b0a33bc344419b99ce076a0bac0050c4605d435f8a7d0336020c4ec8857058600f4212842709a50b0e00286bf0c4616f4198825d0cb9076e161851c82eb066c0ba841d03b600140d6819b02ea0c042b4856713b2))) (q (ReplayFast.packedGroup 6 0x94c60c42fd951e0bf264dc0d9020208b460c4a5d84b206e4103865a93b700f40e98cb106051fa6137829b10121fac4138831192a266c2c181bf0386023c5508d24853709bc4ed829b0b42181c52e429b8b4225d44e382f5100e0a6c3f44c9590622f2c3d749db8b4225d418b8ca286ab0ebc1aa83b28e9f20f46428ca313b6099c3a74a9993462a62180cda7195a279c651830113b51c1635e8704991f158c6474c91995a20f45cf8ca2991f201440f87e715de2072634c81f10be2072631cc33060916b62d687e6920f32e440f89070fcd3106197824d07552e065c084d2895b12b432d4c3b904632ec6a84c01827a1de23bec8310efa1f625e3cb771bca051a537cbc70a391df63be8a6f0f892f5e44b85dc97431de43e08aa310092e0e6bd84da96eb2d1403f4b2d98820c2254fc7ab13cb20144f28778952307442f885d693eb2a4441249f3805227ca4efc03b0072367c28c49d184ce1eaa49ec5b705c62f5a490cdb306060c241008db6914b160c2e548778d4635622d5c5ab0fcd0bf640287e715ca1e4a12fc25f03ee0bf2433c87303a607245d041c5849a07121f2c86701be21cc1f2800e90cf00dc01c8c62887332e421c881e810319b4040422d845a0c1a3a8cc970d1505de0bb8224894b1d44252416382f6058c0d94725886610c423584ae82f308140bc46a584120d5a33cc8670d1d020604088048b4b27d40bf42db9242208a040c66b0fee0b6c04088250a9a251c3bc82e11a150b6e33582d9904a22c440f4081900a020416c87f90cd624d440042d98cd62dd416c8a7d0102169416d88251916251c3bc45a589622a3c2bb853510ed15de41c8c8f0e4910e63ea8793103a169449e42d98cd60b6219bc87317410b6654f8824830326bc41240818ce61d9c5ba808105b219ac0c042d983b215dc6348625007a037c18388a516d906065ba80810ce61d9c2bb82d90302038467083370cf21a9421c88748d4b2dbc2228b7a85b319cc3b38b75010215dc16c82bd030233844e886a516de17bc2228d1293a3038433c89d10512277c61e49d181c2016404d88728cf301b404a8058830319cc3b38b75010215dc0c0800e8aef189c0eb8c68830311345ba80810ce61d9c0cb803d071206040148dd8810319ac040443981c22db4143844500b2026c290433782fe05cc1028b82810319cc3b38b750102076421c8161066e063c11882330bf90cde33987670d4a0cd419b867910c910e6339876716ea02040ec816d02de15dc21c8469111219e62b78c3c810319cc3b38b750cf230ec4e8828b05220b6c0408307060a075c600838893a32db419a844513a2003c07088830a422cb43194c3b8ce61d9c61d817302fe081c1028cfd060530ee339876702e2274400780e1110630f459685730c66277c2228b6c9107220c30149d1889a2744301846f170a065c505857293a311344ac467986722d944e88679051527464e88173040e33f461d49d182e2231c2f989d099132db401680d91a5131fe5488922953f153460b4a5f8b46297a154c4b104ce0aa458b866904fe1be42c28587153d310610b81dc8c7b0fdc31e4a7f8bce29fa5bacc410cd620943ea8c8b14aa2dd263ac38518e931f66588c7510d300f4198c33101c221a263ac0df07ca00dc2b48ced18c7113468743318c5e075c198844d0bb9310633987671882313e3608b66988319ac62087a70f4223743da4c4190461f5464b88f4982b1a8c34f83590c0a287a605c0911abd302604786d114e908960dc81b5044a0642602caa30efd2abe55789228de711dc379494390fa217a43bc669128621da5fecb1716ae13940c3884a97f7035c0814bf997da24c25fbc83914e61a7a5f3c65f13221962170c2e10a0a2c4a493c46d095d1d9e49388208dd7198c3b3461d8c3a1baa260ca3109810a6e2d3829a969b00645a649d98d36322206ec0dd13b114561a08c1484db12cc28a405184da0142362c5a90d8927464e8802c969b14045a649d993b235ba125c37904950c7613c831c830b161c0c2491584ce245218fc2c1063d014625b8050866318bc198406784ae019a5eccc9110e52f2e1348d0097870bb467b489b8d7e226a5ddc2791989112601d8448974f218447d8849030a1b425b8c2dd17b129b625083d686bb0d745364b478a9e2cfe09a857c830b183c0c28596915318640c488a8838f010c0e34833901e20b6416883315de1fc258fca8f0cd12bfe1f58b3e959b11a42ff4a8395061f52561c70f019d245e25e8916957b20ac2c18be4957714145fb4ab7845e2d1c2ed411f8206047c0a44aa386b609bc1598870924f19ac33687c1124e2092040c05501f6020243bc66710ee0a3254ac8e10fa12a26204842e8b5716ac3c94a83904a322c46d4a7d8d8230d253bc231032129ce418860b1071295640f860b104924ce11488248237046c3368932948336844124a2b903e20944a5c60b045124ce499822b023524ce3e089279916280208ec07b05b6140c08e479586de1eea3c2c26f0f811ca63f486150fe1172664688248b731fe430a880088532e14493411b82362082131c7950b061e343c78cc30f09066e35e899e823705942dd894b0b72046c0028729115a19bc0cd8262876f0ad43eb42638f822a3c499419b8a32345c547859f0336134c26d8913007200dc214805b1872184451583b70d2e) (q (ReplayFast.packedGroup 6 0x91465842c18bea347a11fc175002600dc19881a399aa076a009c23f0ace19ac0098c19034620bc0b28c9c834719ac00987ed0946168c0ba8c1906621f1c2b1880b07ea08fc5088835098a103c0d183cf1b4e1ec20d1c2690146128c4af853b0a72168c1fa8195881e28c4376873d07b1028e2c28aa0802708fc33585690ace004c0b28ca4802715a42b3803d0fce15042b1866b047e08340ba83310e0a06540d18da7071a0d8c05183cf073a20245328a61094628c42bf840f082621841f986e510920c4c085801303261d8a0d1c3630f7a0e7c3e2419586c615a42b3803d02ea18bc106823f0ac6111c382838d0ad2159c2a0850d014606543f587a30f7229d4530831704d22bd438785df0346334c007803f0bae06ec6bc42499aea0be20cac5410ac608fc1c68175088e1c141068195014609241e7839d10121e9c5328a61094628c42bf840f10c20fcc424810b020e23420cac5410ac619ac0ba823f088e0e34382820d014609243178567080e15a43a481950f4e0b0457a419582ea158c2b384070e921504335823f088e0e34382820d01460924317856907ea23dc3318599032a0b062ef8cd30745065657a868914ca29843d783190946247420881950dad09263de87c50f3e29941fa899b134223dc1f682490946183433184bd0afe2c3c0848ba681471fbc406883114a20fd44cd824909461834208857f0212028c073423f8cd620842b38569007a08fc2d382ca847f05d42a085630ad219ac11f88d507c60f3c160847b06ba111c3e687b91712177c4be800f00ea135c2858353184d0b2e2b1854107c60f3c24d866b0ac615040ba8569047e23541f183cf058211ec1ae862302ca111c1cb85df12fa003c03a84d70a160d4c256878f059635a2256c54107ea266c20780850932016432d85171bb50e5e5c4839d0f790d760ba866b047e159c3118165089a068c60c85dd1322088c161c6ab0cbd0b061f183cf02ea159c11f866b02ca23542b185690a82111c23d803d0b7e143410683970f9a1f8c3d187b905820c3413482c306ba265c62988fd04fe14e40f98ac10de21b7c395871503ca033c5e543978c460e5c24dc39d0fa10e5e2d382c3041a29941cb87bd0f4e298447e82c103e62a1c430884909360fcc20743978bbe169c1fa840f0932363432d8c450d0a15e411c8a2d072d11ee3f7839d10190f8e0ba8567047e19ac46a85630ad2369c43484070e920d3c16185df12fa0e8e007827d9702136a11fc66b0ac6159c2038175047e1fb460c880b105e0cc431783f50b46128c3e38411081e0f3c13e8d2d0326369c13787db06b620d43d8895f177614e429d8a3110c21b9414f808d002509f626d84d30e9234c4285844500de01e400788591a8508fe2b1866b047e369c1e78175074611ec13e85410d661da425683530a161d4c6cb435380f633341a983e2895b2cbc1ce8d6888f715a42b3886902e90e7e1fa84a30e5e369a11fc23f0746158c0ba844704fa15041e7839e847f19ac2b1847b047d09f63f587ef0f9a09f43dc447b82ea158c2b384070e9215a41d1844700c6111423d84db069e01bc03c82c3005a177c695447b8c5e00f2223c5690ace21a21d1c1750d561a3c349885901fa0404164851e873f169c41e8bed073a1f4440487bd0f4e24542518a8706b60c342078b571ae609fa1cec5a707ea266c1f688f7081e268402680910cc611ec5c843638b42169c3f5435586c621ea17ec6b90c522c020bac175053719ac41041c184b205c40dc41bf893224ea0abcd8d101a1fbc41587dd0f661f242c185a707ea25542cc861902ad06b61538ae882eb19bc33581bf02ca12b4647851d0a3207040d686bf18ce05d46ce89871a5e23bc26b839d04ba0e7c285801f017905d6647851d0cd6369c0ba86bf11aa147435c862910ba076c26d84d301a6005405d8354835b323c28c88970cd606fc46a8da7035a07066478519112e19ac0df8da7191e1464256851d01be03640b2829b038200f421e8485005a0bf412c86ad0cbd0c062d387e6853718a432541c18cd6323c28c851d01be0364439816509b6134c00a80bb017200f421e8485088e00b40e68a5d060605e45be41bf8cde12b4647851d019214643358301033619ec3a783cf1b3a261c233847309ae142c0df8c3f176106fe4f387e90536209c4188809192a0e8c29c854f037e070429d88628e9f323c28c851d095a0c040cd867b0cd6369c4f3883b1972241c5a98af5190919ee1be887301b2037c6cf800f007a10f433d4301860219ac6478519112e1d3a180c66b191e146442388970601211e647899f095a147428c80d901be211c3568303110e30c2423c2ff110a1a5a256c66f191e146401d8987006e076c64784ad1136146401d89870cd6369c0cd8c850a3a21cc1bf803709b6134c00a80bb016e31046d6800f19a2276a256c66f108e19ac0b288d5191e146401d8987006e14746d381db0c5600ec1c180d910ce0c0c352835713e6093c25648478cde19ac4238c8f0a3200ec4c3874f9b4e1d3a423c03b191e14644c380370a3a19ac26d84d303b6016c07d80550706219c423807f09f60e0c4df8c90994b327401e4ca3901a1fbc41587c90f661f741fa85a70b0632864d0859902af185c0ab4c9d8c561afc12a8be69707326c5c14c8f991e159c33581650d561acc5f3856305fa) (ReplayFast.packedGroup 6 0x31d433581d482d70f84140811b020a06d40bd8823036605ac21184d683672fb43e081830f1e1dac11f879682d705ac0d941b597da0fcc1cb881e836706cc0da825705cd0a066b8851c83ab20840ea805b177d07565f6839f0f55058633782cb058219ac009807307c20f740ba8c7d001e00f40ea862f04fa175c432802d028a080c103816106a60a0446182e907550b2e009807307c22f5401682c102ea31f420742c1802601cc0bc83e107ba05d44cf851d059605e40cd851d00e6004c1f08175058203645ea833514dd0b0601682c101c505e60ba807300260f740bc84470ad2159c60c862f001e101c669440f807a34dc203c5df196d05e62b1817500e628440bc8337002605d41ee85690ace2f5442c868f0d5e34421f9c80d0f021ecc1638bb6873f1f0441183171aa101ce03981750026215c5c285190a3a11141cf89131b863724533802d07e631b4007816f039e2df444c833687e700dc19880e2873f01cc13243978f821de4402823f847e29d2197cbbb107a1ec2039c39f0ac605d400980731226370c6e484db1a6211342228be1072e00b42b4856702ea004c335832f007a0f8e00781cb19b10f661b6823e84fb00a4013875d0c061134688407398321adc35581750c5e158c1cf84db1a620e5c5f08445089a016c00984d30a0209f42b485670cd60cbc1ec81a300e60944509802d0762082469b43d989a6140426d8015169e003c013888319a50e7e223817484fb158c0ba80130cd6134c26d850102f234c4222827d1b8621645ff427d80b628440d1c1a30f8e1f6c602880a834720f432441798d5619e20bac66b1042004c0d1817502f209f41f0839f1972146421b881d091e207a1cfcd9d073d068e33581a3197205e4009827d108605d428c851d1b92076c3918a6709b610dc5f0803913d21ae436783d918de0c2c1f18be9065d0f8e1688969051605b46e643d99056123c41841a3802609f4421817503450cde5d087d484fb05e469e801304fa05e46ce81750336135c5df833589f20d4a13ec17504cb0684009420b85ba27c20d0cb430e3505e6335882102f205d413e83350bf6004c1f08b6d19be36941d181cd02de0c0c1058b6f06fa0684132433582f2004c13e83e116da05d40cd88c712263694103839d107e19bc3b2427d84fa17ec335817502f2004c42185190a3a37245f080df066e00ac19a83a31b3e003c22781cd02de122c5b7820b065e06860d08d4c8747219c59143378a3a037c28c8be109b6004c53388430cd62f4421e8a71065e0cdc01e818b02da219c0b0427d82ea05e400988430347066c53384db18721d920bcc29b02ea147406c851910e6004c3358b4f19be36944c381cd007620ec0d1817904fa35320bccb7d02f20c0c1be8438834719ac28c801310e6147406c8b4f19be261c41d866f08e636940e681a3033630c41818359100a207440f89d10faa301c303863c814b04f415980a4873f2ffc1a7c39d0bfd05d614d86b302e906565b689da82eb15a42b3803d02ea004c335834f032a372403a8a8f07c2319406b802d073a20ec411881d103e35144d986071ba10e765ff8349183506560ba856300260d3c2b4819507ba3674632800f16960a44547816d0f8220143628792832b065465c866b0ac6004c1a7891302ea15a426d8dc300b634c40a2843717c20e741bf8397065e0b4412886ab07650e763be8c39091e18420cac195069d0e5e1e58a0886bb117c22c857a869f05d4009834f184a34f42b1870506a71eac68689e4869f05d42b4834f18ca28145a589a30d2e34f21a7c5670026068c25781750cd6134c26d8b4f0a0234c408089a3086e113c1e5869719722a3c19786ab0d6e0d3c1288b74869f256c1a7432f8b76006c21741a380520f845a741758ad2159c01e85690ace0e0c0d1817516da276c18181c9191105d62b18013122605d465c838307c2136c02d8a8f06260cb418181bb103a172c303881e862730e432441a382ea0e0c0d1831318660d4c07083048627004c01483e1169e136c070805b060a0c2c189832e86a7004c2b385691866276c00783dd09b6326c5a7432f8f5a1ebc4e387b286270abc5cf42bb80de17120d1c66b02ea0e0c00981a305762e0c56e42bb9076036401681c90606080411b827d82f631a20d1c02907c22b740708b4e82eb33ec2fd89a302ea0656355874482eb15a42b3801302ea06542278c3116f6276c007419587c211a46ea851e82eb002c1ee8b4e802719ac410801302ea065431181a3048b2e1428c851d088a034c4ee8bf0834706541228013034509160ba80130c462a4461e41958cde065211fc08d05762b2c56f41958cd6004c358866f048a0c4c11f88230fce181426287c106c6207c53084a30c72179c40283f50c7a065211fc24506a619ac1978313002608fc0ba803d07020d7413e87a3072e1ee213ec27d0f560e5e57a85df0baa2e1428e844517e109f61b18bed080e1ef43e2879f07ea128c157840f079e09f21aec363007a2fb420387b312ea0f3c157827d8e92146428e86d309b6134c13e844510ba034c1858bd100fe02ec5f8820307550d4e42b8174865f09146a2824510460c4e0098175133e14745c2851903461114165c0d310b21aa45f84245802605d461e802b048a0df41978d92848b05d4122862d18f909163358175002630f416086cf0d72))))) (q (q (q (ReplayFast.packedGroup 6 0x4c05a8c2f0a82158c0bc84271b6a25246b141798ffa1fcc3fc8c9f0f9e1f842d383f51342166447b83ed0c2e05820a3c49f1af903e600987f70f822fb417280f910421eac3ea8cd70ef103e600f85630026141c2b4856716ee051c07c80ff0052312428f848113f902d633580b482eb358c47c880c82d724fc048808f10921c0c39d8069099a0d741eb4161897a199c15a835512d9048648587c481c72234071411b911a250a071c3f7128502d600985410ac602d206ec3f907ee260206bc87d09cd02d641d809b903e20743fb880500ff127c4a0885f07f22e92039c69315321a3a009c07f10ae004c04d80730c46091401e4013813601cc03f862311360cc401b801309be19ac5c2851d197a02d448981db09ae038c06b80fd0236003a05ac66f002601cc04d807f170a226c1988037016a0d4a04dc66b00e6059403f809b183201cc35f801309be188c12a837f01ba197c5a284db0836135a071c9dd005a093c50d409b983201cc009866b02ca01fc26f86230d5603745ea809b0ac60cda06ec9dd005a093c32c40b5984a2f54321800e813715a42b3886900fd020e1d880b5075901fe03988d5002619ac0b2807f0136020c1f080dc810701fc039809b0d7e004c04188430cde370c33581650a3214744d680e30e46048461f8ab2824312ac2348a710cc210bc12e801a81c7004c42180730d7e226c1be832d01be1bfc35c83b11b3e006c314864515110386070800e8137020c03f866b002601cc0b285190a3a244c04d81211b3a135c2118d9d130e00e400983e100e619ac07182eb051a1d5c5a540e3930e00ec01c80e301ae331c0b681a881c700b4071817104b200245bc41218cd6020c009807f0a32026c4c3848b00e612a41f0816519be36945b6816f05220a2c61684d108660694659409b8106004c489807f0a3a01cc533809b0c5618a463683368137020c0098a6712260cdc03f808309b6016c0098a671b86244c28c866b00e6059404d84a9087a122c217802d16da006c6a082a70c91026e28e80df01360e0c01e409b8a3a037c0098a671b92244c28c8073007a0e8c04d8b6d003612ac538842e8137219c1d18253160637345b6408380fe19ac009807302ca235404183e10136037628c86bf1a72261c25488ed0cae096c300409b81ba19bc04d835281bb004c041809b1b3a2efa04dc08300fe01cc04d8d390c5618a4687409b80fe004c041866b00e6235428e80df01b219bc633809b002a03741ac8a9e81bb369466f81cd00e6004c18182090402048204dc0dd00b6026c41040dd828e140406e40a58a022b22041c26500ff004c03985670ad201fc01e862b014a2a0404183e118ca2dec6cb80d7005a093c0b58a1a810701cc2b3856900fe00f400980a507c2319406b802d049e020c540862b1b2e106c21082c2814b01fc6e480730ace15a403f803d0c56002c3358083014a1afc12a81651386113c03140a58ace01fc2b4803d0106158c009807f05760cda041c00b00e6235400980e116f60e0c182844f095611a421289f280ff15a42b3803d010601fc2b3856900260f841ee800f032a3674540807311aa19ac6328913140a2d2c6cb81a915ce0a3420d816d084a0baa041cc1900fe370c2b480131086051403984db01061afc12a837f07660a1c1d8408380fe136c00988430ac619ac02d831310161f6c052877e80ff15a42b3803d00e618ac03f8a8100260f8446a866b01061afc12a837f02ca197c32c841b0c02216c6cb408380fe004c1ee800f0ac6020c1a98c65002a01cc31580130ad2159c46a89db01b21a941ab824f0243286c26b408380fe319400983dd001e2a042808d9700261404039862b0ad2159c2b188d50cd60e0c4ed80d903a61a941ab81211242020c127818b0cb60b9420f8b7680ff15a42b3807f007903765a682e50181026e4e88c3a80ff01cc2b180130cd6134c5a784db0a02016c5aa80fb045a068c35f825506fe2d12039c01300e60f8403f817902ea026c0b080dd02d6180a0b0c009085205820bcc66b002601cc04d807f07c20f740ba89ed02f205ec0c68c75001e0a040e7816f16fa22646a3418d80e601fc04d817b15da05d20bdc17500260f741f0817913da00dc198862f001e334c3018207035214720bcc0130cd6066c5ff834912262164007807d02370a44146816d05d5026e03f801300e60f840ba85630ace15a408d8075007a18bc612809b00b2145c06b802d144a05ae104820712a5058603a801314222ffc1a48c2502922fec42c411b8ad2159c01e8175002601cc1ee83e100fe046c2b485670cd618bc0078cd30c06080c104820704fa1aac35b8b6b12260f8c14881450762254208dc6ab16c901fe337811b02c205d4576816110aa01fa08dc66b02d605d403f8bd910422fb408d81790f81037606e851c8237004c03981750c5e0f840b0803b095e01fc5ec811b001214045ea8ae1005a00640e58d37031a080c11b837f0ca505ae0b0807f002601cc1f081750a3a035c42c80dc82c305d42b38569007a0cc40b0866b0ac605ac41087c117da05e640f87ab0ef2208c40289e507b229d20b5c013184a01fa0b0c1750ace01fc2b4803d0662158c0098a11184a0d4a03fc17502f227b4335801300e605e41f083dd02ea0b040b08c75001e0a04013882102f601fc337816a82f705d400981610582) (q (ReplayFast.packedGroup 6 0x146337880500a2208206bc10f01b9014603f80d700260144076889b09a903b607c84b101ae014410688230a6a207c3e08d45098203b40aa854b0de905e615a8b6081af014407c80d700fe226c31a8331041a004c54781790b4e1f544118c9702f7028c498854b0a9e09cc13888490daa1a2c5cd83d3064623220bcc331103a01fc44d87d509620cc4547888d00fe226c1068013104605ec5cd85350a9e1a2c34383230bc6218a06bc0f900a20cc469f409b8136035a0b1c84b02c313a414c859882ab153c582411b8ff21fec42085e10c0e23e45b9848f0c7618e431e85390a7607b423a86e880a313740b1807f02aa014408d87d90f8a28440b0411b81f2058c03f81551076014408d8a110fa9046e0bc811b115a1f5a08dca8f09621d9c106811a82f32a3c5fc416380fe055402880f90962083419881630fb61f643eb85a10b06046e30388d7023505ae04d894082c70ccc1d14161904e160c009890a8237223431e809b0236139a028c50d041a03e4028876702c21f04011c54b06b62604001802282c3083400984dd01f21d9c25881a909c9026e2a786e110921cfc53689390aea07bc53c405181f220ec2588331151e083403f801310e60e8c1858339067a0cec28e8c110192003c0a6809b111a153c0b08051103d058615487ac80a308344ab84e3109601443d5409b89ba026a0aac6bb133d053e31e898081c72f8462c40d787ee0fe40b080d68047152c2a784b1056a2be437786f50e2a033c3e0826f144e0374551802311f50376187839103c60bc2011c6ef0e0e008c29984cb154e01a40a788fc80ff01fc60c40a38962251447a84cb132e2cdc3458ac10af601a422c8323081901fe335807f0662158c00980a314220dfc317820d0a8203743de8d63101a0554071880882ab09bc4cb8687146215ec2be85df143a175c1b6810703760bea06ec0dd00fe0cc40518a110a8203b61c6820d01da051e29a89970e8e127c4a0857b0afa11dc0d240ed8f9209bc25886690b0e127c605894081bb01fc19885630026028c508838d041a15043f987ff0f7603b406e87fa81db004c03f80a314221ffc1bf862f0a82038e35f825502ca038a06ec26f132e28c453a80dd07f21bd4048836d09ce066415240dd89d62664048813f143a2afa051c0130ac6058c2a0807f06621d9c076850d002615042b1807f06621d9c2df80f11afa083425880dd0f6e1f741378ab10146051c4cb83f907ea05ac27340dd8c6a08340aa80dd028d05563e48d81028e0fe41fa8b37168e15ec370835d094903c63f987cf0ffe1eec1888d5d056a09bc0788ad105e60bd451381551572083a076c20d01da051c6be84b1128225241fc83f702f21edc3ee8ab114c205aa0bcc9810f8a1f246c08537166e2d1c2bd835d143a05e44e4416380fe0c840b180130a8201fc1988563041a06340ca81b30fa212c44a0826f011e024402e884a836706542b18805002615042b1820d00fe0cc43b381a981ba06320cac5410ac6127c402418d99321ef427284e7011e0244425858704e224c20b1c07f0662158c0098767041a1504076c7f30ff621043dd80b58f9e357415a826f144e0a7c0c3808f0122212c4d084e50c1a12ec4c0407f8026020405a837f0ace004c03f876702ae2b6431586bf04aa05944e186591866216c6cc847e81c7196432f85df0932038a03fc563100a004c05a837f041a150403f88f10c561afc12a81650cb2197c2ef849901da058c348857a82c712c44a0849f0ef62652076c7ff01c71a242bf830b14c501fe00980b5071a08342a080f901c601fc413867d1062160c41d84b1132e1d1c4468941034a15f203fc38d00fe1a443a38941093e15f405083f9021203b203fc5a100fd038e05a80130ac62a3c0ab81210a8203e44a0849f09622074547883b01c5055e35e88c481f3004c3fb40b58cd602d42b1801302ca03e40c6876702ae35f400987f30f7a1f4462b87a717da0c341ad88f310de1dd4131801911fa2d5c129816282af158c009818d0a8214340ca8157028e25040d487d70f86232c41541a987f208342c18be50a6a2cdc2be868b06ba05e44cb8747034b042405080e682f314d429b8b4702f1055e3fc8c9f0f9e1eec3ff8311132e2e242f285e311f6068c33484e504ee09d40ab41a38e1e199c25e891703861c720cac013031a02d4106854118ae1fdc25881950fae1f0c3d6894106b6023c5fe41958026150405a818d0ece315c3fb84b10b0606543db8a470f41065624f83f707f212c40ca89810f3d06562c18a470f8106362b18805002602d461785410fee083424f882307f205ee3ea8c9717362cdc3458b4706ba05e6191886282af0fdc36840f98026158c05a80f918ae055c6be850d002615042b180b501f2315c0ab876702f212c447b8b1082f31fcc3fc87cf0f761f843ff83110b4e266c1fa89a1132e1a246b385c10bca199c17c8a9d1471055e00980b501f2315c2b1820d0a82055c3e887e31ac62034345857d064604d45b1415782ae03e41768013016a315c13c85630c6a15042588c2b093e349c29a8b37132e1a2c343857b0e8e0d7451f85e50de630820abc0130ac615040bc40f98ac6004c106854102f61d9c0c680f9194614d40ab40f982f602d40b2862b0ace1aec5f3825301f106363f987f9193e1f3c3dd87e10f4a169c1fa8ca082f7) (ReplayFast.packedGroup 6 0xffc475828b015205c40d5802d07560f6c0ca817b0859014e029818d032b05e404c8097013a16dc0a780ad030a039416e80190cde065412882310362019c0b6802d001e0f6c2218dae832b00f41c58401065a0c1c0e881d9005a003c1ed89ea831b02742db8913029e16d46498187938a208a0c2c2dd00ee050c4f0417b87d20f34232848508a1014e0bc8099012e02b416e801900a605ec1ff842d18be02b416e818513c2050c058418585ba01dc054817482f7003c0b68b93007a100421684a719e5014e0bc8099012e0b7400c80530152050c0bd803d01620f6c007816d172505ee01d817b001a0f6c0c88067005905ee422800e80a705e4489809d079e16dc0a785b5015a0b744f0805b00ee05d41ed8053029a19bc3fb86c9075e0cb426687c10cc612cc25a8819102a240c53a4179813a16dc0a7808502bd053e00980048257046c09584ca823712cc258880281c705b41a18c72813b02b400c809d007202640a08bbd01c600345ee40e3815a0b7404e814113c201dc5de8099003200e457081230252014c0718225086205c414483cb005a1bfc2368d7f060a2adc34b814f0235027604a80ad05ba006403d806d00ee02a40bc805301c610c41ff809c82f300340b688e5007a02742008bda81c7014c1ed8c3f005a095c0714175987e264c016416b894e10ba0afc81112c22012056c0ad05ba057c146411b8ffe203440c85230a86046a0afc15f002613f4280808506160d0c0b5880d12c220620b5c9c50d15058e16e88ea82bf13f42808085100a1fdc552882482572714291881881c702f40c881b6817b00ec01b8251036e230c1d540b1987e316c016409585ba006414680b1036e0e9c1d289bd13c213f4338801905ba0a3405881b7074a02f412889b3051e05b411c825d07320e9c4de8bbd13c2025401e84fd013a002c0718a091671025627e8085012a04ac338800f0d7231841e383cb0c0a0fac20b84710bbe20ec31d87f716662022058c0b105ba0a3c0b6815f006e0642058c2dd051e06740b6828d136600640a0839b075226f405880c309fa064401d82330ce2004c2b686b8816300640588191007608cc4e1872509ea1024005809c82bf0b74146833f065a057c1a088eb00322aec5de80bd13c213c43388191002600ec119856d10ca226c55e814f938a32aa071c2dd029e0a3419f832d11d6006412e8251074e0e9401e89bd177a02f44f084a709e210bc0718671079e11bc0098c0d033e271455e414f812a05044dc411b927225e42bd83cf15fd042e3f8879d0cda25ac407866315c90416259881a81f30a345b7807d040e00b206bc10b02120a7a049c54100260f242a080130125026e00988248127209449b881c80ff0acc3bf40518f120b3c3b840338bce2c1a009c66b0cde024c3b3803300fe27b400940239462269c26040138026008c04980330b7e014428680d712ba2014009802300fe00cc28680510b7e024c06b80f1107603e404d87c1023600f429a8b370d1629840828687063211844308849103e1c640c2826f0a4a062431e8c090549046e011882281e31afc6b540d79afa1f5407887c1056a12c404d815504de0d6c4c68af9053e06240c38849011e1c4406b8a2e81e31ffc07887bb0f9e35741888178804720140198a1100660c8441d809301f214343ea87c1056a026c08d8a27029e06242c98023093d046e1ad87c0812700cc03f80930d6a046c22588790bb9046e65880938066215c03f803307ca014401e4033900a00cc07c84b1012503765b880b582b60642049ca8f0f0a19a2019c0930066014403f801306fa046c05a80dc8237004c03f80930fee21cc028837d0026046c1968853060603642d28ad6823712c454789d10cd102d635f82fc8147033c17c40939042004c01984d5002600cc05a80a302ca014434d850d02361fcc6b1880d0fa2201c15a858316561a2c5cd868706160c8c2ef85e30dda009447d870d0eb2058c01e84730c5205ac37a855f06c206244a28093054505ae09a88ff168216020b1c0df10d5046e01980b501f21f545478013056a208c0b185a7103a325c345817b17361a1c191811a82c712c44468155103a14d44ca88a90d162cac5cd827106462a9a051c7fb10121f6441388311b22160c15a80a31262152c2a7827304e22dcc5cd8687064628bc08dc5e30dda06241b08619031902d62d08013006602d40ba8806816b004c01986350d9e143408d80b50d2220ac3eb83b71b16026c5a3816306b22be4120816b0c1e1be443183d316b6301a0b5c63d0942303c603416380a201fc35c81a70c61046e08d87fe806701fc0cd8032824307e40ee403390422074402803302c605ac2c180130242315c5fc4163806605ac0b18c2f107506362ce8b8d0539058e45484b102aa160c52d827304e2058a0b5c0130a1a327c3e787fb056a315c3d28267185e1eec1ad8a270e6e291c186831f03d607840c4824703461cb2019c0331039026e1fc818c8067004c04d88050066168405ac6070962160c446863d10be235c0b540338c6a1eec3e788410c0e053c019854b0169026e40285a10faa004c3fb819508e6026a0cac05100fe2c020b5c18910fa05aa04dc60711ae255c31e885f0312026a0c6c54b093d043e40f85ad10410146335805081c70d445f080e30a1210aa076c66f1009037640381751011))) (q (ReplayFast.packedGroup 6 0x20142a185270d1607d425c84e7047215f433485130212012c47d82ef18a90a6629889d285130dec06f8304850f178c40e4281841e020213ec81d04ef179443141238a8e280202bc0570246002202bc0570246002a13ac7c90f6e213c46c879e84db187c44842158a06293a066c0cd0f91058e33285910541041e24182150de90336259852309961a2c07984c90d0e11840fa88fb0e1e144c02180cd020e15f2018c4b30a2614440b180cd006210ea135c3770d4105d62a9810d0af904ce2a981328007000c5924091812205d20bcc2e102f1099634d8c1684c7004c4ac41b191ba06c2072c5350d1901d6601819c801f01d400740d581aa003a06dc0db001d01be037800e80ab0154007403f807e003a005c00b01c9002600480e484c3148c59f4259896614aa12bc8190a86203208dc11b17ed094e40a881b1162200a128c69f15163372127cdbf107108ce44a823283b722bc2a88a9303b509162a3887e8483199c2654147834a051a11fc3eb07be0f3211cc0ef01ee15f211bc2af04ce047619389d70d11007e00f866d023908ce40a8b3b046319b4402422586fa0eba095c7fb102a20c429380030255088626984d718ca0f845e8420f8b660b7c34086c704ba13fc05a803b17cd082e63f882c833b067404042038052268c5ff419d840626240ce8d9d0cee135a0cec203033a2622101cb1500260602100c5c91ba1042e53e810a83db1e5440041778f1623dc3c7410b82ee1eac4e8822b021616cc3c982ab03060a741b78b150f8105de627810b0b66194a085c177121a22f43608693130a0d1c61a8b670bda19ac05b8201083a135c27f850303da042a100cbed151e19b4040820082ef24342f686c116ce19ac61a85f90d2626140bb8081117a0d1c05b81ed104905de26b84ff09b619fc281801d16a200340bb405980b2003a100c0b10cd10416082880083db19ac3368a290d4e18543eb897b102507ae55b828e83c31e9c51b854d00261ed2038c071001d067e1d783b5044e098201cc039033d07765e68b26824b0c1c18181250711076e2a98dc483ab076418341cb8c420dc435041c3976201ec61f83e109b10706535882483770dec18141b5811a2cf20d9c2d1143230fc5cc41b192ca206a05ac5b30a06007405a81b683571ff42968816835307dc13041a78fbe004c3e941a58d3e088435141a387ba134a0cfc03b0711067633b84d28337134c26b846f17a106661ae84c8832b199c33185a911021a74437418d8572060c513836b06da09bc2aa8aeb0d89061654b80e70af905ee2938da882f3140c00c89bd05c62f1c01c803715c2195415f80b5816a06e20bac08f10fa166c2cc860f14f505ae4008535107101b6249843280cf0b445d6400389662c9c34384c903ea03cc23088fb0dbe0094383873f0ec205ac001806904f6019c03686688007000c1eb416b8966132423083d10bd6019c0348045008619a42e1826c80cf13242308a9b00ce1b420b1c003008609b4556815b88fa10ea08dc8390a8e2062071c80d0a4e200a06ec713002602c205ec3070606049458d40b18162046c3f940b78dc62f0c69a40b1823626a2056c775128a1f4204acc31060901b62c485ea80cf09ac2c585ea800b02b400285010a0a0b7400c8053012a02f406e80b1005a01b405b806701c629dc0ba40dd85ba23ac1a182dd016e037412883ab06f20dfc51540dd816e053c1a182dd02b60a2c06e81ab07560dec515415f888617520adc06d01c602dc015834305ba039459a81ab07560d0c16e81ab076a1af41c589b51a5102f60298343015a001427e85010a0a0b7400c80bd04ae0944016816300da02dc071800f02b619c406ec6bd07020eba05ec05305ba23ac5b8816d05ba00640db80530686001405b80bd032102561a182dd04ba1a62029c0050a0a13f4280805305ba037402d89b9026202540a7815f0ffe203440c852311c5057e4e28a350af9056e1ed803d07fa05aa06ec0050a0213f43fb82db100902b602982dd00ee050c4dc408385ba006406e81b6800b014c16e801901860614105805b00f601b40988141010600140ad817902f6057c0568081029e2b84218872508d60704016415f80a6082c00c82dd018601b403d8083000a056c0a0817902f6003c1e585190262057a0bdcdcf09ed056e0028053188e00140c2817b02b6095c327802c82b7014c00c82dd018601ec040814f00da06140db8b7102b6003c0b883fd18c200b20bdc08300a6082c098801905ba030c03d815f80b602b60af817b02561fcc3fa84e312f10016029801905ba030c03d805b000a288424884870b6e053c21683cf015905ee095857d138a1ffa056c7f7099a12cc408400580a6082c0a0801905ba030c036809702f2373c00c82dd00a6082c0a08179030a0014056417982da2e4c01e40ad80320b7402980c3013b01b40074005812e0034337866d0ae200141128c610e61025e2b680130ae5020e04b805300320b74061806d00f60614071800f041605041fe803d04a20ffc041837f118624f4338408380a6082c00c82dd018601b403d818501c6003c0a083fd007a09441ff834301061af43618670812f006416e8053018601b403d818501c6003c1a180971a0e00b204bc3db086210b42da84a7124e1a5a029c2dd003202b404e85b7029e05e44898097030a014c1a180e3001e) (q (ReplayFast.packedGroup 6 0x13cc3aa8b9d0a3902be0b28131028213f416980af04aa05442558433085602cc237866107520a320a8c91305a630fc14684fd016610c41a88d30815313f427b80a9051904c60a0812b026202be5c3803d095202ba098c32d05a60de411683030392075c0e98c89051a03840598c6082570cb41ff8401007a0de4116830303a60382066c14100be004c04982d30ce61b240888be3015e100409580cd007902be27e84f7029e02bc219412b80be024c0a080130262244c04f838d080200f4106882517be1fdc3e089330aa609bc1b78a7312222eac5308ad1117d044602f8b870a82004c04986730d920b4c066801317be2092066c32d0495024e06688f106860b4c049828b0d2e069428c82071599024e47881a5012503361a18b0d034a22b441281c110fd017e0f288ad02a607940a88013000a0b4c04f8279071a102c0c3812b027e04440d4835906fe0e0401e805f0f7e1ef42a180cc80bf11cc31a80b1081609bc513829f0772055404781890dea1d340c6802101de017a0c6c6f50e02039c034857d099606320d4c01302220c2c35f8187075e0eb4098814104aa00f4314890f0d7104fe35f801305a60cb444f837d03e61bdc0a0800b00120274146412b8026061c1c6812b027e07a4066832d06fa0c0c0d483ab026215f20d4c223035107a60098187016209e41c6825703d21fcc40184cb164e2f4c0798033184107a6009818704f20e340c6868b0d0e00cc0d5413f830e02c4176826f022204fc12b868714620c6c2f3822503d206362a187f4827f0bb4088826f030e02c40c6868714620c6c2f3813f044b1fcc0f4c0250e7e07a209fc13f09cd04460c381110d16063640c879b031a20320f9c32d044907a6264827d08c20f5a0d2c3430a2a06f20c2c1a5132e0612066c7bf019a1eea0f2c6730ce1070e1bc830304460eaa0d5caf71841054e15c815282fb05bc04e4159929a0eba0a9c0050f25054628081c2822b149c4db868b0a22144c0fa845701d22d62088c7bb0f922c9c3df40f5900a24243bc40d1870a0c0c18280d101b6216443685d481b707640e880db01a2110c01640eb806e0492067c25d05ba0afa051c0d50059017e23c857c809f0b4446940438cf22622017c015038d008e13c82a90022013c0c98023062e09a44498af50d1607cc23186df0e2a010c017800102a20922027c2a9050e0a5c41b831704f21a2c660817c8087008c6e08151005f008c57a81f3062e1a2c2318b1d0dd9008e134831705061a2c07a89830046131c023802f055a01aa017c3170d162bd423182a904d21c04383870f0dbe07a4568882505f20dcc28780ce80470c5c4c1829700460b1c410402384d219a457a804b0b7e0c5c141868b01ea118c01182a9104a2d640f48ad105f2010c2c385850db61b7438a87070e56028c593806a80470a5c18b826915ea1a2c4e38b0f08c6008c262802f0a1a14c4027898305061b7c37887070e5604541638a22809f00bc18b82a9138e2c3c3458af508c614c4378872b03ca143c390826904f219a40278152805f0aa413c802f009f064c008402f805e056418b868b161e271c075402f852e2082011c29702220aa43fe80230dfa1c3c194883703560c5c3458af504d20c740278283098e017c017866901460bd2088c1ab05522c3c18b89c70d16056413f8801063a03ae02780eb179607940a88b1d0e4d013e57a83170d16118c58789c704d21b7c378829b0e2a1c84395866902d20794027811084ff056457a83170d16118c58789c704d20ca401186f10e1e1bf439081e5005e09fc1628169000204460a88d76805f0ca418b868b15ea09a4263805f0cd2033c088802e82b30c5c3458af508c62c3c4e3826913060a0c16380f50dbe1bc437687070e560454263805f166219a2051c37106e60564051402f9b822344017815883570c5c14b82a90d162bd42318b0f138e09a42868b270a6206ac40086df0de21bb4383872b063a0a944c18283058e0452152c3170d1614c457a846304d20a9415741e5862e09a417a8bcb04320792157c29b0cd10aae29687f68553004c18b89f90d150a9628784bf02a22f2a14bc66b052d0a6e0f9871f02a50a5e14b828714290a5e04d8287862e1a2c57a846313aa0a1c31a8269009616fc5ac836f15a100be01780ce850f1a6c52a885084fb0ef41df427b85721e7213bc27b048109b624e85450af5098627e814f0869065e0cb80970a3108e62a48260814f03bc07980a6820b0414334422b945223da038c07100b1071e0e3822d0a3a147c246803c838f037c43a41a78a8615340d3411580d600040e3408b8972156404584e6800714b4001404b8096014c3ea8b8b050e2ed408a813986d2272a08ac9e304f9042627f8b12803f08542d9801e80a7014c410822b1a96014c4108109104a153411841098536014e02987e706020424025c04b1049042640e85e5151e0a1c1368c8d12362494496888b12e208741f78adb15aa298408a4053951e102c0258825021220742e48bb5125a222c2a3855300a61de409c821d043222ec1e085ce82730a1c4fd863504fa1bd429d813880a71a0c0258825047220744968553176a308c14380530f5634144e889d515e609da052c3ff07ba029211cc04b104a102c5478bb5103a24b448d888b052e2492084c04b104a15346a5404b951e0a1c00988110cde) (ReplayFast.packedGroup 6 0x19b4129404d8cd601340298a550cd600443368a291a9d014e33580110cda28a4412805700a61a7a02bc02f00ae0b8402fc9650f01014e302805705aa2c4c27f866b00a612e402f405380a62dfc2dc40578cd600443368a29104a1a7c25c866b005e181402b87ef0e52017e293866b002219b45148b8e80af12e433580110cda08aa026c4b90cd600443368a29009a015c47b87a280af0b844b2876c809b19ac5578824805f042c335866d002228a4412802f04c9010e47b87e4805f00bc08580110cd608cc412402f8d8619ac412836f118a1f02014c08d056e0a8a00dcc29141d0046008866d0cd62a0a008c081008613fc45c801b0cd601d4014802f00221f0461984d700ee071c00a85b1042900be335882500ea19b4040801b00be024c40240298102010c27f88b9036619b4040804309fe0b545898805003619ac412854d0cda27645ef892306b227dc302817f0bf9006e040804309fe015c00d80630086006c04084ff044200ac26984d718ca0f746ce805516da07340b78028803719b404080430132012c02b85b109fe08840ce866b003605e4170801104ea00bc02684d280db012c343402f8b62020427f866b007612a401c818f04be085c017842b07ba03840e68bef196500be25483fd0926038432d82071965006e02180570b62020427f8221004e00ac335802f04b61b1c340801b00221f046198289028a071401e84a900da197a017c0810086026402584ff005d02a60d387d0805f1a241858d6d005e135a04cc19d0cda19ac2bb406385aa2c4a02bc66b104a19b463f8804809b261c0cb40438cda010c04c804d0c4a065c0218099009a30a4302866b104a174c02b80df12fe0c2202bc04d0c0a19ac499404d8132010c33680810152015c0cb85190baa018c0268a0c80af026402180ab18d60204335882501521f041b7889700ae370c03c88e90e3502ae2f881fd0bae2fd40fb865d0cea196a054c081152231ac06c851f038e040402b4099846219ac412854d0086020404c85ab035e16cc340828105be097410a80b5003a239a04cc66b0cda02fa021c66b0cda201410580430cd619b4402882511ba1f54049c07711c21f0203bc66d010219ac03b802b088a147c61e8263032e15bc248846f1112136c426805480ef19ac3368db106f20dec01e89bb0896321a021c08102160674021867709a6225c131851f0bea066a02fc20f0d020b7c12e862709fe02d202bc4db09ae13fc44b404d801a2d42014c66b024a32d4181400984de1f1a003c91302a600142058093015e00241858c3f065a114c0c3868b10321ffc3e48a59096609bc2d78669099200a42c38041000d00a634582a103061e6a004c2d30516015c015800502e6057402f866f00ae00a4057805f02a6013400483070199013626e809f0376013202bc0af00be13f416980c50cde02a402b81410ae22884059828c80af02a402f80af0cde13f41698057018201dc145802d03fe07e40b783ab02a204b400581110ae1015e054810500be02bc062866f122613f400282d3013215c45108487015610ac14980c705a60a4c057802703fe07e402b83ab02230c1c67240a9820a017c05780c50cde244c27e82d3015213dc04c828d0516310c03b80ab03f2081c0ff805708620eac1838351071608d46d18824820b017c337809309fa054c16983ff080204140a1802d051a05f414541058ce61374169809f02a201340828099007a0de41d783ab04aa1b22082c0c100ee0632063cbb902e5031602f80c5028600b433780050ce616ec0a0805f09ba054c169809f04b6031c1d68105007a0de40264105880202a414582070929031e12d815300be244c2cf80af02820014169809f0c8e0e8432080c7015215042b8848d051607e42ec8a8f020a0c0c3c3410584de280408240c78c821374200804d007a13840e48d14818b024c02f84fd05a619cc08883ff080210640a880c5018e026403b803d005a09340b783ab076a34241bf86470d9104462cf80af0126017c27e8153000a0b4c33981110cde13dc042828d0516310c03b81f9040e07fc02b85bb07560ed418383590c820a7c2eb826f0f0d044616985410cde044463b83af0ca20eaa088c673104a1b240ac40af8ce6053c16980af026230fc02f84fd025607040a6815102ca00f40e1819f0a82044412a83ab06b2004c522419f838230fc169828d197a14720b2c56113bd053602f84fd0126004c0578131187e04ac0e0891309ba054c00282d3013e00340a683e7085605940cf81a90349070604c856509ed06a6254848913750696257803d12fa095432683b4833f308c3c380351049059614481c3170e00f42548be28257004c02f84dd02a6027c0268289025504c605780930ce6004c02f84dd02a60014169809f005604c4364819f065a01320a8c09d070e0302098c02b00be13f4169867302ca12ac098832d0512070c0958b871b4a10aa098c05f02a6004c066c4dd013e013641287c104de2144500836f006a045c2418001800228f201ac26f10a228041b78a4d15e6045c2418a3d006a0134024872b0cd2269417d81e70b8d02be339801300be00141698143028203340b28131015e0ffc200803d04aa0544059809d184620940d284ab04c211bc4be865b16921e1a0d2cc3f031b00b40b7828a82a3050402f867302ca04c40a1800505a6)))) (q (q (ReplayFast.packedGroup 6 0x19bc0a940618672231c06881bd0bea17cc030814900fa0614081879102da03540cd84db0cde0f740a9414d824205e462b85ed104a053403d88c70c12097a0a6cc57104a04842f681790012053446386970f820c2c4954121841e209462b81610406048403d815d005e0734016415d98ba054462b821702b904861078825028a0534090820f042106b644e878282fb30a460e4085917a059203fc15309ad00be1f085c48013002412b882480130984004807f18ba054401789630289002603f817d00f6136c0d6834907be0214153828f02da0164064830b04aa00243e0829505e906b60d6807e84c30ad43ea425780fe3174153825504ad097e0a887390f81095e34d80b70d4600be01782b50151095619c8ae882fb05f4597817884a7244c0b281890d1e11bc142424d8a92212204ac697037a17cc06c821f091a059c04a42098d1e1a4c104819d133a0712125cc37001d09260d285da848f069c2ea4241834a18ca11ac6e10ec21bd448881f5004217ac53080e7175508ce2ea8a91034a00b2084c0df185204220dfc69f037e15ea118c541033908ae4db8144844f06c40ce422581b20712061c5470a4e030a111c207044306940ce421f81b2071a10cc1650d2504c60988668842f2bbc0aa40e181c2071210acb69120508463378824841f05844808178841b04840a641f782a207dc412412192ca054205fc547017d03ae183822d024100de01b812101d5082e30d85510d3d081e0dd81a9007907fe0ce8d21038d07f654089871b3607120fcca8108ce225c69c81c517fe286c07e898a83ef24d40b041f38a0222e201dcb2d007607120f4cac10e1107965f9803c82fb0ad4158817c815f150c05741d380fe19220e8c53b14d1051e2a68146839b00ac1ce410997820422026c5e10099002e286800a839314342b541c78a3e20420e2c51d1021038607088108387145c40840d381a6204206cc0d91021037e06f88108383110440841bb8aca20420d8c44b102106a62b08810834f113440841a5888a2042057c523015d00c629680308347149c45341a19a8a03ea075c1bb01d5028e0ec80a2833f341407d419d8a3220420cbc52110210046008832e805f0044017418f8022356a004c0110011043e008810e831b00446ab41898022369a0c3c0111859061600882ea82fb00443cc417980221f6a0b2c0110d990586008882882bb0044417415980221b2a0aac0110fd9054e008850a82a30044405414f80221ec20a6c0110efd052e008867081f7004441040f1802216f2071c0111075004e33780e30642188c00988110baa10dc0788013102228d440284b90a2103c6293882281c7177c19080131022036e4db8822816b02d431186350cde0df407d80f10a821eac50f80131022052c25c880d01c61a2c343830b0bbe036a0a5c823100a27e44db899702f6144422b88f70aaa2a342bd40fb8c462a441be8a1f113e042c08480fb13b902d63e0866f0026204405a84b9100902d633780131022208c5198623002620442938513016a224c177866880ff004461c807f0fb5026613380991009042608485d6828b004c408414398021f52090c15d024103e63e889650ee103ce40289730fcd01a624b803c80c32db407c40458dea01144cb806111f501165548bab15c501060a18701008201a40798b208083011402041438df61bd431f821f054505062658241096e28f201ac35f16ba0e3c388886103c60bda000c8b504de000401a401f84de0d6c48f82f305ea0e4c1c881e30092007a09ac69706161b4a098c16309d104b630e869e8257165c2cd858507f5046e2ea8bf50cb5039619385e901c904463068718810f021c1ba407790e20a8c332866704e209cc03b818902aa212a010c1f50e661d6c19580210bd5042e1968291051a0b440b940c583460312048c3ed07ea2684275860d0121036e06d8302820b1a8410c810481b7036c2ea41098146175206dc3050147075c0e880db007a10fc22480a2820b172c2e6858908aa11f437440ff84ba0b441d6405d9146017207bc0f30e69033639682468137026c40840c78a82068451440c589a6135c1f08d32818705d40c240c18a4e253a05fc9970af61a1c3458acf08ba308205ac663171d01461668050816711845ac40b1856a0d945af88da8083010414f40af893e0f145f540ab81fe052a04cc5af12d9025e20189aa812701bc1c380c28103089c5f3403b807600dc04b40778cce058203ac5410a3628a2031c8bd0d2d017600784d680af01ec666404d8b422ecc49b85a1009a225408c88490c16123c45286890d0e03dc0f3845510c10136305863b0422246a021c16d009d00be4058c810a86004c40b401f827604d456188fa802319ac412802f003e08c400888dd0fb90046008801f00ae1f4c021809f046219ac3368a29009a209202bc2310cd623744124043808619ac00f8231104a23743b84043846219ac00f8011011a25840d887d2803f19b4402802f003e010c335801112ce1fbc4b2878105c2046a029c05d0db1007e00f866b104a010c25c8053158a1f04345830b1615014e2938042809b149c25c81550309010e0088810803f19ac3368011145201343d482d500a6010c08487e5003e0fd44cc877680870044026866b0cda28a40588043002201343fa866d00a619ac51482e1128e1dda029c0110cd6) (q (ReplayFast.packedGroup 6 0x51434d866f01ba055c5f687f7100a02bc3344011833e002400087ab0d7a223c0ab8bed0d260c2c1a2846f0da50026412881f1296207c00889f512e2000440e833300121a5a01ec207001900464bb8010803f1de44b28804801b089c006401180020ccc008401583da2272008c095044a06f2004c93713de15041ac819d10b62b32000c0150002002400f801300221eac0a287f709661f544e8881f0a4608e41368b1915361be401dc5af00a5007e000866f002a00043d5869b0012037400f40278a8a093200ac001004e004c13c81450012207c3fb866f0a4612cc26487d514b203cc402840b0a86259400a831500aa07a2013c001028a00243fb881d0966009c52b87c0804f051429184b30996016c19c8b2901d6032446680ec8003000400d882480030004412818d0d460004013814f04ce067c0c6882502f2060401e86350a82154c01d87c10e6e0c34179839112de086c0f18107019900ee2f681090389009e0008825031a00ec3514001904a00f431a800900ae016405b80010faa00445f68d87027222d43e080270cd2307c14e40598faa060401e83650bda1a8435186050a82091c5e080e080af00f40c08057140600ee01e81810bda15041108bfe804f163c01340018f9e0d9415a87bb1b8e280439b88e103962bec24180010dea00ea02bc5ed118d01562998198807704f4396803a807b1f544128a5511bd00be1ea83d1005d00ee1ca8ba9072500be10a88fa804f0ad44c7400d807a037c0e24009801a19bc4028009001a1eac008814512c21f542aa84b913a22c6458b808f01321bac334401f951e375a00ac13b0a52238a006c825002a00bc00680151b050036006801f14ce0f7427c84d7002a018456381c5197a01545e880d3039e304c3028228803f00540178009002a280c2a081e1015233c40e2835f0d2900564128015003722744b8869d1aa900560068009004e00ec00a84f90036299a00ac00d003e253400a403b8a0207cc26b8c3100f2018a00ac0270012015c618833d07c207cc26d8015178a00ea02bc06301b20c12013c67902ca17b434b80751861007e0048541038a03640318c3107c2031a006c825003e00bc004801f004e360c006401f904a35542a38825004e002400681bb040e007c33c81d702ca05f42f681a518e1007e013800903be003600f81c5033a13ec0064027904a009c02c802f9a362272013c02700d22092013c05900ae00245d185ed0d2e00bc1a6898b03f6081401384db09a6054c05c80bb10ca19040dc8ca880d30164030815300ae01a426d88971b120672034c009002201842688079117a34640f08cf104d204d202cc057001201cc2f6869718620cf403a81c900b21fc44b3880e80b301d444e897106b2181450f815f00d2135c26d8153112e11ac5eb81d705fe101402c849703c901a650f806f02a602ac00a8baf1556134c097889708d62f5c0eb840500d101d60d28109038d01ce0fb8825060231ea02bc05702ca01cc349868f10b2040407e84db112e01d4128882480e70024039405782ca19e4412824502ca19e4104854110fe20ca017c10101fa136c44b81c6804f225c2ed401f9166067200dc4d7002a0542006c0150591002600480570692006c017801f18ae043c62e8145013e114c19c800d0f6e1f443e687d9015212e44bc84a30196233c13780d707e2039c51d89cf03dd003602b8349003600bc00f8c57021e317419c800d004e0d6c3de402786b601da006c01b18ba201402b830b001a0d2400d802f003e315c19c80270be605144bc8c830486051462e8543097201ec0c48897156e07c40bb4077828a150c3e280910f71009e62e88050f82051425c826f163d007e02b801b18ba0ce400f87df152a1eda00fc05706920ce405b801f16ca059409085f3034a06740e381271852175200fc057067202dc09080570692006c62e807b08a60ce4185800904a6009c26d85f703f206742a08a03003e1f2a01ac391072600d409e8782806b043409e813b006a1dba013c061004e135a00dc01b00ae0ce40048145061619bc07c8d0d02860e4a00dc057067202dc185800d00360214068401b80ee2d940b2805706920d2c0d2819d038e049c00d407780ae0ce405b830b001a01dc0d6889d12521f7a03bc009001a015c19c834908a60c2c05b807701a31f7c494878280ef06bc3508cbf0aa6372c1c88393027600d2030c14909ad015e02b8913029a034434b85ed0012018433780e30ef22014686808d00ed034602b814d18ae034403d802f069e1a5a068c0d5029a315c02b869709b60f8406885fe81ab053433780d4829b053402b823b029505460e38a810389053603e8062815b12e444e8557161101fe03f80ac80c7018c10c414983fe07f42694121913a2092068c29102de0a440b8818e80ff150c2a3880e80af015c03f80d100fe31740a281038fce259c402407f80ae1a5c5b285ed02c9015e02b866f00ae1a5c62b807f00f60624237834e80ff01fc06ac05b03a5021605b889c80af1a4c34b816500ae22f444b8825010a02dc68c889d0461021610f8547035d015e26d807d010900be03d802e804f06940ff400d829a04845b2816501aa01ec3048151001a0d24017815512ce0512006c9130d2e06f4013807b00ae24640b9800d189503560a6812116ca05940a2866f041903460de807d09ae) (ReplayFast.packedGroup 6 0x174402f823280cb07640ea8b6d0bde092202dc019000a2db4255800500aa17bc0d286571362065a008c30b0ea1001e03480190022001420a838d000e1fdc3f38033815600141768c97103e2444251868b006601942c04021815614d454b800505da0082008c0690032001409f8415013e18d41c680350022000c024c087100100d664b806c802b006412e832d113e0df435f8d6080230064002832d00aa214c412835901321a8a002c011000a012404481a0800b00440028a17000a004401a80190022001403d8071000e021400a81450a5a1f0404f838d012201ac06084a3136e1a2c12c85490bd20c6c02d4091828a18d4001407b80320054008807b028a0a9c2938c4d0d1500160348019000a00540a28011054e1fdc0ee8a58800b00446718019002a051400280b50205022603480af0029021615c878a80e30ae43c6406b85721e5a000c825100a1fdc2a681470001018e2a380870001005600a8a2a80bf01c400c40358572018a00ac0150069012615a8078806b0984008401580d2052c1c68011002a285c04f827b0186006400a8011142e001c07880b50f82209450085410aa2017c4998605033a14540d2802d13ba096c08d40158c6a0044671809f006a000c05a8015104900d601a87c1104a28042a8805f00321f0401a88251402150400882a700d605b4145830b06822774024406b833a00640d281a7013a26ca01ac7c100220a9c5208019143206cc4ee803480bf012c530806d0d1202442ae853906322bec47d8a4b04d50126345808910a20dbc137860515a500ee1ac8876804f06cc00c401180760044013805e807700440a287c10a4e29844db889303ea19bc40284b912c2150c46680490af60bbc22e803b0dd9009e0138068807f244c00c402f80061fea013c02f013e00440a28c230f8200fc05c8026807f149c675402f807e01ac1b1809f002205143e08027820602d43f38011028a149c4498a610fee0c642598003172a1324017894f0946218433280a9004d01ae00c8011028a001448987c119d614b405d403f816e004400980850b0600fc13781450cde2924035405f828a017c05040bb83461f3a05cc007003102de00880af8026012c1154087815602ba010c0210ebe1bd2008c011029500d600c81a503fe07aa008c069002202dc41287d50f820c443ea8b611aa900ae0558b2701ee2c92008c0ab071a004441287c112661fdc64b81cb139a076c5da826f179e293430a868b046a307c043401180d200ac00887c10136294c3c9402b80561f04188889300320c441c680b7114e31745c48463006900ae3e087d50056048c412402b803229040d9802b034a088c11081c7045e13b40cd40b598ba0062058c0ab104a02be29380be815709e400c403182b600c2054c9cf138101de2ad807710c502960a2814a814319bc0354019833e006204cc541012b01540cb81b108fd006600c80fa8003000422d40938002093a048c00102d5023e0008cce811300046c04085800220aa041c00102b101e600087dc80df000441c406b80022032034c0011045018e000879a807f00043e44023812601540b381a90105006600088230032207c01f814500ee1eac58782990dbe1c5401185270cde2014030c96111c6290c466403f8f56006440f80e3104a2954000889510461a7c08c8b0f176a248c4ea8a7f10c61bb4109821d0e86018a00cc01900262a3c4e8803f028a292440240478002036a01fc66f00330004411801919761f5441287ab016223d200cc0011046209431a87ab0032322c4028923191a185401187c10d460d6404984b9022900660008823104a00fc2cf8c2304ba01a44128061007e167c611830100322ed43d587790b52137403780470cc619942c68089010e0a8200cc4f904ba0062023c00110461eac03084c500461f0403a805518662744334811d0002208c4ea8bb50ebe045c42486ef10c61c0c3858ab50a7205a434388a1008e01ac5d580a100f20c1201fc0011046209431a87ab13aa00fc4db817b125e2d6422e8bc8807f00044128823176a1eac01187c109ba01bc03a8055186607544e880850ebe045c2c2858710921b5401f8091011d01be0008823104a172440e804b0d3e154c03740858002208c3d58061098a274411b8001104619a45da875f022e1bbc55a88490e161c0c4ea88630a721a1c22e809502d22284023806b09860f0c2bd8bab010a165204ac1950af5024e02a8c6300eb17bc03a4091834e15040cb40838362065a034c54700d1006616e80cf014a0064041818b0125023e34f8c150c0a00fc0d385dd032e075c103408581421a74482407986b2241202fc00100bd01de2f3852f0d0d01ce025868880df00044118689064e1a1c29d8539041604b430e810510c501a64db85270bbe06fa032c0ef184101863fb800100c2038c4118c970f56207c072832915361a2c01982770dda01a40a2806480d312cc01d40658002207c411868710c204443a0882505b205d444a88ab10c60874109806394be04aa030c7f7000218d43d58823192e23d419487d50d1601b434383270b7e02d45ac882508c22eac0ba8a97099e01943af80e680b728ec2c0405980962dfa02bc1c500ab03644ee810880a706740d380e0802300444124009951e0802000c00911e20002008c1230f8100260008009115a004400480010f56))) (q (q (ReplayFast.packedGroup 5 0x16fc00687f7071a064c00182ed004620943bc8ce3192e006409988ab0d16179c30986f9006601ec3738017014d006664b813300421a2a006c019001a052c0238144803319bc00c802d103e2094026881c805b00140068687005a149c344830b000a00f411681d7017a177404e81c300a500b60218027005e003c02e84d1088613bc1e64019801a00b44db8019135e026a016c00d000a26dc0034019801a001402b803f008600bc00c801d008e001403380270086015c00181c11a5226b40ce80710352059a00ec0270bde0072006c04b000600b42f385e90ef200344028041028a12e4045855500c230e43ea80f5011a058c1fb813104e209cc5d3884b047a04da030c805028a12e4002800300ae00fc021802701120df40178091003203d4051823e808318d416c400d805a18d402585df000a19bc4128a55112a0d943ea8971001900b6025802d0026207a017c067012500b640f814b009600b42ef801d005e25ec412402f810e1f7a00ec0050102000c02b803f04ba010c013809300322bc41ef8443079a064404b83ff02ce007404c89ff036d00b6025802d103d003602b803f0086009c033809300320904542800d07be282a016c0050006020403a805500f2009c016830500de047a003c07500aa01e4116803c800701a400180a5000a0bb42938805136e2334030868b0a8612e4074871503ea144422b86de800702d4020866f0a4e000c003809f104a1f542a386a303a200bc0ba89b706ce17a403b4041816a13740038145104a1fdc3ea853502ea2a5c04f82b506ca1a8402081408033092c00c409d940e0062020c0ab0081017602e8018813303fc00c409382160062021c0430031024657e8018811f02ac0d5404f809e0062044c89f0031003e007801880cf019c00c408581561cd2040c2bd003101f60c3801880f702ac610407996da0062039ca19003101c637f801880df01f400c406b90a6006202bc32d003100fe16880188073012c1558686800701a405780690c6a027c03580030032015c01f80f1000e01ac04180050a4e1a2c185891902fe0c0c09280bd00720202035c00700e2006462e814a807f209401f8007003500fe003803f00c9015e035806f00ae001c049889c80d7015c0358635013e000a035c01905ae3144574400380061fda02bc06b00de001c03c80050126236c350854100ae023a035c00700d601c64128065806a0014008805f803201540324011800a01540088307045a0c141ac88b707121a840cb81290c0a017a035c01905ae0014574830b16da01d4039405b8032001402a8065000a015402d8307045a0c1445b8389032e04a42e9805f834e) (ReplayFast.packedGroup 4 0x52c00180010042004602887d500061de4412813d02722e5c4608b8b0089001e2df80070022006400180170ee620040da87f2803300640028055000600440008057012a01ac2a083590d461e743c1880f030600a2008c0070b7e004400b87f68023004400cc825000e0192008c0050b7e001c1c68023002e0122003c00500020044003801900060014293868b00fe0c2c0568824803301d402a807900320c1a003c005000e00442938001000a1a1c34585df06162a14092801982fe01f2008c14b000a00361c680b1004500060068001002200e40a24011800205142df8011002f12cc296800505da006434584c9064a0c8c592868708c2009436f874b0e2a044c1dd8030802300343fb4001802200040c040118002004400687f71222000c3bc88250faa0d9464b86a1027a207c31b8580802316fc006863500221fdc2968b270d0e07d400c8717173602ca008c0050002003402f801110490006006838d0fee00ac00680170fee0e3400c802d0001006629680190d0d00b6002800300ae015404a806b0a8200ea00bc38d001a1fdc00b802b8096001417686870a7e14f4344808503ce209440e8c8d1149005e00687f7002e2dfc010c005007a0de40eb8090802f00343fb838d002e0066259852d000a0bb434584c903ea11840154017800a)) (q (ReplayFast.packedGroup 3 0x38c03480030fee00140a2801300b100160348003192e01b4412800500020c04071859f0106006c02d40058002308c0718005002a001c03480030069001e1c6806900061fdc00282ed192e001c40289390d161a1c230808e800f01a40028001001a038a001c00101c602bc0018181000600041808c2301c6052c0028081000e076404e8125158e01e2003c4f90189000e00080e31846001c002803f00e6019c02180150006009c049800f009e015c6948037135a002c0388c7903820672000c00100d1001e009801d029500060018001028a19bc00f4001800e000400440078002000c0088007071a005c0318824802f) (ReplayFast.packedGroup 0 0xfb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438653 : (runProg 6 (evenMask 217) (s2438653,get4 s2438653 0) p2438653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h48 h50 h51 h58 h61 h64 h110 h114 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u112 := (R u48 Z2435 48)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438653 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),Z1777,(R Z2804 u114 114)⟩,⟨(R Z469 u66 66),(R (R Z1293 u58 58) u154 154),(R u7 Z1977 7),(R Z3104 u122 122)⟩,⟨(R u70 Z676 70),Z1468,Z2264,Z3412⟩,⟨(R u51 Z905 51),Z1570,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z4030⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z4150 u50 50) u114 114),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1130 7),Z1839,(R u51 Z2824 51)⟩,⟨Z528,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u48 Z2025 48),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z721 71),Z1494,(R (R Z2328 u105 105) u125 125),Z3495⟩,⟨Z982,Z1623,(R u51 Z2652 51),Z4050⟩⟩,⟨⟨(R u1 Z370 1),Z1178,Z1883,Z2890⟩,⟨Z576,Z1388,(R u57 Z2083 57),Z3301⟩,⟨Z771,Z1519,Z2382,Z3644⟩,⟨Z1019,(R u1 Z1653 1),Z2704,(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨Z433,(R Z1212 u72 72),(R u6 Z1924 6),Z2911⟩,⟨Z625,Z1420,Z2185,Z3328⟩,⟨(R (R Z840 u89 89) u113 113),(R u27 Z1539 27),Z2419,Z3817⟩,⟨Z1057,Z1730,Z2755,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R (R Z1798 u67 67) u115 115),Z2808⟩,⟨(R u27 Z480 27),Z1312,(R u71 Z1994 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z691 7),(R (R Z1480 u89 89) u125 125),(R Z2272 u112 112),Z3420⟩,⟨(R u51 (R u27 Z916 27) 51),(R Z1585 u91 91),(R u57 Z2505 57),Z4035⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4159,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),Z1845,Z2840⟩,⟨Z554,(R u27 Z1376 27),Z2043,(R u123 Z3242 123)⟩,⟨(R u71 Z729 71),Z1500,(R u48 Z2333 48),Z3522⟩,⟨Z987,Z1629,(R u51 Z2656 51),Z4054⟩⟩,⟨⟨(R u1 Z379 1),(R Z1187 u8 8),Z1890,Z2897⟩,⟨Z580,Z1392,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3311 u112 112)⟩,⟨(R (R Z790 u72 72) u112 112),Z1525,(R u48 Z2386 48),Z3663⟩,⟨Z1032,(R u65 Z1673 65),(R (R Z2721 u61 61) u181 181),Z4088⟩⟩,⟨⟨(R Z442 u2 2),(R u57 Z1223 57),(R u70 Z1941 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z641 6),(R Z1425 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3372⟩,⟨(R (R Z868 u2 2) u50 50),Z1544,Z2424,Z3868⟩,⟨(R u6 Z1067 6),(R (R Z1745 u66 66) u114 114),Z2768,Z4108⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4133 u50 50) u114 114),Z161,Z161⟩,(R u7 Z1116 7),(R (R Z1824 u44 44) u164 164),Z2814⟩,⟨(R u27 Z493 27),(R (R Z1320 u89 89) u122 122),(R u71 Z2002 71),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1485,(R (R Z2297 u61 61) u173 173),Z3443⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R (R Z1609 u64 64) u160 160),(R u51 Z2610 51),Z4039⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4163,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),Z1849,(R Z2855 u115 115)⟩,⟨Z560,(R u27 Z1380 27),(R u57 Z2067 57),Z3247⟩,⟨Z739,Z1510,Z2339,Z3550⟩,⟨Z998,Z1637,Z2690,Z4060⟩⟩,⟨⟨(R Z391 u137 137),Z1194,(R Z1902 u69 69),Z2903⟩,⟨Z609,Z1412,Z2158,Z3317⟩,⟨(R u1 Z798 1),Z1530,(R u48 Z2390 48),Z3696⟩,⟨Z1039,Z1695,Z2736,Z4092⟩⟩,⟨⟨Z453,(R u57 (R u27 Z1231 27) 57),(R Z1952 u110 110),(R u123 (R (R Z3050 u91 91) u115 115) 123)⟩,⟨(R u6 Z648 6),(R Z1449 u157 157),(R u123 Z2206 123),Z3378⟩,⟨Z882,Z1549,(R Z2432 u112 112),Z4019⟩,⟨(R u6 Z1074 6),Z1751,Z2783,Z4112⟩⟩⟩,⟨⟨⟨⟨Z187,Z4138,Z187,Z187⟩,(R u7 Z1124 7),Z1835,(R u51 Z2819 51)⟩,⟨Z507,(R u27 Z1336 27),Z2011,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u7 Z706 7),Z1490,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3470⟩,⟨(R Z973 u148 148),Z1615,(R (R (R u51 Z2618 51) u59 59) u179 179),Z4045⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4167,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R Z1874 u5 5),(R (R Z2880 u64 64) u184 184)⟩,⟨Z568,(R u27 Z1384 27),(R u57 Z2076 57),(R Z3261 u125 125)⟩,⟨(R u48 Z752 48),Z1514,(R u48 Z2343 48),Z3632⟩,⟨Z1003,(R u1 Z1644 1),(R (R Z2694 u114 114) u115 115),Z4078⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1202,(R u6 Z1918 6),Z2907⟩,⟨Z616,Z1416,(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨(R u1 Z811 1),Z1534,Z2395,Z3757⟩,⟨Z1048,(R (R Z1718 u2 2) u50 50),(R Z2750 u125 125),Z4098⟩⟩,⟨⟨Z460,Z1269,(R u7 Z1967 7),(R u123 Z3085 123)⟩,⟨(R u70 Z661 70),(R (R Z1453 u61 61) u157 157),Z2251,Z3385⟩,⟨(R (R Z897 u66 66) u114 114),Z1562,(R u48 Z2450 48),(R (R Z4025 u50 50) u114 114)⟩,⟨(R u70 Z1089 70),(R u51 Z1763 51),Z2794,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4123,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1099 70),Z1783,(R Z2805 u114 114)⟩,⟨(R Z472 u66 66),(R (R Z1294 u58 58) u154 154),(R u7 Z1978 7),Z3158⟩,⟨(R Z682 u110 110),(R (R Z1476 u89 89) u125 125),Z2265,Z3413⟩,⟨(R u51 (R u27 Z907 27) 51),Z1575,(R u57 (R u51 Z2499 51) 57),Z4031⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z4151 u50 50) u114 114),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),Z1840,Z2834⟩,⟨Z532,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u48 Z2028 48),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z723 71),Z1496,(R u48 Z2330 48),Z3517⟩,⟨Z984,Z1624,(R u51 Z2653 51),Z4051⟩⟩,⟨⟨(R u1 Z373 1),Z1181,Z1884,Z2891⟩,⟨Z577,Z1389,Z2086,Z3303⟩,⟨Z777,Z1520,(R u48 Z2383 48),Z3645⟩,⟨Z1022,(R u1 Z1655 1),Z2706,Z4085⟩⟩,⟨⟨Z434,(R Z1213 u72 72),(R u6 Z1925 6),(R u57 Z2926 57)⟩,⟨(R Z627 u69 69),Z1421,Z2188,Z3351⟩,⟨Z845,(R u27 Z1540 27),Z2420,Z3823⟩,⟨(R u6 Z1060 6),(R (R Z1742 u66 66) u114 114),Z2761,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,Z1799,(R u51 Z2811 51)⟩,⟨Z481,(R (R Z1317 u89 89) u122 122),(R u71 Z1997 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z694 7),Z1481,(R Z2274 u112 112),Z3422⟩,⟨Z925,(R Z1586 u91 91),(R u57 Z2506 57),Z4036⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4160,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z1846,Z2841⟩,⟨Z555,(R u27 Z1377 27),Z2049,(R u123 Z3243 123)⟩,⟨(R u71 Z730 71),Z1502,Z2334,Z3524⟩,⟨Z990,Z1634,(R u51 Z2657 51),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z382 1),Z1190,Z1892,Z2898⟩,⟨Z590,Z1393,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3313 u112 112)⟩,⟨(R (R Z791 u72 72) u112 112),Z1526,(R u48 Z2387 48),Z3670⟩,⟨Z1034,(R u65 Z1679 65),(R (R Z2722 u61 61) u181 181),Z4089⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1225 57),(R u70 Z1944 70),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u6 Z642 6),(R Z1426 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3373⟩,⟨Z872,(R u27 Z1545 27),(R Z2429 u112 112),Z4015⟩,⟨(R u6 Z1069 6),Z1746,(R Z2776 u50 50),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4135,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),(R (R Z1825 u44 44) u164 164),Z2815⟩,⟨(R Z496 u3 3),(R Z1321 u122 122),(R u71 Z2003 71),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z701 7),Z1486,(R (R Z2299 u61 61) u173 173),Z3445⟩,⟨Z951,(R (R Z1610 u64 64) u160 160),(R u51 Z2613 51),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4164,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),Z1850,(R Z2857 u115 115)⟩,⟨Z564,(R u27 Z1381 27),(R u57 Z2070 57),(R u123 Z3254 123)⟩,⟨(R u48 Z746 48),Z1511,(R u48 Z2340 48),Z3598⟩,⟨Z1000,Z1638,Z2691,Z4061⟩⟩,⟨⟨(R u65 Z396 65),Z1196,Z1905,Z2904⟩,⟨Z610,Z1413,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3318⟩,⟨(R u1 Z802 1),Z1531,(R u48 Z2392 48),Z3699⟩,⟨Z1041,Z1698,Z2742,Z4093⟩⟩,⟨⟨Z454,(R u57 (R u27 Z1232 27) 57),Z1958,Z3052⟩,⟨(R u6 Z650 6),(R (R Z1450 u61 61) u157 157),(R u123 Z2213 123),Z3380⟩,⟨(R (R Z894 u66 66) u114 114),Z1550,(R Z2433 u112 112),Z4021⟩,⟨(R u6 Z1076 6),(R u51 Z1752 51),Z2787,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4139,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z1836,Z2820⟩,⟨(R (R Z525 u67 67) u91 91),(R u27 Z1339 27),(R u48 Z2016 48),Z3211⟩,⟨(R u71 Z714 71),Z1491,(R (R Z2324 u105 105) u110 110),Z3472⟩,⟨(R Z976 u148 148),Z1616,(R (R (R u51 Z2619 51) u59 59) u179 179),Z4046⟩⟩,⟨⟨(R u71 Z313 71),Z1168,(R Z1875 u5 5),(R (R Z2881 u64 64) u184 184)⟩,⟨Z569,(R u27 Z1385 27),(R u57 Z2078 57),Z3292⟩,⟨(R u48 Z755 48),Z1516,(R u48 Z2345 48),Z3633⟩,⟨Z1004,(R u1 Z1647 1),(R (R Z2695 u114 114) u115 115),Z4079⟩⟩,⟨⟨Z421,Z1204,(R u6 Z1920 6),Z2908⟩,⟨Z618,Z1417,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3323⟩,⟨(R u65 Z821 65),(R u27 Z1535 27),Z2396,Z3810⟩,⟨(R Z1051 u69 69),Z1720,(R (R Z2751 u113 113) u125 125),Z4099⟩⟩,⟨⟨Z463,Z1275,(R u7 Z1968 7),(R u123 Z3086 123)⟩,⟨(R u70 Z664 70),(R (R Z1454 u61 61) u157 157),Z2253,Z3386⟩,⟨Z898,Z1563,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z4027⟩,⟨(R u70 Z1091 70),(R Z1768 u3 3),(R Z2800 u114 114),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4125 u50 50) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R (R Z1796 u67 67) u115 115),Z2806⟩,⟨Z474,(R (R Z1295 u58 58) u154 154),(R u71 Z1988 71),Z3178⟩,⟨Z686,(R (R Z1477 u89 89) u125 125),Z2269,Z3415⟩,⟨(R u51 Z911 51),Z1576,(R u57 (R u51 Z2502 51) 57),Z4032⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4152 u50 50) u114 114),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),Z1841,Z2835⟩,⟨(R (R Z550 u44 44) u140 140),(R (R (R u27 Z1348 27) u59 59) u155 155),(R Z2034 u8 8),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z726 71),Z1497,(R u48 Z2331 48),Z3519⟩,⟨Z985,Z1627,(R u51 Z2654 51),Z4052⟩⟩,⟨⟨(R u1 Z376 1),(R Z1184 u8 8),Z1886,Z2895⟩,⟨Z578,Z1390,Z2117,Z3305⟩,⟨(R (R Z787 u72 72) u112 112),Z1522,(R u48 Z2384 48),Z3651⟩,⟨(R Z1025 u5 5),(R u1 Z1656 1),Z2707,Z4086⟩⟩,⟨⟨Z437,(R Z1214 u72 72),(R u70 Z1935 70),(R u57 Z2927 57)⟩,⟨(R Z628 u69 69),(R Z1423 u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3352⟩,⟨Z847,(R u27 Z1541 27),Z2421,Z3854⟩,⟨(R u6 Z1063 6),(R (R Z1743 u66 66) u114 114),Z2762,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4130,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z1800,(R u51 Z2812 51)⟩,⟨(R u27 Z484 27),(R (R Z1318 u89 89) u122 122),(R u71 Z1999 71),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z695 7),Z1482,Z2276,Z3425⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1587,(R u51 Z2598 51),Z4037⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4161,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),Z1847,Z2846⟩,⟨Z557,(R u27 Z1378 27),(R (R Z2059 u72 72) u112 112),(R u123 Z3244 123)⟩,⟨(R u71 Z732 71),Z1508,Z2335,Z3545⟩,⟨Z992,Z1635,Z2664,Z4058⟩⟩,⟨⟨(R u1 Z383 1),Z1191,Z1895,Z2899⟩,⟨(R Z601 u5 5),Z1394,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3315 u112 112)⟩,⟨Z792,Z1528,(R u48 Z2388 48),Z3689⟩,⟨Z1035,(R (R Z1687 u105 105) u113 113),(R (R Z2724 u61 61) u181 181),Z4090⟩⟩,⟨⟨Z450,(R u57 Z1226 57),(R u70 Z1947 70),(R u123 (R u121 Z3028 121) 123)⟩,⟨(R u6 Z644 6),Z1428,(R u123 Z2202 123),Z3375⟩,⟨Z873,(R u27 Z1546 27),(R Z2430 u112 112),Z4016⟩,⟨(R u6 Z1071 6),Z1748,Z2781,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4136,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),Z1828,(R u51 Z2817 51)⟩,⟨Z501,(R u27 Z1328 27),(R u71 Z2004 71),(R (R Z3208 u110 110) u125 125)⟩,⟨(R u7 Z703 7),Z1487,(R (R Z2301 u61 61) u173 173),Z3446⟩,⟨Z957,(R (R Z1612 u64 64) u160 160),(R (R (R u51 Z2615 51) u59 59) u179 179),Z4043⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4165,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1156 71),Z1851,Z2859⟩,⟨Z565,(R u27 Z1382 27),(R u57 Z2072 57),(R u123 Z3255 123)⟩,⟨(R u48 Z749 48),Z1512,(R u48 Z2341 48),Z3602⟩,⟨Z1001,Z1639,Z2692,Z4062⟩⟩,⟨⟨(R u65 Z399 65),Z1198,(R u6 Z1914 6),Z2905⟩,⟨Z612,Z1414,(R (R Z2165 u105 105) u110 110),Z3319⟩,⟨(R u1 Z804 1),Z1532,Z2393,Z3703⟩,⟨Z1043,Z1704,(R (R Z2747 u113 113) u125 125),(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨Z457,(R u57 Z1234 57),(R u7 Z1962 7),(R u123 Z3083 123)⟩,⟨(R u6 Z651 6),(R (R Z1451 u61 61) u157 157),(R u123 Z2216 123),Z3382⟩,⟨(R (R Z895 u66 66) u114 114),(R u27 Z1552 27),(R u48 Z2437 48),Z4022⟩,⟨(R u6 Z1077 6),(R u51 Z1754 51),Z2788,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4148 u50 50) u114 114),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z1837,Z2821⟩,⟨(R (R Z526 u67 67) u91 91),(R (R (R u27 Z1344 27) u59 59) u155 155),(R u48 Z2019 48),Z3231⟩,⟨(R u71 Z717 71),Z1492,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3489⟩,⟨Z978,Z1618,(R (R (R u51 Z2620 51) u59 59) u179 179),Z4047⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1172,Z1880,(R (R Z2884 u64 64) u184 184)⟩,⟨Z574,Z1386,(R u57 Z2080 57),Z3294⟩,⟨(R u48 Z758 48),Z1517,Z2346,Z3635⟩,⟨Z1009,(R u1 Z1649 1),(R (R Z2697 u114 114) u115 115),Z4080⟩⟩,⟨⟨Z425,Z1207,(R u6 Z1921 6),Z2909⟩,⟨Z619,Z1418,Z2170,Z3325⟩,⟨(R u65 Z824 65),Z1537,Z2401,Z3811⟩,⟨(R Z1053 u69 69),Z1721,(R (R Z2752 u113 113) u125 125),Z4100⟩⟩,⟨⟨Z466,(R (R Z1291 u58 58) u154 154),(R u7 Z1973 7),(R u123 Z3087 123)⟩,⟨(R u70 Z667 70),Z1457,Z2258,Z3388⟩,⟨(R u27 Z900 27),Z1564,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z4028⟩,⟨(R u70 Z1093 70),Z1773,(R Z2801 u114 114),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4127,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1102 70),(R (R Z1797 u67 67) u115 115),(R u51 Z2807 51)⟩,⟨(R u27 Z477 27),Z1307,(R u71 Z1993 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z688 7),(R (R Z1479 u89 89) u125 125),(R Z2270 u112 112),Z3417⟩,⟨(R u51 (R u27 Z913 27) 51),(R Z1581 u91 91),(R u57 (R u51 Z2503 51) 57),Z4034⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4158,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),Z1842,Z2836⟩,⟨(R (R Z553 u44 44) u140 140),Z1375,Z2038,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u71 Z727 71),Z1499,(R u48 Z2332 48),Z3521⟩,⟨Z986,Z1628,(R u51 Z2655 51),Z4053⟩⟩,⟨⟨(R u1 Z377 1),(R Z1186 u8 8),Z1889,Z2896⟩,⟨Z579,Z1391,Z2124,Z3308⟩,⟨(R (R Z789 u72 72) u112 112),Z1523,(R u48 Z2385 48),Z3661⟩,⟨(R Z1027 u5 5),(R u65 Z1670 65),Z2713,Z4087⟩⟩,⟨⟨Z440,(R u57 (R u27 Z1220 27) 57),(R u70 Z1938 70),(R u57 Z2928 57)⟩,⟨(R u6 Z635 6),(R Z1424 u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3353⟩,⟨Z856,Z1543,Z2422,Z3866⟩,⟨(R u6 Z1065 6),(R (R Z1744 u66 66) u114 114),Z2767,(R (R Z4106 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4131,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1113 7),(R (R Z1820 u44 44) u164 164),(R u51 Z2813 51)⟩,⟨(R u27 Z490 27),(R (R Z1319 u89 89) u122 122),(R u71 Z2000 71),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z697 7),Z1483,Z2283,Z3441⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1601,(R u51 Z2607 51),Z4038⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4162,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),Z1848,Z2847⟩,⟨Z558,(R u27 Z1379 27),(R (R Z2061 u72 72) u112 112),Z3245⟩,⟨Z735,Z1509,Z2337,Z3546⟩,⟨Z995,Z1636,Z2667,Z4059⟩⟩,⟨⟨(R u1 Z386 1),Z1193,(R Z1901 u69 69),Z2902⟩,⟨(R Z602 u5 5),Z1395,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3316 u112 112)⟩,⟨(R u1 Z795 1),Z1529,(R u48 Z2389 48),Z3690⟩,⟨Z1037,Z1693,(R (R Z2726 u61 61) u181 181),Z4091⟩⟩,⟨⟨Z451,(R u57 (R u27 Z1229 27) 57),(R u70 Z1950 70),(R u123 (R u121 Z3037 121) 123)⟩,⟨(R u6 Z647 6),Z1434,(R u123 Z2204 123),Z3376⟩,⟨Z876,(R u27 Z1547 27),(R Z2431 u112 112),Z4018⟩,⟨(R u6 Z1073 6),(R u51 Z1749 51),Z2782,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4137,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1122 7),Z1830,(R u51 Z2818 51)⟩,⟨Z504,(R u27 Z1333 27),Z2005,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z704 7),Z1488,Z2317,Z3469⟩,⟨(R Z972 u148 148),(R (R Z1613 u64 64) u160 160),(R (R (R u51 Z2616 51) u59 59) u179 179),Z4044⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4166,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,Z1852,Z2862⟩,⟨Z566,(R u27 Z1383 27),(R u57 Z2074 57),(R u123 Z3256 123)⟩,⟨Z751,Z1513,(R u48 Z2342 48),Z3613⟩,⟨Z1002,Z1640,Z2693,Z4077⟩⟩,⟨⟨(R u65 Z405 65),Z1200,(R u6 Z1915 6),Z2906⟩,⟨Z613,Z1415,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3320⟩,⟨(R u1 Z806 1),Z1533,Z2394,Z3756⟩,⟨Z1045,(R (R Z1716 u2 2) u50 50),(R (R Z2748 u113 113) u125 125),Z4097⟩⟩,⟨⟨Z459,(R u57 Z1235 57),(R u7 Z1965 7),(R u123 Z3084 123)⟩,⟨(R u6 Z653 6),(R (R Z1452 u61 61) u157 157),(R Z2218 u105 105),Z3384⟩,⟨(R (R Z896 u66 66) u114 114),(R u27 Z1553 27),(R u48 Z2439 48),Z4023⟩,⟨(R u70 Z1086 70),(R u51 Z1760 51),Z2793,(R (R Z4116 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4149 u50 50) u114 114),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),Z1838,(R u51 Z2823 51)⟩,⟨Z527,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u48 Z2022 48),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z720 71),Z1493,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3491⟩,⟨Z981,Z1621,Z2647,Z4049⟩⟩,⟨⟨Z368,Z1174,Z1881,(R (R Z2885 u64 64) u184 184)⟩,⟨Z575,Z1387,(R u57 Z2081 57),Z3299⟩,⟨(R Z760 u8 8),Z1518,Z2348,Z3641⟩,⟨Z1013,(R u1 Z1650 1),Z2700,Z4081⟩⟩,⟨⟨Z431,(R Z1210 u72 72),(R u6 Z1923 6),Z2910⟩,⟨Z622,Z1419,Z2181,Z3327⟩,⟨(R u65 Z830 65),Z1538,Z2408,Z3816⟩,⟨(R Z1055 u69 69),Z1724,Z2753,Z4101⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1292 u58 58) u154 154),(R u7 Z1976 7),(R u123 Z3088 123)⟩,⟨(R u70 Z670 70),Z1462,Z2263,Z3390⟩,⟨(R u51 Z902 51),Z1569,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z4029⟩,⟨(R u70 Z1095 70),Z1774,(R Z2802 u114 114),Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438653 ok2438653)
