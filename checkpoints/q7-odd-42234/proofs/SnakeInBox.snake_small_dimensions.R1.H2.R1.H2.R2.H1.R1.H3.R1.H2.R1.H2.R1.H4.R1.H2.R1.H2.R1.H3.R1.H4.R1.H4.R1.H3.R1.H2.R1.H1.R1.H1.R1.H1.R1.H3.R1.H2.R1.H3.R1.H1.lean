import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2205238 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 119860189937736) (lf 548883) (lf 548883)) (lf 16040468655) (lf 7583965263) (lf 206716307046456)) (node (lf 10256777031044749778962) (lf 3825639449) (lf 50033349713947) (lf 3211543)) (node (lf 6375596055) (lf 105015844192414) (lf 13134568224772871192612) (lf 3342673)) (node (lf 56628540203047) (lf 57729259987013) (lf 13355938164705535475754) (lf 3375485))) (node (node (node (lf 13691617436) (lf 1753174) (lf 13691617436) (lf 13691617436)) (lf 97318457409704) (lf 6107586627) (lf 208915598770268)) (node (lf 963870386419851410) (lf 136901614280873) (lf 6241820701) (lf 3408169)) (node (lf 2214846489) (lf 13624713411) (lf 130857454854342) (lf 3342685)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 62129722662957) (lf 125354526933016))) (node (node (node (lf 84672462880915) (lf 138554169589866) (lf 84672462880915) (lf 84672462880915)) (lf 11363446580124630417428) (lf 120960574849172) (lf 2031856)) (node (lf 50031738724379) (lf 4094124085) (lf 6376087631) (lf 3359031)) (node (lf 11476967587) (lf 117111747289283) (lf 62129454227497) (lf 3457383)) (node (lf 8560118009301034107016) (lf 7315497035) (lf 9298240007368015970476) (lf 1376296))) (node (node (lf 117110136283283) (lf 105015777091735) (lf 122060220711062) (lf 3195149)) (node (lf 6241394717) (lf 139100906021045) (lf 193520221159456) (lf 3522881)) (node (lf 99517413499043) (lf 56630687883331) (lf 136905372803301) (lf 3359091)) (node (lf 11611234469) (lf 6376005711) (lf 111225344864161882050265136) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 7583965257) (lf 16712016089)) (node (lf 118207768879251) (lf 66524279119897) (lf 12765561280206010400794) (lf 3408153)) (node (lf 10805829783) (lf 1441185969646010416) (lf 129757943210180) (lf 3473749)) (node (lf 100617059377319) (lf 12101424440460528091144) (lf 1941613) (lf 3473789))) (node (node (node (lf 1695919) (lf 131956025983066) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 46734814781461) (lf 1711436585126035516)) (node (lf 10330428896601853558792) (lf 1116994424628740264) (lf 68725718556701) (lf 3522857)) (node (lf 2214830105) (lf 46734143692867) (lf 1908841) (lf 3440993)) (node (lf 89464347826477860678582308) (lf 1663051) (lf 110016382146554406048989228) (lf 138548666662936))) (node (node (node (lf 46732801122323) (lf 2031736) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 12617996332616565440534) (lf 3219847)) (node (lf 87421711769747) (lf 33539064504365) (lf 52232909938767) (lf 3506487)) (node (lf 29139809902627) (lf 125907840344261) (lf 62129453998121) (lf 3457387)) (node (lf 58827831861283) (lf 7315497029) (lf 62129856929839) (lf 116560312827956))) (node (node (lf 117110136348821) (lf 104465886920854) (lf 136903762043081) (lf 3326221)) (node (lf 12684861595) (lf 1135011022429847708) (lf 6778806307) (lf 3342663)) (node (lf 125905692598437) (lf 127007083520195) (lf 136904835899561) (lf 3506547)) (node (lf 15906218149) (lf 100949364644900102929465414) (lf 16175194349) (lf 1490998)))) (node (node (node (node (lf 110512261243017) (lf 125358553464916) (lf 110512261243017) (lf 110512261243017)) (lf 7583703087) (lf 131955422773452) (lf 2072811)) (node (lf 100615985488019) (lf 66524279021593) (lf 6241869909) (lf 3522841)) (node (lf 12819095707) (lf 1597507) (lf 1062977070777794724) (lf 3408215)) (node (lf 127005338427555) (lf 119310502125765) (lf 62129722712109) (lf 92369177608216))) (node (node (node (lf 1812111379) (lf 128658162139236) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 1531274456545656852) (lf 2072765)) (node (lf 119307280507029) (lf 34638710399003) (lf 121510733455517) (lf 3244337)) (node (lf 10805821596) (lf 46734412161093) (lf 57731273498665) (lf 3539297)) (node (lf 97318121824421) (lf 12175256455500821782594) (lf 130307900350637) (lf 109962437656616))) (node (node (lf 46732801187861) (lf 103366241058964) (lf 122610110881991) (lf 3350935)) (node (lf 120407060603027) (lf 4094074909) (lf 122610177982622) (lf 3440955)) (node (lf 29140078370853) (lf 1026932878649893058) (lf 128108608659657) (lf 3285391)) (node (lf 1053944579064430763) (lf 13758980293) (lf 132507192090855) (lf 131953475846196))) (node (node (lf 1237015) (lf 31339772813337) (lf 119311307448473) (lf 3260687)) (node (lf 14832378013) (lf 4228341791) (lf 7181459491) (lf 3457353)) (node (lf 1026915284316102818) (lf 118211393151171) (lf 132506789159081) (lf 3408249)) (node (lf 3288719399) (lf 13893198023) (lf 16175177905) (lf 119859250413626)))) (node (node (node (node (lf 147339658756124) (lf 138552693194836) (lf 147339658756124) (lf 147339658756124)) (lf 7583703081) (lf 5704933395) (lf 1925307)) (node (lf 819742003801809042) (lf 101717107875993) (lf 51133398294605) (lf 3227941)) (node (lf 14966841503) (lf 5570617411) (lf 13208364209916567371814) (lf 3539287)) (node (lf 1035923583082487970) (lf 128106595147913) (lf 68726792478797) (lf 109961363914776))) (node (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 33538661834773) (lf 121510330671253) (lf 16980582641)) (node (lf 7969822186296669536392) (lf 11584834534455803985946) (lf 139103053717661) (lf 3424565)) (node (lf 2617548835) (lf 11953940565911115702338) (lf 66527500754985) (lf 3457381)) (node (lf 128104447402121) (lf 1053962173398221003) (lf 139104396091597) (lf 125355600674856))) (node (node (lf 99516071190675) (lf 11437260579666835947542) (lf 122060287959238) (lf 3514795)) (node (lf 981886983952629915) (lf 68723570810925) (lf 6376005665) (lf 3408193)) (node (lf 10773348923201055662114) (lf 47834058006599) (lf 132506789404841) (lf 3457393)) (node (lf 7315267629) (lf 15906480325) (lf 1076488969238724782) (lf 109963377180726))) (node (node (lf 47832447000599) (lf 8120639543) (lf 1117012018962432152) (lf 3227925)) (node (lf 1302559) (lf 34638576148511) (lf 59930162274341) (lf 3490125)) (node (lf 56627600613411) (lf 963883583378350274) (lf 59930565173323) (lf 3506553)) (node (lf 4228243495) (lf 16040845519) (lf 679987) (lf 131953878499386))))) (node (node (node (node (node (lf 141841429446674) (lf 125357748158536) (lf 141841429446674) (lf 141841429446674)) (lf 11745452199) (lf 5436448841) (lf 25233924152)) (node (lf 10256777044239291965458) (lf 8120639541) (lf 12765570287955625001034) (lf 3227927)) (node (lf 6375858207) (lf 105015844126878) (lf 13134568226422339960868) (lf 3375445)) (node (lf 10847144907794660253730) (lf 40136939708425) (lf 13355938164155175485482) (lf 3391869))) (node (node (node (lf 148439304618014) (lf 125358956118106) (lf 148439304618014) (lf 148439304618014)) (lf 131953275027628) (lf 6107586579) (lf 208915598770236)) (node (lf 1253401) (lf 136901614280857) (lf 8389369933) (lf 3424553)) (node (lf 2214846489) (lf 13624729795) (lf 130857454854310) (lf 3318163)) (node (lf 26940786647049) (lf 8560262138234951729288) (lf 68727060930605) (lf 126454038577176))) (node (node (node (lf 1220629) (lf 1917034) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3162371)) (node (lf 50031738740763) (lf 4094124077) (lf 6376087583) (lf 3408183)) (node (lf 11476983971) (lf 125907840311491) (lf 66527500738633) (lf 3539303)) (node (lf 1400875) (lf 6241787981) (lf 1957999) (lf 100067638165556))) (node (node (lf 99516339658901) (lf 104465954168998) (lf 119311441764553) (lf 3244301)) (node (lf 4093878293) (lf 139100905971885) (lf 6913040483) (lf 3547567)) (node (lf 125905692565667) (lf 56630687948871) (lf 132506789388489) (lf 3391859)) (node (lf 11879686309) (lf 5302214727) (lf 13577312605488510795824) (lf 131953610063926)))) (node (node (node (node (lf 13020446866) (lf 1638472) (lf 13020446866) (lf 13020446866)) (lf 16040583343) (lf 12396716465226540220488) (lf 16712016057)) (node (lf 100615985504407) (lf 3825541145) (lf 12765570287405265141786) (lf 3424537)) (node (lf 12819112095) (lf 1441185969646010400) (lf 129757943210148) (lf 3490133)) (node (lf 127005338443943) (lf 12101532526851584983048) (lf 62129722712165) (lf 3506557))) (node (node (node (lf 13825851550) (lf 138553095848026) (lf 13825851550) (lf 13825851550)) (lf 3557187603) (lf 1531274456545771588) (lf 1711436585126035516)) (node (lf 10330428900450345598984) (lf 1116994424628641944) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 270365) (lf 55530236715075) (lf 62129454243941) (lf 3473761)) (node (lf 89464347826474012186542088) (lf 58829979623499) (lf 132507057873125) (lf 1245208))) (node (node (node (lf 29139004497941) (lf 2064508) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524836) (lf 1540282755446358038) (lf 3227907)) (node (lf 102815008792731) (lf 33539064504349) (lf 122610245099727) (lf 3522871)) (node (lf 55528088969251) (lf 125908377215173) (lf 66527500509225) (lf 3309933)) (node (lf 10994736874783114616866) (lf 7315628109) (lf 61030076833871) (lf 119858847760436))) (node (node (lf 810733705035423890) (lf 1515577) (lf 119311441666201) (lf 3162383)) (node (lf 14832345243) (lf 1564735) (lf 7181492323) (lf 3375433)) (node (lf 125906229469349) (lf 118211393167559) (lf 128108474212521) (lf 3539315)) (node (lf 15906349229) (lf 14027448519) (lf 132507192107217) (lf 109963645616186)))) (node (node (node (node (lf 11275534473) (lf 126458065109076) (lf 11275534473) (lf 11275534473)) (lf 3288703017) (lf 5839167571) (lf 2072795)) (node (lf 118208171532435) (lf 101717107974313) (lf 6241869901) (lf 3244315)) (node (lf 14966579355) (lf 5570601027) (lf 1892455) (lf 3424599)) (node (lf 127005875298467) (lf 128106595147973) (lf 68726792478821) (lf 98966247473176))) (node (node (node (lf 3422724115) (lf 131956697071716) (lf 3422724115) (lf 3422724115)) (lf 3959840803) (lf 121510599237829) (lf 16980484317)) (node (lf 101715094446217) (lf 33539064487979) (lf 139103053766861) (lf 3309873)) (node (lf 10805821592) (lf 55531042054213) (lf 62129454243913) (lf 3375461)) (node (lf 101716168335525) (lf 113813212455107) (lf 139104396091621) (lf 116559507521576))) (node (node (lf 10182836931263069331474) (lf 846777897163456660) (lf 122610110881943) (lf 3416479)) (node (lf 102815008776339) (lf 8389107765) (lf 122610177917086) (lf 3277119)) (node (lf 55528357437477) (lf 1630279) (lf 128108608659625) (lf 3375473)) (node (lf 1417261) (lf 14027432133) (lf 132507192058063) (lf 138550545711156))) (node (node (lf 47830433718291) (lf 66524279136309) (lf 136903762026649) (lf 3293455)) (node (lf 12684861589) (lf 4228309039) (lf 1876069) (lf 3490121)) (node (lf 1026919682631049378) (lf 127007486173379) (lf 136904835670185) (lf 3424633)) (node (lf 4228259887) (lf 16040714443) (lf 8892402629997261095088) (lf 125356808634426)))) (node (node (node (node (lf 1417373) (lf 1736788) (lf 1417373) (lf 1417373)) (lf 11216124826914795126824) (lf 6107619411) (lf 1794235)) (node (lf 963857191877664914) (lf 136901614297257) (lf 68725718605909) (lf 3211559)) (node (lf 8191210140627843104918) (lf 6644359235) (lf 13208337187768711561254) (lf 3359067)) (node (lf 1035927981531652258) (lf 114912455598217) (lf 68726792478765) (lf 116558433779736))) (node (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 29140480991253) (lf 120960776315076) (lf 16913465584)) (node (lf 7969822190145161576584) (lf 11584825526706189451290) (lf 1135028616763637916) (lf 3473717)) (node (lf 2885984291) (lf 112713432342723) (lf 57731273269289) (lf 3359079)) (node (lf 8560081976655523119240) (lf 1053962173398212802) (lf 139104396091565) (lf 126455112319016))) (node (node (lf 117108257235091) (lf 11437233557518980268054) (lf 122060287959190) (lf 3547567)) (node (lf 981886983818403986) (lf 68723570810909) (lf 193520355475536) (lf 3440961)) (node (lf 95119098552483) (lf 56630151028807) (lf 136904835915977) (lf 3482023)) (node (lf 4094009381) (lf 15906611405) (lf 1974385) (lf 116560447045686))) (node (node (lf 47832446984211) (lf 31339772715033) (lf 1794139) (lf 3277077)) (node (lf 2214846491) (lf 11732412989545260630046) (lf 13134568226422340206660) (lf 3408207)) (node (lf 56628003282983) (lf 1035941177416278210) (lf 59930565173291) (lf 3539321)) (node (lf 7449468967) (lf 1712209) (lf 203416228479026) (lf 138550948364346))))) (node (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 62127843418185) (lf 206716307046456)) (node (lf 87421443301523) (lf 31339638497305) (lf 12765570287955625000986) (lf 3277079)) (node (lf 86441664369572614550798358) (lf 4228358193) (lf 128108474179749) (lf 3391829)) (node (lf 100616656707747) (lf 44535120453641) (lf 16040960235) (lf 3416479))) (node (node (node (lf 1433759) (lf 126458467762266) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 1744981) (lf 208915598639164)) (node (lf 18143619768341) (lf 136901614182553) (lf 8389369885) (lf 3457321)) (node (lf 270367) (lf 111063963566275) (lf 127558852591782) (lf 3375457)) (node (lf 57727649128485) (lf 8560262142083443769480) (lf 68726792429645) (lf 128653061865496))) (node (node (node (lf 29138736029715) (lf 138554572243056) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608667668) (lf 1761367) (lf 3187075)) (node (lf 50031738707987) (lf 4094124061) (lf 6376054863) (lf 3424567)) (node (lf 93469629776035) (lf 125908377182403) (lf 66527500738601) (lf 3359083)) (node (lf 58827831877675) (lf 7315529805) (lf 62129856929895) (lf 102266661453876))) (node (node (lf 117108525703317) (lf 104465954168982) (lf 136903762043093) (lf 3260685)) (node (lf 6241361941) (lf 139100905971869) (lf 7181475939) (lf 3227973)) (node (lf 125906229436579) (lf 12027736546106405347394) (lf 132506789388457) (lf 3424627)) (node (lf 15906250925) (lf 6375989319) (lf 13577312605488242360368) (lf 136351656640566)))) (node (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 132505178579145) (lf 16711884985)) (node (lf 118208171548823) (lf 8120639529) (lf 999920078253801626) (lf 3473689)) (node (lf 14966595743) (lf 1441185969377509408) (lf 127558718357668) (lf 3539285)) (node (lf 127005875314855) (lf 12101532530700077023240) (lf 68727060930667) (lf 3539325))) (node (node (node (lf 1204243) (lf 1785946) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 1531274456545771540) (lf 2072813)) (node (lf 10330428900450345582600) (lf 1116994424494424216) (lf 121510733455565) (lf 3178801)) (node (lf 270361) (lf 46734412128323) (lf 66527500755045) (lf 3490145)) (node (lf 89464347826477860678582280) (lf 58829979639883) (lf 139104127639781) (lf 98967321215016))) (node (node (lf 46731190542357) (lf 103366442524820) (lf 1540278906820018198) (lf 3260675)) (node (lf 120407194837147) (lf 68723570860085) (lf 122610245099679) (lf 3359035)) (node (lf 29140078338083) (lf 125908377247941) (lf 132506789404901) (lf 3342701)) (node (lf 96218878664867) (lf 100344827939109294114947140) (lf 61030076833839) (lf 126455917625396))) (node (node (lf 954848893111279762) (lf 3825655861) (lf 136903762043033) (lf 3211535)) (node (lf 10805813397) (lf 4228341815) (lf 6913024067) (lf 3408201)) (node (lf 125906229502117) (lf 127007486189767) (lf 136905372803273) (lf 3252619)) (node (lf 8707709976289488486564) (lf 14966989007) (lf 16175194289) (lf 116560715481146)))) (node (node (node (node (lf 13423018121) (lf 128657088397396) (lf 13423018121) (lf 13423018121)) (lf 62125695672361) (lf 6107603027) (lf 2072763)) (node (lf 118209782145171) (lf 101717107974297) (lf 8389369947) (lf 3277083)) (node (lf 12819095703) (lf 6644342851) (lf 61029808136231) (lf 3473751)) (node (lf 127005875364007) (lf 110514274869385) (lf 59930565189709) (lf 100065759117336))) (node (node (node (lf 5570207763) (lf 138553766936676) (lf 5570207763) (lf 5570207763)) (lf 3959840787) (lf 121510599237781) (lf 16980484285)) (node (lf 6789122479188201341064) (lf 11584834534455804051498) (lf 139103053766813) (lf 3375413)) (node (lf 10805805208) (lf 55531042086981) (lf 62129454243881) (lf 3391845)) (node (lf 92919941079177) (lf 981897982156300482) (lf 132507057823949) (lf 117659019165736))) (node (node (lf 10182981046451145187346) (lf 1499191) (lf 119311441649815) (lf 3449251)) (node (lf 120407194820755) (lf 8389107757) (lf 122609909481630) (lf 3350935)) (node (lf 55528894308389) (lf 47833655337027) (lf 136905372803303) (lf 3408241)) (node (lf 3288703019) (lf 15906513101) (lf 132507192058031) (lf 1474612))) (node (node (lf 30238650343447) (lf 3825655849) (lf 136903761928345) (lf 3326223)) (node (lf 14832345237) (lf 4228309023) (lf 59930162520133) (lf 3539273)) (node (lf 1368103) (lf 127008023044291) (lf 8855486620552901755048) (lf 3449251)) (node (lf 7449485359) (lf 14966972615) (lf 811091) (lf 126456320278586)))) (node (node (node (node (lf 1679517) (lf 119861129461846) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 5839151171) (lf 138554170359994)) (node (lf 963870386017198226) (lf 136901614297241) (lf 6241820749) (lf 3309863)) (node (lf 1318945) (lf 6644392003) (lf 131407277777095) (lf 3391835)) (node (lf 1384489) (lf 8560262142083443769540) (lf 68727060930661) (lf 117657945423896))) (node (node (node (lf 10403094675) (lf 1884262) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782372) (lf 120960776315028) (lf 2064632)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 1826911) (lf 3506485)) (node (lf 2886000675) (lf 117111478853827) (lf 66528037642341) (lf 3408231)) (node (lf 8560118005452542083208) (lf 1679437) (lf 139104127590605) (lf 128654135607336))) (node (node (lf 99516339626131) (lf 11437260579666835849238) (lf 118761685827734) (lf 3383707)) (node (lf 1286173) (lf 103916399665325) (lf 193520355475488) (lf 3473729)) (node (lf 99517145063587) (lf 56630687899719) (lf 136904835915945) (lf 3506545)) (node (lf 7315365933) (lf 5436465227) (lf 13577312605488510992464) (lf 117659958689846))) (node (node (lf 47832447049751) (lf 66524279136297) (lf 52233044189267) (lf 3326229)) (node (lf 6375612447) (lf 105015911309471) (lf 13134568226422340206628) (lf 3178833)) (node (lf 56628540153895) (lf 1646665) (lf 61030076801099) (lf 3187075)) (node (lf 11879702695) (lf 5436465229) (lf 2039929) (lf 1523770))))) (node (node (node (node (node (lf 1597587) (lf 128656283091016) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 7583965261) (lf 206716307046456)) (node (lf 100615582834835) (lf 66524279119913) (lf 12765570287955624935450) (lf 3375385)) (node (lf 10805829787) (lf 4228259873) (lf 130307497435301) (lf 3424597)) (node (lf 127004935774371) (lf 12101532530700077023300) (lf 1071986469458493610) (lf 3441021))) (node (node (node (lf 1695903) (lf 128657491050586) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 51132995624981) (lf 1711436585126035516)) (node (lf 10330428900450345598996) (lf 833265998702641304) (lf 68725718556749) (lf 3506473)) (node (lf 2214830105) (lf 1613893) (lf 1071984270166769830) (lf 3408225)) (node (lf 89462576903014139050622984) (lf 8560262142083443753096) (lf 68726792429613) (lf 131951596797976))) (node (node (node (lf 46730922074131) (lf 1966192) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 1540282755446358086) (lf 3195139)) (node (lf 10404368998033204142098) (lf 8389107771) (lf 6376054815) (lf 3473719)) (node (lf 1351717) (lf 117111747322053) (lf 57731139051561) (lf 3391851)) (node (lf 58827831894059) (lf 6241755205) (lf 62129856929871) (lf 109963242962996))) (node (node (lf 117110136316053) (lf 101167352037526) (lf 119311441764505) (lf 3293453)) (node (lf 10537361557) (lf 851282596235411612) (lf 6778806339) (lf 3342661)) (node (lf 99517413531813) (lf 118210990497987) (lf 136904835899593) (lf 3473779)) (node (lf 12684992677) (lf 7449862223) (lf 13577312604388730732592) (lf 138550679928886)))) (node (node (node (node (lf 40134926082057) (lf 119860995244116) (lf 40134926082057) (lf 40134926082057)) (lf 3288719401) (lf 114912791199944) (lf 136904768684216)) (node (lf 118209782161559) (lf 8120639513) (lf 1810525) (lf 3490073)) (node (lf 10671579287) (lf 1441184869865881632) (lf 129757741613220) (lf 3359063)) (node (lf 100617059360931) (lf 12101532530700077006856) (lf 62129722712141) (lf 3383707))) (node (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 1531270608053633044) (lf 2072797)) (node (lf 101715094462613) (lf 1531963) (lf 139103053766869) (lf 3211569)) (node (lf 88521357631641) (lf 55531042021443) (lf 57731273498697) (lf 3514795)) (node (lf 89464347826477860678565896) (lf 58829979607107) (lf 130307900350669) (lf 100066832859176))) (node (node (lf 46732801155093) (lf 101167217803412) (lf 1540282755446259734) (lf 3326211)) (node (lf 102814874558611) (lf 4094074925) (lf 122610177982670) (lf 3391803)) (node (lf 55528894275619) (lf 954875284611965122) (lf 136904835916005) (lf 3244399)) (node (lf 1053937981860438178) (lf 14027432139) (lf 13503521126143398363182) (lf 128654940913716))) (node (node (lf 954862087519248530) (lf 31339772813353) (lf 136903762026697) (lf 3244303)) (node (lf 12684894365) (lf 4228341807) (lf 7181459523) (lf 3424585)) (node (lf 810742502202319010) (lf 127008023060679) (lf 136905372803241) (lf 3375481)) (node (lf 1433647) (lf 16040730831) (lf 16175177937) (lf 117660227125306)))) (node (node (node (node (lf 13423149193) (lf 131955623329876) (lf 13423149193) (lf 13423149193)) (lf 7583703085) (lf 5704933443) (lf 1925339)) (node (lf 118209782210711) (lf 136901614297269) (lf 6241869853) (lf 3522847)) (node (lf 14966579351) (lf 5033746499) (lf 13208364209916567371846) (lf 3490135)) (node (lf 819750800968704162) (lf 119310502125705) (lf 59930565189677) (lf 102264782405656))) (node (node (node (lf 1812127763) (lf 1867876) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 119311307415701) (lf 16980353213)) (node (lf 7969714099905612644488) (lf 11584834534455804051482) (lf 139103053717709) (lf 3391797)) (node (lf 1335331) (lf 11953940561512800755778) (lf 66527500755017) (lf 3424613)) (node (lf 101716168335497) (lf 1053955576194228418) (lf 132507057823917) (lf 119858042454056))) (node (node (lf 10182981059645553156114) (lf 11437260579666835947558) (lf 122609976533143) (lf 3482023)) (node (lf 837756402579759250) (lf 8389107741) (lf 6376103969) (lf 3375425)) (node (lf 55528894341157) (lf 56629748359235) (lf 132506789404873) (lf 3441009)) (node (lf 3288703013) (lf 14832738501) (lf 1080995317913600174) (lf 102266795671606))) (node (node (lf 47830836387863) (lf 3825655833) (lf 977398781112287384) (lf 3178773)) (node (lf 14832607389) (lf 34638576148527) (lf 59930430971973) (lf 3162443)) (node (lf 30239321546787) (lf 127008023109831) (lf 1925227) (lf 3473785)) (node (lf 4228243499) (lf 16040714439) (lf 811059) (lf 128655343566906)))) (node (node (node (node (lf 1679533) (lf 138552827412566) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 5839151123) (lf 2072701)) (node (lf 963870386419859607) (lf 101716973658265) (lf 8389369941) (lf 3375401)) (node (lf 2214846493) (lf 13356277955) (lf 131407143297191) (lf 3440987)) (node (lf 26940786663461) (lf 7969930299079227113608) (lf 62129722662989) (lf 119856968712216))) (node (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782356) (lf 118761551593620) (lf 2064624)) (node (lf 1269787) (lf 1548349) (lf 6376087639) (lf 3522869)) (node (lf 11208532131) (lf 125907571876035) (lf 62129454227529) (lf 3424615)) (node (lf 8560118009301034123400) (lf 5167996997) (lf 139104127590573) (lf 138549740404776))) (node (node (lf 117108525670547) (lf 105015777091751) (lf 999917878962077846) (lf 3178765)) (node (lf 1946378261) (lf 103916399665309) (lf 193520355377184) (lf 3506497)) (node (lf 125905424130211) (lf 47834057990211) (lf 128108608430249) (lf 3539313)) (node (lf 11879686315) (lf 5436465223) (lf 13577312605488510992432) (lf 119858981978166))) (node (node (lf 10256632915856673923090) (lf 3825639465) (lf 52232909905947) (lf 3162391)) (node (lf 2080595991) (lf 105015844192430) (lf 13134550210374361710628) (lf 3244369)) (node (lf 56628540137507) (lf 44535120453701) (lf 13355938164705535475786) (lf 3219847)) (node (lf 12819243183) (lf 5436465225) (lf 25233924200) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p2205238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ae3be866a941b229c11e4a0b86420eda504c5fb131a111a503c22704792816215873909fd280e2d084fc9403089443a49ff8b2618824fec5890c41216610c85e68e6f13ec42c873693f714ac27d4629857e18a24fcc59d13f11c1e3ba870693f30ccc4fbc42b10b21c1a329c5dd0ca61d524fac7750e6d1a2e3ba868a93db089449c826d13d927ce30d830293e30e343c386ef8eea1bba4f7c46310c127b63c386c504b11b2e37186ca93d70ccc21849e98812279e09684e093cb0d744f1c4470a2e27863a0871493bf276436e49dd85d6098a4edc54f0a4527663ad875893af0d74204838693ab15442dd49d386ba264c4dd844693a305ac2a9850c939f162c4e6c4e509f919be3378022939715342844655825a137432a86068e5b1cbc39649c78b1a1882329c653138d27264a18938938f1e0c310451d868a142428e832491d323a411e49c58f0e18924e1c12d12fe27064dd84dc937f0b3431249bd857e18924ddc9010e49254e2718952937318940aa89b78f1a1afc11e49b58f1e1d4a4d9c067017926c616984dd0c4a26be45d8726935b0a7405d49ab8b8a26a62758516934f089411e49a58086268232cc6590e59268e154806705552686193843e933f0554446499d86de156c23483a4933711a43074999825a13724cbc04f048126560be85189327102426d48b782fa17ec28c88b70ec51b163ba86c48e7f1dd439f4991811e02ea4c7c2c1056d19664b486590eb919761a9865c8d931c5c39786c8931b1c443c2876293171c9c26e498988260d74199844710e210aa4c3c28f025a180c26e86558caa1dca481c90312f1261610c81ac930724043b749818a9618124bfc079089525f610c85de92f7104c2154979882610b24bbc1930a4925d614786028dc304b4185465b8cb61b824b9c12d001e0a2c0564971828e093a4b7c22d04b125b614b824a92d710242ee49698812179a4b3c52d0bfd25961ae851a92c715142ff419f84ae067c184496180ce09424afc12d014d257603c895b85da09624acc593093e18824abc48f064e11024aac5930c45254e0be851a92a3105c20c886c90d321a412c494f89ca165419a84fa8d831b043c78686929b010c127477f845a17ea323c77f0c8d1986330802292970d4c226458380f211320ebc1db03ae0c3a1d8c5830b020f041d84949809608fa4a3c2c1061525161418227058208f232fc65f0031250e45e86029283104c49fc04f085924f619984fa85130a243014645916213ea321c6450c8524ee1ae844692730b4c3124937809e08fa49ac4fb0e7210aa499c1c50392121424180c1018a24c61d783ab10d91bde3be86f6925f06340df492d87aa0f4c284492b83221492494c5d50322148a485c37712150336066848c924f0f5c1a7492586ea248429084610baa174c491c097005524860048375123f148448ec5250baa065a48dc5490a7e1ee248cc80b0a8e20da48bc285122b003c05649139042119440d44b3896a12ca488c36d0a41243e1418602921b23342ff46f18eb61bc2485c5d30a4124262c48508920f12fc26e470f82ea099a32ec65d0e1e111a482c46d0c1d1c4e3ba8712920721c422349018f1e1c3a47fc1e7049d23f610c81ae91f715bc31f46d38ce21d4436948f982d61594285467586ba145a328c0230ca219d247bc40909bd235646a838e91b3236421847058e0a1e1439348f58caa1bba479c31f06f523c614b860e91df04b405648ed8b6a0082354c1ab0cb61aa2351c7750d4523ae08c8207060523a642b862491cf22c444745bb869614222dcc5b90b75215e42b86b891cb215c38348e389c6146a470c18d0a45237e1b7852091bb063445948db840e00aa46cc70709c2195632a872891af1b6435bc7850d6d235637687358f0a1cd22ddc5bb0041234e3bc868f8e5e1a3a468c8910e49233e360878f0dad233632a877291971dcc3ba86da919315cc45443b387660c92463c34d0041231614b82648d4b0b1c31246578cae1a92461c341087523062df8020917f189445ec77111771e143c148b988ca183a45bc6530e79226e44d81aa8d7f196c35f48b58d6e194c3b8860291670a4c133470b8cb21c2a458c42f0e731ce43ad8708915f0904456c70b0e5e1af2455c7850e0922a6150860e914f21dc35d48a586a61492451c8910edd22861ad85168d9b1974366489f86de226244dc89b0d49227635386f38cb21bca44dc6570eee181a1f3c363088e0f9c28b44c9883613241b184469133118c22e48978c0a21ee43d86b6912b0a5c1334893844e0b3411e48918f1e1cea447c33309fd223627184fc9117119422d48898a1a142c1ec85b70041221e286850b07b20d3a43fc3f710fd2216272858b0b01220e27285930afd22063c087458f1e1d1243fc20b00551a7e0d4873b0f1e1a7a43ec73510f71e143b846c78d8e1d063ad874090f3010c21648778cae1ce243ac07904b121ce199842a90e31c3c32e87028cdb143c284856902dd12ce25980208cc319b4324c0190c921982437c5c50a31190e321800290db000c00c86430efa197a435c60504ae21a63b788678f1e1b02432c59d10c70b4c311486186de116242fc17f0302217600180230c8e1dfc336485b8cda008a42cc62110af19543c3485586a6146a429c08f08b921460c685248a7b14f4300484f80ce10fa426c2790c05) (ReplayFast.packedGroup 6 0xb2440d8897106e2aec24784a30ee6110433186d1069619e415b860310161a54018877901fe03ec02a868f001e02aa189c1f710b60ffc1ac82bb088e0e3427b831306710aee1ff8359071107de08184c510b5072e4a182cd137e0b6c311848f094622d4166881b112e20dc11387730da2281c164823f0292198c33380430cf21aac22083270696180c40587710eee152c37881cb00aa2bbc007838b06360c6438b41cb806200d415d871703ee072a57ac6f1070d2aee11382cd05b61e1c3c086b90d9a2aea54dc78b0e5a137203fc4a3153500e62278447007201fa579c02f083e112a2bdc3ff09bd072e2bd81ca95e30d2c21d4aef940e0b24576c14910d900de20f803708951a5611382c9047e193c0188695018d2ace45a8ab295d70cc44054ae7844e1e1c3c086b90d9a2b9c15b4ae988da2a8a573c227157e08fc02480c688331064024842c95c319ac570885a95cb01340564ae38aae237a570c65f065a191a56fc3270a192b765418375110d2b1e1608ac695b715842a788470b0220f256cc41310412b5e17687e88e6719c439984fc8d271a4c34a864b0c9e12741964ad583f61184569c4cb00552b46235836f08b907ee1bb802a83eb07d40fd81a894f31adc39a822702aa15142148a78865b105c196842a833f1dbc3bd88670cb6067a567c3270a1d2b361998502959711a41d34ac9882e13bc3394ac7809e2434562c8d7047d2b0e209844a95830b04092830a957f089c1658abd80a208fa55dc23f01be0ada496c50d0a1204fc4964ab9801e0e3a53ac54d0a15225e0aa8545112e281a390c1550a0512ae00c87210955126624c8a74956f17442904ab5863e1182559c2870593089c1644429848217d421484fe92a305240a88950915f013c457893e95630c9c2a7850c955f105c20c8642955b108c3254aab8a96200a554c72f0ec61eac14e87e8954f0dfc26d4aa588ce2a8e047845a954313bc54fc4210e2d05e60bd817910b92a762498a9b8806136a54cc2870c052a5e2868509125b07a40b7440f925a103a54ac21906112a4e047826485930b24548c15104792a3e211842101862172499c70508551c7e368871f12660ad2546c327028e1432545c49108592a262b0850a950f153c2b38804950b0fdc1bc4a838a9e1482540c34b101529fe10c896894fb01942214a7b80aa193433d474580e20992391c0c510d91ba633c86628b0308643914003866e000c37343e38dc61d14499858086cb0f8c1b280030dd129e611388ab0d6e1c5c1208a0709ce13a402880490592190c32f8a77893a29d619a842a8ecb0b043b24a73904212fc4164a71845a095a537c43f063e1172536c3ed07ea0e92535c4070802198245ec8bd12a929a603c844e94cf12544164a65906e15143e04a63840a08240a24a618aae148252fc5450ca9296e52d8a5d9086164c41b4a5b908620cc41b4a59908620dc52bc2c712a920ce27284fa8f1f1e3c41f859310652956204800f0719254e41b87c1107a254c3f444d1804a1352267c4d1004e133a529c117013526364c687af04ee1e424c6c28b04ea1e523c7c58d0b3a20c23c2c43f01ea10ea3bec09504c91db6002876c83c305040f0477582aa224a3b6c0610ed7093c12681e702e11da623787678ab6183a3b2c22704fe055411e476385da09d4184476188de1d462b3860e8e5f04b4145830e83c307840b74723845a0bb413a817d04ae233c184471d82a6223238dc7590bcd1b56298898c80331b5400c40038daa000a33ec6d50cf9008e39180228ccb1d44332464f8ea2193a326c7510c99192e3b6864a8d331db434c46838eda1a0a33cc76d0cf119fe3be867e8ce71dd433947178f0a1d8a37dc7850e391b3e3c286ce8ce31e3c33846e38f1e1c6a082c6e302091a463718690879b1cbc1e646f98e5e1c5a2fdc76b0bf51a5e3b485fa8ce71d942fd46718ec217ea334c7670bf50fa637d83e8879b1be41e641058d2e0412011c673004519963388022803319a400c46638cc60062327c6650031000e32780028c9b1934001464b8c96000a451c4e3114528a62a88a28933f14c44cf499b8ace266a505c3d11415294650c882c949f15a4307490d825a0a04185475b8a8624323a4c75b0e9129360da83a09497004405e48a582ea229235cc7750d711d1e3c287468ee71dd43b9860294930d2428847838c061e0c3b8466b8cd6008a4d4c35d13510b6e25282db0c49291e02582db047d199e00c87230ccd291620d84469487125440747598eb21d6c3954a4191761c4251fc9090bb928f6038825a8da71b4c01146478c8e000a372c76d0dc928ee24a86208f071e143c1862294730d9c22e49b5823a137a1cfc3fb073d1cee4da873a946f106c4074a3591761d52519c3490a1123b62db88ec9463008c33586ac945f06341314a2d8a8225f2515c19304d128a61b685248603045408c888a85ff0c0401282fe944f0de41f583f70be5289617e887e944721ec11e4a21897212dc01043df898a137c1ef8446943f04641814a1d88121714299858d0bb9228e29686011146146a50dc24f049603cc0364a198c361ff250bc2c70fed285613a8a13845a0bb412b4935882a24d23b1c7630bf528460af850a90e710544394a0f8ac214423ebc227044a1f5a506c465087926360aa8a0d133d20e627184e510711dfe3bf898d12fd)) (q (ReplayFast.packedGroup 6 0x16a4311419f953626fa072c043059a1f0407d89bf16261e2c3c6840307fe1cb432d80e509ba113c3248125041e216a07dc48f0879031e2b3834b0a1900e61438319050e2bf424a81cb01f500363e0884b033e18e442382c104fe086401c80c7106e05543b285410d761adc4ec86570db206bc0d487630e5e0c3c5548309001a07e43f487ab023a04ac26c8b090bce20842cf85a10c9207da063c0390f8218e4423821904fe0b0406386b70db21d8c397830f15521fa43d5811d0ea2005c58482a8818f1f0413f82c1140e05240a38227047e010c1648039097a18e442382ad10362afc58b80490f560c7436d86d90dae1c1c36286ef0d9e0f0c0638289108616b4285860b15b6159c3f48017011e11b405c42898e0e089c11f8049157e281c0a382c915920a243388aef085613ac1938331150e1432063c69314e6208423d84c7098a031c20388430b5a142c28785290ace153c193880b13ae20f2203c289056e0bbc57043c3882620842368ae908b61fa4038895a863b1f0410c830f0612113c07e84d709b20bbc23a846d101620842a484c503ee2b8432486470e120cc41aa8af4855b12f43e08219078612bc539846508b2113c21f83530db60c9c1a586ef101610242a4838680731f0431c8847043209fc1608039106e05543b285410d761adc32b86d903521d8c554830902ea27743f440398f8218e4423821904fe0b0418e881b00721aec35a86b713b2240436c87630e5e0c3c55487e90f5604743a88017101610242a485e50b862c244108413088e0d4c1ae8a83107900e63e0827f0582281c0a38227047e010c18e881b162e1eac31c8847043200e442185ad0a1618243058567089e005c40586df017a102439689b480731f0413f8abf0582089c11f8a07162e1eac2038149028e012402182c9043200e415687250dae264c227847510150ab615686710e5213ac383883d156210aa01cc7c104fe0b045038149044e08fc0248043162e1eac55f82c9093a0a2432f8aef0dae13bc3b1830f089e1c5c092847508da1c4440580391041101e02187c1043209fc1608413084e2544410840708da136c1e0844f8f821cbc1878aa90f56047405e8751002d10060968054863b1f0431c8847043209fc160831d0d6a1adc48086d90ec61cbc1878aa90fd21eac08e84730ea2183c00b880b0a9e02ec41e8071011e113c410431d884a1f0431c8847043209fc1608227047e010c37283c3091e12bc416831d0256039418783c18cb61cc218ec27f059208641608745063a1c9436b84db09ba0c242008407024a0bbc330431d940e051c11386e3090619c4242831d018a2bbc2858407078214a438d84da8e8b09fc1608a070292089c11f821908461084577864d080e19ec26d80550e62196c39746e58582089c3e0827f047e010c31c88470c660f0e10c8441087a0d2c239880b0f561cbc2a486db0dde2c0a0cfc7c110920a1c0cf881b15321dc41e18a79106d0f0e425819f078519fe24886778c2620b2255c147159d0a26213828909e219c21e1c7c110922a643b886b711561dbc320881b044e0a1c160823f009222d437289450292051c2d986111086184c144850f105a0c9c18dc41508550ab614484db080e197c557864309de19c2144c49d084e198c33884ef0c95067e3e08849050e212c11382c10c061dc43bc877b0d6e1a3c32d8945051212f415687ab05522a943f482ed033d0ab616087c110920a1c4a280a3025a243439782ad05d60bb40d187e90e8a02aa154c61314e50a263e08849050e212c30187710d6e109414487ab07860aa4416831b10410aa623387c110920a1c1608897106e089c11f80430c0610f421f8779091e0d2c396801709ba047405e80b7011e0aa218dc2c1050e089c487841b0ee21dbc33886b70df624044a2823f15f2111c0a48af3063629ea1e1c7ab050e0b0411383c308ce2c6c021823f10f62a621e1c2c1050e089c3b987290f561094410890f0ee21dbc35b8901128a08fc0a4804315e62c6c238880b01ca015433b864305970d5458a40e58256039426e40398cfe190c1aa803885130a1c1608897106e089c1448987025a1b943b887770ede1de43bd86b70de22404347872d0cb6251411f82cb09be0c2c3978043008a0f0c17682ef05e206940d184ab15de2c1c05584210d02216c1ef8082963f010c2204b1d88c610ea581c32706962c0c4054a8188ce10f2255c48f084a12ac1e383c308822ae45404b1b895e10f23a8c4750ea12c6645d86c290af215c4df4b17850a24da58ac41d088d113e1ae844e962726fc4d784da9623153c30749438502250a587c353161b104c2234b0b8ab6237a584c08f08da02ea3b3c4750ecd26b6047846d135921862348860960f0a1416582c90c912c1626f8a9d02461982581c40915712c062378af095ff16ac2844afd893e0c6257dc54d0b66142a57cc49715f1163e160890c81c310244c980e109bd1016202858f0bb92be6060848495ef003c1c54ac78226010255dc4df07861372559c3271571063e0c782629487089c160890d056e1b3c36c49498aa2237a165c227059625224a1c227158d22d6143860310f62afa372c28715651aae1ff8359071913de038845a87130b1c37040a5814a137219cc49f14850c4e32486630dca0c4a07dc8b501f60c664a189be81f70b34113823f0086) (ReplayFast.packedGroup 6 0x129e253833108552cde1088b3696ef01c44624b7582ca094247ec549001e0a2c47e4909864e24225b9c14703552dc616a8308911b051c44648518aa621425b7c24f0076286a5b6c1d906112dae2ff887d09fd2da625e899296cf164c27e41cb8396102a39bc59d0e6d2d96584830a96c7127c4e3493d8a7e24f250eca1d093e1d5445d89c696c3102419985dd062613ea5afc49f06661cda5aec53313c92d6e1bc852096b30c9c2844b578b1217ca5aac06708792d4e2c5857e96a3099c5898264969f03d4493800700d92d2e127824b01e62d2a16ec2dd05be00825a6c24f0496142c28680f307b22d2e0f5802096930a841518012968f11dc00983a0927b162c49e4b4588ca10ea5a1c3db01ee0082556c4211559062e2ac818b0a452d064f7889f022e026259fc5230a420da40c9800a967b04ac25084dc9677045404d4b398b8a1f3a59bc2170cc12cd62728ab1956217fa4bac28f12e92cce07480d6944709cc1128a230c0107d61268251054205c20a5c4e31662052c0fa8b328e3b11341f2844a8297223438e814a966705e442d81a903b219220fac17b03ea1462598c1530297052c4364b2f80f2029a42bc857112522c62d382d50c450b262a3833311620b22596c35d0da7106c25f844685f71b4c17d410581860bc40824b2b8426054c0d44b25801e2c9236ac2c1044e1b52545c04f082a2a2a164c155059217dc4474b2996422942387c0710e1d2c9e0ba81bc964b0d5c1c54b23893e2b242fc893e9643106c25f844a962f127c4bd46938aba1a4a58ac1ff04452c4e1038198961322ec36c4b078526093a581c1f903e20c221f0c4e107c2102a57ec49b0c492bce20a849b08592a4610c85e588121792167c2cf15212bb6233843e93db01c44f64259893e24e203ec22504da0bd403e8258957b054457642d185a22af2577c6031197232c185494784da0bb44a34aeb82120282573c55d0c1d2b6e197864a959f12fc4bf4ac985a6013c24f88ac8af713142bd48ad847e1ae43c389388e4305f445642c982aa151c16443c78b4a1c841e386209307180c4c1844c95871b2c12d4ac180fa112a156c54105592afe3008ab18ce21dba45bc5c509d622da554c2f115812a6e1638622953312fc4c94a87895e110227ac8bb0c4222ac38b84f5085525d6096830b0db623344ba4a7b817a02e4046813089cf139c274864294f306f40e081fd04450b26199888f048217d41644a59893e26fa523c4e709d221b2521c7870c4527861ae89aa93bb02f405c81090261274e20989d2928304b44a089d78e0a13724e7c33302aa28124e6c5730c1d26d619a832f10d926be338878090e3104c4bf8871127d0f061e0830a92a30434098462b8b4e0b5431545b182ae27322d7c5b10b5e008249bc2a3122f019c1264307889a278428d41ad82fa01e41ae853b001e160c38a87190cae1a4436581ad01560c1c12e490f86c20d8c42e42e585c60b9401045fb8d9617ea460c4c514d122d603c87aa915b1cf428c489782d6142a43dc2d304fe05543b1486f945a0c4e39a8754855b139415683128eeb0b5c093830e8ee7096434a82f50cd51d8e4fa86b909fa17dc11e474b855a13ea16cc2d90b4e188a3a2c4e904521c5a392c29704c51c6e23284588207192408146e5821e0262081c3e50206216a34ac25903f2096a1aac41d06aa1132349c18d053606f2334c045045608fa195c2d305021ae44fa8245047a012c02285f7045213f427f85a50b4e0cac43645e7887a10fc07b88c68bb313ac43744d9868e2c7226bc5d10a45113e22e83f511e5109e1a689ca880f105424243dd87f217621e1c87b047d0e4e3488718871f1c2c34b4321850224da18ec39306330c7c1a843158a820c4e0aa89ce859322b421742ad90ee19a2144c5bd118107de275871683970064380400d801a1f520cfc5550c1d03ee30f863e814b1c1c389872d12f2029456140e5851604b4186403986420f441a8400d8f82003413f87c1007220dc3ba86bf0f1a26fc52c861714cd00e63e0803910920b3407286bb0d6a1af435f86b70de22404347878d0db226fc16d8623091e127c40d85890c3e067c3d5847301f610ec02d8065068a0d34005802102c6142c0d1c5610c7d067e247849f10362c0440584a3059a1f04007819f12260e2439782ef05e2084c189419f891e127c40d8b01101603ec021812d122d03963e080391092039440d849f137e1e1c3628227059a1f0458b87ab1126051c0cf84bd07861c1c113823f00922afc2158673064e0c542868aef0ace2baa0cfc7c11126052424f89bf0f0e1c1c55f82c9059a089c11f80490d261e3432d8b170f56010c589819f024a068c184844f05de11d457083ff1015068e3c086e30f0e1c1c107830715c22b9c1ee84150905039607287c1007221244498147059a089c063880b084a187c31f8561034611cc48987ab097e131c2628a47025a072c2518403137e26bc27041cb960e1a5442d82ef1485068e4498147059a089c11f8043018e202c3e080fb087e26fc19387870f1a1bbc32d844f041e06940d1838b071e0f9426c840306160bb417887e910b62c1c307829d0f55039630f863f0bb61f0401c88491126051c1668227047e031c4058425059213cc072847312261eac5238045025a067c251866715de1d2c20e8355088e282438884ef1176))) (q (q (ReplayFast.packedGroup 6 0x24ee480880b104220f456c893a98e3104c49d4563908e1f042b187e8855b08941564c6f893e2052087c10f0135134601484d09853185c6144c6d96f20ba41254c6b8c2631aa2c0c7fd107a211c3e085810fd1311e623881a98d7068c615403f807e116a58cca1516321a923f0c2ed0fc131a639a87550bbd317e62f881e942b05f450a4c678c4a0b1c49c87c498c313ac13e835d18c218121bdc3f506f52b5e56b87fc8ff71fec24f87ec821f045c087848c95b32b6440d4c6585061f52631c293049531863bb87411791317e24f880c98bb0bb43ed43c38786180262dc03b00153166155876a977b056c0a24aeb87e6282a3ebc7d71779296e05e876d15d602e250bc8371086296c42544ff89ca13fa3f9c7f30c4a27fc50b4c578ac215b41a8486b84fa21aa4ebc81b0faa275c3d54c558c4a212a07ac0f501ee094245bc22d116d314e14a824e98a304540888c4f8082002a3f9c6a50fe5296e2c98a5a989b15b431f4a5b8c421e1c4fa8a5a9883185c6204c4b85ba0942624c2730c012876421884b1036202c4238a1d107900fe01f848c9883184c62081a30c79311e421880b108e208441e835d082613ac2e289e2988b01740204c0f981e20222c6c8430b1a211a4c7c227131d310e00687fc84e71fa413987d486e3116c22c802b012a0dc40054c41864e14a46144c3f863e0de261ec29f049930ee0be85d898730a0c13687e4986f04441814c35906e206c421880b1096211c2728b8692cb00f44b24c338c2618fa614c6131432212c52e8c2914b530c62b68c2f906e206c405884b107a29745af4a5b94b6212a5b5c14716d50ba600e801f05d130b62288378985321dc3c48a9a8f1f1e3c614883491ab003c46a4c2b8c2618f2614c8410b1621124b1c9630f81309e08c81110919259607380d68177208441e8965101501be05c80bb01da01ba28cc4eb0a311fd63fa87cd0b1e1e8a3fcc7f90fa2250c3d34c258052009c1814c23893e2042610c2a1049520e641c883109d620ba60fc821162e206a60ec4e516d5158e11288b685f3158c2dd42f785ee0be442d41238246137408080aa82f705ec1e7c5cd0a310e864bd842b082a207219dc33b07420f3c1924c1b846a19c2484c09308c10e1e4ec86f10bba24241c34c1988ce2d5260bc16704a530560338aec8e47154c29140c181821c8a5fac36f17e9304e2a88af098230c542c5886e981f1efc3d48a5510893036248893e981710fc3c2806a9813051c42b4c0786ea002a602c2d30615300e5d6852495cb154c2924127824e2b92600c5d317ff17540154bfd91da17ca5fdc293145d2fe60178082976706fc0de81e30445286e1498bb282e3286c036801b02e12fde348878c91370a44007889a97eb157c2934bf38442289a5f8c16d1696143a5f7c83d0f821f544e888368913126c2444bed8612235c11e4beb853a0a6c0094be98ae611bc14d860e97770a3c13c879492671244199893317752f9e0ca826297cb057c2864be384320392542c523150a14925f0c7710d6e25125efc55112212f761d5866097b7167451d49a38496268c1284b6d83ba2db23ddc7bb0f7214e441747bb8a5a15143dd486b8a7205f44354bd98aae174c1b6852693230a644c84bd7896212b40104bd581de245a5b3c4e516cd2f4e140866897a328842e043d982d6225c28683d916952f3e4488867179217dc12d4bcd81ee0ba21cec55b07420e7423a8012975f099c2928baf0a452efe5df8388979700ec04c42098412065a578c34b15e21424286878507b607a40104bc982fa14ec28d4bc7812a09a2531c15f14c500fe087803e978b15342914bc38aa2148a55fc4e5157d2f06049800a977f2c243524bbd8f8a08b43e14bbb897e136a4adc26d12b52ee64d78620807f00fc06b4bb784ee0bb41c449fb89c627ea59cc7d116721f325dac6ef070d05e6263817893af04b44eb893e97670624131495f809e0a044af4133826204cc076801101712ec64bf87a8975f045443f4bad841200aa5d5c3390c4122de29a88b696bf14bc5af4a5f851a297a56ec54f15b928061388a008b63165c2d84b618a7e2d825c3c53f170d06b613a81ac96a708dc0064add92922b7232ac28f0ca92b262728b528dab09fc36a442785022b22167c27f059d0d962da8426862f0c5c1b249e18a66278249ec4e51279062e2ea818a8dcb00fc3724911922200aa45fc49f117e181a5d4c6910e192e9e14e8750974b0d2c220470f800a059450d41ab8d161a8c055870f0355269e13689a6974716643304ba188da2e7e151860e835f003c14581ae973b023c14a82669737286c5b7800516a102963c380a50f152e6623680bc972715a45c94b97853e093a5cac2cd0c452e4e2398b91854a183a561cac30e852ace3778ab316892d7e2718b5e971f01c45904a4380ce110243dc2d310f6290a0c2c18504c525be176896e86c70d8c4604b8d86160c3c0f9821a97170c2c187864903e61abc10d4b89844a096a5c3c333093e1cda5c2c4e9027213f25c1c043057e093227cc547001e0a2c09682190812137c394872b0d461bbc4ec81af157213e44b44b818c2218fa5bfc473033d2906520862083b307640ee830e87970f2c1e284e096fb1a240564b2385022c8a5bdc59309ca255427e82bf028e092a5bcc13f02e112a61698225047d0b5e16b84a90c49) (ReplayFast.packedGroup 6 0x1c4445d87eb06ba3214294852f0c1e20dc23b893b016206640b58c528363104c038856d0c1e11d42258b6f0e2204fc45d8199153606c45ab477f897a1dfc57a82a30fe715b43f94af5904232f4638477f8f562084209877f0fd11c5638a832715e91a6634c8848996720dc2d6884298e3104c34b86f918e2202a52cc3210f551a6634c883d09d61fdc61984eb0bee18e440d86171966296442046998d3220f2649cc930f551a6634c8cc58c26212a65cc5c502f126be14087948fdf18e442543d587aa104234cc7fd0c2e089c30f8cb30fde206c20989ae82b3197c33186430d32012411f824304fe0562658c2f1131d329e02884a1085931d60028cb095a71334569489b8a96226a61dc52f18e930b629a8c3a89131054244414b8a62052a499c41312652f3e0be8bce964b14ec592417b89d605ea4adc22512b52b560ca8ad497a30f6c5e84b4f832a07ea5a1c3f518592bbe21c8b4e83d707ac5a149af844e127c4d789be824b0bc40928aee985f16b42854b9f898e146609284dc830317340c0851880db184c0364b618582269a363c83d0d8e14d43e04a498c6a292417241798b162d82036c84b00da05e415082a3052e09ac41e8a5b8ffa18263d58ad70fd21f0452d838882f301b45ac82a5188501b642587fd107a182403681790c1e11b44cd8b9f1036127c3d5880b0d4a04b43c3878d0cb62edc3f483d9194e1f040a3853b0516003c0d54b9f82f21824307846d16b3206c3ea884b19721ff25a6c16b18c524ee0b28b4c8e1f05ac1508b4c8a3709b413b879282f305e442543e7951a25ea0bcc83d0c7e1ff4304806d0e1e146c30b8b59052e206c41086090826127c1ec880b10861f04352835d09d614ec3c3878119661c1c389873f127608d458b83e702f12d6640d87dd893e2d6435287dd0f0e331436285ab142a225c3da4b59893e1a943c38cc50e0e16ac5ac8b168a3718fc3fe806d0c12206c410849f18ce1e043c3870708262c5c19385090b56210c28d87d4972f05ac5cb4b4782ca221a4a5c0d100811c3e3fe8609185e2e7c304806d185e206c66382970c1e1c3c1ec861716a201c424f87ab025a1a943c3878b19661c1c389872d0bf210ac270832710420fec4a58b46998f206c30b849f0d4a33166598cbd845a1fa25cfc475173d32de14b83d8985f1ff4304800d185e11d45c84cb38f0e2b6442184eb0ce530be65e881a8ea30a8c3a84bb994d61382593cc5d0fb61e6c13b880d0fb61e6c1c48b19919e2576116827712b92ba639f832b11c6051c59349ed8f1a196c5db481798ba32cc3ed406d80da18fa3f9c4750c1d01b641e884b00da1fcc40d849f18ce1e1c38387d518862c8c15287aa8fe70a5c150881b0ffa127c3f48b190f81169e65b87d480db212c2d3806d0ffa206c3ea8227093e109c3d58ae908da1fa456b89ed08b5169e41e884b00da1ff440d883715b21f54113849f1272138c4d7406d907a1824036860f08d230ba01ec03d049a093c17485a68277079c010406d909601b4073c49f103501b62ed86091036183c036847706fa185c41c87f30f0e1e2c38387130e5a297460f87fd106e208456c87ab17720cd4197812d046608d432583df09c21bfc205406d903611d43fe883710422b644058817058e138c297835d02760bac642403d807a039c0364cc388da2e42617c617185d1fde30b87f699830b1c297813a997f17e443c824c997b212c3d587d5044e109a65dc61714ad32e61138cb7884e1eaa65ac7ab12861f5240bc84b106e1fa456c8816996709dc1c448178d4a138c11689ae8c13184c30447f98ff2205a658c09516a132be1c7842a995b01245234b7785d62dda655c707086132a62e288428c13182431f4ca7852e2e6a62dcc5b0ed53296199880a990b23140388c849947051c4a646098c2e182252dc8cf142925ce03382a308e6296a12ec58300f209ec12e871891cf0ccc126824b0086051c47346d5827e002a304c83d1096310461586090ac215bc2b68ca3087610fc24780430f82202c3fe8837108629744ff86d50f0e1f54345884f12e61eaa5cdcae91735328e6158561186132860038098990b32141834c9f80f209ec12d4c9d91221b5a63ec3f3076d306e09687a496bf05ac583486985da21a22d3c1e701d200822d2c16718c5146e2758c8682f30ca40bc851a882f107c263885e8277138c24f86250f0e27d42d287810d9a1c1c199888f16be10ac21885a70bf2105c15b82b501be04ec60d4c7b88821dac127816117ad31be637884094af1fcc3fd8c2314ae31ba62fc01b18f51fae4048c7d0fd51fbe40f8c5f0d4a1fba64dc2ab04993266044800a992f17e41684c958e8e2212281c3270a05324e4bf87e8992303b4077824c991f1d044a94c8d88e22d5260dc65f155e306c3214c8b8c2e210a644c84b091e1a9450c4c87844e19c212ec6cb04b910a639a86b708521c5a534c35d14d11fae35287ea990b05d41314b718dfa102a5b6cb6d09f9084e1098b708b4b0cd42d284fa96f71cd445d8b7a990701c40554bf1803e2fc2640c28d051e1e42043c087001531fe031825298f701a463d4c7d9012127c3ff4c7b97ae110263cc43b0882019c23c4c7788121ffa63ac4e30ce92596275851a8d8f20f43e088430fd21ff461d86c7142907d627c87a881af035c4b28b33003607d2639c2930499)) (q (ReplayFast.packedGroup 6 0x4b43148509112e142c1a287c102ca002c145800f148e1fa403c80ab0d0e219c480895d1651291e2b0889700360a5c12680e9008202446708c0100522fcc5414629825a111403485890b66212c523850718be20b4539841b092a107426e87e90e4e0a5c45d86290499291e034801d18961ff45a5829716321fa2502cb93002e02f24a5c80b06ba142444b850b064e0d341a287c1002e0594010800b0a7601a405e87ab025a0a2c007838b0dd61bd44808691165a02ac4168071129502f603482a308e62f5405e49958bea2b0a34fc27502fa1a7c4ca49d3904229cc4e9490f843215242a7850d0a12051c2c489690eae1d74351872d035e264c3d58ba114e510c620a882c85931cac384881b086210ac270804315b204745cc404982aa2814164804900a2291a34ec42715ce01b2213c29b0d3a0a8415284268d3b0a8414d87e9054a09ac263c82d1036105416844278c363332168c7d5044a1eac40d812d084e1244545884b13ae22bc38688ab0c72130c35f865b0e4e211c1688a5503ae2ee2226c5f9046208bc22684c7121d1a6e40d8821122633a45a2441d888a20b4539841c898b111430a861b14a2212c539841b083b12544e14393888a186c40d8ad9105a29cc24889c286bf010c52880a707262c820c1c1830d361a743238023083a13141af844694031f5450087ab0d8a1b6c4864acf88362b3a652c81b194a20da434c22d10d134262a988969a0f05a44444c5d828e06ba4fbc49f13ee2c9a1cec55b06d233741ce46f98df211324f6c9ed0d491cee39d899497c3153429047f598ba2f823f0c7e10fe92f863e4858f0f351c765f0860280f7198c32f864b0e3a01ec34a4ac1893a197a524c16b1492318a2c8c2170b22177a39cca770e72253a391c18d0e451c76335864300f61c72263c4c7158134162a783f2905f150c4174b278fda2c9c40c4313862625a25f2c7bb0c0115ae2b58be49a07010c34c4c318aa230c2441c1650a1d220644088829a0304b413b8b2e99ff21042728834864b0da41924c83881e17ca42fc2f510bd0e161a98385190533f610f8167038133ee00b80b482c7058c2854cf98a5a14dc4014bbb9776180a453c5430a8a1ec23b2c765114e0c5267bc12d0f4133d6191852099e706345d94cf184fe1e42677c2d31399230603c835500f2230442f8b8881db04c407680f1087933b65bd873c997b00ac5d68cbc99d7016c21f484f88e60a8c4278ce99882183a673c46f11912c6658c8bb68e771cec5484ac3958617e40d64ce590ea233c1c449bd8a6a26f2671c3130bb92b0e1ae817d04f601e45618bc899c30de41f94cdf910e2a5c0b7801f069d33760c6829b19b72ebc517417182e21daa0fac7bf03ea202266cc2a30ecd33461508cd099af3244098417989ca05e2494c3730a4123d6494802a8a7f23d44c943f587ea0fe42904205908e20dc29f880a83fb08040fe85228407080c1028522940320843ea87e914021eaa54aca950f81236e1f988db10fe148a66ac36d07390ab641a88450fce1efc15687d299a7304441b4cd18c1e0e5c0df4ccb853628ba1f9c525175a14821f8c3f307e214821fbc52307ee14924d7c51b135d330642388370fba1f02642c009152d158e42185630fa930c628681e90a112736112826d115918260b6825089970a945274243809e090a10ec469139906c6047829d190a2a4a0c4c21d031206fa036c61b186606c4668863900da30c42658561174220f43fe884b131a1822265ccc10ada132a660cba1107a132c234860f04d6296c4254c3180da30cc66886390362186c2b788a914720a8423480150336132e3fe8ad7107a206c405884b198220da036cc3319a218e40d8861b00da133426582971996185c6698cc908a630c43074cd3852e158449d860f08a62d42665c56f1152114c6654cd18362186c619863916b2310c51cc56f1985188e00580991471164e312862318de164c61145a78b4e1f52208c8ed0a110f4e1d283a307a61042667c5690542066a666c7fd15ae32d440d4cc999922252665c8b31993236c4624cc7853627322d3c2250b4d320e64184609973206c41c883d106e211c4058cb9108514460b48510896b12d42598289197f05a42854cbd840206fa642c8db04cd0e3e1c7893e98e3138c29788e6984305ac6104adb8e0e19cc2158231045e2b6a616c2310c952bfe57f883c92070bf404888c4810b104c481405980b202140204b91825a1eaa2e0c01d003617025abc01b02da222257fc84b108e210c3f487c10b1a32a429a8c2d0e7625f2387c5690e1d2bd62878c410a15179629985e484b309644254a5585e6084418649df90162e9c3f449bd86ba2952437c56115fd1fde11286728fd7177c4ef830e8fbb21bc4cf477f88ea15cc5c841b18bfa186c0d846c18ad222a20d8c1b11091066e0b5893b038206f40fe819a8d3304b413b895d0d822cba0d8c83d036213ac3fb81b10d3230cc271806d09a2287c3ea8639103620dc2b0877f052e1c9449d83d903311dfe27188370ac21f7442541b1907a1ff434c881b0c2606c431f46c98a56162c2e2841313c625f41b087570eba27d4339872d129e13f411a8b3d1661112e4bf86c912b90fb645588bb0e2e26f465f41b180da18e42688a1f097a1f543bf88c5022e00ac1f683f9109623140388725052e208420981b10896) (q (ReplayFast.packedGroup 6 0xb7e4258a190f562b5c5df424785be0af20fdc04108b6034426940938aaa242c3878b57004a024c1108343026a25242078bfc81a7155400585230a4a17541b781fb0126225409a88ed05fe034a09ac0c91889034e2aa850906de2e8431c80d3048e067a069c09308ca1834228834f003a04d408d80d300790bfe0498ba10e1e0bfc18081110c2a010402182af1016212c528881b0f821eac007812d131a2bcc28ecba901590d0e049851f032e14f4484408b8ba215542848aeb0baa174c44b8b57063e0cfc1a1802b0a4a005c010819711e20a5c648808b0a3a249404b853d82322312045c08b0a7904be045812f0a7b018c05a451d8a3a0cfc23b40d5812203544628041184e01741eb80208a2317a444b424794ea242c0b28247001614441f9802b06de17540fe8c828a23024c563845a895315bc454437b848223cc0138bca8263089429e410781de041c098406b88ca01ac21e843f07ae0d44003831f14de026408b845880d711941bd84bd0e36222c01d8c0b00d60c7c00e835086f70114425837b0d721e1c35e872d008a1194307826b095220dc40587ab0faa1fa4169812d121a01fc26f84dd05ea0bcc1ff84a50cd622c432f437b808a1194307826b00860dea254c0430db61ae41bdc7d50fd212a442540458c5e14441bd8cc308ca183c14d88a90c722d1419386150c2220dc3d587d50fd2210c3fe812d128e011436d41b788ba116408b81b68a230dec288834d068a1a54506875b02d2057c010888f80be002a3adc62d0a151a565108633197d14461bd8b45144218cc288453d85822b144a345178c2a211c3ea87e90ffa2b5c4ad88cf11690dee31c85690ae61574294837b14422d141938611108e20dc405883d10861024654858b19c627ea1bdc52908ca0dec22c84bd0c22211c41b880b107a138c20488431952162c2ee87570eba27d439f872d1066145c1938aa7089f123c5a2437b803e0c743178b4484831194227888a836f2f2c04c843d000e12dc1a84183887e302c01d800711160dec22e4045908e162c27288cd04d614f4424829b0fd208940ce87ab09e61c4c362868b13ea27ec28084fb107a053c294820508de06dc41080791a0201f412d8695008a060a0dbcb41113e27bc01d80931636134c53683f9036e2fd211ec255046e20dc466823d1092150c624423d844a20dc42586b9048209b4169823d02aa1f04305c56f0c1d16862398cea84831ae441b82a50f82055414e87e9134e0b4c425826b044a0904021837d1232167c23986a30c72182c4238219081206a40ba817d107a14944d0835306fa24645da459f906e167c3ad88488b3f0df4652881b106e1c1c2cf888f02aa053c0ab87c10b42206c56c8415155e20b434e846d0f56013c4f584a11581223e383883710360df4652859f139a1ae44fa888f12321f042d085f915b21054416861b0d3a1ff423687ab04860b343f749cd8bea1686215849f0fdd167e1be8ca5106e211c10289f5103624f44218707139a2b34447859f0b4217d46538cad085d273638389f502ae273427d85f5194e10bc53b8cac939b1674308884a89972cb441640f189961f0430f863f0ac22bc43078017053a03c4247843d0876016c032834d068a002c4768163004103c63f4827f05a6273449c80430f0e10f435c86c5134e051c28588890bd203c405b80711466148c0ba8b8894671fa441e817d171128be3758901165928160b680209297112c3f44937801204fc542490f8b660be245ac2c10b1e2a543bf87aa8ec705542a0859d0ec50c8635c870710360c8411387fd0c362a2c416486d884a11cc45a891286af0d5c1ad885c89df0ce4415849110310e661cc801689cf139c27785a8903b1d1411485a909e21c5a31bc93700ce18dc172834708851ce62ae8cdc8d93123406680d100560644005462987e20eda139c771109209cc30145e780420a245194507882a104c40e433b86d20cea1c4ca2f031a2eba072c20f05de039201bc84700ce010c3e08843006e1ff43208389106e179c61985068bcf33645d386c6806f19040338ad91042211c40d80430f82210c30d882d14e612442f3883709ca162c2a0842d0c8a1ce4381870911560cbc48086e310ee1c9c20384fd167a00dc59845e780ce186c02187c10ea2141e40d882d092229cc423880b0a0e264c1938cab0e51141e4238549103620b45398491121e311a1c4c06715b2208440d804309e613942c585410c8a329466c883d00da29cc36440f78066038c436401b803611bc1a58784803701a400d880b140a1eac1c480f70fd209dc2f38251184205943e0800f087a123c5108bd701d604b43c283450a0a141c00580410c7e01c405586870d161ca426e84e1097a29cc1fd845901260d4c5e7883d180207ec0fe85f28bcf0e24034801b0bcd03de034829711e2093c126850501ee110a1c4ca050f56202c034801d08ca04b44a587e916be0a5c3e0824d0c520a2c00782e505ba20b4539884b0ffa125426e87290e621a2c32d80ab16ee0e224a5cb29140a1eac212891300f209dc096880b08f618a415087c1001e02ac343886712ba2942314ca4718be31042128913140a1eac034824f0a0e18fc314894a948f01a400e8a46965310944898a050f5601a400e882d083610744258a4785ca1834126494b8b7620f400d894a8c531114405856100d2) (ReplayFast.packedGroup 6 0x18e442580e71722137207acbaf04c5039e02e801f0e4e22ec352883701af1ff402cc9ff007718644214027804e2dfc0cf84650c7200ec539884b08f620843f4803f8f560b7c0f4403b804e067c2328b7f0c72007c410884b0fd21eac09684dd0e521c9c34588bb1a022e0c31240278076017400f819f0c722dfc3b48465004e00fc53987c112321eac405828b025a003c26e87290d1606ac65180ac807f1fa442588210f5600e6416841b0839009e0cf8b7f0aaa017401c80270ba6175402c8009007e00aa04dcad70fd2212c41087ab0ffa2634672403f8eda11943b58043086a186c07a803e80b31da4232847b0eda002c5428193126e093c021825c804f1db4232876900b2148c29086d516860de41258027049e186c59984350919016623280090a42148c18f837300b213543b68c7b086a186c06b848c80b31db42328025032e03d421a8c7a8073067c23287690aaa00e467a83f116b500e602e8b7f0c72174401c403f8fd2088441040398ed200e463d8043021d007e02e8555091e00fc47882970c72007c5bf876908ca01643b6809b004e039c30b80f5021e282c58f410f8f8220dc48c884b0f56202c421828b025a003c5bd8b7c81eb043c61388c481cf18e4058ca671095026e01f829700ba007c02c876d0aaa23c42328b7f0136332413385d3032624a40054059807e00ee2aa8cdc803f00fc31c855500ba007c66e84ef0c360a5c47880590162099c462803b032a30da02cccd911e211b414b824f126e1daa01dc4ef0c360a5c2478267118a06540c98a1f0606123402c86170752002c19185210b86212c6378c231102295a00fc03f052e18e4277861b0aaa23c402e8389003e039c22984cd15aa099a00fc555091e00fc14b863909de186c01e838900ba123430b83f10076099c0c98171000e18a400f8c6c80770a5c02e8555007623d40c981150e4900ee3b5803b02e1039e14b84d1143e1c94462819318b6001c529403f80ba155401f88a90c72039c661846509de186c3fd87ef19761e3432d80f481cf18e4425803f0aaa22a4163847301cd0b1e3f48639058e0c06425849505bf186c41642c78c72212c41087ab03d32c643fe403f8c72212c247812f03d2125401f819f054610f402188210f561fa434c8a50807f123c09781e9092a067c151855500ba24845068b4500c201a40058b410072242c47a882d0c36133401f41e9825e0b7c0f4846f08e610943f487c112261eac405886d131a04b400780ab0d0e219c4ae835f04a107a6097846508de1554247863900ba07a4004891f063e0b1c22041e9950a2de409f81e303d2289c48f42df825e11bc232805d0aaa183416f824903ce1dac5bc800915090b7e097860d049e18e4163c0431096125412ec473084a20b430d87e9122608863d586990ff904be31c80d18aaa03445d0801300ba04bc277884b10361eac416812d082a07ec35286210ffa081e30c80cc83f7206c3c3878b0e0e1cb421584e1194a0fec4ce412f8aaa03445d0861b025e212c3fe87e913da1eaa097c5550c3601740688ba10ff6212c07a86d9058e22ec30b859281eb127c40b879a81a3208407a861b14e618e409784ef01a2155402e884b10361f043d58cd91232329458b8a170e06197455b4135902227fc40a412f81ea186c31c84ef01a229cc41089c30fd103d631c805d15b203d466c87ab164e20dc42587e90ffa127c5db822d09ea1b6207ac05d0c72212c40d849f01a732943fe8c1f11ca1a92068c2070a0e2032066ca5d1095024e579842f10120ccc41a408b8666191202ec05d02ca29d42d985890aaa24ec1518297111203d430685e901162b740348a0c811703d404580690879022e286832710961fa440d882115b21eac1c989f680bb155402e8007026a024c478829719ba022c5418bc5167e0dd418f8373032a11dc00b8509005604bc476408b80ba17a4045409380ba03341ba805d019a0c7c2aa85090bd22f140ba85890c720d4c09a84f3046e144c049819f0546034c30d80d0819b15545f085110199024e2aa805d03f604d423b800713a2142447685e900c62f140cb80250142024a103c507146d07ee19f836913a2033209ac05d0aaa2d5c1b28345004214243c280690c1a03a622081eb049903564cc879c81a7212c41687e91036208456c87ab093629042c140d197de1fa44108ad90f562b5c12e40cd923a2f82049c2a319b2335c67d405d8c72024c2aa800b0e1e2d5c02e8027004a034400e80c9026a016408a81170122065c29185250ba217a463e8379039e142412383910c3a067c066826b05bd034602e8025004e18e4049855500161c3c5ab88ed004214241a483d106f22adc29281971206035430e405d812615543878b57013e034402e88ed004214241a48c3f144e00a411040d18a460fdc5ff409f97c2174c682405d8aaa002c02e801d0c72024c387851f01a60a5c1518197013e00a41018041019e03441da861d0b56161a069c51f00ba007431c870f0aaa2d5c588824d05ba03a45e6804101a61d44488809f040e2f9a069c379168600a41f8848d044218742d58a2681271554005890b01a6024c1f9802b11b62eb41b781fd0406320c2d988ed0b5616d402e862903f6183422a824d01d201020fdc55500ba2d3c5d0819f04d607ec3728457048e187436482df891e0b7a17fc2c70c4d))))) (q (q (q (ReplayFast.packedGroup 6 0x19411f84d784e21eaa255c46f15e1109e4258b93084e293c23280b114e6264a213c7ab0ffa0a6c5db87e8882731343074407815602b4017805683730fdc2928a85187e321201bc81b00da20b4248883d037220845398037165a262438988370e52158454c8846806f17f44058475006d06e614e8a93173a23ac0dc42e9845a17ec53840b988e60a8c03380b885930ddc1fa871a81e3206c239801b01e21f52158c48f0d36299a111c7c10c2a1ff43d581af0c2607f610c812d105a29cc26e87270e621bec32d84070e5e0ac45f141af8faa176c0d7880b0022156c66c846906de004c1748520835f1f54212837d081206bc1518ba10aba153c00b8837194a0b2443b893d0c22210a0d7c40906fa00543d589e90e521cac38386a30dde27640d7883710e619da0d7c7d50bb6153c0d787c11a120a840b585bf038207f411141af8432152442c8589035d0c0e03682a993a606ce248882c802315cc0d9881b08de183c00887d50366206c5f487e904da18e40228821054a1eac03c8516836710942138613084a087456c801114e612aa008c01119ce206a008c2a1043a0aa4150821d1042104c2128639108e18542b9830300da20f441684910efe1eac0d9812d1492137441b87290a561c1c008842a8957109426b806d0efe20b424884250955135e2128767060619fc4eb43038ece087430a81b3004e33642b988dd17f606345b7811502ce0c0c58a820b19a2149a008c3330c72211c27184251016109c3838415085a0cbc00886730066192c11983358c2a1ff2008c707082a10942168043066a0c9c38989f508f60874410844706a6004423a87ab0956093c02681471406198a008c573198e0e8c0088c9289ab124443944d18e521c9c38388bb01262e0c57e44cd843a0052168c82d108e1eac20a828115160b4445587e90e4e0a6c4f4821d101512ae416841513ad0e3e2758225071d12263e8879313d21f1a22fc9e9108d114e258806c88a320f43f487c1142a1ff20ccc29716a2009408a81990e49112e2768a9e883b2ecc0128cbc83bf0d2c2b5415b82b6077c5de441988ba0abc22c440f8a1614240b688c687e715441f7c3f507e50f4e310884a87a3184431e43c9994a307a1dbc18d0ab2135a1dac4250c3e0b7c60f87070f0e26fa1b6c36d14c10d3e41a85410f7d00de30886771042212415186390c5e18c44238b55049a206c1a780368113242c22c845b0112023447a8c06875316cc47c43a5827e065a1cecbd7191904ce0088aa3011e2644086813283bb1c8c0ee818d10a221fc08a82668733150c2ff43938812125432943918a92195c3788985114a0e2a1bcc6150c22339c28983738d8e211a1afc29704990d3e610877f106e202c2048932869311941b7855b13de0d0e53683d2835f06bc2558ab883732e84236810b173a023c0dc839908bd077e0ef81ba867f124420a88ae835b2b0c2fa81ac866f12fc4e140d181a20c8e150802686370a9447d860e85ff10fc1eb8a0c85d30f4c1f783a485bf206c24f884a858f023404488f500150abe22b811707e5098e0138297025d097619985470812235449e423988ca0a8c05e806714f5042e15189ad1526042c66b4221950608261048524840f2b44571808d180107ee12f86cf0d6e0bac4a282c1044e051c15a823f038607a6021814518a107764288375031a154c1fb8723178e002c5158a63124506ce3f488210f56112c3fe41ab93362d2456541718536293a00cc60105a622f2000c8bb1156105457e86210856077407183c90cbe193c00c867b0dce1d340d5800100a608e40b884e70e2d0006000803309ea0cda0d5c8ab082a10ac1e486fb06660ca42d4817100a600cc01887170af212220b8c8ab08560f2420c881d0c8504d6506843f069a12ea087c49509221f9c02287da81cf28bc4de40d7843214cc204800f025a1384394872b0d461bbc4ec8985071a14542f2409b95060dd44a4854f15ba04fc0d98cde803f187c01382a305420a5c3d587e9003e111401e82af098900f63f487fd045a026a00fc03d01ce12f430f802705420a5c135801f00ba034441b87c1104204b44f7888b101601c400780ab01ae1a22073c01f00ba00f441b812d09ba1c9c06bc8bb0d4a035a01ec02705461eaa013c01f00ba15540cf8639004e043c09a803d14e6212c5d08469002a206c41687ab0ffa105409681fb0d4900f602e801f033e18e40138135007a11a440d8617019a210c41b884b101632943fe82ff09ca1e1c4fa87070a02328c4f540d3838e0ad201ec027103604d431c884b00ba007c013803d19b2034a01ec6391096007c0cf8027026a11dc41087fd0d4a22ec3c386c30e0e155400f8639004e043c09a84bd162e25e43d587fd064e010c096895d0fd2039c127803d049a138417481e7179a0fec1c4848d073a335430b83b6826b043c0138639033e007c02e861b14e611142348619019a212c310878713ea1c1c09a8913194a0c6a09ac80f1002208c41389eb0666139402189710a01043e02e8639004e155400f810f02e220644068ba10f3604b426e872711761a9409a86190fd905c62aa805d003e067c31c8027021e212c4108ba108d21eac652812d09ba1ca43938707117610ac352841514a1043e31c884b021e3364222805d0c72009c00f881b194a034c4bd87070f0e081c310410f803e) (ReplayFast.packedGroup 6 0x105427589d90e821d241c385910bb20d6c32f86f7155e04f41d8418f825a10244f488d90e521cac3458387070602b2080c5691986011431c810500da1c3c421810f020206fc0c782d10f3d06fe3e88b390f961f1c24884090a661224215872b064e276451f418f825a2a2c02782811052200421785c5081214cc19385090b1217743ab868b0e7e02b41c189aa820322ac393870d0d221c244ec85691986011431c810500da1c3c421810f031e20a43cf88010f9617144af812d081214cc4f485e509be10141c384a107ca040459b418f8c7204142b48cc30e1e22ac393849105a21222087c7a3104a20ec4098431100a079424882b480830114082806d0ad2330c02084810c22043c4128813042e1f32087c10500821204022806d0ad2330c3f4881b105a1eac1db88430faa12441c74041820a20f40208611053608740b88175008a18e4082806d0ad2330c2228913105a1eac405884710861244299845f11a21762020c5690082330c31c829b043a00540df8bb303fe063c5e3800a8083011431c810500da15a46618481083a0844005801100821f8c3ef87950f861f640878a8b056b1c144f44211808a15a40af8011110d01062b48cc3020a120428d8615083a011431c806d005a004430888430082051c44340418fae010441487a7067e1f42020c7d7098e1b6c02086b50d7a1c2c25582ed0fc2084427583c10ce101063eb82b5132e0102263c7070d7212ac15a82ed1286010602087c6890315a46618ccf0542133220ec04510350b46022806d042f1244022863905a107963d18825181a1f32082c6150ad2330c0228639020a2a0c4288397002a079424041058c7201142b48cc306de0dd4443814702d6131c1bb89db002a1074135829b042d01063eb89970f8a1f0c1768409025a1f2c248804109c2130c03a81050e610ad63ca879316c21e5a020c4090fae04b44cb83c10f8a1f0c3e587cf0922138402087290e4e1cc416182c50e0e1bec32d842b061a2954198847f166e130424142178ffa139c26b42118d6e1b641608aa90d7a1c2c35a86cd0d72163c3fc8bed06160ad43cf83f70f4a084410b812b0392124438f84c115c1139e56b8cb489af1f243f682c10fea235c50344c786de01142b48375110e05ac661818d0903184c24044ab8fe21fb43cb8a8b0f8912063f4851b098d11fe1d68bdc85d30bb41744431904a10544094427900210543ff43f78f3610543cf41b788b211740db8117179610fa1f4c821083620b21e2c7fd12961eaa1e0c7cb082a1f22113c7fd044e1f521dbc43110350e5e234855b06de21841fc8418817f22ec37d8625090a0afc05f82bc86871c9459d889484130824290432b8cb227a2020c12d04ee0102141ca990eb207420f2c2a102d634240e081e502d629e2130c34308b107ee0048b4683d305ac68482890c6a31fa0ecca73188d018e0318295049907462a48a908387281412541458b562a22088c55d198501061e089e8803315641db818d05061f54195826b0536006413480711092149429183531802025c41080411306106c5284041904220dc42184e5044e0b040208111083619da088c6f90d2d01060ec884880330064141832b0536212414c826b106e1f541db884309ca06342ac82eb04c2149429183f70316236c2e18a2502221ff411382c103f6070c0f48945047e29640a3804310363144020814503a2056c00a8397072a302a0f4c3531086139435d86b50d721d243668787056e0ad44aa81c9038a071c4258677151e108423f848107d203041e2857e83870b0411382eb0ce619c436886b5056a251411f81c3028e07a20fdc26b03f50cae0c6855919b50a0e0c685590379076642580cd0f0500660c68559003206f61498baf17f500662ac818d0a4a0dd41b4880b063e0edc41b87d5003215640c68523180220dc2928369037a0bf43fe87d510160edc31c829b0c1e212c06685ed153624bc3c3801508e6167a0dec7d50ab20634292837506d2202c18f83b71996006642485431042210c27282830032181442587710ede1adc30a87fd044e321c1608ad9083608fc4168043150d05ce2b782810bb6028c0ce84250c722fa414d884b10160054307891305a604b40de883703b220f41ae852f02e60cac36d87290f0e2434187857b173e18ac0f9866b0d5a2e32195c52f15d107661db892f108608344aa8b09061d06f631c84250ade0a6c307891308ca028c5f48015050206f4096884b05a62fa4405832b094a128c0ec432b8c4a1e1c3c586b90e5a13742138a7283b304b442582d314ce109c35e86b70d721cb436c87870af6243418781f30c361ff45548b950cd6076432f41738c72212c25284a314ce04b416984250ade0a6c307891308ca2fa440582810bb605cc19584270d761adc3a086d9061e08340df892f02ea20f405d84eb1915109e0a3889314310cae14d856f037b07042f8850a82e704b4169829b106e05cc34981c1037a20f4106817506ba0c3c64e88e282e704b4169819d046e051c19586db121a0bac0c2817303a62e2a078c5ab0c7d017e3fe8b530ffa10940b887e9084e1424285834d068a051c0b4815f0042002c02f843d091e12e4425885701e2135a213c1710fd212ac40587fd044e13cc2bb8589196616ac2d7884b108e0b345ca87870f161e3435c872d0cb6109c258843d0086)) (q (ReplayFast.packedGroup 6 0x101a049c2190126109c145832b1002200c5ed87870f121e344fa89d90cb62d9c42c8be30e5e1dd40a38153057e29ac4b682f50809109e3d0879f0f322f6c2048a350941024e10c8017054602f45d587870f1227d438389d910b225a463b88011006109c5b38147129a024a05ec2a301790fe642383f5995220f21f9c8471086156c2e2883c8013153c00443d58a9e14221afc04306bd0e5e22f880a86bf0afc1af43118696159c23783d485130a5c47883110ae905b651082e3144205b41288273944205b425c82890872143a0c3c4c109260ff426d408d86de1f544a48551072e149410481750286023413989ef08c201c43728099022a00341f98a19030d0fce61c86c30ee22e245dd87e484e702342a885250412050c4958949072e0fd41f98ad3067e10640898463001a09cc0c3c8ab095622ec15e8615057e212c2778624811b2b4423589490aa2023422c83f91805056e0c3815a827b212c41b813d108d14065e58ca106a210fa09ec13d0f810e7e339874b0eae0c9c1cf85e089f71574470444f8e6a22ec27d8621064e113a240c78713ea1ae424085008a3b11cc14e860f0fe615bc00b80bd0faa297441b8473053a183c294887b0f81146e40187b110f61f1a28cc295122d145e5b286248a2b119414e829703051446232860f11e20a740c1406b8ade0bb451c806a8a0f33e4417449b852e009a000c49b00010fbe1ba8377012e23d404a42c788ba116404683ee84fb0dd41bb82c6817b019c23980bd13b9023e116827d011d10062db82f8806b00d420044f5853a1d9a273c7271331135e4f4839187221caa266c8e9018f051c063436788e60d9a263ccd90141131629f8ab88943152442c449d827e05ba1c8c28b001e195c1c88a8d11f901be236806e87d7159c2dd43d5874e0e8c1f583d50b75122624a84bf13822cb2240c9a50489029625f849b014a2f6a026c28b0e0e1a8c56d8a77085a2cac0268662889b11cc3074429829e10a43a2426188d22324009855b06de0982218c543073221f44194001915600045794133853211ac09944298bea17e421440658b5e103a02dc065051214241a6834500b6008217bc46315e1034e116864b0c8e19bc17b80d280b7058c02d40c98192313a131c51d085901be08c806e826313143fe412f84da04c206dc323025d018619182628017018400540cf819e002a064c0c90015025604a800a80b7016c005402d805a002a002c00501b502660028098813b001404e40d78516035a20fc4910a31107641584bf103d0cde20d833680bf186402f44058f5e29fc3ec43f784320f0651a8968849f04b43d440f18b5a03c209dc77d030a002a02fc05f0fa9042e21c860917ad023e2a28abe80df023c14e801718ea042c037410980ca12c421e40b9808633ba050c0670546005c05e80a1047225cc1a689170276093a050c0b9054611cc4d981090b42305405043b180ce314a1c7c08f048106c613a81b0870f11d4209436793aa0d2c3198a7d05110d6e11281550e650d0e169822511d106c616982251371002600483750441046614e846d1546214c08c877d06850466236885306ee2a8c08c81b08687301c22b8a2a867f046446d425d8ab60972199c4910666151c49a4313808a18fa188c60f0c26068a173cced187506b64058843107a13ac03684250c26212c4278015035a20dc2978311186612a448982e719da19d2188c80b107a01b44278015035a20dc297884309d61fa4309884b0f820b9c5bd8720835b01b442787ab084a20f43f48613199e1f0457f81ad0ac2244c30742e780da213c00a87ab1016109441e87e91952211c1738561199e183c3e081ad12250b9e036884f0f561fa413b883d0c26212c048825b8c36296a12cc12d0f820a2c309884b108620dc036829716f61a2405d880b001e02b40218c7b03130c9c61440bb88de104a048c513106e20e40368613186615bc12c846508e611bc410880b002a14bc421884b0f560b9c150825b0fd206245bd873d012202ea12dc613019a212c289883900da096c54d8a1885cf144c0368c330c26096423784651042202c23987ab10960d743ea82d102e60a0416987870fd20b9c35c86c50e260bd433488c084b3184c0ce883719520c4413582a505420a6c42587d51086033416887ab0fd217342e5878d025a0894169865b04b22434187815705ea28c410d43118c1630ca12dc27700f2210c2e585cd0f0e1b143898ce7089a202c339887504b60d5420f885e812305d41a188950e4a02444f942ed88ca12a2173c7d510960b4c50042d18faa033443142b588e60a94573425d872e237a12cc86305a626bc4db424980da0c8c31f42178f8229fc40542118cfe06ba0ffc81b1086211c3d5880b106e09743e041e786ea14820f2c0f303ce092417341bf89be26ec4bf41b38a9208642c583130629063e423884b101627e441b413d84fe219416987630f0d043e3d5825911ca24fa082c10519e21e4a082c28105161eb2080c8450f5227a440440418366206a003c5691986010400386110201001e0048007043a11a41b3829b08b2117408b86228203011440d8639008a15a4661810500da0104387810f0622210c08085f907ee10541e084271052013c20485330b8a04b4140818f093a128409e868d0d761cac4af899709be01c40a384bd156a143209ec5c50a66) (q (ReplayFast.packedGroup 6 0x24164805b193202bc21e863302c6288202dc4651116134c086805b016d02163f487c1105a208453980850faa304441b808b0ed20d9c153408b8faa089441087c104ea086440581b90a922a4414181750eae125c24986a30d8a1c4c0d4807d059605240a8807a810b185426383c4806f210c01b809301c2015e212808500ae004407f88371086211c2c5883d0f8214d400180df0fba022a07fc05700221f04042842500820edc42380ff01be2e9c3d581fd066903fe008842508d2037c4788ba70faa1eac4eb893f097a1c3434884f712bd037e30a837280af210c042883d09d610944238003101632e41548533000e1f0402b873b0fd102162128041076e210c423800302f220dc042880b01be001c09087c109ae1eaa06fc409084a01041db882d104229cc54c87290e4e1cac38387130df627641d08979090612141938331075a037c1ea858912d6178c1c08b3701fe1122090c80b02221f040e887570e0e18b4215832707a90216423842500820044090808482f305e440580110f8204840a9cc110fa90486008823719b2088a070c84716c6212a049c843108e2d8c6624037884a00dc049861300da156c61a4093908600dc41b84e5108e162c2128003105a0edc5d5884b01c21f0404983330fd2202c2ad883d116e0cd2070c425006e15742b98cb881271094416883709ca211c2c585290f820ccc405855b107a3304045c7d50c2a1ff414b87c100820edc41684e5108e162c51687570ea627d41f184fd097a29cc0a38b9a806f14a4212854f0ad2159c41e806d076e076401b856300af010440587c1108e01bc02b40378a9e159c0368041076e202c2b487c1143a20f442188470c2a1ff445b87e9006e015e06b87aa8007022c41080fb198a000c070808b07f2211c4258a73002213d43d58057103601044a0822280af0fe407080110f8213d4423801310861da414b87d5062220dc3b283348007022c1f4800300ae038404583f9108e210c3f48a73002220dc3e084e50b1615041ad87d519b218541e2405781c20fe44238093103601040088057046e021630a8c4280af004411180318ea21f52001c5c307f2022c070837d10821f9c415841d00ae13cc5418353012620642778447010a1c4445586fb12f6121424183bf00620ebc2be8003045e2822049c46f1825015e42388410b8e1724045841d1056024c1fc80e10f1e33fc09087e700ae08dc11282ad0e2e1dfc3888bb080af1da4135846f084a20d43e98cd919ce2d243d4824f0f7e0d3c5678337037e08643888719092e124c1fd87350d221b2c32d8057074e0c3c0ed8502824320ac3f3881909de04843e98cd9066e1ea2090c7e7046e21c4156877f0f51015e03c82770cc6197c33c866b0ee604841188057165d040e145800f0a9204b4204868f0de61cb40568ab913d2010c4ab40e181160fe442380931016208420480e103221f040a981e70f5604b431f8613105a29cc08184df072220da0f3c29d0899054e423880b03221f042a4801701c2022c410840910860fe404985c30fd2054c3d580bd0faa18fc0d98613106e0fa45398a8303720d4c4968715088d054e13a88470a9208640458821081204b4007807902a602ac309868d109627642c6896883230384405808b108e10241fc85c3056a1eac09684fb0fd230cc0a9c82107d229cc0df40e19016022c410884708120fe42e1881b0c7e184c4168a7300822a644998729106e1c4c5878a828137208464f87e881170fe442380930b86026c45c808b1292241431f8613000e20b440d880b0f561f0424884d68117024c04d860f07f2170c5858c3308da211c42187ab106e022c04983f9013622e4423881b042230d204dc63f0136210c13583f9108e024c2e188df03220a5c15087ab1016054c48d883701c207fa0c8c5c301260fe404d88df0c26210c13588470faa1eac0a988370117162c272880b040a06cc3e0831310360edc027808a82a7001c4a48a830f82148c405835302ea15240078409071a22744c2409b90860fe404985c303ce211c08c8b0b054a0a8c31f86130faa202c3e081b3106e2a0c29183770136054c01283a50eb5054e269802b1116064464c41018a9208542d189688127210c42383f50a9e20dc272858b0ab6202c2ae87c1002e024c309882d0a521024199881b02021eac0818821042e08641958757091e2aca081c4bf0205040605e81008207211c27c87c081c3202c2c587c101c204060d987d481c3119440584090f82005c11c87ab036e003c1a9838d0dde1d5c10b40939866024a05cc4bf01c22c12049c3f90a9e1e3c2ae83f30a52024c41f88411062201c3de882707ee2f6a049c3f90a9e1e3c2ae83f30a52211c04981010f7e1edc3d887b90f5a125451d84e5170e1cdc3c4878b0f660c9c4ec872d13d22a643c887b502322bb405c840482030404081851b092a208c0d987ca820308640808103906a20240d987d28203146c1e089c681270fe42a783f30aba14a42e4801701261efc3db87b10f7212542728b8717b61ecc3c580bd0e5a27a43c840938f1e005c049882b106a33fc40483330812128440c87570eba1d7c05e86a30dde1cb432d81f50f5223f40808be302a6125c2498103181d024e11b801701260ce424a84a50946127c05e880110461e7c20484a1051604b400787570eaa1a2c45d88b10dd2) (ReplayFast.packedGroup 6 0x1c404b84bd025a0a2c05586890d1a1a2c45d86b70de21ca40548639109602cc03f84dd107a123c05884a50a762d14506832700862c940c4856111e21f54169824517a62af2059c6391096027c24d8555156e0b42054c8f7108d026e3e0880b0f56003c1a9809b064e02a441e82410a7601c41c586f50d2202ae096828b015502a602c809b064e0d4c23287c10f560ddc0548639093615543ea83ef025a116c25e884b067e09a40ca8ad3016226c2054c80b001e211c00185490c2e0e2c30886f1016202a204dc35308ca1f0440587ab001e2d143c2809b018e211c0018617105a18444258549097602cc1ed83d5106d031e232843f00862d1424780590f82202c3d5800f0c72126c42581050faa04b40568bf71271026e232843f00862d1424780590f82202c3d5800f107a144428a81830a76026c41b85750c72212c096828b015a1a2445d8b7b0d4a210c05cc6190ff9026e232851510161f0441e853b0a222d142478785087e0d4c007856104e62fc442380030512212c010840901e220b41de838d0a1e1bc437781650e561d5c0cc8b5113261384080845709861304094864906e207bc42d405988ca1eac40587c10fd209ec02c809b06a6031c41e817d01721e1407385610821039e3e0883d0a76003c4238003081203c41c6850f0dea051c35440b9818e026c05c837b1419031e02c8465018e03865c08002818f2c4402e82a6817301641a6834501360d4c3e087ab0fd209ec2328aef017218e462b884b0c1e0a9c02e801b107a096c09a40b9891e0c9c40587ab001e211c2a4838b0de202a6395839681370164232880b0f561f0438d845d097a045c5e58a0d087e123c193809b108e152420484c48137119422e871b022e2f2c21f834d141a32843e087ab0fd209ec31c8c57013e212c307883d054e296c00d82dd021604d202cc46500b2026c38d845d022e2f2c17f409b80b21f0448c88370f561fa413d84651016003c1a980a901362d1421f84b7095a010c425882d0166211c09681b1015a1f54346801f191d02ce20489f117b5026e1a9880b0f560c9c1eb838b141a1bd4021809a81530d4c40587ab091e2d14506832700860e2c37a809b8d2223ba02cc09b00b2123c18c8b448137119438d845d022e140202cc7c112321eac3f4827b08ca202c007835300b2211c204838d0dd61bd437888910d221cac4a9837506a210fc02180a900e22da422d405986a61f0448c8059054e11940cf88b9063a060a02cc639109620dc3e087ab0fd209ec00f883d12a6296c39e88bb00b1017e41b854f00bd016e3f48821132a20843f4807906ba05f42c183070e3217dc365809a806300c431c826d05a6016c43781450696051c16f88e880b70b4c13686390ace210c02b82df0c4a23a43c381470e0e19cc275850b0a1a20f42f483271292307a02bc057091e2c0202bc2d304da133201bcb0d062e120a001c847108600dc3c389f5008a1f5431f86130006202c00887c1062a20dc2b38056800700dc423805b0f8215243c489d900062a4202dc0b30c7e00dc3c389f51086211c41b893d00b502ce31f86130ad2015a052c7f70fd1011601b878913b2210c4238003008a1f0405288370b16150405940a5808a1f0401b878913b2211c00180a503a2202a059c97d108d02962b38c330165011661980450ad202ca022c2a1006e1e1c4fa8843108e000c41b8c330b1620b4052821d1016081449e881b008a0e4c42540a5986620b44218037108e20dc3c3873f014a1574059c0fb1096015e02b805a814b208441e89e11016339c008877f1036212c05287aa812728f41204037806e18fc02dc81b1086211c001861300b620f42758093016602e43e040b3908620f42758613108e000c29a80b310420fa453980c713ca202a063c84300060df4423853509d60864070883713be031c34f40e188e603fa059c473107a13ac42380e101ce02cc41b80ff8b161f7431b87d48167159c1a588b901662bb2073c847017a03fa070c83d0a6a0674239880b002e1cec3f480df871e2a944d6878512a1024e421805b107a13ac309881b108e000c3d580b90f82037c40d805b107a000c4238613108613ac3d580b90f82024c07089130026039c07fc7d50622334a073c83d108e1f0429a884300061854363828b025a23c42b388370b16177c3f58757057e27d4446896c81c3000c4238613108613ac3d580b900261f0441680e7097e106c405846f01c21f5430a87fd00061eac4238535108613ac4f18353078a0a2c09688f10ace20dc2c585df0fd60e7c3aa82b31929038642387c10a6a210c0018311106e162c634899e81730044022880b10420fa45398b5c81270864423405b80b6206a042c07700e6217202dc84700b6156c40584090a9e20dc2ae80170f8214a4309882d1086000c54881b30eaa1d743ea87470e5a185405e888515921ff43d581c5038e0eb407080b91041016e3098843108e000c04283e9062622e43e0809300b50216423808500220c4c15a880b002a208453987ab081204b40df87e9053613ec497820119e5021642387c1010a024e0f387ab0126202c2378c1311e2054c41b40e1908e0d2406fc80b01271524548808b82061d72042c7c1108e021445c805b80b618545d08b4915ae1eac1a48be31016040c36f405b917211943e087d5054e304412e8837002e)))) (q (q (ReplayFast.packedGroup 6 0x1343c389590075014623482a300a2104c31b8615076e017a01ec7c100921fa413a883d02fa20dc2718009007a01441f4805b0c2a017e17487fc80b70a8c1c34051854601b41ce806711fe245a01ec049007201b4028861b007901460048049107a18e41bc40398f5620843f48a7307d200e41e286151095012641b883d09c6002414b80490136212c05d841310362b64036804108ea0fb453984e70f55012614b800908d2026c209400980a21f5402487ab1016002441087c1025a026c425805b00be20f4244882d00da006c30b80450ac223b4207405f80ba153c42380030106006c032405b8136212c02887d500921eac00487c1106e2464037805b003e211c2ce805e80b7002402887d501361f0448c884b00921eac096880b104220f4244805b105a185c12c406f90962084405881b15b20f2416f8703031e240403080ae80a31f0440580490f56003c004828500a2206c56c804f025a098c020861305bd014602487ab10160024410807b000618e4425806f14ba0142037c07b000618e402487ab10160024410807700de1624028c84b0f820a1411b800f025a0b4c43187870f161e34345872d0cb615ec602872f03e60034028407780f6000c31c884b10861f0402487ab050a202c007800910421a84353865711761a3c39686dd025a0b4c43180ab05b615ec602872f0b32166c03b81f30cc101be03d80030ac218e442588430f8201243d58285046e202c0078009104201bc3c687430dea01f441e83d5037229d4193834502ea04fc0a382bb02de069c0e981e3144e027c16d80f910c6083c5d1407d80061584421800f104214ec1ae89a9071a0e2c2e183fb064e17cc507820d18b901be03d80030c72212c3e080490f560a1411b880b001e002441086910d7e196c09682d300fa301439781f300de20f429d800d0d560142037c285025a3014169872f03e608dc00783d500de0c9c0d282bb1126014203ec6eb11221bb435f807b0006158431c884b0f8201243d58285046e002403e83d5037229d41a2813f028e07840b7889303c61ff4513809f0442186c52882fd14e60fa405880be80fb196c34880030c72212c42182370f82202c02487ab001e0024410883d0a7626a40bd800d0b96014203dc237005d01be2a781b90a1605d45b9405f90161f04045821680a30b4c055890d00ee01e417d4049901601243f4809308e602843ea805f0c72212c621806f09e608f43c382d300a101be02487e9012602843ea87c104de002402f86391886212c1128473101620dc2b082d300de210c03d850b0c36051c05888e880f71fa4112826f10421624476886301ba04243c3878b105a29cc1f486b90d8a1c4c052872d05960b3c03e84f1153a01ea037c09300920284017405f8092024c05087d50006017c30c806e80bf000c024809301421f54239805f09e602f6308813c8127028c0708009101618e4000855500c2212c16f8092815302a440d40af907a01b426540a9860620f2024c0a300920384004880b0c72212c16f80010aaa126c049c7d505a627143ea800910161c1c2cf8c1f064e24b40dc40018c72212c2ed881b104220f4036882d165a00043884049802e079c05e80e10c721584425851d005f18646214009802e00bc23680091036012408c80de80930124044c09b109501be3fe82c10b01012600b802f0012206c11c8c430092187c3f48017005e002440d82390faa11b4405806f0a9e18fc164861b083202c4044827d19de134c021810d016d01be169861f0fd211b441b813d047a1e1c028c955007501263f48017005e002440d82390f8220f40be87d504de1114024848f05622d1450680af048101261128cef1272010c3c38aed0d8a024a004c02f10161f04212809b10960b7c02484f300de1fa4054861b076e002441e80510faa068c5d0405184ea33bc49c82d3044a23a402887870292054438386b90ce6129c27681588013026c21287c1005e01bc3f4827500920b7c425854f00122e8444380b38faa051c1a140a98f8200bc212806f0fd209d404d804905be212c3fe86a50f0e1b14228854f00122e844438c090fa901263e08919106e109404d82df1096202c0178049107a01b4271882d076e273c43987d50e0e0a8c3c38625057e239a024c7c11232109404d82df194a285c41b884b101600bc08c87e90c2e20b41db8873031e1c2438380d110ee1e1c3ea83c705b209bc024409b8c7201663088002808f1ff416688ac805f016440d880b0f5611143e0809b0c72212c16f804704aa02a441b8919194a01fc01740a98c720b7c3e0828b025a206c405800f0ac201fc34480ab015a01c402787d509360a5c0fd8b50808f01643e0809b0c720b7c42587ab051604b440d880b001e1fa42d38061107a01b441683b714b6098c0238619108613ac0548329066202cc45d81f715fa08bc16a80f681671c9c39e89e706fe2f22054c4eb0a76003c2158caf0e061c34455822f11221a443938bc90302048c1ab409b8f56202c42380030c22020e10c854910960b7c06b832b107a167441b854f09ad00be145812d001e1a2435086d90dda1c9c09380ab015a048c1c58ab909ba00bc04183e508061a0434286490cca2cac0fc821280ff18e4425881b115622ec59186a50faa1ff430d882d15fa0d7c57940598f82202c3d5800f08ca016404d845d0e36) (ReplayFast.packedGroup 6 0x24000846f08e60a84212891310161eac096883d091220b43f481ad163202e2000c00910360004234847500222b643d582df021e1f54003806d007229cc31f899900fe1c9a003c0610c7d000640d8009007e1f5401d82a10e521c9c38388bb000211dc003884b05be1a9431287fd057e186c610882d076e1342003c81b0012001c652867f0c72211c40d81af085601b41db4001807e00ec39487130e0e00243ea82a11016206c051846d1042000402280af0c7e01041d081e9194900fe01f87870136212c16f8938807f202c004859f007e022201dc80b0faa00ec027804d0f55013e00480a308da00044238739015100ee3ea880b0076028c2368821008a20b40208a99108e00060308000808b01b40308b81008900ee3ea880b103600243d58015007601b412480610cfe0e5a01dc0090faa0a8440d882d076e010422f86390ade018441e819b106e21cc29784e30e0e239c3c3803a809b1f5440d80090e7220f4036882d076e010422f8639009a0afc00f87870e0e21cc43c8b5f106d013600487d5054231c46108836809320f43d587e9084a11bc489880b00921b5c0968947026101261ae807904e2219c4808b890b060d545348363082d011e58c8130807f187c2b4881b05be00fc3f48225008e2084169893904da1e1c474870707cd011e3f4881b046e15a466185a6807f187c16f881b007e15a414d8047120a077403683b7021d011e14d880b0ad211dc051863f0712000201fc61f08de11a423a881b05be2b640874027973a2c4c54940039866009c3f480090006123c31c884b007e206c03680db0c361a743ea87fd008e11d42368ca50769011e3ea86391096186c113881b0f56013c1388046807f18e442580270012123c01f804904d60a9415087ab0faa04b4169861b15ae145a024c00908de182a01fc0270012000c035882117ae18e442587e9091e11ec02482a5007d0126004821f0c72212c2b7844d0f56005413b8cfd01660702013c00900060a6c619856f003201b45eb81e717d21eac00a817319fa1f52001c48f004e0124309884b18d60134004817100a2000c07888970a1210cc02d40518c361ff4004829b109632dc3ea8c6710ae01443c38147198611343838adf183d01463d58009046e05cc5ac404d804e184c42486030ee222ec644404998d63314026804900a2015c036800317ae03c40b48af480af187c31d40518c3e002431d404d809220f43f48027091e0144424804d0faa2d5c5eb881b0c061dc43bb88ab1176195c4fe88f915ea14243e08147064e14e40be81a9117e10ac2fc830510d50146004805700d9013611b861f0092009c24782d3009a01b40288848809b012441e87e917ae12c420080571112202c00487c1028e212429d8a2280931fa4013848f009a2124309804900a31f544e4884a809b00242b484b5109601343ea82d3044a009c247805100ae206c34e85a711d211d402d8147110e17a4286831f0a41015e5eb84b11a0d0146004856900ad01360048569096a017431f40499092009c247884b0c7615345ab8bd70c061dc445588bb13fa2bd42848d0902ca0c9c60f892104120dbc4934027804e1f54026804901e20144424800311da114c2f484fb04da1fa2024c0270faa01342478af502d212cc5eb884b00b60124424405b90362bd40b4815f028e1f54036866d0c360c9c3fe8227059a319c3c387070d72307c12181110f5501460138c64809b00243e082871091009e1358027009a05ac0048c2a809b0134129402784d6014442480090ad21b0421a806d004e015e25a863e80a317f4615404d83d62bd2024c23718c900f64f7889f022e026201dc2bf003d00de0b68a428063130c20f402f89d208cc338401f8162315200dcbc10191002600480030c2218fc004c009003e159c01787d5006211bc1a5876100362d2447683a7141e103450240318012007c01787d500ba18e416f806d00622e9c14b87ab133604b4539807f131500c600f802f0faa00243a88009003e00bc3ea805d00da0edc416863905be206c2ed856706fa1eac01c803108560c9c0d585ef0a1100c640d812d109622ac38387270f0e137427082d70c4a0f4c26082d50796072a017c639109608dc00f800906fa0b4c01782df12721e1c19087ab174e277c112803115b20edc046806c805f18e4425802f0fd2089402b402f8ec20d2c237856717d60e9c2f783ea803f1f0441b801f0faa00dc41e8531007618e4017884b106e033443d403b803e1f5405e8002806f1f0441b801f0faa0554004837d0a2609fc070863910960b4c01d881b05be06c4474893918861fa42fc822b04521e1c3c0861b021e1c4c371882d0232208453980368077007c3ea80e10c72212c16987c104fe002441b815508de00ec42180cd05a21394240403b805e007e004803b007a33641308639003e212a01ec03b007a126c070403d801200ec66c8039007a011400f8cc4807b002466c8617007100ee41b883d09c600243e080490fd205f413a803d00a21eac01d845114b62b5c362884b0db618e45f18846807700ec0048837107a138c02487e90f8205f413a803d00a2004c29886150c320c044258469106e138c0228a5d142e15b422783270e7a21541d1403b801220dc41e84e300921fa43e0817d04ea00f402887ab0a62206c03683b700820ba43fe86151096)) (q (ReplayFast.packedGroup 6 0x18540498327006e258403a81470082181c3b88735106e13fc4214037811610f43f487ab1042340c3fe4011801e005c01b8011009e1fa44058843107a20843e0853718c1003e00b8c1900ca00dc30a867715ae00a428987e9106e1eac40587fd108613940968543073208b4023876f0ef21dec55882c50586219c396865b14260c3405e81f10ede219c3b88735001e2ab403d81770b2a018410d40298c061dc43bb876f0e82219c3f488370f56202c3fe8843107a284c2a1822d0052060405b817f03ee2ab43374037810216cc1d48037012201a40a3840f0a9a01aa024c0670091012e17282e10b7a0d3402584408057099450d80970056061403e800b086e11541d940578a520e2404e401d803a015c2208341012a04ec6278c510155019600b8065051e1eaa032c0c9096e031c13583b100ce1464066815d08820d040438c4f020e02d40da8064819b005c065c28d0f8101261a380488193005c063826b05ca1464126824b00d200840b38c80818f031c00b405185c60142063c2790fd1023619e832480f311ac52540778c961bfa031c327139500de126825102d60232012c3450a11004603c804f00ce01dc008803702da007c540806302ca14140128a84818b118c21e40c1971e099205fc4bf008b139420d83990a861dc43b78ab10df62404017823515f20b2c4988044817b102447b847d09c102ee17880c305720adc184830b03aa07242fc8235023e03f4498848a817313ac58183ce816f13ac2e588a0816711ec269400588f60012058c47b077102be23d83ba815711ec06c40a9895e20b2052c2911229009e14a80268147258c00b40a18ba60db204fc4b709b102761be85068137319400b405594ca005a000c00100a902660008c5880d700040354093800231e2048c0011345023600082aa8117000423c40898c06005a040c0010c81011606080450926121a012c025032d005e0008848801f13943bc872d0ee21d1c3a78663030e16541d585cf0afd003600682370ef21a3c3b788670ee21f0423d822d12de2a8438b8071082a106c21183e9076e191c326889f0d0219ec40580170102003c0968047058a101a040c0710f5602040338467016e03e407640558c061dec32d87790e5a1dc436785db02ae053c0aa87c100aa022456b87fd07a21fa4160898f10862aa40628aa101a6061c06040558ede015433884e3107901563bd865b0ee21adc20a8aad0842108c358864d0cf61ff41608b8d047e04b40958054811313cc00c4083843e07b203fc0010c79018e14a82e500c6070a03ac067187900a613c807510d2181a004c009005101f6461802880f72e14117825680f315442dd80790b5616b403e407980f215442dd834b186201ec5e88ba503be020c00e85c1111e184c03f832481071544578834b186201ec23785e70c7501ee2a885bb00f223b403d834b0b660d940ef8c310112062c041808b011a0da44478ba509621872046c0790aa20d2c28685bb17c22b942f58a4c8117186c03f8325111e033c62781150579020e6008bde80ff0fc41dc407b81e607ac5d240798aa22bc423882f7069614342dd807f11da01e40418165028204fc04e8bd91886186c03d88f5099e032c15e80ef0235020e03c85510b7601fc4768af108e211bc1a58a9700d211040f58c9a80f315442dd807f0b5623b42d9834b186201e40418a9700d2317c220861d01d60224123825f05fa30045e240898406073a041c5510b7601fc0c985e9178901fe2a88af108de190203ecaf108de18ea03dca290aa22f0c10585bb0b0a17a42eb40798aa203d41a58c310aa214342dd818d032612745788471002603a4034800b0676008203bc34d006d01be33c866e80db19ac5b8405f801e02aa02dc00f01ca017c02d406b9092202c41e87ab0f821fa40be889a80cb0a64043826680c3199c359405f8d0619ba02ecae313de227c2ab85d3055d016e096828b01562fe40564059897a1234539405782ba2c1a028c29f182d00a6005843c804b00a40128ce0809f019c5cb404d85260f62025c1e50a1d01262388442808f04b414788cb0c0d01162458487155a125c3314041914e2aac3dc403f8abe0dbc23582c6807708bc6164039831a06f200fc16d08820d34172825080230d1401b4009867a10ea003c5370bfd000e1f084dc8003038400080090c72000c40d869d05be0edc01f810f09521f52001c009000218e418d8009000212a400087ab025a1f540088003087a010c0038a18802300243d581730fd2089431c884b00020b4c140812d0022210c2ed819d105a02c401d8039003e145c474804b0f161e3417982f50cb60c3c0eb843f043611fc19386ad0d5e19ac32483fd0b320f32008c0090c72212c30b80b1007e1eac008812d0faa0a040b982d30a2e186456b403f8c720024000831a807718e4004800100860c6c01cc6390162002442587ab00221f540b98cef0fd10046004856f00020bb44788038800f00240b9812f0fd100060048001084a11cc48987ab000e1f54070863902e6212c02387e8800f0024003832301c1001e00084730f56002400387d5009205cc31f8009000211cc3d580070faa01240b98058800f026c31f8001084a244c237880b08e61eac096883d1096122441680090ade001c65b8617000211bc40588370a5e002415084251226210c04882e6800f) (q (ReplayFast.packedGroup 6 0x1340654003892210543fe85db0ee21ddc3b787790ef622ac37d87410d1e1cb432d842d085600c40218327139620f427581f7190e089c11a823311062d7c3e0853902f6000c4c3848315f2014c1d6806e80071f04018849104aa006c25f84c1004e19bc32887ab0c961c04096805b065a000a003c677010200142d980010c2a206c42187e90ffa1054248884d045a1dc40fb88ab107a018c2154005802e020441b8005014621344b3800c800b000440d88371086139404087710eee1de43bd873511561adc37d86570e821cb432d8677082a124426a80050e2e10ac216832f001631943ea8009000e089402a852d001b1fa400c883c801700cc0188491082a176c11b800d167a2664241800b09b50036019880b106e176c00d84c1001e20f4296800d01960a3c13c87ab02661fa2006c043101600440a5800d0f82047409687ab053e01e2007c8370bb6004c02a80cb0022003a009c80b0bb6006401f87e90f5600ec09686ff0005004609580e300060c3c18586fd03e619aa007c80b0bb6003409682070f55003627284e10396165c0eb84fc800f1cd400385b1115613942148aaf0e2e08ac4da842f04763072005c3ad0816014c33e8700800f253c0034009992e329a003c5b10cbd001620a84988003005c00080810b660be430a800d000202042d985db001e001463284250cee202c3fe8c43044e20f429b82c1033a159450880070786009401687710eee1dec35b86cf08961d0432d89450016051c617884303ee02e405b866f004619e432586b30012053410d830e801f0014632800101022bec0a3800d0c2a1c743fe400d800a1f52005c0c31961002609580348003001430a87d5002e026c11387fd106e020404487710d6e25140008676800b18440328017000a0b9425b804b0012012460c800b0c061dbc48083b1028e0a541de82e10cee003417580c1104100363b8877b0e6a196c41b87fd1016208442180bf0a8613945b6400b8c22001417082e5096e002402480171832012c33b88370fd21ff44058821108608b42a1841b1669002633b800505ca002404f837d077a0b8415f801700ca180c3b787790016240439687ab01021ff441085db05de049420d801b025a0f7c03684de80130014004800d0cee1844032801705ca12dc30187790d1e1dec32d872d0ee21bec367844504aa0b8415f800b05d61eac3fe880b108604b405d800f00b61f04149802b0039003e1ff84c109bd003600282e5096e0b8415f801700ca022c03e86770c061dbc480813700161eac3fe880b10420bbc25f86d316420b2c1ac808480171dec32d86e10f55002600282e115ae0afc00b89750f550016308800d002e0014033847100ea25840058147087e0c9c0044005801a0014005800f015228840088463087e0cf4128801f02c2025444c845b189e0dac08980b28023003c51080a9091e00340058017002a02a4247801700ca180c3bc872d00261eac19b87e8801f001400680c5001a0014005801700ca19dc2208251064e051c0088c730013210c41b805518390016317800d001601a4002809f0042010c00b8065163a0c9c00485a5010201743dd8be50eee1de43a0868f108620dc3d587c1107a307409680a7015a01c40d0889906a62592004c069001a001458e809f0042118c0048161007a024404085b90ae2087c0418143039a06ec1cd83950be60f7422c4005801a005c007800b000a123c0548a21002b169441b87ab0f82006c52f401380360352005c90f0101001630a800f001a005c03280810cee180c2ed837d0ede1de4480872d000a20dc3d588210ffa20f400d812d08362c84369802f0992137c55d807306c201dc2054005920201a42ab80a10072004c00a808d001600144bb805906a629144104015815e0cec058400f802e2eec3bc868f00861eac4108d010fd10036308800f02da2884054801700ca0054033851900a201040148c15064e18543008ad700821dbc4338843106e1fa43fe845109ca284c0068139183900a630a8843106e1fa441087fd0f82106c0474015801e28840b680a9091e005c032801504aa169402086070ef21cb40148327087209440a38045120e00da022cc1b183a33da014c065001e005c0b68a21002a1694020860704aa02a42478029087e022c22280378c2a1dec32d87790d1e01043e0880b0f561ff432a84c30982016a014c043002a0194007801702da28842d280410102202c42180450f550056007816d1442005400fc25102c200da00ac065002e003c054816d0102007c51084350c2a00a400a81b706ea002c0b080910ab2056a01bc25102ce026200fc065002e003c00880a8803712fc41040118c061dbc48087ab0fd22b3c410400f8c22005c032800f0a32185433b801101021eac4058843025a00dc5a685b30f82152c4c087770ef21bc4347805f014a01c4021801f16ea11040a38505064e0d1444d840f15722bdc00d8175070a09a461280b2806f202c28c87ab006e20dc272804500861104128832716d5011630387790d1e20dc09680a5014e02b43e0807118c600644598147107a05d460e8383114500de294804119f20a4c01c80571009004633b8615001e146400b80650116024c21e832700861eac405884310421ff40968011106e2d343e0898111a60292008c4bf0862165c2ca8044801f003c00b80650022) (ReplayFast.packedGroup 1 0xfe184400b80070cee020400285b30002185440d8843000617fc301852918ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2205238 : (runProg 6 (evenMask 217) (s2205238,get4 s2205238 0) p2205238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h58 h59 h61 h63 h122 h123 h125 h127 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2205238 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4104,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),(R u48 Z2019 48),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z496 u3 3),(R u32 Z1387 32),Z2294,Z3424⟩,⟨(R u7 Z704 7),(R (R Z1583 u96 96) u127 127),(R Z2566 u58 58),Z3696⟩,⟨Z916,Z1802,(R Z2722 u61 61),Z3873⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4131 u63 63) u127 127),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1210 u72 72) u96 96),(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z526 u67 67),Z1416,(R u48 Z2342 48),Z3509⟩,⟨(R u32 Z745 32),(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123),Z3749⟩,⟨Z954,Z1848,Z2766,Z4025⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4160,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1293 u58 58),(R (R Z2168 u105 105) u122 122),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩,⟨Z590,(R u32 Z1482 32),(R u48 Z2384 48),Z3572⟩,⟨(R u65 Z824 65),Z1724,Z2660,Z3789⟩,⟨Z1003,(R u6 Z1915 6),Z2803,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨Z457,Z1354,(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨(R u6 Z648 6),Z1514,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3619⟩,⟨Z876,Z1760,Z2684,Z3833⟩,⟨(R u70 Z1089 70),(R u7 Z1967 7),Z2882,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4111,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1155 71),(R u48 Z2028 48),(R u128 Z3095 128)⟩,⟨Z504,Z1391,(R Z2301 u61 61),Z3433⟩,⟨(R u71 Z717 71),(R (R u32 Z1609 32) u64 64),(R (R Z2588 u113 113) u122 122),Z3712⟩,⟨Z929,(R Z1821 u44 44),Z2753,Z3877⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4136,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),Z2126,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z551 u44 44),(R Z1423 u96 96),Z2348,Z3515⟩,⟨(R u48 Z752 48),Z1695,Z2647,Z3760⟩,⟨Z973,Z1852,Z2776,Z4030⟩⟩,⟨⟨⟨Z431,(R (R Z4166 u63 63) u127 127),Z431,Z431⟩,Z1312,(R Z2192 u44 44),Z3320⟩,⟨Z607,Z1486,Z2393,Z3578⟩,⟨Z847,Z1731,Z2666,Z3806⟩,⟨Z1022,(R u6 Z1924 6),Z2810,Z4052⟩⟩,⟨⟨Z466,(R (R Z1374 u89 89) u123 123),Z2257,Z3380⟩,⟨(R u70 Z667 70),(R Z1531 u96 96),(R u57 Z2497 57),Z3651⟩,⟨Z884,Z1775,Z2688,Z3840⟩,⟨(R u70 Z1102 70),Z1979,(R u128 Z2887 128),(R (R Z4076 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4116,Z187,Z187⟩,(R u32 Z1172 32),(R (R Z2061 u72 72) u112 112),(R u125 (R u121 Z3136 121) 125)⟩,⟨Z512,Z1395,(R u48 Z2330 48),Z3439⟩,⟨(R u71 Z726 71),Z1640,(R Z2593 u122 122),Z3718⟩,⟨Z937,Z1827,Z2757,Z4015⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4148,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1232 57),(R (R Z2143 u44 44) u58 58),(R u128 (R u125 Z3188 125) 128)⟩,⟨Z557,Z1431,Z2362,Z3547⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1704,Z2651,Z3764⟩,⟨Z978,(R Z1874 u5 5),Z2786,Z4036⟩⟩,⟨⟨Z440,(R (R Z1320 u89 89) u122 122),Z2201,Z3328⟩,⟨Z613,(R u32 Z1493 32),(R (R Z2431 u112 112) u127 127),Z3593⟩,⟨Z856,(R Z1742 u66 66),Z2676,Z3823⟩,⟨(R Z1054 u69 69),(R u70 Z1938 70),Z2833,Z4059⟩⟩,⟨⟨Z474,Z1378,Z2264,Z3386⟩,⟨(R u70 Z674 70),(R u32 Z1537 32),(R u57 Z2506 57),Z3656⟩,⟨(R Z894 u66 66),Z1783,Z2692,Z3859⟩,⟨(R u7 Z1116 7),(R u71 Z1997 71),(R u128 Z2900 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4121,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u32 Z1181 32),(R u57 Z2074 57),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R Z521 u67 67),Z1409,Z2334,Z3491⟩,⟨(R u71 Z732 71),(R u1 Z1655 1),(R Z2616 u59 59),Z3724⟩,⟨(R Z947 u67 67),Z1835,Z2761,Z4020⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4153,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1275,Z2161,(R u128 Z3301 128)⟩,⟨Z577,(R Z1452 u61 61),Z2374,Z3566⟩,⟨(R u1 Z795 1),(R Z1718 u2 2),Z2656,Z3780⟩,⟨Z987,(R Z1902 u69 69),Z2793,Z4041⟩⟩,⟨⟨Z450,(R Z1345 u59 59),(R (R Z2217 u105 105) u123 123),Z3337⟩,⟨(R Z630 u69 69),Z1499,(R u48 Z2444 48),Z3615⟩,⟨(R Z868 u2 2),Z1751,Z2680,Z3829⟩,⟨(R u6 Z1073 6),(R u70 Z1950 70),(R Z2858 u127 127),Z4065⟩⟩,⟨⟨Z484,(R u32 Z1382 32),(R Z2274 u112 112),Z3415⟩,⟨Z686,Z1546,Z2560,Z3677⟩,⟨Z902,(R Z1794 u67 67),Z2706,Z3863⟩,⟨(R u7 Z1127 7),(R u71 Z2004 71),(R u57 Z2928 57),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4106,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1148 71),(R u48 Z2022 48),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z500 u3 3),(R u32 Z1388 32),(R Z2297 u61 61),Z3425⟩,⟨(R u7 Z706 7),(R (R Z1584 u96 96) u127 127),(R Z2567 u58 58),Z3707⟩,⟨(R Z921 u3 3),Z1803,(R Z2726 u61 61),Z3874⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4133,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1213 u72 72) u96 96),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z527,Z1417,(R u48 Z2343 48),Z3510⟩,⟨(R u48 Z746 48),(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3756⟩,⟨Z963,Z1849,Z2768,Z4026⟩⟩,⟨⟨⟨Z421,(R (R Z4161 u63 63) u127 127),Z421,Z421⟩,(R Z1294 u58 58),(R Z2169 u122 122),Z3317⟩,⟨Z596,(R u32 Z1483 32),(R u48 Z2386 48),Z3574⟩,⟨(R u65 Z830 65),Z1725,Z2661,Z3792⟩,⟨Z1004,(R u6 Z1920 6),Z2806,Z4048⟩⟩,⟨⟨Z459,(R (R Z1370 u89 89) u123 123),Z2251,Z3375⟩,⟨(R u6 Z650 6),Z1525,(R u57 Z2490 57),Z3620⟩,⟨Z878,Z1763,Z2685,Z3835⟩,⟨(R u70 Z1095 70),(R u7 Z1971 7),(R Z2883 u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4112 u63 63) u127 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1156 71),(R Z2034 u8 8),(R u128 Z3096 128)⟩,⟨Z506,(R u32 Z1392 32),(R Z2302 u61 61),Z3434⟩,⟨(R u71 Z720 71),(R (R u32 Z1610 32) u64 64),(R (R Z2589 u113 113) u122 122),Z3713⟩,⟨Z931,(R Z1823 u44 44),Z2754,Z3878⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4138,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1226 57),(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z552 u44 44),(R Z1426 u96 96),Z2354,Z3524⟩,⟨(R u48 (R u32 Z755 32) 48),Z1696,Z2648,Z3761⟩,⟨Z975,Z1860,Z2780,(R (R Z4031 u63 63) u127 127)⟩⟩,⟨⟨⟨Z433,(R (R Z4167 u63 63) u127 127),Z433,Z433⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨Z609,Z1487,Z2419,Z3579⟩,⟨Z849,Z1733,Z2667,Z3816⟩,⟨(R Z1027 u5 5),(R u6 Z1925 6),Z2818,Z4054⟩⟩,⟨⟨(R Z468 u66 66),Z1375,Z2258,Z3382⟩,⟨(R u70 Z668 70),Z1534,(R u57 Z2499 57),Z3652⟩,⟨Z886,Z1777,Z2689,Z3841⟩,⟨(R u70 Z1103 70),(R u71 Z1991 71),Z2888,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4117,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u32 Z1174 32),(R u57 Z2067 57),(R u125 (R u121 Z3137 121) 125)⟩,⟨Z513,Z1403,(R u48 Z2331 48),Z3445⟩,⟨(R u71 Z727 71),(R u1 Z1649 1),Z2594,Z3719⟩,⟨Z939,Z1828,Z2758,Z4016⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4149,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1234 57),Z2154,(R u128 Z3198 128)⟩,⟨Z567,Z1433,Z2363,Z3550⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1707,Z2653,Z3775⟩,⟨Z979,Z1879,Z2790,Z4037⟩⟩,⟨⟨(R Z442 u2 2),(R Z1321 u122 122),Z2203,Z3331⟩,⟨Z618,(R u32 Z1494 32),(R (R Z2432 u112 112) u127 127),Z3610⟩,⟨Z858,Z1746,Z2677,Z3826⟩,⟨Z1057,(R u70 Z1944 70),Z2838,Z4061⟩⟩,⟨⟨Z478,Z1379,Z2265,Z3388⟩,⟨(R u70 Z676 70),(R u32 Z1539 32),Z2541,Z3658⟩,⟨(R Z896 u66 66),Z1784,Z2693,Z3860⟩,⟨(R u7 Z1118 7),(R u71 Z2000 71),Z2908,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4122 u63 63) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1186 u8 8),(R u57 Z2076 57),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R Z522 u67 67),Z1410,Z2335,Z3500⟩,⟨Z735,(R u1 Z1656 1),(R Z2618 u59 59),Z3733⟩,⟨(R Z950 u67 67),Z1838,Z2762,Z4021⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4154,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1277,(R (R Z2164 u105 105) u122 122),(R u128 (R (R Z3311 u112 112) u127 127) 128)⟩,⟨Z578,(R Z1453 u61 61),(R Z2379 u112 112),Z3568⟩,⟨(R u1 Z798 1),Z1720,Z2657,Z3784⟩,⟨Z1000,(R Z1904 u69 69),Z2794,Z4042⟩⟩,⟨⟨Z451,(R Z1346 u59 59),(R (R Z2219 u105 105) u123 123),Z3339⟩,⟨(R Z631 u69 69),Z1500,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3616⟩,⟨Z872,Z1752,Z2681,Z3830⟩,⟨(R u6 Z1074 6),(R u70 Z1951 70),Z2859,Z4066⟩⟩,⟨⟨Z490,Z1383,Z2276,Z3417⟩,⟨(R u7 Z688 7),(R Z1560 u63 63),(R Z2562 u58 58),Z3682⟩,⟨Z905,(R Z1795 u67 67),Z2707,Z3864⟩,⟨(R u7 Z1129 7),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1152 71),Z2023,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z501,Z1389,(R Z2299 u61 61),Z3427⟩,⟨Z709,(R u32 Z1589 32),Z2583,Z3708⟩,⟨Z926,Z1806,(R u125 Z2728 125),Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4134,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),Z2117,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z528,Z1421,(R u48 Z2345 48),Z3512⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1687 u105 105) u113 113),(R (R Z2644 u113 113) u123 123),Z3758⟩,⟨Z964,Z1850,Z2770,Z4027⟩⟩,⟨⟨⟨Z424,Z4163,Z424,Z424⟩,(R Z1295 u58 58),Z2170,Z3318⟩,⟨Z599,(R u32 Z1484 32),(R u48 Z2387 48),Z3575⟩,⟨(R (R Z840 u89 89) u113 113),Z1727,Z2662,Z3801⟩,⟨Z1013,(R u6 Z1921 6),Z2807,Z4049⟩⟩,⟨⟨Z460,(R (R Z1371 u89 89) u123 123),Z2252,Z3376⟩,⟨(R u6 Z651 6),Z1526,(R u57 Z2493 57),Z3635⟩,⟨Z880,(R Z1769 u3 3),Z2686,Z3837⟩,⟨(R u70 Z1099 70),(R u7 Z1976 7),(R Z2884 u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨Z141,Z4113,Z141,Z141⟩,Z1163,Z2049,(R u128 Z3097 128)⟩,⟨Z507,(R u32 Z1393 32),(R Z2324 u105 105),Z3436⟩,⟨(R u71 Z721 71),(R (R u32 Z1612 32) u64 64),(R (R Z2591 u113 113) u122 122),Z3715⟩,⟨Z933,(R Z1824 u44 44),Z2755,Z3879⟩⟩,⟨⟨⟨Z368,(R (R Z4139 u63 63) u127 127),Z368,Z368⟩,(R u57 Z1229 57),(R (R Z2140 u44 44) u58 58),(R u128 (R u125 Z3186 125) 128)⟩,⟨(R Z553 u44 44),(R Z1427 u96 96),Z2360,Z3545⟩,⟨(R u48 (R u32 Z758 32) 48),Z1698,Z2649,Z3762⟩,⟨Z976,Z1866,Z2784,Z4032⟩⟩,⟨⟨Z434,(R (R Z1318 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨Z610,Z1488,Z2421,Z3589⟩,⟨Z850,Z1736,Z2674,Z3817⟩,⟨Z1031,Z1926,Z2819,Z4057⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1376 32),Z2259,Z3384⟩,⟨(R u70 Z670 70),(R u32 Z1535 32),(R u57 Z2502 57),Z3653⟩,⟨Z889,Z1778,Z2690,Z3854⟩,⟨Z1105,(R u71 Z1993 71),(R u128 Z2894 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4118,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1176,(R u57 Z2070 57),(R u125 (R u121 Z3138 121) 125)⟩,⟨Z516,Z1404,(R u48 Z2332 48),Z3446⟩,⟨(R u71 Z729 71),(R u1 Z1650 1),Z2613,Z3721⟩,⟨Z942,Z1829,Z2759,Z4017⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4151,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1235 57),Z2156,(R u128 Z3199 128)⟩,⟨Z574,(R Z1450 u61 61),Z2365,Z3563⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1710,Z2654,Z3776⟩,⟨Z980,(R Z1900 u69 69),Z2791,Z4038⟩⟩,⟨⟨(R Z443 u2 2),Z1322,Z2205,Z3333⟩,⟨Z619,(R u32 Z1496 32),(R (R Z2433 u112 112) u127 127),Z3613⟩,⟨Z860,Z1748,Z2678,Z3827⟩,⟨(R u6 Z1060 6),(R u70 Z1947 70),Z2839,(R (R Z4062 u63 63) u127 127)⟩⟩,⟨⟨Z480,(R u32 Z1380 32),Z2269,Z3390⟩,⟨(R u70 Z677 70),(R u32 Z1540 32),Z2547,Z3660⟩,⟨Z898,Z1786,Z2696,Z3861⟩,⟨(R u7 Z1120 7),(R u71 Z2002 71),(R u57 Z2926 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4123,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,(R u57 Z2078 57),(R (R u125 Z3155 125) u127 127)⟩,⟨(R Z524 u67 67),Z1411,(R u48 Z2340 48),Z3505⟩,⟨Z739,(R u1 Z1659 1),Z2626,Z3735⟩,⟨Z951,Z1846,Z2764,Z4022⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4157 u63 63) u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u58 58),(R (R Z2166 u105 105) u122 122),(R u128 (R (R (R Z3313 u96 96) u112 112) u127 127) 128)⟩,⟨Z579,(R Z1475 u89 89),Z2382,Z3569⟩,⟨(R u1 Z804 1),Z1721,Z2658,Z3786⟩,⟨Z1001,Z1905,Z2796,Z4043⟩⟩,⟨⟨Z453,(R Z1347 u59 59),(R (R Z2220 u105 105) u123 123),Z3341⟩,⟨Z633,Z1512,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3617⟩,⟨Z873,Z1754,Z2682,Z3831⟩,⟨(R u6 Z1077 6),(R u7 Z1962 7),(R Z2880 u64 64),Z4067⟩⟩,⟨⟨Z493,Z1384,Z2277,Z3420⟩,⟨(R u7 Z695 7),Z1572,(R Z2563 u58 58),Z3689⟩,⟨Z907,Z1799,Z2712,Z3866⟩,⟨(R u71 Z1142 71),(R u48 Z2013 48),Z3052,(R (R Z4089 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1153 71),(R u48 Z2025 48),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z503,Z1390,(R Z2300 u61 61),Z3432⟩,⟨(R u71 Z714 71),(R u32 Z1595 32),Z2586,Z3710⟩,⟨Z928,(R Z1820 u44 44),(R Z2749 u113 113),Z3876⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4135,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),Z2124,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z550 u44 44),(R Z1422 u96 96),Z2346,Z3514⟩,⟨(R u32 Z751 32),Z1693,(R Z2645 u123 123),Z3759⟩,⟨Z972,Z1851,Z2771,Z4028⟩⟩,⟨⟨⟨Z425,(R (R Z4164 u63 63) u127 127),Z425,Z425⟩,Z1309,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨(R Z602 u5 5),(R u32 Z1485 32),(R u48 Z2389 48),Z3577⟩,⟨Z845,Z1730,Z2663,Z3803⟩,⟨Z1019,(R u6 Z1923 6),Z2809,Z4051⟩⟩,⟨⟨Z463,(R (R Z1372 u89 89) u123 123),Z2253,Z3378⟩,⟨(R u70 Z664 70),(R Z1528 u96 96),(R u57 Z2496 57),Z3641⟩,⟨Z882,Z1774,Z2687,Z3839⟩,⟨(R u70 Z1100 70),(R u7 Z1978 7),(R Z2885 u64 64),Z4075⟩⟩⟩,⟨⟨⟨⟨Z161,Z4114,Z161,Z161⟩,(R u32 Z1168 32),(R (R Z2059 u72 72) u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨Z510,(R u32 Z1394 32),Z2329,Z3437⟩,⟨(R u71 Z723 71),(R (R u32 Z1613 32) u64 64),(R (R Z2592 u113 113) u122 122),Z3716⟩,⟨Z935,(R Z1825 u44 44),Z2756,Z3881⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4147,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),(R (R Z2141 u44 44) u58 58),(R u128 (R u125 Z3187 125) 128)⟩,⟨Z556,Z1428,Z2361,Z3546⟩,⟨Z766,Z1701,Z2650,Z3763⟩,⟨Z977,Z1869,Z2785,Z4033⟩⟩,⟨⟨Z437,(R (R Z1319 u89 89) u122 122),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨Z612,(R u32 Z1492 32),(R (R Z2429 u112 112) u127 127),Z3591⟩,⟨Z854,(R Z1741 u66 66),Z2675,Z3821⟩,⟨(R Z1053 u69 69),(R u70 Z1935 70),(R Z2831 u63 63),Z4058⟩⟩,⟨⟨(R Z472 u66 66),Z1377,Z2263,Z3385⟩,⟨(R u70 Z673 70),(R u32 Z1536 32),(R u57 Z2505 57),Z3654⟩,⟨(R Z892 u66 66),Z1780,Z2691,Z3858⟩,⟨Z1110,(R u71 Z1994 71),(R u128 Z2899 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4119,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u32 Z1178 32),(R u57 Z2072 57),(R u125 (R u121 Z3148 121) 125)⟩,⟨Z519,Z1405,(R u48 Z2333 48),Z3467⟩,⟨(R u71 Z730 71),(R u1 Z1653 1),(R Z2615 u59 59),Z3722⟩,⟨(R Z945 u67 67),Z1834,Z2760,Z4018⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4152 u63 63) u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,Z2158,(R u128 Z3200 128)⟩,⟨Z575,(R Z1451 u61 61),Z2372,Z3564⟩,⟨Z792,(R Z1716 u2 2),Z2655,Z3778⟩,⟨Z985,(R Z1901 u69 69),Z2792,Z4039⟩⟩,⟨⟨(R Z446 u2 2),(R Z1344 u59 59),Z2214,Z3335⟩,⟨(R Z627 u69 69),(R u32 Z1497 32),(R u48 Z2439 48),Z3614⟩,⟨Z863,Z1749,Z2679,Z3828⟩,⟨(R u6 Z1069 6),(R u70 Z1949 70),(R Z2856 u127 127),Z4063⟩⟩,⟨⟨Z481,(R u32 Z1381 32),(R Z2271 u112 112),Z3412⟩,⟨(R u70 Z679 70),Z1545,Z2553,Z3661⟩,⟨Z900,Z1789,Z2700,Z3862⟩,⟨(R u7 Z1124 7),(R u71 Z2003 71),(R u57 Z2927 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4130,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R u57 Z2080 57),Z3158⟩,⟨(R Z525 u67 67),Z1415,(R u48 Z2341 48),Z3508⟩,⟨(R u32 Z742 32),(R u65 Z1670 65),Z2639,Z3737⟩,⟨Z952,Z1847,Z2765,Z4023⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4158,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u58 58),(R (R Z2167 u105 105) u122 122),(R u128 (R (R (R Z3314 u96 96) u112 112) u127 127) 128)⟩,⟨Z580,Z1481,(R u48 Z2383 48),Z3570⟩,⟨(R u65 Z821 65),Z1722,Z2659,Z3787⟩,⟨Z1002,(R u6 Z1912 6),Z2797,Z4046⟩⟩,⟨⟨Z454,Z1353,(R Z2221 u123 123),Z3372⟩,⟨(R u6 Z638 6),Z1513,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3618⟩,⟨Z875,Z1757,Z2683,Z3832⟩,⟨(R u70 Z1086 70),(R u7 Z1965 7),(R Z2881 u64 64),Z4068⟩⟩,⟨⟨(R Z495 u3 3),(R u32 Z1386 32),Z2289,Z3422⟩,⟨(R u7 Z697 7),(R (R Z1582 u96 96) u127 127),(R Z2565 u58 58),Z3691⟩,⟨Z913,Z1800,(R Z2721 u61 61),Z3868⟩,⟨(R u71 Z1144 71),(R u48 Z2016 48),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2205238 ok2205238)
