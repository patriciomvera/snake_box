import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2440093 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (lf 7315234859) (lf 1663171) (lf 16712081641)) (node (node (lf 100615582834835) (lf 1245208) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 6241787981) (lf 69826572574799)) (node (node (lf 2214846491) (lf 126456722931776) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 14967038151) (lf 210015244632126)) (node (lf 125906229502117) (lf 9298023808194401697948) (lf 7181492323) (lf 3277083))) (node (node (node (lf 1679533) (lf 3359079) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 1630279) (lf 129758144315562)) (node (node (lf 84122774184073) (lf 128654135607336) (lf 84122774184073) (lf 84122774184073)) (lf 101167217803412) (lf 1695823) (lf 140203907735759)) (node (node (lf 12819095707) (lf 1753174) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 14832853195) (lf 16980517057)) (node (lf 100616656707747) (lf 69823216672799) (lf 130307497435301) (lf 3244331))) (node (node (node (lf 1220755) (lf 3359091) (lf 1220755) (lf 1220755)) (lf 16040468655) (lf 14027382981) (lf 110016382146554406048989228)) (node (node (lf 10404368998033204142098) (lf 136351522422836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 16040845519) (lf 13577312605488510992432)) (node (node (lf 105563922071704) (lf 1966192) (lf 105563922071704) (lf 105563922071704)) (lf 35738222026805) (lf 139103053766861) (lf 3350935)) (node (lf 57727112241189) (lf 140200551866527) (lf 130857454854342) (lf 3522871))) (node (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795126824) (lf 58829979639883) (lf 139104127590605)) (node (node (lf 6241394717) (lf 105565599039546) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 1794195) (lf 206716307046456)) (node (node (lf 55528894275619) (lf 136355146301546) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 69825364418591) (lf 3162383)) (node (lf 8560118009301034123400) (lf 12953559225) (lf 132506789404901) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 55531042086981) (lf 9150666052579048063144)) (node (node (lf 118209782161559) (lf 136349643374616) (lf 118209782161559) (lf 118209782161559)) (lf 33538930286643) (lf 7315628109) (lf 69826438324303)) (node (node (lf 2080595991) (lf 138551351017536) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 122060220711062) (lf 17114718431)) (node (lf 1026919682631073957) (lf 35738356244535) (lf 7181459491) (lf 3178789))) (node (node (node (lf 148439304618014) (lf 3359083) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 1468229558850871362) (lf 68727060930667)) (node (node (lf 88520954912905) (lf 139649252048936) (lf 88520954912905) (lf 88520954912905)) (lf 30239992635415) (lf 7449731147) (lf 131407411994799)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 14698504347) (lf 139654890193088)) (node (lf 127005875314855) (lf 106115691405487) (lf 129757741613220) (lf 3178801))) (node (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 15637995657) (lf 132507057873101)) (node (node (lf 120409073901723) (lf 105565330604086) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 14027448525) (lf 16175194349)) (node (node (lf 3422855203) (lf 126459138850916) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 1135028616763703500) (lf 3547567)) (node (lf 89464347826477860678565896) (lf 9371810785588751483038) (lf 130857387475110) (lf 3440955))) (node (node (node (lf 810733705035423890) (lf 3539325) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607919) (lf 129206509478091) (lf 8855504637150434525356)) (node (node (lf 10805813403) (lf 125356808634426) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 6241820693) (lf 208915598770268)) (node (node (lf 55528894341157) (lf 138554572243056) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 122610245099679) (lf 3293455)) (node (lf 102815948431523) (lf 12953460897) (lf 136905372803303) (lf 3195205)))) (node (node (node (node (lf 11342651529) (lf 3277149) (lf 11342651529) (lf 11342651529)) (lf 11879686315) (lf 14295802051) (lf 13355938164705535475786)) (node (node (lf 819742003801809042) (lf 102265856147496) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363464596172608782356) (lf 15906480331) (lf 110620845065368920025317422)) (node (node (lf 6375596055) (lf 1736788) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 8120868889) (lf 17114833145)) (node (lf 30239724216359) (lf 35738356211743) (lf 13134568226422340206660) (lf 3326245))) (node (node (node (lf 13825851550) (lf 3342701) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 15503777987) (lf 68726792478765)) (node (node (lf 828746454143238280) (lf 116560312827956) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835849238) (lf 14027448519) (lf 140203773452463)) (node (node (lf 35736342749209) (lf 128657491050586) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 68725718605909) (lf 3162371)) (node (lf 127005875364007) (lf 106115691372703) (lf 61029808365607) (lf 3375413))) (node (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 127557309087940) (lf 130307900350637)) (node (node (lf 981886983818403986) (lf 1490998) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558569) (lf 1761493) (lf 16175177961)) (node (node (lf 3422904355) (lf 138553766936676) (lf 3422904355) (lf 3422904355)) (lf 35738221977629) (lf 1135028616360984732) (lf 3227913)) (node (lf 128104984289447) (lf 11806208975238779568176) (lf 57731273498665) (lf 3309885))) (node (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 129207314768067) (lf 1957999)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 94300641436780481776779288) (lf 14295802005) (lf 1711436585126035516)) (node (node (lf 99517145063587) (lf 139654889193596) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 140202699579551) (lf 3195157)) (node (lf 129204361715875) (lf 5033730115) (lf 136904835915945) (lf 3342663)))) (node (node (node (node (lf 630829) (lf 3375461) (lf 630829) (lf 630829)) (lf 11879686309) (lf 15369609413) (lf 131407546245291)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 14832738501) (lf 132507192090799)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 1558297154291458122) (lf 17114800321)) (node (lf 56628540203047) (lf 69823216705591) (lf 13134568226422339960868) (lf 3424553))) (node (node (node (lf 1812127763) (lf 3408241) (lf 1812127763) (lf 1812127763)) (lf 91277957943850287122169894) (lf 127007486173379) (lf 68727060930637)) (node (node (lf 50031738724379) (lf 125356405981236) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 14966972619) (lf 9372026984762365821102)) (node (node (lf 106113677910169) (lf 139652607492186) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844155546) (lf 68725718556749) (lf 3227907)) (node (lf 1035927981531660455) (lf 105015911309487) (lf 13208337187768711561254) (lf 3522869))) (node (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 127557309087880) (lf 132507057823949)) (node (node (lf 1946378261) (lf 131953610063926) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 1794263) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 52232909938719) (lf 3244301)) (node (lf 6789194545579406164104) (lf 11806208974138999439392) (lf 66528037642341) (lf 3375425))) (node (node (node (lf 47832447049751) (lf 92369177608216) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 1679437) (lf 62129856929839)) (node (node (lf 14832345237) (lf 117660629778496) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 6376054855) (lf 16980353213)) (node (lf 125906229436579) (lf 139100905971885) (lf 6913040483) (lf 3227927)) (node (lf 1053937981860438178) (lf 13624713411) (lf 132506789388457) (lf 3178833))))) (node (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (lf 3288703013) (lf 1613893) (lf 136905372803241)) (node (node (lf 118207768879251) (lf 125354526933016) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 7315529805) (lf 69826572574767)) (node (node (lf 2214846487) (lf 128655746220096) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 14967038103) (lf 210015244501054)) (node (lf 810742502202319010) (lf 9298023808194401632412) (lf 6913024067) (lf 3490079))) (node (node (node (lf 13691617436) (lf 3408231) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 56630687883331) (lf 130857655943338)) (node (node (lf 101715094462613) (lf 131952670539816) (lf 101715094462613) (lf 101715094462613)) (lf 103366241058964) (lf 5436465223) (lf 140203907735727)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 14832853147) (lf 16712081601)) (node (lf 127004935774371) (lf 96114251527134608856825886) (lf 129757943210180) (lf 3309867))) (node (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 15637995717) (lf 110016824868412175078228012)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 13577312605488510795824)) (node (node (lf 1335331) (lf 2031736) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 139103053766813) (lf 3416479)) (node (lf 89464347826477860678582308) (lf 140200551833775) (lf 130857454854310) (lf 3211577))) (node (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 11216124835161333678124) (lf 58829979607107) (lf 139104127590573)) (node (node (lf 4093878293) (lf 116560715481146) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 981902380739608722) (lf 16712016057)) (node (node (lf 29140078370853) (lf 138554169589866) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 12913148743045081579550) (lf 3211535)) (node (lf 8560118009301034107016) (lf 12953559217) (lf 136904835916005) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 1459212463857246274) (lf 1925227)) (node (node (lf 100615985488019) (lf 138548666662936) (lf 100615985488019) (lf 100615985488019)) (lf 31339638579237) (lf 14027432139) (lf 69826438324271)) (node (node (lf 4228112411) (lf 139650862661696) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 8120885333) (lf 17114718399)) (node (lf 1368103) (lf 35738356244527) (lf 1876069) (lf 3195173))) (node (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 1468229559387799623) (lf 62129722712109)) (node (node (lf 101715094446217) (lf 100067638165556) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835947558) (lf 6375989319) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 999920078253801626) (lf 139654890127552)) (node (lf 100617059360931) (lf 106115691405471) (lf 1062977070777794724) (lf 3211569))) (node (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 15638077637) (lf 132507057873069)) (node (node (lf 120409073868947) (lf 116560447045686) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813353) (lf 16174948559) (lf 132507192107217)) (node (node (lf 6644080675) (lf 128658162139236) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 995415378645057692) (lf 3383707)) (node (lf 101716168335525) (lf 9371810785588483047582) (lf 1908841) (lf 3522875))) (node (node (node (lf 954848893111279762) (lf 3359103) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766697) (lf 129206375243971) (lf 9298240007368015970476)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 5704818709) (lf 208915598770236)) (node (node (lf 10773132750418941878306) (lf 139654083887216) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021045) (lf 140202699612367) (lf 3326223)) (node (lf 129204227498147) (lf 7121298999747529801888) (lf 16175145191) (lf 3342661)))) (node (node (node (node (lf 11275534473) (lf 3318163) (lf 11275534473) (lf 11275534473)) (lf 11611234469) (lf 15369543875) (lf 13355938164705535475754)) (node (node (lf 963857191877664914) (lf 105564391079976) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363446580124630417428) (lf 14027432133) (lf 132507192090855)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 1794139) (lf 17114833137)) (node (lf 56628003282983) (lf 69823350956087) (lf 13134568226422340206628) (lf 3162407))) (node (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 14430101703) (lf 68727060930661)) (node (node (lf 828750302635278472) (lf 117659824472116) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579116744491030) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 35736342732825) (lf 131956025983066) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 51133398294557) (lf 3187075)) (node (lf 819750800968704162) (lf 140200686117047) (lf 61029808136231) (lf 3391797))) (node (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 114362498449544) (lf 139104127639757)) (node (node (lf 981886983952621714) (lf 125356540198966) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953558553) (lf 1794261) (lf 16175177937)) (node (node (lf 6644129827) (lf 139653278580836) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 1826911) (lf 3260681)) (node (lf 128105521160359) (lf 11806208975238779568160) (lf 66528037642343) (lf 3277119))) (node (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (lf 1080961229026328744) (lf 981897982156300482) (lf 62129856929895)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 121510330671253) (lf 1711436585126035516)) (node (lf 125905424130211) (lf 106115557138589) (lf 1004422578034032798) (lf 3227925)) (node (lf 129205167055019) (lf 6644392003) (lf 15638257833) (lf 3162443)))) (node (node (node (node (lf 147339658756124) (lf 3391845) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 15369674949) (lf 130857723322570)) (node (node (lf 2214797333) (lf 1376296) (lf 2214797333) (lf 2214797333)) (lf 103915996881045) (lf 15906480325) (lf 140203907735783)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 7084382990303170461848) (lf 1558297154291458074) (lf 17114734785)) (node (lf 10846928735012546469922) (lf 69823216705583) (lf 130307766132933) (lf 3457321))) (node (node (node (lf 10109040946669330530323) (lf 3441009) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 11879702699) (lf 127008023044291) (lf 68727060930605)) (node (node (lf 50029859659795) (lf 126455917625396) (lf 50029859659795) (lf 50029859659795)) (lf 105015642742935) (lf 16040714443) (lf 9372026984762097385646)) (node (node (lf 106113677893785) (lf 1867876) (lf 106113677893785) (lf 106113677893785)) (lf 103366643761306) (lf 68725718556701) (lf 3260675)) (node (lf 1035927981531652258) (lf 105015911309471) (lf 13208364209916567142438) (lf 3359031))) (node (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 127557309071496) (lf 132507057823917)) (node (node (lf 6241361947) (lf 136351656640566) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 1761475) (lf 811059)) (node (node (lf 93469629776035) (lf 138553901154406) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 69825364451407) (lf 3260685)) (node (lf 8560118009301034123428) (lf 12953575613) (lf 62129454227497) (lf 3408193))) (node (node (node (lf 10256777031044749778962) (lf 98966247473176) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187619) (lf 6241755211) (lf 69826572574823)) (node (node (lf 14832607389) (lf 119859653066816) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 6376054807) (lf 139104060407996)) (node (lf 99517413531813) (lf 139100905971869) (lf 7181475939) (lf 3162395)) (node (lf 1417261) (lf 1614019) (lf 16712016101) (lf 3211601))))) (node (node (node (node (node (lf 141841429446674) (lf 3424597) (lf 141841429446674) (lf 141841429446674)) (lf 4094042157) (lf 55530505150531) (lf 16175145129)) (node (node (lf 100615985504407) (lf 128653061865496) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 6241755205) (lf 69826438324327)) (node (node (lf 4228128799) (lf 131954281152576) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 14430036119) (lf 1720444884026638398)) (node (lf 1026915284316102818) (lf 9298023808193998979228) (lf 6913024035) (lf 3178785))) (node (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 56630687948871) (lf 1941613)) (node (node (lf 101715631349911) (lf 136350717116456) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163456660) (lf 6376005711) (lf 140203773485287)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 121510733373595) (lf 139654890193136)) (node (lf 100617059377319) (lf 96114251522628260181950494) (lf 129757943210148) (lf 3457325))) (node (node (node (lf 1237139) (lf 3424627) (lf 1237139) (lf 1237139)) (lf 12819226795) (lf 13356277897) (lf 132507057873125)) (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 1712209) (lf 13577312605488242360368)) (node (node (lf 2617548835) (lf 2064508) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 139103053717709) (lf 3449251)) (node (lf 89464347826474012186542088) (lf 140200551833759) (lf 127558852591782) (lf 3359035))) (node (node (node (lf 117110136316053) (lf 3441021) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783081) (lf 12175328513094859710530) (lf 9298240007368016167116)) (node (node (lf 6241361941) (lf 119859250413626) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 1744981) (lf 16712007864)) (node (node (lf 55528357437477) (lf 139653681234026) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 122610245099727) (lf 3244303)) (node (lf 1400875) (lf 12953559201) (lf 15638257893) (lf 3490115)))) (node (node (node (node (lf 13020446866) (lf 3391835) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 1459221259950268482) (lf 59930565173291)) (node (node (lf 118209782145171) (lf 98967321215016) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834789) (lf 13758980293) (lf 69826438291535)) (node (node (lf 6375596059) (lf 117661971955796) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 5839167513) (lf 17114587327)) (node (lf 30239321546787) (lf 69823350956091) (lf 57731139264549) (lf 3227941))) (node (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 13893165251) (lf 68726792478821)) (node (node (lf 6789122479188201341064) (lf 102266661453876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947542) (lf 7449862223) (lf 140203773485231)) (node (node (lf 1318945) (lf 1785946) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 1810525) (lf 139654621692096)) (node (lf 127005338427555) (lf 140200686117051) (lf 1892455) (lf 3260721))) (node (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 14027366537) (lf 139104127639781)) (node (node (lf 837756402579759250) (lf 117659958689846) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 16174948557) (lf 16175194345)) (node (node (lf 3422871587) (lf 131956697071716) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 1135028616763703452) (lf 3178761)) (node (lf 101716705222823) (lf 9371806279240076607646) (lf 62129454243941) (lf 3178813))) (node (node (node (lf 954862087250813074) (lf 3383707) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030833321) (lf 129207314784459) (lf 9298226494919463764140)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 1531274456545656852) (lf 208915598639164)) (node (node (lf 10773348923201055662114) (lf 138555109113976) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021037) (lf 140202699612319) (lf 3522835)) (node (lf 129205167038635) (lf 1597507) (lf 132506789404841) (lf 3211591)))) (node (node (node (node (lf 368669) (lf 3342687) (lf 368669) (lf 368669)) (lf 12684992683) (lf 125907840311491) (lf 13355938164705535279146)) (node (node (lf 963870386017198226) (lf 116559507521576) (lf 963870386017198226) (lf 963870386017198226)) (lf 11363464594523139899412) (lf 14832771277) (lf 140203907735787)) (node (node (lf 86441664369572614550798358) (lf 126458065109076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184553) (lf 52233044189259) (lf 17114833089)) (node (lf 56628540153895) (lf 69823350956079) (lf 13134550210374361710628) (lf 3227943))) (node (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 15503843527) (lf 62129722662989)) (node (node (lf 828750302635262088) (lf 119858847760436) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015777091751) (lf 16040730831) (lf 9372026984762366017710)) (node (node (lf 1297054836638056472) (lf 136354072559706) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 104466222637226) (lf 68725718605901) (lf 3195139)) (node (lf 1035923583082487970) (lf 140200686117039) (lf 13208364209916567371846) (lf 3424565))) (node (node (node (lf 10182981046451145187346) (lf 3473785) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446959) (lf 1044949476048404616) (lf 139104127639725)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 66524816023607) (lf 1745091) (lf 16175177905)) (node (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 52232909938767) (lf 3178765)) (node (lf 101716168319113) (lf 11806208975238779502624) (lf 62129454243881) (lf 3309887))) (node (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (lf 1080969475564880044) (lf 1053955576194228418) (lf 69826572574827)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 101717107974313) (lf 120960574849172) (lf 16980484317)) (node (lf 99517413499043) (lf 139101174472885) (lf 1144036915530023070) (lf 3277077)) (node (lf 129205167022243) (lf 11880144576919061954627) (lf 136905372803301) (lf 3195211)))) (node (node (node (node (lf 1417373) (lf 3424613) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 125908377247941) (lf 130857723322538)) (node (node (lf 3825410069) (lf 125355600674856) (lf 3825410069) (lf 3825410069)) (lf 103366442524836) (lf 15906611405) (lf 132507192058063)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 9150449853405299277976) (lf 1558296054712582170) (lf 16980582641)) (node (lf 10847144907794660253730) (lf 69823216705567) (lf 130307766132901) (lf 3162411))) (node (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 50031738707987) (lf 128654940913716) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 14966972615) (lf 1974385)) (node (node (lf 105563922088092) (lf 1884262) (lf 105563922088092) (lf 105563922088092)) (lf 104466155389082) (lf 12839352759550854397980) (lf 3293443)) (node (lf 1384489) (lf 140200551866551) (lf 131407277777063) (lf 3408183))) (node (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 1663051) (lf 139104396091597)) (node (node (lf 2214830101) (lf 138550679928886) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 1761427) (lf 24831082546)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 95509714830349899919622172) (lf 69825364451359) (lf 3293453)) (node (lf 8560081976655523119240) (lf 12953575609) (lf 66527500738601) (lf 3440961))) (node (node (node (lf 10256777044239291973655) (lf 100065759117336) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 3557187603) (lf 7315497035) (lf 62129856897103)) (node (node (lf 8117414157133615939732) (lf 1572928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719513) (lf 5839052823) (lf 2089087)) (node (lf 125905692598437) (lf 7084401006900703232156) (lf 6778806339) (lf 3195163)) (node (lf 3020251173) (lf 13624729795) (lf 136904835899561) (lf 3244369))))) (node (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 55531042021443) (lf 16712016041)) (node (node (lf 118208171548823) (lf 131951596797976) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 7315497029) (lf 61030076833839)) (node (node (lf 6375612447) (lf 136352327729216) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 122609976533143) (lf 1720444884026638398)) (node (lf 1026919682631049378) (lf 1564735) (lf 7181459523) (lf 3277089))) (node (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (lf 3288719399) (lf 1468220762757849154) (lf 62129722712165)) (node (node (lf 101715094462601) (lf 138549740404776) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 7449747535) (lf 131407411994831)) (node (node (lf 14966579351) (lf 128657222615126) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 14967070875) (lf 1144052860462170304)) (node (lf 127005338443943) (lf 106115691405495) (lf 127558718357668) (lf 3522863))) (node (node (node (lf 1269907) (lf 3473779) (lf 1269907) (lf 1269907)) (lf 16040452267) (lf 14027382921) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 184723389923404) (lf 13577312604388730732592)) (node (node (lf 2885984291) (lf 2080894) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 139103053717661) (lf 3482023)) (node (lf 89464347826477860678582280) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 3391803))) (node (node (node (lf 117110136348821) (lf 3473789) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 120410416455883) (lf 9298240007368016167084)) (node (node (lf 6241624093) (lf 1523770) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 6241820741) (lf 2072701)) (node (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 140202699612375) (lf 3260687)) (node (lf 10994736874783114616866) (lf 12953526433) (lf 128108608659625) (lf 3178821)))) (node (node (node (node (lf 17716936713) (lf 3490139) (lf 17716936713) (lf 17716936713)) (lf 90673421238059478307651620) (lf 13758931139) (lf 61030076801067)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608782372) (lf 14832738507) (lf 69826438291503)) (node (node (lf 4228112407) (lf 119860995244116) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 8120885273) (lf 140203706269886)) (node (lf 56627600613411) (lf 35738356211759) (lf 59930162520101) (lf 3309861))) (node (node (node (lf 1695919) (lf 3309933) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 14430036163) (lf 59930565189677)) (node (node (lf 720660063086346376) (lf 105565196386356) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437233557518980268054) (lf 14027448523) (lf 140203773452495)) (node (node (lf 35736342749213) (lf 126458467762266) (lf 35736342749213) (lf 35736342749213)) (lf 105016045559963) (lf 51133398294605) (lf 138555110064320)) (node (lf 127005875298467) (lf 106115691372719) (lf 61029942616103) (lf 3309873))) (node (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 15637979273) (lf 130307900350669)) (node (node (lf 981871590655615122) (lf 119858981978166) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136309) (lf 131955422773452) (lf 16175194289)) (node (node (lf 6644097059) (lf 136354743648356) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 1135028616763637916) (lf 3211529)) (node (lf 97318121824393) (lf 1581121) (lf 66527500755045) (lf 3277117))) (node (node (node (lf 954862087519248530) (lf 3408255) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 129207314800843) (lf 9298240007367613317292)) (node (node (lf 14832345243) (lf 131953878499386) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 14832803989) (lf 1711436585126035516)) (node (node (lf 95119098552483) (lf 139654620758136) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 140202699579599) (lf 3178773)) (node (lf 102816082649251) (lf 4765294659) (lf 16712016103) (lf 3227975)))) (node (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (lf 15906218155) (lf 14295867589) (lf 131407546245323)) (node (node (lf 963870386419851410) (lf 117659019165736) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608667668) (lf 15906513101) (lf 132507192090831)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 52233044189211) (lf 17114800369)) (node (lf 56628540137507) (lf 69823350956063) (lf 13134568224772871192612) (lf 3408169))) (node (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 15503909063) (lf 62129722662957)) (node (node (lf 1269787) (lf 1474612) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 13893198023) (lf 8855513644349823500462)) (node (node (lf 88521357631641) (lf 138553095848026) (lf 88521357631641) (lf 88521357631641)) (lf 104466222637210) (lf 68725718605853) (lf 3219847)) (node (lf 1035927981128999074) (lf 140200686117023) (lf 13208364209916567371814) (lf 3473717))) (node (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 127556637982856) (lf 139104396091621)) (node (node (lf 2214830107) (lf 128655075131446) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 1745043) (lf 16175145137)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 69825364451415) (lf 3195149)) (node (lf 128105521160357) (lf 11806208975238511067168) (lf 66527500754985) (lf 3350935))) (node (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 1053962173263995074) (lf 62129856929871)) (node (node (lf 12684861589) (lf 116561118134336) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 1761367) (lf 16980484285)) (node (lf 125905692565667) (lf 139101174472877) (lf 1144036915261587614) (lf 3211543)) (node (lf 837765199746654370) (lf 13356277955) (lf 16175145189) (lf 3342667)))) (node (node (node (node (lf 1679517) (lf 3457381) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 1026937276964839618) (lf 1071986469458493610)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 103366442524820) (lf 8707854109071898132676) (lf 132507192058031)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 1558297154224209946) (lf 16980582593)) (node (lf 96218610196643) (lf 69823216672815) (lf 128108474179749) (lf 3195179))) (node (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 1035945575865442498) (lf 68726792429613)) (node (node (lf 10404224882845128286226) (lf 131953475846196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 16040714439) (lf 13577312605488510992464)) (node (node (lf 105563922088088) (lf 1917034) (lf 105563922088088) (lf 105563922088088)) (lf 1548349) (lf 139103053766869) (lf 3326211)) (node (lf 26940786663461) (lf 140200551866543) (lf 131407143297191) (lf 3424567))) (node (node (node (lf 117110136283283) (lf 3375485) (lf 117110136283283) (lf 117110136283283)) (lf 11215908654132681343016) (lf 58829979623499) (lf 139104396091565)) (node (node (lf 4093911069) (lf 139650191573046) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 1794243) (lf 2039929)) (node (node (lf 29139809902627) (lf 131957099724906) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 69825364418639) (lf 3326221)) (node (lf 8560118005452542083208) (lf 12953575585) (lf 66528037642281) (lf 3473729))) (node (node (node (lf 87421443301523) (lf 105563317338136) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 5436448837) (lf 62129856897071)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 1540282755446259734) (lf 210015244632158)) (node (lf 125906229469349) (lf 9298023808194401697964) (lf 6778806307) (lf 3244315)) (node (lf 4094009387) (lf 1630403) (lf 15638241449) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2440093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x251c473825d071a0f423b1c33506760eec3b14b3993ba0a3a0ebc5470a8a008a0eac1d703aa116a59bc01f00420df259ac12907912cce2e786e1141a16e2598c2a1053a03dc0354b2f8762021415f4b2d91da0d0c4814b2b85a22ca613f83890555210e42186dc964f05cc2d24b2584f209dc46344758a56100423a4b238af215ec4aa476190b61d82590c3f908e929de2da8a770b212c7e1d6872e963b09e41474b1b8c5a1ba258cc25d0d8d2c5e2e68590900b214c402481d90a62072586c39304ee2a841648b0c962b17d43724b138dca18043954b118c66294c57286e8961f16043428aca961b21943df82ac8f831f8c3e04b0b8dbe1c92508ca110dfd1f7e41e87de961317345298ac50e052c1e56286fe960b17bc3724b038346170a580c79b144a1b8257fc38705792bf62f185c2907b20fc41e4afb8bee28f257cc17f0bce169a57bc38d0e012bd63138af095e7001c00584e295e315ec2c94aef8db60aaa4cec2ad133a0aaa3b2c76500512bb631486e893d327a43094aeb8c4a1692574c3490dd926ee00289bb0f092b9e33d86fe90a3261c3198850955315e45544ae593fe217a571c86914320a3a435c86b15c321b441b4adf94fa1bb256eca7d0dfd2b6e42886e095b31b9417f872a95af022418280b295ab19cc2c085b495a709dc1474ad182ce27f2567c1bf0d812b3621b85ef08b12b2e0ca85b6943b065436e85b7143a210a564c39314f60aac563c8710f7f214c3df4ac590e22b0e4298824958309743604abf8cea1bfa55ec4e101992aee4ef8592957306bc2e447e1835e17123a4c7490fc12ade34285b4956b09fc1564995932a2072559c2f905392ac634285b6955f01d41c482ac955b189437d4aab8c5a1baa554c1950b712a9e19f829c954b15ec31385d90b211cd642e87348eaf1d5c0144aa384ee0ab2540c685150127061a083d2932f0b8413c8341051d1d563aa801a90a3265c42847338e662702550c3530dd920d602882908d2300a43488769102620d254fc46308be26f2382c38d0e091fce42d87f287030fe4246841e86ff0e0400e837e8573055415c82a08e971bb442f874b10d6269254ec1a903c12a6e24b84930b452a660d685c4952f1a7c54ac1ad0b852a4e17d82bc950710f45414a918932107a4e7c543139d2a3e3788a8d90be21063a588410db92a2e1ba829e951310d42e04a718bd6170a3dcc7b914e21b82543c19f03bd2a160d082c095071a742e04a8187261c0253fc6e914fb283c42f4a7b87261c0a404c8531011201e436880694f30c443724a7793fe206253ac6030e5529ce3b388330fa5129e25284a694e31d2442c4a6f86be0a723b5c8150e8300a43a0876a94db0d241924a6b8d1a1bfa534c2f90dc9299e32c80228f33214c3cc4a65941e2062531c12904920f22530c30314bf181c3724a5d82aa264252dca550dd9296636985aa947b106c2d1465d8cba28f252bc3b3143529564ca87b494a719ec528c5790b69293e2bc85b8949b15e433d85cd0b6d292e1d382be949306a42e14a47877a0cda522c7db07b11e5e40d8796948710dc2e04a41849200c251fc7b30fb5129e25386fe8f67218c3d9481b90c6206a51ec65f004528ee4c5867b14251eee3dd886d0fb11d163a288508ef7216c3bd4a398c0e285251bc703095a1c023bec85d0ef928d61b28336946718cc2e689fc94630dac19b4a2f90aa209c2db4a2d85f20afa3cdc3430dd91d1e3a3879a94571b743d8886d108128a63318022944f1bb4512c84f1447218c43047438e8621843764a21941e1ec250fc15507b60a7250ec7431045286e17982be94331d243dc4a17909e218c3d982929007218c4014a15861e1b923dbc81f0f6d284e3808a11909a283e436886a941b27fc4264a0b90a2214c41d479590961e52504c3230f8b1d2c3e247ef90961fba503c52d0a3127764ee87b2940b0be41604a03886e17bc2e24a0184f20d2414749ff90da20824fec5790b2527ee1b8802293f3169c2d2849b0cb6008a4fbc4bf13cd27d635884bf006127ce0fa862293e315ec313861293df068c2f885c493db1a4c31149eb8af618b430849e990be20a6436882893cf093401849e58ce624f24d6c4d309b226b24f1c9b91259278626c897693bf206c4eec863109d267603c80771339276e4408051116d209e41f882693b305742d449d7878215c4387481f8e8e207a4eac0750559274e0ca82aa93a3127430d49cf8a82008a4e6c3bf0679272e1b789a89393187431182230922008a4e3c3c106691d8e02380ce8eaf1d8c39bc01b0e6e1d5a4e2c6730b6d270e399804d13831cc400249bf88e218824dec00500361cc442d87549377216c39849b989b226de2698976936b0aac4d9c84d136321b43dd49af8bb2164a4d5c9ab0ec126b638889769357216c3fc49a98caa194c01149a786be0cda4d2c3990e01268e31989a186a61baa4cfc56f12ed26760cb819913370014014873510ba1d8a4ccc7630051265e37489958e8a21924c9c6dd130e2104436884c9323136c4c7c4dd001926360d185c49317174c3704989835217124c3c5d90dc126162e589838836169a4c0c2e1119125fe464897d85d6223a4bdc97911920b844554979859e0b54457496792f2253c4ac85cd12cd25e64bc89490ba625324bcc5cf0bb2255a4bbc94312eb24444b9c50b1241) (q (ReplayFast.packedGroup 6 0xca43e3822f1885204613c834915d21bac2448a090a7a036c072832505221ed43e4453d8a7a1cfc4084a0984f22822624c9950dd5311e2fb85a6988b0bfc5d24c438c1a079a2d5c41b0b55310658e834502be26f261fc279068a0a4439f80370f02030261ec27906921a0c3478231128224f419185e90f921db43da8869163a2114375815d15d624ea61dc04d052930e613c83490eb61d843c08c3915d21bac29c853b0eaa28261a2820114121ec261cc27910ca217c3da87c518720c92307c60f03cd30e613c8c1d052201340604c37904e1d7a61ac8bf0cf622ea619c5eb148530c62bf857d0e6930be342893e902b0b741a0838d04f21ec43d987c5141e1f6c19283230e021c0c1e9810d046212b406b87610e821e1440a81350a1a158a616c9410cea24fa615c4030b4d30a60ac81f6984f242c1c488de984b210440c8592984708ac11a81c297c70ab45bb8be300f5308633d8900983f161c3b34c1d84f20d1c60dc0530521306612886c6982f17842d247b982ce17743dc8b1c982b059c2cc4c139136172c2eb85df127a250421b8a430cae1a7c2e285090b4a055404481b298230b9413c81670bba1b84427881b0f661f1c60382930afa15fc2bc857b00a6013449e893f0e661d5420485990c6a2504607c4370bd6303634985c09817178c2fa8c09927a19ec4a04c0785ca0d1613c8344980b18044b54c018b4a300447e4c038b0e1f1a600c15d132d284650886e097ff169c2d1822103052ff604482be868b0d145fdc163051d2fe63a4887697ef17d42d24bf584ba0b741e84bf387320ab25f8c5810d0a1f1c5f7c86f0dfd2fb62f185c097d7018c27a4be9873a0e6c3ab4be7817a26f2405c25d10152f9613c87c697bf2f7c05f4be38ef21d925f0c7c710dd28861c6881714421c0a5efc77d13312f765ee82eb05c222325eec89305ca22ba5edcbdb05b20b944554bdb911a0b3c44748178682205a5ecc947125a155c4904bd784fe0aaa5eac56f17a715c40184bd1896612f422c4bcf87120d0c1e84bcd9126176c482466783ea199a5e5c06706e60a7a5e4c8d70c5a234a5e3c9530bba22a25e2c2470496056a5e1c1ad0b912f060fa8b7d0c392efe5be861a976b17ac2e04ab18b022ac25a3cb4717692ef61c6839911912d1e3818bb1168d2ee65dc8bbb92ca18b44a94bb992ca2ecc4a94bb7964618b42c84bb591c229ec4634bb38af61642436c86d12be18b44a64bb187321c0a554c9531152257455488de975f130435d8bad805615da5d0c12701252e7e20b845294a7218c4a149e593ca24fa51aca35111e0b4c43c4a3585d20b4443e486d8c5218cc4a548639242143c440485b90b6239a42ec08d057d216e3758349116d20fe003883e90a70d24319884514aa1baa425c5790f8d212630d880f0cdd20360ab880c908f177c370484582ce2802421c5cd113d20fe02f883385420a7c10f8184902f09e416e8167051d204e1c482d107a1203e30d82170c4520361098182901709fc1c482d1032a0aac3ddc7bb07a11fd613b8ba08fcb173452947e3874e28d23ebc23b173d006e3eb801a800b1f5c00247918fae1e42014c81300511cf6409873c8eb720cc3ad473f90661cfa39dc8330e751eb641987ac8ea720cc3a9473990961ce23c6c84b0f191de642587788ee7212c3b9475190961d423e5c85d0fe91e7e42e879e8f1721743c5477190ba1dc23cec85b0f391e4e42d87928ecf214c3b347c790c6210a3d3c86310191e9643187c68f0721b440542398fc608e201dc7e300751db63f187ca87eb205c1fa4115902e04523b4c817101d083e41f820e8dbb212436e4767908a1b723afc8470db90fd63f283f484731e9c11c420f8f4a083a08ac783022900ee3b6803a80531da4014475b8ece00a200dc75f00351d663ac801a8e7f1d6c00d40058e7e001239ec73d00091cee39d80048e731ce40024b118b9a2c42539c67b14e529de2bc8a76966715e45994bab8bca2d025d4c31916d12e9e17e8b2e95a317445684ba58bf61b925d1c30b14dd2c862468b208e6315e42c18585000a05b4398885b0f112e8636d828102d6164a5cfc21104e92e7607d8551173700841c24b99887a17225cbc86b0e012e56237861a972717140c58b9185562b1c3804b8f88de1a9c30d4b8d932225da416c83f10592e2e00880b4971305f40114b5796ae00325c3c28f0f6b214c3da482b90c620aa5c2c31516cd2e0e20c85aa9703193c30d848d0b452dfe091833696fb1924325802296f707b419a47618ec200a25bcc21703f12dde11b823505552dd6072829096e7055c19a475d8036204c3ae4b718c521baa5a9cb530d7d1cd639a800496df07cc19a47e990ba1fa25b6c01101592dae0ac833496d300440594b678bfe1b925b2c60712ed218643188610dd52d8e109833496c310dc2f9898d931a26425afc5f30dc929ce33e867f005229cc1d14b5d8d0a1bfa4d5c9ab00512d6e0fa833496b3104c2d14ae188061314229482195c220825abc0c5066d2d563608b538dd62d46511883894cf10642d14667867a0cd407689c88cb7196c53346658cca00843334b4f83520af2412c853104a16da5a6c5db15812d2e13f839906492d264d28701168f0e344644b45835e0b125a1c01f003a19a25a0c4350b892cfe1d085610e052cf6412885310e21c0259dc89b1282) (ReplayFast.packedGroup 6 0x1d743d5878f04be26840b542298cf6173431982330452293441086c094df0c245374c89823e0242643c2ad04660aba642c04b04fa0a42641c01108ad27162c089c4990317743704c7f8ab629aa63ec6930b8531ee2ad86fe93bb27741484c79828e07f40f34c718a1622520a5c14b02d931960268738988718cc35f4c3f89d20a4261ec85f0f0614623b6c76d10d130ee2bd8766906b0b7c41a476b8bb62bd22b1c76b0ac52bd60b38af498731bfc55f867b12a930c63fc84c6983b207c3af4c0b8d061c02514c66114512fde3a6800e9677003c0e2c1c9038a089c1314ae98b021f1a297c4c700361ffa05ec51f0a3202f405c852f1379270e4e18754959f102431a8c14868b0d1445b4a218bd21b9250cc34b141318ec3754815949a18cc56789fc831f16140c785b6864319342f283210c3920462f28a3c8a7b17ec4c143458006251a0afc229038d000e13c800311362cec4a283490a7a1c8c47e838d05ba057c48883450e0628dc3808c3d14322044432885f10d21ed43e28749183a0c941e9810d0f0f1e1c09a481185ba0d2457486eb0a62189440a8817140224ec0ae8bf6868b0b741a4827910e221bc43b87b514461e943a48c1d15d20c941e985310a72040461f415f868e139416e838d0e062884438886f12761ed45118a01068a20440ae815f0a26282229ec003167625141a4889b04f21cac4a08c3b0a7a24446218703146e1c043418a1911020c5c61c886510be1ed43e28325021a26643b38c311276302c3724c398cea24fc33883490dd61894319893b0c3a302c1904a19869209e41718c710f6228643e28869064a2ba408685311871310e488834904f221c443787b514461e9457486eb064a0c8c62a85310a7214ec31286330e7e1d7449d87810f4631d40ae8295009a03043b3802502a7054c621453d868e14f262dc2ff0dc931063da82908a7b13941a482790e0621c443787b514461e9457486eb18aa0c9419186250c7218a431980db0a7a1d643ae801b12761d5405e87730f461fdc3b3815303ce1ccc0138583127a178c2d2815d14020b8c6324c3b80062cec3958941128a226c1cc88d105fe316c4888c7918f6219463e87b5122231041a48279187531f62ad855f125a13644904c7b86922ba437585310a7214ec31d892d17d213642af892098f324440018b3b128a0d2444d827918f631e4432885f141e1bfc3408c41122230ee3b38ba5127630c60b38c3b186131e61a48c7898f70d243d88a19141e21a437f8ae90dd61a0429c853b0c762fa262dc34700062cec395839911a20bfc4a089450692316c4378a2318f31bac3198ba51275316e37f867b160a24f259dc89b04f20c7c38f871d11fa25041c6834105ba2cec3ee87db0fb21ed43d28a0f068a2c7419283230e0628dc380815f021a08c44cc867518b531de51187bc98eb17ec2d24c7394aa2ba2638c2e3106931be52a829098db0c14635c6010dc92bae0ae8aea98d3178c3724c67860a1b9262fc3171609301e2f78a4298030c145824bf5871a26161a08bf490c70e34381480788b6168c22b84970f7312c426740038006250a3b8c41b0bee19142d140038006226c17289b9130a1ee2001c00310e21ed43a289451136250c17286e10b9617742ef893b1282195c3908c0088f716a44068620864320342d2403b89a2218a001c03b128a0d1c4a1889b05ca139438186ff073a0e6c1c688fd0e4225042ef86810cf61b846208765109e21343f787b30f4e201c6038c5f09a613444968921000601f405c851a80071dc413c873700060a4419084298a3611ec28f400380aa000c01a842909fd319613c87b30f4e0a5402a8003017a119428f4c638f4e147a62fc4d10132294a3c3c75b0f0d314e0d582bc80d303ac01f80689827134c49a4c118bae065437089b317ad0d1e26984d117b101f613c8346807725144a1891100762ec43818387071a23f428888d111020bf45fe89728077244428885531222317c4968bd90ab615742ab889b182224ec44082e504f2304c370884f109a21643e389b118a61c043388c61127a1a3c2c285b10b0626643b282ab0e6a1de405e804d00fa00ea630c5e51485314e1c38399071a234462988fc98bf244426c897296eb193437d4347868e2dd262ec4890e6d316e3cf81e698b319342d44c5783ca187262ac34b0dd608041914c41873a0e6c4cc4bf384fe2fca504c92d04f20d2418f885b15d2189424485370eb213445ec870310e221bc3b387a5064a169405e85e30e72160c49e47b9925a09e41a489430f7224ec5048ae918aa1ec43e28c409413219442f8745141e1b8438087030b96175c3388a0917b131561a48279163a057418f885b15d2189462b884f109a1e94620ca0f064a145c3814a09948624f24c2c92d06920c7c4a187b9127631544c28a1910d2216442d86e10c4a172c51e49858692250c3dc893b125a315458e815d141221943a289850dc128261a48b1d02be057413c8291068a250c3dc893b125a0e6c1ce831f10b62ba431284890a6e1cdc3ae89990f4620bc2ad8c591412310460186410bbe1a045084c59909e315e37085cb0b4928263d28a0898ab0e3447e839911a20e1c13c8349122214c457488650f6a0a444bb80511102314e17e8bfc98a329f43814c4f88ca006c3fb4c4d821200e40604c4b8af217442ca4a09806e))) (q (q (ReplayFast.packedGroup 6 0xb745fd4acf8bb62b3a55bc581156d331617d8cc482a708040a94c29848630a2696c1571a5932260218c889be7115c258845a9be30b744294a89951200c2693c0431a4d37be1828ba49bdb0bcc1d982bc9bd70e645eb4de986222e926f3c00702f22cc26f2c35315a70b245694de3880211ca6f0c3bd0579377e04482f7058135e65988d79000e356a66fc34919bd204e1a188129bbb17f46eb4ddb80ca0c341504dd986921baa6ebc3190dc937562f285c29ba70c6452f4dd182ae06126e7c36b0df5071e3a6800f038d37360fa861c992f0d4c64b88650dd5372e40f88550dc137260d082bc9b8f001c0374ab587122ad26e2c30d00ca2e2a6e1c277055d29c634d8a7084671a3c38082331b75370656287069b7f2b7c3804dbd8bde17026ddc5790b6d36e60c4815a9b6f0be45104db58c5a15ec5558593067e36ce0ae829c9b6305540c24daf85d632026d6c6370ea936ae1c985790ba2065459e85b69b5317bc2e14b978cea2e5c5a64da7832a20926d2c6031429368e28a86109b430d4c13b82909b3f14dc29a87369b3b28243ab4d9b86ae366629d86ec9b2f100c2764d9586222c126c9c2d5056134d612a8d349b2318ec12d86c09b1f0f2c6c6c1590679362e02882969b130bec5a74d8782f20a8a6c2c68f0e01360e1a186ea9b030d541e84d7f894a12b435f4d7d872627524c4c5e7131135ee12e83d89af30a8401e8b309aef081c1e841d3858a074c15f4d7593be16526b9c62d0b2535be3198d6f0b2135c641c8a2315d935be40f88670dd135b65f08d169ad72dac0d94d6983520c040f04d67816a02cc01e80969acb1164650845a9ac70e9c6b180eb134d358e179829e9ac30dac19a4d5f8c4e18426aec8c711ea2c3c4764d5b8582343415f4d5983ea18826a8c2a1053a03dc6a84d57853a35561b383690045354e150829d0b4a169c07b849b1aa3088c0114d4f8be228526a6c6e90dda18e41a687549a970c3c18880128ed31da443a4d4989c2351e26f800c97bf127407d80229063147c28c810b01b62f7a115c1a70b8504163808a37020a08ac4cc4641803620c43204d458b1e322a6a1c98713be2a926a0c05f00ce033a69fc045174134f613b82c9055534ee15e82c1024a024a1ffc45b07fe115a69cc04100d934de44688bb115622fc457880b115934d612d87569a6703ec07783389a63155c37f4d2f891a11ca696c21303ed34ae07780ce96730b3c13b8b390dc134a614f82a3061e06122b0c561072e1c1a379c3530de5308e0c98c230b6d31ce6398a0099831aa46604d27823e024a55fc557157d34961a78169052d348e371845a9a4315743814d1f811e0b12027c35b009e0a5a68ec55f14d533ae0da824b19d5346e34287009a3310845994d178aae1c0a68ac583020f161439c4105820a041c3814d13847e09d2688c6cd0e1d343e17e80891495343612481b49a1709741a98b549a130f443758d0794461f6a682c27d0f8d34061198d009a0705340a2828e9a03089c1e84cff85061f1a67ec035137933ee1b582a299f314c43764bfb869e2fea67bc34f051e080c1e84cf58bda170a679c1f3067933c63c6816c99df12ac2da4ced8fb6288c5504ceb84861872674c24d079527360f989cc99cf0d4c1c98277059221c443b87b50f7e1d2414782ab19cb06fc6714c518a62155c6288aa099c70d4c1e84ce183f20cea03cc27705920e4403c82ac98370d4460d49c185920e244e04cdf98de1baa66ec1b30b91336e344876099b3129c2634cd78fce1d340078051081504461d082ad02221c0a66ac63d182a334e24286e894130d645044073874201cc15647cf86ba1cfc3e74af58bb62bd2668c841109928be0ca82d9145e211a667c365066933361af8334999719cc2c08a1c9993090413940df87ae037c1e84cc78ce21c1a662c1a5075e0b0a661c39f16ee1c02660c1f30c3932fe1c982aa957717740b38abb0dc132f62e2869f036515fe2be857f0e65204e12e88129977059c2ed825d191e1f741e84cb9816a02c408c813c996f115c3dc845a996b1c641a24cb38812101c4de4af182d22bc2658c6510c9e008a657c1950b060abc03b8738995b0c44655c065053d32a600f801d0cd9329e300845a87ff0ffc258843e9337108c212899a994b0de41bd802299471f0436e4ca187ee10fa64fc337042a0cf264ec3431015282e35f8a0b0dc1326e19b833b048a2de264cc17f0b49325e1a982dd02ce323a64ac5db0af619d42c88c93969a206c41c4af58af6307457a4c9186ae04cc1ec452f855a321c1c8876089031bac374835706aa12042974c8f903a1ed42c98c8b8db60a3a588c2f905ee294a53bc3bd0669205660e85908fdb1944327829d054203dc01147e98afe09ec3b344e786b218fc37542298afe09ec3e341138c6615e42e6867b102a1c0437f81130452139c2da8a771622208c56184851036288c41d89fd0dd61afc07382090eaa129c3b044e78cf6205437f85cd0af218cc2558c8b107620e440e8a230b221ba41f784e70fda13e421344e7890a1fa4273840a991b0be415e4c8b8cf6205437f84ab0e0208a408985cd0af218cc35f87610ff2322c2c8881f10ce1ba424084c6991712ac23f84c6902b19ec2e685790c6621c44378873103a2b0c511883d13fa164452688150dd21bac3608209028a121411380e70e6e) (ReplayFast.packedGroup 6 0xb41c080070016107c00f80cd0ac93c0e2b5852a8acb15942954b1f89a62c7a780c309195529964b0894f12b225b468d8a650d692c7e58f860113c12c7e2698b1e9dfb0c3c7564efb861e0a7258fc9b90bf62c7a77bc0b51de130164b58957160e257a58fc9b9163e002c1c384030b96107c1c080210926356422784430bde181c2a68ef50aa63bdc4a2871f1b9e1bec0c4833f065a056c0c58c051df63bf477fc94b160e252277ecdc11202227c5db89549df7255c4af894d0d0a3962602c96b1152254c60288c51976242a77bcef90aa61b9c77b4ef99646252c2c089489def21b41c38ef7128e1c0c438881d158616444a58949113a2c3c4694ef7874e1caa48ec92b123a14344454ef59ab215342614ef38df60d943964ee98342056a2b2c56512ed3a7614e82a3061a01aa58fc56b1d3a2c7c2fd84d3001615ac1c0870b1dd13bc649089111ddf14344404e9d9dda119c74e4eed8a560cbc37d4eeb934223f2774c4d3083e124c22184c29dcf0dbc0114ee58c3a19245be8e479aaa391a771c125023e0cf2770c24907953b7e08f8043012d3b764ad8531125d28362e78dbb141a1b82343c1930d0e16da76dc26f0bda0782602c62512a60e0420f861b0926259422c8627180927ee011820713f538a60b88e289db317e47374ed78d4a1c3a760c6a514850a960bd82a497cf179c2e140b981722f9a5e9c76b0c4e324a2efc123067a2dfc10a81f88a0f226c2ef8940811b3b042b7870d0e122f4c0d882c5011a141c5e14ec189ba3b04387843b168a3b52760c3c3078a3b0476ac4db00191db63b683249da70f0c768c3c500610b0e18082c29d533aa41914ecf84ca0762741c6af1d050b0e1e28085058533d634d8cf48877023c671408d9a3e0234671843b0019347e1e28d1e9d9b172434fc69d0d3e00c2765c6330dd110ee21d85c89d930e9c19b49e79c0236221d8c4c10252279a1d7c3b1075e00c2763c78d0eb13b1604783c5168a2642716ce2d06693b0e12e8b549d8306bc01886af17313afe355870e9a03170c0d88a8899fb05e41504ce38d5e1ac40184cdb886614220cec3bd0e1d05160a2822d03fa0672139c23d04e531763458cda93f7018414f479383520b02103c37313f506fe1a98d0107a20a3c67b81bf033b06743c9816c820b0e4c2d8858319f903861a987dd10ca21c467183d313422a84103810501c231724cec7bf0ece160c4ce4ebd8c46203c6144ebb89c2003251fc3d1147e0a3a75cc3050606004a5bdc36d16f53ade18186e485b70b6c43f82d510f90b6e17682db11913ad669d81a1001933f61a982c904ee1c04438886f10ee1ed43df8a230e920aac1568aa1134233dc1488d0301ca122467e4eb382e6169a583c685160e2ac2758c64f0bc62fb42e18e5302b2188a757c33f1d5b05c414e4a2b902e15e45154eab82f216a20f8c1f100613aa60f2815a9d4f213c3704ea582ea0de41514cd18b023342751c33b0242033a750c36306c2008a74fc5e515113a7637d8e9b86de0db4011445f88be1d5a74cc04909e93a5e268892093d315ec555862d13d13a56357870f097a1722749c3a705793a4644b82eb11f11a463808a370d2135de1068d769d1f0b44140818d197d3a36067802302420db40f483349d173a2c44e85d712913a2e2e785dd113d3a264a885dd114d3a1e19d83351a57048469549b58bae06544da86e09d0b17ac34e8e83886a171a740c5790b9e164273fc4d509ae39f61508171001939ee0798caa9cf30b844c54e7784f20b84668ccd1131535ce2bd8d729ceb08841514e738e6a1cdc13d8bfa9ce3075c3354e6f82fe32642d3849b1aa139b64b58393120939ae46881951279024626e80909cd3087c07d83829ccf341c6c14e6580c20c2414f4e638bde1142730c9a90c39397e1b7836d065e008c4e7846d0a553976652865714cd380616085c51c02170a5a8cb510d7d396e1df8335048e1c3a5bfc12916fd39663838e57958a36ea6e0c67b1b8229320fbc6210c36091c0fb4e55848a07da729c4b707fa11ca728c5f10b85023604682c49c9f00240494e4d8d621c3a709c11f1c25392e31488bc9c9314c43744e47818e0cea393c6050e4d391634288bc9c8718146fe4e41868633e271fc57b19a11e4e3c98788832f06540cb816a9c7b0d5412d83d09c7707941124e3990de2692159c39904fe0aca71bc07f001938d656e86e89c671ba453e8a7a9c63044c45f4e2f842209c2716c1e50c2538ae57b8a7d1b0538a60d181de9c4f283c57b415182a2079a712cd831c4729f44314e218d0a36aa70fc8ad04fe22aa70eca8d0dd1386e16482dd111d34de45788ad068634da70cc125078d385e00e85509c2b23bc31988e89c27010c0664b178af22c5a708c9110a6224b2707c445088e127a0edc25103b53836257848b099d30de61b8ad49c17069415e4e09827a04fc07880110161381e181833d02b206d2702c3b7078224241a088f29c07115c22c8493083d380609289f69bff00440f14dfd802207826fdc24b006135f61438df8999717546654c95837a37da5dbc6271929000e143800295e30b4c6be46b58c162eda317c62f15e11ace07580228a9b1acc01786b48a93152400f854c9bf306f41a24cbb85ba32ea6fbc6fd068937d63198b54945f175c51740038dfa000a55dc2e51575357e2bd8d5e97f7)) (q (ReplayFast.packedGroup 6 0x154c5d78ebd180a251c61c88711586271278bcfa101252eb60178bac9663134c5984c758cf636aa5dccfbb12e106c60d882bc96633d746f889b90c02181c2f78b311e3503367c8861b03ee18842708f43005a0332598c9b91eba17bc3038601089e107c5488df10aca172c201802107021cac5dc830b128e2cc414e818502ae18844a28f191e5a234c1cc8f2496630cfc59887271e2e19d4375886510be20745618a0f1eea26946ae4b3186163e4431084d909c234b47dc8b3097730c2c1c08403145a32347d0818b1b6231d47d5829d0aa62ebc19f861b128a3014436886510be20745078c3917713efe46c888f130a23227dec8f512ba25ac454890b1016237a572cae515d93eee47a895d12d622a44858c9d11bd3ee618583e51ace3e840594df1937226b42f784d31be13ede4a4889f1202205c45d4fb58dc6356a6f8c9b90b963d7420f83810c02181c38c88e71f6a25044a2893b113622dc6f888fc9f6b239c01084e11f6a06140ab86211282251449d889b11fa27941a1825d1be93d467a889089f6b007c7d987191e393ece151829d062201aa711ce230f353ec63cd8a7d15ed3ebe33d8af6965706545954fad8dda3d3c4568aa111c13e767a78f9d11593dde0428030965b1bb43748b2d0c5223bc3cd890497f32fe457b4f179e2e2b147bb4f73927a239c7b988fc9f572ff46bc40a3857a028c1624fa98c521b027d3c8ef000622fa021c0430019392e72588be9f4b0d144734c27984e23d27d0c1271f413e8e1c988e09f43047c2954c21984224127cfc32302160302590c70f164214aa6bdc89b128235ec47e41e786520c9411781e69f3b0d4c4704bc38e122f0a7cdc1ab05893e6603a8880938b24fc4e2893c9f2f2f146a44f95827602ba7c9c90507122362788c6c11e2222725e1c031178600324eec9dd0dc100f601e800c954b2a9449f40cd819a07c4260852a9f23186c12386209f1f05bc0ec4f8d80561aea7c5c6331bb13e264ef88469f0f069c2e44f8582f60a72590c4bb16413e0e4708393118d3e061a483289c3f07ac3104b25964a387a7bfc2c5057a0bdc69f4f7d857a00340d580309ef70e644654f7992a625944b88bb9132a2c6a7bbc8f312b6258c46e868513493dd646988d717922eca7b9c68515ed3dc629f8a90982323cc4b688a711ba242416c838918213dbe7a686ed16362cb233acf6f0cf619d44aa4f6f92ae1a144af4f6d86160a7a7b5c4d3083d33861dc8ce09ed3234c16788b89ecf07b43104f659e4e07b47b1c61d0c4211bc35d4f6191ae18a446c4f5f8ce6342a2b2c5651ebb17ec4dc4d379a6e230a7adcd070dd926d616c89b49eb30a8c14e82f700d53d5e07c80fb05453d5617a82a09ea70bdc1504f5186823d2a7a7c349068622ba608c8f311ba256c4b68c11114d3d36474879b11fd0f3679383cc9e9723cc46e890912b625a440588a68acb134c7a485649e43227c79089489e93137c5484f479aaa0a8a7a2c2d50dc13d0e30085ef0d753d0637d8f3f86da0dbc20c80229a07340c0df4f1792c623744ad8b0f114d35764758d5d112131d663a82f3091a0a8478b852a9e7b250449e893f11a2260444d4f3b97ba1b8279cc9650c5225aa79bc02f078d3cd61fc800c9c8b391445d4f3391be0b3c4624f3185e620ca797c30d053d33762f88cdc930306544e2497992f2236c164890692f325e44c045658aca352278bc03f1e2d3cb64a28941022624f2436c86d0dd52ee65dc89709e5723cc4618909102e229a78ec01f00420e0a788c25d11fd159626985648e4f21b478889508acb159478e87270b3e36e47918031019204a42958b2103ea18742f285f70d753c8e1248eed83de056a6dcc3bf078200c2393cf1d0aca002c1c384030b96107c1c080211ab2110c3938129076200c452081ef077e0ee45e18eed0c0e18047918dcf1b713c8e2a98ef914ca3c943818871103a16444368f1192c6189c4b44eed825200c41df83a903de29043948dcf02b60624302872c8e4f35641c385cb1dda14ac064833309b200c4520824d07520efc1dc815b1786057439386070c02299477c8f250b2a3c8c40c89631e22256a792c89d1292252c4698d1b158a2c3a791c5951032283c7918f21113d3c8e0898d1b12bd3c864ab8955176e2402532c8a912e225744b2896b11be2ee40ca881913fe2712393c5cb0e4e299477c8f250b2a206440f8a0f13fe215479087031e563c8c27c8917156e2452795c8971b5e23e2790c8a91b5e242a78ec56508863c842cf85fb1e3a2c84793803102523c9c01881250a1225da794cc090e013c9e12682450c393c862b2800b083e0e0478f801f000e03342958f2109b215da532ca6512dd3c96489892312a63c8e2858a649e43001c066870d0a553c7678e8f1f825204842954f1d80622904122815a9e373c541a288f51e3323a4475811311dd3c5e07580cc9e2b0d144794f13868a23c2788ca0f1a351596269856494db09e45364f0f816202cc078806e9e1b16042db4f0b922e160448a4f0992da25a44b188a711ba256c3398f078b0228ba782ce6b11353c0e1d9872e98eb081c58fc2f3053915962b2859f09b231d44bb4565963e00bc016800b000e0e1c20185cb083e0e0400f80cd1e060f242b286010bde14ac2a984c10c363be438f894510da251c3818871103a164449d4565963e) (ReplayFast.packedGroup 6 0xb445644d3b8e3e1c7427084df1af2003432989a90dee354414f815500c234ea4e8c9d112791eee3dd8d3c9ea33d444795009927625044738633201221942bc89950ecd40e61658852a06f25a433d89709f1b00b47c65035893a19ba818c6750ce625927bec2f91ef9327644d88d1193a23f27bec59b0b3a16a427084df02f200324e8c9b90bf627427b1c03d10652d465a886e89af33d8c5028c8d024a3c9c1e449d193a2251255ec2f91da628b46468f7d02aa02146bc49d191ce26e43039031137240d44a389d10e4e172c38c8941113623f44f28ec293a326e430388e7127640c481a89b90af2251c4e88719157a18cc47e8d8310ca15e43b3901b84fe234255ec8a311b2406c48287bd165527464dc9031206a251c2e58719128218cc44d88fd1d8619c438789d1078a3b4c237901f003e2af281ad0312067044c49d50318c0226e2817c155001936d66da882310de2ac468d818b070e32327bdcf7b11c5391672288c4a05b245c342891ea0570b2c4604521939e148432a8e1e905320a441b49d18a422744424476d84fe0d0c6c183890ed940a612a867f1be905de33181770b51409e4ab9025920a236459588a2a047255448188d71656228279bc02d1e6d3fce1e1870e9c7709e44cb83411fe6057419182511c754086016802b0d6d2e563558b949e073c0c387501f88de212280ec9c9042a0e0a7a6c11b024a02ca70acf4d0dd21bb470a86330686241280dd01511b1274623689d0a03309ac1f55017803e127455e4c578686288c3d28d830646189462b501584fe1f1a809c67103390aa62dc82a910814046473893b127e18b4807cd8311f940361df900b8cce0032804cf4f0dd5401e041800c8f3723f43cd88e68207040c09a403b8076401648885111101400e288891097df2f945f74eb589b23ad2800c4030b313ffe37d8f2f00c226a2089c11312813b3e0cf8ece9d6b137c2708eb49ffb07d40ad4faf92d224247d788f281e303c4079829e9ff719247f74fed830a055c7f64a0d83162832122c245066d3fe613c88409fef033424f4abd957a14aa7fac30702f6076242ec2fb1b9221740064ff386820b841e8499591ce09e445b462f8c5e2654273434b8c7e0d2c3754ff189ce1d527f7c46d1ab13fb6723846d0c41391e72380229fd735645ad846d1d41109634684250b693fa60c582bc9fcf003c0e44fe59d423602773c4a30b692dee6c08b7b1dcd360619b8335018e36027f1c63f06aa1baa7f0c1930d1e36ea6c0c1ed0045334e511881b0c7a334c740425784ae36026ccc35b1b3137461098dd09b6b206c5118db49fbf0d4414b4fdd8fd6102a7edcaab051a1f1a7ecc1671ae53f5e217800c85db0bac176887883ef07dc0c089cf16e907de10f864d02f2329423681f69fab273c37d4fd3905a21ca7e8c53b0a721d52761c3431d851fb6040800c8b3b16743f64fcb8b0616d27b1cceb1f9606ac7b149d98f66288c6ec8a010c4a27627e7c8b71f9b0b3c4684fcb82b233aa7e4c34904f20c8a7e3c765195f1614657415f8326057a099c1330ead166e2cd80cc9d933a847644e6d8e061bfc736867b1e313f1633a87009e6b087c7b28f3516e93f0e1dd83b900613f066e78181139d3ef653f87009ebb0c244fd4d339a6615423d4cf2716dd098e3b087a904c5385e0108e169e930cdc19d824503f103362698f5d1e9203327ddc90706a623027accca51eb13ee65de8c269f57148c64f4fa19aaa3eca7b8c895032a232a7b5c7b51bc93cd67b38525193d3cb677789209e4b26546b940cd89be033278bc3051e2d3c8626086b8982b30545d988bc982b2ecc60a88a092ff25fc16a82d911253bde4818a7b11ad3bd619886209b9719d437f4b219362370a56ec8d70726240a532c0c90679159617284439b9616521c0c4bd098217221bcc1e902b5033606684d309c23d741c083791ab200321bccf5d09a6107c1bc89b9089e007c1c084e109b2110c38f86e30aca3e847878ef08acb01bc790444b84ee23643b5888e8887172c20184d313723d743008b21128a13842f7800d0e4e0de420f80210c0e062400f806f089e110c1c0844b019a1594371872b1dea03247d083370a560afc19f855314ca1bac33a8adc9deb13642698ef507ca3bda590c9b909a63d74227841f003e03341bc85651642134c270806f09b21b8c38c8f21827a3bda665c27719953bd619b8b6b0a4e3bd46f84f1b84ee2bd2736ce6d11b13c66480839311a93bb61a98b70966f07d419e4b3186be3c024f0c8ff0c5a240a1bcc4d3019a15941bc8499152235542cf8335066e0a8c0658b3090db00c40cf8df086f303342b2837909c2373c20185cb166e107c00f89e10c02181c2f7800d1ab23bb419f835f1df21c9c49d8591103e206c433883910da229c4ad896912c624243398b4c9ddb0cd40ab8fb2964303242b68b208d6b1ad44ca8aaa9c27149c19e4df19dda00c259bc0cd0aca138459b4c398c363e4435d4b378b3e10646aa8f47066a0cdc598c6b303d200321bcc48d070235542cf8335066e3d1c06586b303d23cd2066c9b91eba2cc47b886fb0e3e033459b8f6a819b134c5988f5d1ee226e437d837b194a12341bc833f0e3e1c743718df10aca100c2e586070bde30e42f786071f7a0334790894111ce226c47e880b11a130e65168c8d1c26062c6d8852b1f56)))) (q (q (ReplayFast.packedGroup 6 0x1d9c13b87e79d6e2342205c50d12810fbe33d8c930c6e18d412e82dd0b9a15e440e87991586165461187e5084a063c1f7840b0fce1fac3b0873300360e5c13e8351147d324e6498ad0939b1c4445b89cd1289381e1e08e24939b381c49d447188e2032c4e64e2581922cdc6a44e078a1a24f44a086331c0e21947754e0791fa18cc40e8ad11136298470344718d5a07cc80684710c45326623786ab1931381e2bc894111a2268c13b8a8c9b83385c81a4d7984ee1d9a286c71d0a1932664f98d4898a70afc70382c48a1b22dc4a2892112221c5c4a3893b127a15e447e8bad0a1a23425f2c7030dfe0e1c33886668a1b14346368880975b09dc1c982c9208d2e8613b8e1c925311c40fa800c85670acc4bb423d83c6077c11e81ba856724f4159871f128a2f9415988b712521c646a99032966b37a477849298e460ace49e88e7174216042bc8be5166a24a4159872b127617ec82e893e8567416c1594929966a22dc38882b30ada15ac2bc8bad11f224a4491892b18a60d0c466880b112e31361878b66975b2eb462988fd0b021b6c468893f006225141c486ad18ae3a343de8c4c975b15e449d4b358af20acc2a98717175a2cd445b871d127617d464c82f9191a316c73781b4993323f42bc893b0bea16046bc8c99128e234481d889a9af3189432289631c4a25925d0c93d11ce2f945d08d78975f316c6a44ba1856640245d68b3520362ebc4a08dc1068a0be46468a2d036a001c0ac82b917420184372872b0b3639848204dc1a03640241598bad166a25042a98303116e32340c5894711fa0e346e08b67127535e65f290090566154c82a894711fa234444d8f0504fe35e2837c8931302232282acbe505664154804c71120364024159856d0ad622dc629c2f918a600c2804c9452012419651c88b6a0370acc38b88b720360be4635501b8aa63ee480d876710e21c0c4a34c9d8b9a2d344108aca98a70f0c6298d4897cb2f944bb4105820a32fa5f2d06517ca24f44738c9d050e416e1a29055a0de3bc264ec7190e221c5c4738ef1128a15e464e893a9d1b37748044be5927a41945f288e70e321c8c2a989411d1a251a5f2c8e717ca415482d506f8022181c5e88577024e04745d4505b928e250433d905aa0ab419482a906d8e222512834c2df10f92f96832905517ca1c744794be5a0ca41542a987170e3a24245f28970a0ab239c834891120aa41b464ec9411bde2e9418c8c9ca0db23f413c8841128224ec42f89a2a0d7125c267506991ce154c13c87170ece21c4833c8fd10c6251a82ac2871e9e09e442087b120a91b0e135817d1bfd129625684a50d85419615989769d1b19ec5f74d4d943235325cbc627172d39960038e8c8bbf04a42ef4e5d8bee39721b9c3731cc926062ea8980a0631af48184d6386d2358a61bc581186d418e2ee8c968f770b243dd4e8d9d1a0342814c5cd2051177e01585de8467173c1194c95850e32527f0c5d11fc11a1e2c0868699bf09e466f500d8d5a40327fac26b1fe940c62d690309f0309e47c0506189ee3a5a738c49d1ce13ee618f8fb8a0a70f3c8294979850e25e282fc2f3151534fe2818d3e9a5f0fe46974bdf84462f7a6ffc3131bfd413e32685a49eef19f44cc49d1806e079a351c70f057e1a8c3508f76856713644e8904f056627447788dd71f49416e13c905b11f9417632681f70b49416e5f08af685671c4426c82b2a0b3316c0bf81e303be09940dd4b2b91ba2cac453505791a22cac44d505591fa20d44404c3f8922168a159c9d1187e0acc18586e49aa70c2c5d24c5b82f2354a159cc3f13a2316c159474b8d0a2ba4437870085672514473893d20aa415c2898947122223444a088b70cf60e64380886f0f4a288c43883490e9614ec29c82b2a0af1c6461f50558e4630fa577c5d5032a0b445778aca856728246ec87550ef61e741595053859a0b4c43d4c3f928a30fc49e4f919f2234b431050518e2e246261fc9d1187e413e53c8ef0987f239c61f89d1068a375c7784c3f987e239a710c2f9174930fe61f8e21209b2e941828ef0987f1c5c71089d112222e94163904f209a352c7788319187e34da615c15d185530fe5928f4f20a21ef451187b3187e3eb2828cc9d2049413e54d84cf096a4112826c45908b6328425f90459e6e1c3a626caaf11010ace3df827f16961d9c1918c4d02a606641594aaf84fe0b4c55742cd85920b3443f4e21a08a1c647108944a01332744a04e21a0123884188904b89b23bc2804d04b201224f2825c7172089412613f8ca3165541168228113928a24ec49e8113128d40ce8198946a08b136471082c70e4624f44a2893b11ce251c47e89210af20e3482288b7132a411e3b380e0a08b0be418888d1208a2202620cc4101c1411613f87c70f7a2bc25f2c86317ca21ba01fc03f01d601aa821c5d11ae538864e886e49a7724ec4a3889b11fa24fc71088d093a326e44e887111a7540f645c86271179379e45c888d169a22ba69dc9b90bf634ea2cdc59b05f2138426f800d02f2379c67e85a900c228a269dc9b90c0e3e944dc8607127a34ec4dc89d1207a410638e90310e3e239c47e894715ee21cc41e893f1136172c5608627127540fe40e89fca07b26e44e8871d128134ee4dc89d10e3a136438f86e3128234ec63ac93b128e226c4688c7511f940ee13f81951af3) (q (ReplayFast.packedGroup 6 0x1bea436c5c51bf6170219cc72b0196178c19c802d005e2d0421a8e9f096a398c20c8d491d362daa2a1c4bb096e170219cc0cb0bc6150c436850d067121b62f1886d139f3eac4e7486d987e031c5148f410b450ce6326904f1e7e1be440683390c41150e2a18f3f187e03244364f3f8c9a2dd479f85a2987f14ac23a848d187d3fb682990689bfb181c18c8dfc975b0c0c5d64feb8a460cd27efc9571f96257a7eac9031f8222827e5c5810c253f062ea8ac090db35240b9886c9f4717546854be184ee2f827d0caf10a453df633d8b90865f35541978bdf092214aa7b2c7031e7329f4375421b84e2084410d83349e6b0cf477bc4e103de351a775c5a70442168a772c27705920e82718c8bb118a230c71888b89d6f007c00e866e9d6b40b448a4e8d893a19aa723c1bb03c1099e1338e2d834a0782705c8e720ae23f2595c8f316562422122c2450675381e31688bc9b6b023c0184d9d8dd6366e49f862d1275347668e8f190e0534765ae8ef699b3116422b8493099d335e81388ee855b0ab45f98fa2906b239c48888fd110222dc1a08834993b23f44a08945127e3bb445b4c9992c6230c484896917a6229a5cacb9512a931964808b0712052fc631286f71c592eb61dc8e0a972b255c44f862716992af616482d111192a8e45588d7119223645e9888e950b40f445f499d85922a8a2b0c8d311ae189c46c45438a86273c514817d0b49032e26c80ca8abf087c0c4453b8dce1caa291c2230709102e0448a848197032c49043a198de1bb2065c40b0e46102c38c840b0e3e044c20582b307422e8c0bc818106be148c7a480cb1a8d148e2b08f5d1de10e86205872308161c6449e891108161c7c29188b71282251c49f8945175a18a42c082770e962fc43b38e1d07420e7c2af88650a7214ec6ce452388161c6449e82b3081615847508d81128e0acc20583a907560e1c55e85231e5222dc468889b006221c413b82cb094226722b0c5611a912af65c2840a8d2f0c5c5d245618c9e3fba291c3a705fe137c27082bd001a2dac7f58363196111c60bf8efa8817148c38b8c650ac211c42058d3b1279102e20585230e3a11c46328561127a0be449d8947127e251444d85d11b69148e4a0852318ca11c42b086970e221c9c77c893b127a23f44f288d1193a226a291cc6508e21584159840b0d2e1c4433282f9077a37845ca8007001605640aa8abd067a355c2b584670a46067437284b51fed2e562058c650ac22e52649c3bd1b91319651c840a975f0a0c39c46978e56158434b840b05660dac77e8baf0d2e102c159836b1dfa11c42b082f9053a055c63246978d2e1caa3f4c7e912b931966b083871847251c47e893b128224fc5cb889a8d2f102c23885610d2e2e545d7c93d18ea25025cac2f91ab6137c7b1469785660dac1878efb053e05ec7a48dd3007d11c6159840b08e23524342c1f50d0a3b9434b803101920cec7fd8d548d33180c37246858d3207cc772447185661a1464c847118451a162b082b30816352439581f5000e0dac6b08efd0676031c4d48fb31eca3fb22b0c6850e2e15824d5c65914cd1586159840b0d0a26ac2b084e11a9205e42fd8b9495e3007c5784b958b4a169c24d8fa115e3007433549ab88e231344d581b91a9227360bc8ffc93570be47be8bae8d0b1a147784981803a06044fc46858d0a102c2fa8a788fd3242c4b8896b12ca237c4548f39206217544c0882115811a1620582b30ac21caa318c3110b3735546ab829f03020184011456186d61c4428685610b361bd42a18fc109c23eca2cdc36b1b9e28a43308663018e391c5188c9b03de0f2c094802d08e91586286836b05f2166c62d829d1f8228a40638c9a8a1b19347e080cd8b5203342d2440b8816248219cc5250671102e49e891108160acc2868561116e18c44a389ab11fa25141a98671172a19fc33e89e51dd6219442f87b50f7e1a1446883bd09c21f9e26f900a8d0b09dc164807910820a443b285830b0a3192318c6710cf61a144a0893f0c8a186c3f3861c8ac31c74388863112d6158433a46318e221c742b090308a1b143447e45618c9a1c442fd904f0b46106479a8e9b1fa914363f4887110ca20ec488840b116e0acc28689470e2225144d08b951355143615985610e0234741c38395133214344a284e1154226846cd84890c4a1cdc31884df127e00346ac8529166d14362b08d1d0e020e543b087f90726234438e89410a1a226c2ea8ac104ba1b142418cd89253327c0fc47e991fa22dc3f487bf0816251c4e6904d11360b744688f05125127364a387bf209a234413b8af10e9b374c440442388463f2a0e4c74d0eaa003c0b181c88fd322dc3888945139a0acc20589110fd2175444d8ddd1ddd1fa65ca87e91a16226a5cac6250c5224fc2388b951847381c0184b6786062d9a4e6c8b7135627325d6d04d11a1273620587bf1de2251c4a0871d128a04146f788d0820b09dc1648105175926ae38b8940925309dc65f47df8d821f7c1ec47e99bba3bc23f3c4e1125114361818def1d69102e45b893b11fa248449e840b122214344e685cd128e19ec3f3889b04ba324c31a86370fd220ec43886c50ac23ca468e84c7072a26aa3f4c16705ba15e440e87990f6a1d9c3f48c4b039209f420387330eaa335c7ef47e78c0e308c4388f2907261f9a611c6070af2) (ReplayFast.packedGroup 6 0x23064bc897b118135ae2ff8eb29acf17947754d479c1a11425b4d02102421c3a50bc31316d126de50b86e08acf159c4db4d3392c615ec4a843e587c20f946b34ce785ee0afa650c26d02f6078a64fc277182908961868e6e839709ac1f581cb044932764b488a71582242264cc7b314463dbc795895098df234459488fc984725844a7862d12d930561a989dc979b059c46047b7902e1edc3b54b9b91ba2af45cd4bb7912640e445749cf91a2273c45b4b9d8d5e41124e7c27706a6273a5cdc909114e254447988c304ba059c1a08279147d2dee6508cd896e7349c1624adf85ba21e2551c3531dc91bce1a986f304ee0b246374a9790423f024e7cc6f0de5218649088d111ce2204557834310c21ef23f3c92111a2239c4408c9d18ee2aba354cfb711d508ae354822a8ccb1a9c80f452983520c0c0d6ce01169d03263548622812b032c06381ad005a15b41e080c90e323b5c38884e10a520cdc19e84d90cca05641b48c8d1b2a0252294c0c9078214a20d6c0cb0bde031c3f3856b019606b427089ce9523365477841ad806236e435881ac939f031c3f3856b019600c4494c6b1001a10c42e047e7818e032c1df85ef0fcd03c6078813c877f0efc72647e78062032c06386af151115a624a84ce8aa31efc4ce45298056150a197cadf0dfd031e063855101960cbc2b485288d0b374419d4551819617bc06380cb0a4e00c41b083671c250cbe063855301960cbc2f4871d0a4e352454b8031019204a45bf833d166e06b419f81570ce2251c37f886f144625146ce86eb0c4a305a293c4bd09821702197c0c701960cbc6a485270aa200ac0948b370d7217bc0d64551806207bc19e85ef06c1150e494833c86cf090c12385c2865f031c0658381005e00b46a48527035e363a120cc9912a105060f6864b0c39031e06582410bd205046a48a97018e00b45a081af0e460f2a063c0c7019609042f48d49152e1c740a0838706c20eac06485430fce36942a889cf1aaa0d9c19784cd04e21a144fbc5bf0db11a1619f85c30ce21a124e7c0070676055c7d9801f1eae11d22a8c9ab187e05e42a880f91e8d1f9e2f485c10b8a19c40aa815906760cfc1b489f90d0b251c380886f144636744a245439a9205047e182410e3a032c2f483610756136408d81250192031c1c38665067605642e186711546150c4a34665973a11d4258c01f1735031e6a482410e3a032c2f48141070e1a1434981f5178212c42e1861d018e0d847e1818b0c4a0cec1d5833f0cc9158647e856111a119964a286eb11a221943df88fd0ac334f445b454391fa234444d8945116e150667387008483090406584d90a53317c77844b188de1a9c4f94241828235240658241005e00b41e581af0961148625d84b71571119e0f4833a8483032c2f781410482032c1b083ab0e550d864368a4113ee170a120c0cb0bde05040658d49048210e42e18a41075603241b04439849a1ae21b0c0cb0282352412083870346056419d8e9b0a8230fc61143398c223f4c38042419cbe14840fa86fb0676031c4d4414189b2090406585e9028200b4017869d15110506391871d09c2032c2f48d49152e06b401886930192327c19b833d02b2050400f80fb08e905061c28c8d18d60c4404ac095028204aa120c4d901960ce438f84e106c2090421c8d4908ce12c62f78b4088cf002c5488b6b1d42125421a8e62887300bc70b85e3168210e474685a50b46055424c81f91a6510e6353866717da10e4006424186c2032c19c84e108ce14a42f780cb0e3e385c74684b11dea06b42df86b904822f14123833506be2dec0c4452988ce032c270800d0bde10c477a44b18bc616942d18ef507ee12640068ea116e5119e1b080cb06721c7c2338dc11ded119e77b864f1fc90d8619c80cb09c21c7c1b087e709be0034294866508ce17bc21a8b4109623c5c4f7902f16d6100c5d1833f0e4e24fc295893b1b3a15ec4328767103a112c60a88bf0bb62232295c95112d223744538f1b118512c65a08b6b1d42127c25a84b10b81119e01784bb0a86119c25b8ab90be23a846b585c88a53137c27080cb0bc62d048178b6b0b4e1064750436186721c7c27080cb09be14ac00685610cca17bc77a81ad0b7e1ae41208f97048e3cd419a852906be3a841b08e0f03120c540f0456186721a5c778452b89c2032c71289cf1a8d0ce626c852b005e00b419c80cb0bde10d454484b50ac235240058a911cc52a8e5d48ef092bf414c53245618a56032c017802d0bde2a2425a86a70ce22d040c584350672138426f800d1e2e2dac4f7833f1cc6100c20f849b0ac2373c39545618ac2257c4b58fab1215257e49d8aa312be15ec5e68277117e22bc5db888c979b20543e38bcd0f7a2af465f495f92be22f22b0ca850ac225ac7a0890a8ac32a142b0893b12be3fbe313894092bf240c4af8add114209743dd4f17835e2ae45a282bd09763c5a7d5c8c51e8325944548bd312a51f9e27086a70fcd3bde7128cc1006114ae295872a9deb17142e0824b0d71273e33386a9006114ae4e7852a9bfb30b44a34a6587262e42295cdfd0672032c270852b0bde137c00681ad0d723bdc7cb833506da35840c441ad8b8606b40ac8a65006137f64e780cb0be2138429584df001a068c2e186b904822dee6fe8ef08a572dec329846d0df63bd42954f3f8caa))) (q (q (ReplayFast.packedGroup 6 0x4418980b100ca25da0ddc08300fe004418980b100ca06ec5e885ff0c0a17cc303899f022506ee008831300fe285c09c842d0376103a216c1711d9e00c2207c011062601fc058826580b200320ddc4db0ae5020e03f8a170272004418980b100b20194152837504ca0034207842d0106008c0bd826b1bfe3d642f98607037626e438a8574885b10bc21685738ae606fc2bb440f881e01fc00883130162016403282a504ca0034217871f12ed103e008831300fe02c402c8065054a099400683750a12020c011817b04d62d946ff4083881e115c2298605099241ac24a86fa80ff22b42688083054a01fc1328ed4837700bc25981bb08a63fd4207802280ff01fc45680830626136c1ed8ead00190a961898061010304ec5c5407f915a021c0418313002201fc26d800d02e23b3c018843308a61324103829c80ff22b40438089010601fc18980110102027c09d88c700620a94207800d02e23b3a463c02f1cfa002c20781bb1fea008a040c8ad010217fc201860700fe022404389b90c0a172c189801117160184520840f007a05c476780310e4a13442b78ebf14de0a7477c8727067e239c4a28e1114263874432827f103a3dd2456c313115a019473f48ad96ca0202132c17106ea3a720d2c9770e32044a040c0810272021c6e28a3912ed020603f8313002226b45c588d9034a00c4219842d118e001c04081bb07d207820d2c8d900fe0c4c00882651bfe07840b881a50a0a22b24d6c07f06260044032805900c2027c524803d135a115c216842f0062025c1328e2c9493002c0b88c5b150e00c446384331c0526b601e840f040e008c13589ac80ff0c4c00885f3034e01fc018843511b2116402c84b51492290c04b407f8be60c4c0088e2900fe049409c800d171610c4030845908ae124c520c2072032008a0d3c1a704ca0782509ce110dd926b647081e107d60aec0dd48e1805e00ac13281e114820faa46cc31300222e2c22c84570276124c152c207054a008a456c1bb005e00ac45648c7801a025c0b881a103bd22b621f8009012d21863198c4914651ffe03f813916d91f9e40d8d73144615ec7ed47bb8bca168a3c8c53d02f21e1e26a84d700191db61858bca8d63019c1888e7b0169199614f8d5700ce0884011456786a6097467683d08a570d4c1c98aa101c221a43da87bf0e920a3c6728cbe89c31efc07044df8726284c7a244818f221ffa23ac2d3111111be0c085a488db1ab47f941018202035c3c343c791260bbc43f424189022c62111c57b11fd06fe26985670d6226e406581bf0d4a088c5f683c71cde136412043c789a610d4065424193721c6447e89b90446134c59a89b90446134c06585e3037e1a9404a85671dae170c35882410e320f1c0c58717135a11b454a88e688db0e1c4b488dd114e230c12e8e050f75090626989b9019606fc352822309be178c2e181a31d75088e26989b9012a1ac42b380cb037e3b5c3528719135a1c5c12083c709be0e1c2f785c3031611bc78f8ebb08da13840d1815902aa1874337801d04463ecc04a8b25128211d45cd88e711a2315c7464475921223844648bb711fd11be70b8dc118521872120ced71cde0f142378b8f202e19920dfc4d909a626e4120904d09a626e406582410bc602544d685670e2e11d438c81bf0a5a24fc61f80b711fa2504473894511a218a43b641bf89a626e406589ad0e2e09042f18d490e3202540df86250b4a05740bc88fd128a3d847d68e4b1ed621920dfc9b90e3223f426989b9019626b438b82410bc6352429581430e32162c04a85ad128a1ba443288690f6a1efc3a488e7166a2c943f388d91f2622fc55e81be8fcf23441c48abd102622340dfc1bf1a791ede68386ee8a57068c0b98d6b0b4a056c24d82170cd511d6269809501961c645ce424189b226e470584d3019611d43858d4904822d140428ef0848311d433889ad13721c5c393871909a6025406588fd0482365443042419282239c39388fd0fce374c12089f9127622dc44d8f4f197511d64dc84d3019617bc38b8e0b0e3200b44d680950ace1c3c6d48387078a048426f84e10b86062c8178941115a14b449f88e708ea007c78e8fb31c1e14ac3db901118ee231a456c8fd152232643de87db115a231c7df88aa918f2af45eb452b8a56258a456c8c71a7a22b2746cabd0f7a2f5a741cf571f65382e70589b909a6032c358870b0bde2a22705c9b909a6032c35885670e1e1abc01845e18bc2170267ac1a319e93536705893c943328647e88d4c97cf19fc5f34e7582b206ca737ced11dad397e6ff815503753936060832899cf084c0fc4be7833236ea161c98903521b0416189f48d8306a45f3462b810a339a12cc62b04b21b026d4c5f316072c0c6a446b18ace134c4dc80cb1c9a092426980cb0d6236a2712c93d11a223f449d8b898b9e3d124fcc8e711a20e2447e45d3927a174c4a0497d971227e2494c2d512f915b638a88fc8ad709747f345678ad615b401884d30ace032c2f784e112512a5647e894111a2226c13f83891026315c3ed49298d622a544944e138ec20d543aa486190c225123dbc8d311561edc4474e0f964a22bc4498af511fd31be63788e68ed724fc49d88b70ed6226a1b0c02b005e0d8476b4e019d161b826d2c1a91d0536760fc8a769b1f196c57d497b87863e6a4bccbdf1ce9) (ReplayFast.packedGroup 6 0x3ecc07cc03f16860cec0fa80f8830b0dac1108dd1030a358419d89f7081e002c090801f16860f2c311802f08e5085e10b80851b9e198c326836b08e2019c04a86250e3a1c4438f8059007e0cec19b8f4903ca0e1c005815909c6280c49e8245121625ac4b288a920623f2c4148672848b19d4380886f10e620ac41e8fcb1faa3f7a10bc05900ce33ec0bc80f9801a136c7784067810a373c07c8a2900ce33ec2d084f481f303e40428dcf0e3a0dac10b8245004619a403381f51a51091602c849b092e134c32980131a4620fa10bc0851b9e1c74388871f06d6358419d8121042e0a7c2698d40842f0cec09082f91a961b8c4fb83cb1dc200bc83584d10b86359207cc0851b9e007410b84d3081d0216388805906d61bd41228e87010a075c10984ef0545021674181570426003420a80f9010a0a7c3718b58882b01ac011829f1a52126437185a2848b14fc0634085803a03e4694405986d60c4414f80611956025402c840f053a055c109871f0e220214122802b03f226a40068023005a1c74235861b0d762d7c6348dd0848b033c12283cb066d103e1b58664810b1c444a3836b06220a7c030829d1956025402c84150426008c0ab800d0e22103c5ec8685010a37445d681f913523ffc235861b0ce2166c19b83870e0d166e695862b019d10561b58d6106760eec067408586d60c4414f805900c232ac04a829d0b3611c40bc8181145200346e78415091e168c2f18d5b010a033c19b8ce1070e331c30d468586220dac655829f00b2103c8268873107a0c441b58cab012a1c4414e829f00b2103c5ec871d00c22b3c4a0893b0d0a14b46e78625135237f45a68dd311351a1604a892d10de1e9c28d80b71ba61a12207c311081e377a567c71f11f920fe1b5829d053e20fc6e880670ccb3a8c6b0465386d60c3c77e8f85053e199402f80670ca6326c067802b024207e46b04aaf97a23362078ca7901e2022422485088f9f17747ec420d85260a3c071820d0f9d12ae535868d095616ea339c6731f8111ee326847a952b02e40f3415f909a26c40ca82d910aa209c2eb85b70db60abc155810f0b0616ec0c7874700ea01dc4cd873317ee057a548c9a90df52a1e0ca8701172221c436d8da6945709e45154a7596a22b846b7423d87260b2413b823c94df00740f68e6094cf0c3c5104a49884214224e1ca750dc915f616e825d02ce0e4c53d8277159221c451f818d103a1ed43b3834f06a22b3c149857d1385043651082f9021903c61888ad717fa046c0784a41886e2b3460384b51de9289e7338bce942b05fc2d085638026116a29cca270dc112165ef85a880e701cc169c717128d04f600e854e80e7288418782f90dce1bf409e807284af23f44688881155e239a09ec5e9090a134409e410d8e3a01ce2f48723090a2a4453c84f711fa251c44d888111a2244449d894505a60e4c5208513012a239c13f834300e614e42b187c90fba21c41928257168e28dc08681328ac7234444088fd05a61efc637818b140501ce468827f11fa0b4c50a8e231f62219425687bf00e62ddc2b14a418bd21c8c47e88d107262514242893b07ca285442f8a0f0e0219c46194a158f361ba458d8625127e1a4c66085c31cea1872111cadd0726088a4fbc33b066a048467449bd984e3ee47c149ad979223724cecbbb12e11e46467839311f512162428179182e17a462d83110d9231843c88ef0890b17a453484850bd2104c2188af91339267e484853111ed267665e85e0890b003426b898f166907062d1841b1de104f638e894514d2234437283111102248403a8717128e0c2c47e8393142a226c163893b038219c4349813d0e0224fc438886f0c5a15ec3df8a231f7a0ce474789d51fc62aac073848507e20a0c4de41c18dca0c2c47e8a690e2e0c441638ef111a222044908075128e0e4c2e1818b05621efc438834714f504f633886930e0224fc438862d0af620743df8bb30b2e0704158411781e6045c09e48ef86ce39d22a8ca7b0726154443848d991de23a43f288ea918f2d247c18700915b22dc47e88d107262672403cf8500451ffe31a8dac8233046409f47bb8302008a2bbc41b09ea01242d3852982ba0a5a249c1670bb618cc6474455883617ec403442d928224f45738946881f136c817829c87cb38444a242a58f661f1c114829704fa1ccc1a8875484a716243e3423d86a6310210fccad00ca1be4652841709e9072e2f8852883772b044358b4882670f441e98253026506960938572830f008c5148a6682f7004418981a704de3b6c6ff8031027205ec1108213043e3d340e5417b802201fc13783131db637fc0d1817b0046061c0d2902f0862104c22a86d30f75069618980570ffd05ee00f8021099a061c20c865b13ee1152041c3130022397c0f0407f80fe0c4c00880b1054a285c0328059027206ec1f2842d081e020c0bd83e500fe285c09c8011062617cc0d3803082f72d946b2845719b2124c6508022810701fc0088313016201640dd8a1702720f94216840f00ca2d9403f8a1700220c4c0588059054a019404181bb07ca04e4216840f001a10c40188cc51aca08f482c817b004613340d2440f9fae14221f2c1bb00fe336c1f282a5002217cc21a84590992008c0bd826b1bfd0f96017807f142e04e41898011081e181c53083e507d23bf4723440f80fe)) (q (ReplayFast.packedGroup 6 0x56c79b80130c4a359450a845b09a2100c1f28801122213b402482a3067e3d2c3758b2b90ca1efc6a6480187ca200440289b110ca24f43748b2a82b7191432781bb17721b9418584cf189a26f4009815b17a21c246b2857103e1056e62689bd00262ee40dd8ebf0e1e1ab430c8d65142a06e40ad8990899f133c2598f371d7d26f618889bc837706ec5dcc2f90b3a29a2466c557119a0e4c47c49ef914e225472488988edb175458c41bb8376193c6aa876d13de26443188ac78f0e3bc24f7c1f502f22d6c79183ca8edb0c2c4de41bb996206ec3b68ca08377193415986450c4a31340dd89bd8b3a1b920ddc2c706160be44de8bb913de2b1c6108bd70a6224cc44c85d503752f5e7b88bd6837724cc44c88e511f619ec0dd4c219dba2452563c6e91f7a21944348c210f7e1d2466b867b11d62354409889e94ff3ca41f28a7e93df256c5958ac713dd326e2ea88988567326c62b8c9b0566328c65dc30b18d1328e0df8ca18c9a19143954c99a01e239a585c18b0b910ace2698b0b128618943268ca119320acc47388b7128a2204488805119be0b1c6344c9996160acc3268645194232640df8c41037e3c4a64ccb0b1ba6250a115c22b19312c2e0df864d0c8a2c2a159c4d3194213641594bd791c6246448f8bd71196245413f8f7c9943309c64dc1bf0c9a19143924529867e14a264cc0310d4e2a22647c0651ea532260aa81b6943f02246ef8bfd143e356a270c4e11a79315e26980ca989300147ee4beb8dea2fac51444fb89f61c0a620cc5f0e55309613b81671849296e52d828e970f03841a98b86887717bc5218711087509162f78437048a290a3f0c4370fc2264261fc93d185f30bc4a3487d98921662166c2cd10fa22ac16f88c895c726841a98fed15c530f60df8946986b0c0c5a740c7986a134c06581bf018e36546e98fa49877134c7784c3589a6412a613c4d3012923b63df87670b02408c4764c17849206e25fbc0311787021c2844a658cf62992543c5ad115e22344628c3507262a1a56fc2770a570b74295449385ba268c1a9849310c927be7d7895a931f263c43f8adf10f5263e4c782e305be224a4c7c8af05d222324afc8d1113624fc665894083e326440f88b428faf1aac35680308def137426d85010ae22f0a2a6c93b1fde24fa261c4b90c350de626d8b670bfa1c744f7871f11fa0de40c58dd71472234445b827709ba1c448178947209e19d44af437994c20de44c789ef14722c9438e871f0bfa05cc827893f088a19d446388710ece160449e42cda0a60b34457447789a22442226c6fd088b1c444a3437989a21c744f780cb0e3e17f426e800d02e6056c1bc904f0b4e16940f287d703de061c20c86250dee0774388894708ee1114226854d0cea2dfc01884c30aa6372c437882b127a3f2c49f4b7f81862dfc19b81250a1127be21b89ef13212f865ea8f2088bf118422f4b2f965e00c25b2c38916c924964928b07124d2f5e7bd891e979f3be43e3408b8116003220fc41f08a12f2e4928557125d10ee2f784370e561c2437285090876338c043831a935717dc4d54bc9914218b444e4bbb87d609cc108833484e709cc15e4bb7987622825d9c19517212eb67b38a6f097634ba5d4c67113912e76333899081232abc66c8509005a0242566c5fb159a10dc63084b519b12e6e13886d88cc7018417b829e80bb0174006446f8cc611ba5ccc4c10ae51eee3dd829c8bdb17ec0c341ad835217b40d64b939a5e12ec30e4b8f83ea168c5af8d2f1ab1298e5ad80ed166d121e0058007205e16f42d242a585ba059c2e8857910361ecc56885951a4a121c20382a481e30c145fe8ddf14c603c245acc3d0dd11afe2e6867d1dce1afa033c02d00cd22ce45a88af118a22ac45988b10aae14c47194b778e6a101439b4b6d8a9203f25b2c27f19462f5a5afc61d097618825acc6a7173112de25b802f03e60cd41268b4389b61364599c61d0c46124423944b7896e2ccc14e44b796860be425b8b4983ea264225bc33506760f2c0908c89006215bc3558509096e188a5a1cba306be0c2c599cdd1053e0cec268803e96372f8453d43dd86a6362a034c3dd06160f8418b8069066d2be617d8a4a95cf0ee46794ae1862e1b921e4c02d005e0f2256bc0110c0e3c3c5d480091c1200b421f8cd887970cec19a8121079515a62b48d6493070c645af496b8cf634c24b2c393141e26c43808d3d0ce219ec0c58e51127924d617c8d5b005604940da8c8c92171c644a3483f89ba403400681b91ff920a60fa833a900f160c3e34707876e0ed401844d789ae1354006841b1ad51ae626b84d5001a05e44c14685a00a250a30bc4911ca6185a337c2210cdd0eae1d583348cd30eac01846658b862d0435c4653860e2f2c10388068c2f185c2e0462b8d26007c32486d909162efa2cdc1a90bda31f2271c91b0a6224d2238c50f111511ae0ca8b32882b10d45da440f9276176c44d43c385ee2ff2122c671172508de34d8c32844b05540d9421787860f146d28030830b17fc112413f8dfe08dc38140f991be34c446640d383ae13bc752408581a604fc07e4067805e0f2a02cc06709ba0162035c2f9053d0166033805909ae3bc2033c71d00b20dac0428dcf00ce085c0c2829f01f201aa0c2c21700ce02540428dcf0e3a1c4438f805906d60c3c17c81850546) (ReplayFast.packedGroup 6 0xf7631483dc94d719fc7bb444b903a1d9c225827711ad299e3198d82832b06545b24a638abe37c24f0c003115d148666087871ab207d42908fc300623b8c5a249ad958221ae4358d30933b31b4468479384fe2f3a358c2f7195518b602d80b089970bec2058990888f132c22c42678bd61f8211fc1a91d0a17ac5a78793024a00c434f823f04ce3e1c22386d886e31c5c1a242538502094a177c727058e0bbc35889451792299c61182d9135a0dc45d3869f0c5a06c420a80308c5b1ac453389e105de0b1c1ed8cab12ee251417789e11792299c61182d9135a0dc46ef850b835e26421b8c9e1128a2f245338c2305b226b435882ef058e287c4a2862d058e0bbc358894513c2299c6118bc905b226b42858a63191e32ac032833f06e2081c6d88417057a13d41c383b30a5a267461f8dbe8c5b249c316892294cf29ac35849e1928a2f24358872713c2299a531c9170c5a244a4f0c2e514c5222e1d783c28d630b1c393888b114e1ac4484488b858e1c9c5e4888b0d6223fa445cbc9058e1c9c31689030d630bac6358c228d1b01943588cb885df222c5e4868d05d22784445868d17920bbc6118a6b8e461c9a533ce071171222e39388a711160ba4177890914c71c8c611468d910a18b444140438086047c33e40438086047c067416b94d61a346774149829205aa51ac2cf144b09dc0884a1588063a624f7c55d072e1c0a146c5791036288c3e38a33051a1baa4e7c35319f1273626386c6938717bc56c49bd886e024449c8012935f0bfc582499f872204c41eb497185f20af450281251c9d25a6092809292730c54582418382aa060a499c5d513a61b6c565492b8bf628f2461c67b1185237e18189c2918b0be458948c385ba09dc1c98bb2913328e400985ef086e29a4048434f8d1e2262119ccd304661d5a0b4c637069e05a464589ae91531a0c44cc3950e01221e4c38a25134521ee13e804d0525103620684ec90f306bc3c3413385d204ca270c2c909c120fe1438ae2906f1bf473648358db632ba35fc5790d7d159e16e85668fbf048c5b446ef932a20d21eec5d51ebd088e16f83dc821b0a9c11140d194ce0432062c5cd17cd017e352861a801b017c006406f818a003202bc0570019016e02d800c808f011c006404180820032022c045001900ce019800c8013002403740cf8012033a003c00701a119f600380ce8127001c0494097800e025a328c6291d85168644c8531112916764cf88fa899f133c4c8897b17aa0afc66d8ed2899f13440448ba50d0911b628485710ade07c2171c98b0dc2175c45142b382f226420adc02f005615cc236409b810a19344a28b670c9a0acc13983e5010a17f46eb815b0c8a18941718719059a026c139891085c72e14395427389ae0212074c0f301d220a2042c0850b3a01b62d084cf0c9a0acc036815b0ca232c432786450c4a0b8c4b4895b126e229c81b8f150baa09cc64e8837141e34c4380892b070e298c4c8427385fe0e9c7648ea101d209cc1f542e382b622dc2d084cf056619143128def0bf619f449e86ef1146221c499805105c614c47248865100a1ed45d284ed05fe100c48285a702ba0f72377c5fb1bde0acc65880d50c9a18945d282c705fe1bbc2ea889913de21e4449853110ca01441a988050f6a0a5c61584ec8ddf19ec6f780130dde26841a98d0b10ca217c5aa8b53113221e44028a0f0a6201442768c7f0e0211fc1cb8d348ddf19ec2fd8def174a0bfc43f88fb00a214c47248b5110ca13144028d9708b519f626785a10c8a189448c8915112a19ec2ea8d0b188a23da2d0c06d128d133e32682b300da056c3228625010a1684267859d0cfa189432282b302b6193403685a114fe133a33ec95d118a24e445488df123e14c413b82cb0dd231dc4e944cf92e2230c4ad88dd114e40dc26745a18b420e1c042806d02b60acc658864d0cfa2e944c8834507c22d6c473467d8d2e34e42fd8af317fe104c006804707cf2e941f383e116d91686042859d8bf6106c34b84d10ddd133e13b82cb17650216322864d0e5601b603680850e3219140ad864d1a6e3d4431282b3099e0f94595859c89bb00bc01581f08237046c07e409b916e220447e8051139d02162fd806d099e056c159864d0c8a189437282c70e32250404285a7082620fc47e83e5128a22dc49e88d11136248455082770baa159c68588651c3a0e441c7867d0f7e3f1a042c2b30ca232c432285a103062bcc04286ab0866351c4f94085800e002c80680311b72271a036c4cf209a1c64267815b056632c4327864d0c8a26446f785fb00da0ef4531406d89ba01b400983e50a9218941bf8085005a347c8358de31d7a116c33884030fbe25142ce8865100a24f448884ed013621ec44388791f4621fa3efc98f07ca26f44b488c312b6229c48488f304ba17541a087de937b263c7ce859d10d21d246bd44cf89a226f426749c781862cda4decdef0bf6106c377c01307fd133e0ad82b31962193c32287190bf62e9420d831b17fe169c26884d500c6055c27a8bdf01de20a426784511ca610fc25f86228b3b3e7437741bb946a21fc44982d71191056e0dd864f189a2ee44de815b1aaa16744008179139a199c79181b88b3b1ab43558619138e00c20adc15b0dc61672400c991158d056e372830b189a26f45dc81bb0566193c3268645099e))))) (q (q (q (ReplayFast.packedGroup 6 0xefe511834914250b7e51189a10c4a1e941c68fc903ca0b7c1df858b1b3624c41e786750b161ecc13c8287063e212c354467585be180c1df8a23134209e43d983490dca0b1c2c7cd450f8d0efe51189a104f21e941c68c551542122453680db0f660efc3ae8a011f921e3c0a38c9502d90efe16f82c705ba0efc58a889c877f0b7c163869885bf288c55087a5071a29b406d89a109123f2413c8c550f660d241df80370eba1d643aa878f0f461dcc3bd89411346163c58e82df00aa3904060802502a61f1a2c7c14702da2a8406d838d050e0c7c0de8fa71dda261463c87d9004a1a0c50780c10a2e1c121dfc291052a0b740a389410eba268c1df414b8b1e052a2f6c5370a7115ae6ef8d0d17f90f9e6c38990877f1e3c0b6437b8c66418a15bc75d0eb21f443a8856b06b90606005867881f31bfc15b870080ef3f843478395167901be38f811280d3040c6a9867500ba01a407c8013128e01dc1bd891d07ca30b45ec806f0dfd01de0818069174a0bfc1df88b680df21bc511893f15da2502034c10300de19d4081806900df17ec1858c5b197602142d285a30302106420982071166008a034c1030bf616d462f806905fe1f847d28a4b00ee349c3278ec880d3040c62f805d0bf626f41a288e700ee2bcc6588bff082601bc634806907cd16d62fd808500ed0dee2fd8a40856f23343c8410380ba1caa03bc8ed0b4901762fd894700ba0dec2f6871f125e24dc15b8def0206168444d8103128237bc2da807714fe235a081cba50bf6040a2dacba5058e23dc45888cb072609dc461824512290ade5d285fb125e30b40098acd0636004c4a0893f125a226c47e891113b624f412e85d5056e20ec43886730d8a31fc45488bb090630c215bc581100a2b0c2da8421155e142422c845719b20adc26284c908061b1474d84ed107214b44158bf10df509662ea887110e62b0c41e868704b21d5a49bcef106f617ec02e892f128224fc44d891100ee22da497d04f0c9a23b640685a3172618822f6c05d1f490dee33a805d818e17ec23785ed06f624bc55980590b4e104c14e830b054601742d28625128e23e461688e71bd2004c5798acd127a231c43888730f7e2b0c476883d204a408c13f906f0ce6223a497cde911f705e44c88ef091f3413c3268f910b4634bc20c8413005e34b433c48d58bf60c5c3268a3c919f151c0eb86f903da1d8a464c5bf1cc522ce02e8f6c8b3b13543c381f50cf22d7c2ce4897824219f2435c78703ea272441446798c3a188425d84728b3b12c40c64591978a1aea2a0c86b0d89149e19a89f7079609242e1418d9f860cd207cc18d09ca03e42c8818d09ca03e44a380ff1bde1a5c2938f61119e232404a8e2b11cd149e4a38941031a139407c80ff1bde17ec6ee859d1b2a31a408185410c52149c04a88e71c562782293c62911f6149c459459d8196167464d892e8b2324dc06580951b2a374c78a454191ae240c56e88bd0a822282293c3931dda29f4380418d862e244207cc4e5128e250449f8de9128a18a42988aed10be283c55f80f91bde25046e9869711a903e64a380ff0a2637bc2fd8c5f18d2374c08188b301f2225c56f88f880ef031c38f8076820710dc5208ef5014e149c66d4077837a02644a380ff11fa37bc12e82dd12be234449e827707262e443808245031a21c443b8bd912421ed460f87490aa2306c1eb810300ee26ea1dfc95f12790c5e18b8ba50e560c540098454862f17ec18b40ff81fe293449040ff81fe2b945268ad9128225ac6fe83bf042f085c61a43bf8e3223f46e988d120ca24fc3388ac504ee21943b38ef10af62a2449d40ff81fe37f40ddc71911f903fe44d8ae51282293456c896b0ce209745638b07037e03fc6ca88b7127e234470d84930c52289c49d88e71baa2a241df8af3036503fe57286e70ce225ac56c8aef15121c9c00983cf158e06ec58381bf12820974526893f11a224b4440893b081e19e433b857b13aa289c29a853711ce267c1df881d0ece03fc2c8859305060a044cc816516ed2a265718dd481ff03fc544499f8fba21944cf8e130dd527564a0825d15ca25ac587831f037e19c449f88d1125a220433c867715da01d4432885f10d21efc40487830e92267c64889d5070e1c3c2a98aaf084213fa4eace3d13aa0a0c54e43bf805e00ac2b983be961f0f3c59688650f7e095a583cae5079e14ea577ca4d1de12b1e56c896b149a300433885c3035e2b1a572c945185a1112571c41b0f0e05542d34a4d949a2b664f28940958b3bb449f4a9d8eb6117c3c080bf0a390c5e37283170e5529363388c0693a3226c49f893b11a222dc313857b18491a36188868c92d725042f789e491b321544268827141e2aa44d288d8876302245fe8d5b03ea3f0c66d83b10972188a4aac5e30b4524c6349861c917f17cc54e48bb93de1d8462e8c7a9157015400089d0911b25ac5628a4c90431a042ad8a108fd30d9c71786d88ceb0d1404a88e68b4322ec44686fd117e1754455459d8fd219d446a85a10b3a308412e88210a623c2c4658f71122e0e4c58386290a2a0ce2410c8cf12623ea44108b0e91ab2554464888f11aa235c7b08d710ce525564aa8f1907262b74572906e92ab19d47e28fbd10e218a43df8ac31206255457788a0950f03ac02148ab915e22ec4558abd150d29fe4aa88c31205) (q (ReplayFast.packedGroup 6 0x1bb4699464189a625d2306c33f06be1bb4479437386ea0dcc54845ab90e221bc3a28a230dc21bb474442d98b560b6446845ab80fe226a2cdc07f061201945988f0115160a84448833f040e229c13f841709ea1e1c296849d091e05e43768f91113a2edc4324487890e17122c2cba70d3e3402286c43718c217943578ec510d9138e21b898c881717bc62f89c313790c1e180840a852b0c1c14a85f902fe081c32c8b82891327240fa901c82fb16ac0be81d688df179421b85c514ba169a1cec281175d0e6e47188f319f223920f6c3c1066e0cd45ad80c313521c440f686fb03ae2e32194ce5310910c8e09c8e37142d0bc64c185f10d4a170c0d18800858726440aa85a484f309bc13c429582fe0a7213cc3131c8508fe6ed81710f0d08be13581a11f1d082e1ba8b1e8403175c37041f78bca2a24364881082e71c44034415386162c120a5c06108de061a0a3ca890d4a2352085c2e51901036e82788f90a1a07da060c48f0c41027600182e51d4d014602885370a6a1d72028c6ed0dd20d5c31e875c8097206442f85930dd6057419f8efa804b12bc6974003819a251c03e8a2306921bb4001853713c5000e5118dd906921bb4244802504f2000c0de820a804b1ecc13c8349052a2c7404e87a514463764376848901ca00942c5804b0e7e19043c0877500a20b9c3e3860d06460ca4085803702960302028c09d14460d243768dd909121ecc13c8295004a162c072804b0c82033403e87a512de014446d87c70732036a028c27900fa027451183490dda376424487b3052a00942c580e5009619041618625028e054c44480511022246a0a3c0cd00fa25bc04e8a2306921bb46ec84890f6609e414a80250b16039402586410c4a051c58e82c7071a0b743a588a5047e25620a9c099054e033403e896f14460d243768dd909121ecc13c829501ca012c39b87c302a62c7206dc60d1f91012e3d9827906920a5451186ed09d21ecc13c8349052a1e945118dd904020ca401b8c550216009437680e5163a0b1c373804b05ca0b3c173889b00aa1dbc3bd80c10a26234406d83e4809701f4025891a82a73254178404b828e288c6ec862515f600963d9827906920a5451186ed01ca37642448b1d00fa1f1c01282e70096253c2bf8ff0804b09e43e38a231bb2366c30587b306920a5437680e50912051c58e809d019a01f43d28287004a253c4a9864105ca3da41008c551136166c1948949006e16142c1873b0e7a1e043ba87a302a6052e67c8054804b288c1a486ed01ca376424487a504f2139c114873f0eba1e043ba87a31156079c2988024828f02744a040db8f0e05cc3a88ee8813b1e943d98a23069209e46ec86ed16e22824244814709ca036c29b814b163a0a5439f875d0eea1e8c04e88aa8297036c5118349019a28243768dd9091214dc3ae878f04f21f1c6be814a81b703341438df9045e0e6c5118dd90c660d243768a0916e21e9406d422f80fa304c0a3ca2300fa051c066891b14321e743bd8d9912de138c1a48dd90f4a1ecc13c8c950e0a0a5402680250f8e054c192414789c6288c0668dd90c6628241a48b710dda1e941cd839d123e325406dc70501b63e04117814719e21e82382ca231bb20d2438286ec873b0e6c5118dd90c660d24376848914122dc43d287b304f2366450c875d0ef61e743c7822f004a0a44172816d0002051c7cf4025944636646ec87a504f201343e380c1021600921cdca23069203343768dd9091228245b887a50f6609e41438b1d052a0b1c17282e701ca226c39f875d0eb21e043ba87a3115601343e38025070e054c7998b4f1a2a25720a9c39b073a054c72640259f9229b4012815289c7288c1a4807d019a1bb46ec848914122dc43d287b304f2144c67c853709c6247c39f875d0eea1e8c64a8757163a0a5417388aa8eaf288c1a486ed0a6e3764382c48904f2082a117c34904f20c947c0822f18f1082e10587c68d0f1a5430e42c395d22562066c34914461bb416186e7037e0f94066893b08362762161c34914460efc376853700fa250c066893b1bb212243d2827905ca0b3c17082e71136234447e888105861c6c49e8941100e2dc431d875d0f8e1e8c2c28a94877f06fc49640cd819a01f45118dd912860efc2c7c71b11f90efe3d9834904f20b842c740cd94461a1a03ec0cd00fa288c6ec871712820b7e319893a8417082c763814a819b03344a34119877e033461e407d8e0a17d44a082df14460d2406689470e321bb429686e7037e0f9426a8dd90912189418f828706fe1e943d9827916e2282449f84d10f0e056c0a18757058e0c14148807d13b201243ae841d0f4619e40f381e502b207ac05b832300460e1c07e811905891d5e3c381bf0ea22d7c33c8ed1083a0af40aa85a88ea307940ac8aff06451c163d98a230e090b7e3d98a2305be1c1637282c71bb22bac50042df85be03343d287b314460d2413c85f50bfa30f46ec862512822dc438282911c3623f2382c6ed127e1b9c1f2852d09aa0c7c02484f5083a19e40f289f906450b7e48580cd85be0334354c72311f9033651180cd0d0f3e2c4a04025804a0302066ca231bb21894066893b000617f433ac5a502e61e1a066c7b314460d2413c8287077e19d448886871276376431280cd02ba0a5434b89da8d0f19d45118f8b0e46250233ac2df11f9) (ReplayFast.packedGroup 6 0x5c426984f50f0e1354201841b082e24ec2ee8443128a329437d82a30c4a057438289df0b31110e49d85dd037a25fc382884f1036110c0ae8dd10b32121631286791b35110e42689b1109e1e9446882a31e8e0cfc63789f911ce062c13f8ea882e31b7c529800712ee019422184d301a61e1c4a28171127605e424282a282e314b40de897f0bba214429c8941067e05c415144438a5a1b7c5298007037a25fc4bb80650806106c20b84111276177439e8945194a134c0eb82a312f2084c0ae84430af619e449f473d927617740de870510a214e456d884f12820cfc3128d9b10360a8c0ae8dd1189624c449e473b8dbe3a5c4bb4447886a111a1bdc5dd02ce26da0b4cdaf10aa1d1c42787b310360bac36f8a53013225dc0248065116e0dec0b3881702d20a4c14b86db06a20adc31a8aba845f0c040588cb9045e1fb2316c01106021cec0118df3082208640d087ed0c5908660ef821903c11cee20b84c908b504765e881a50ae60474059473186022e2a383c6670f0d1bde0768ae68ddb18cc12e8d088daf0cfc1b48ba916a919d63888bd88cd7395c380464f873e302a22bceeb0b46116c22b8a9b0cd5115e2d1845b08ae193c3dc42738bfa0bc413986748d9f1e1c26a8b8f03ea09cc30b85010d4a2cca081c3790e3a13440814659805e00ac2b9419b8eca1e540cd42d785ae274a321c2f919f9003600689351c9d183e20d83fe8c1b07d43c345ab862215222cfc75d105e190a229c41b174a17ec1ff84f509ae114a256c5ff0959166e33d89ac81a7034c3c3457d805e1a845cd413d804204f22b8c3bd16e6291a2a4c06519fa1e1a280c6a70c4512b637a817c891f220449088d100ea22b20bbc4f503ae05dc3c3446b88d6176c421446b914617444ab44538156004a21cd007015d0fa6755878687bf058c1ac8b38879b220c2878922876f3a6c32f86fa876b25b4555894e86570b0415f818b06550eae4a189dd116d0e6e5ed88a52056236a1bac31700d10b6677882b1928e2f6441b88710f7e22b403887671282251c1ba81030b420ac42bc82d886eb0c6456b437393a61cc2195c3871cb1038616480e10f7e0412184c94d0e3a254216ccbcb122a24042be889e8563252447f889d118622e2115c07505ae0ac20b8c52d02e225fc0bc81550a9208ac56d86250182366a115ce8b14e208ac5e38d9b0dd2219442f8745141e13444bf8bd90e0a1c0c4498393111d03060ab80c0815302a44a740c181820602115c5eb18f90896452894f12b2410c4b0420792522c020f8cd59091e0602054c9590af202a44ac4143858225a415e412b93623532094ca05191a0f1404940a991e2241c452904911b502863028450813f188c25c8b3280c317cc11540078b36134416c8061044a001c19f80a1000e081c03f82d911a2166c2688061044a0d7c04f89ab00c2166c03f82d911a213441128007040e0d7c04f841908de174a04fc33f013e141c19f80a187ca14e44a2409f87ca133404f84370bd6303c2288403046e30cc2d586710d3e021c28485530dfe2f1c7bc409f87ca3a2c370884f14461bb41cd895b12a209fc42540078872007c11280610b36134427b88d105b201fc18480991322136c14e829f02f2055c05480070272027c33e8421086e10cc19d803106e63a2c1da870f0dc20cac3568793109d001e0aa81570042007c09480a1076e021c1d580070255028636f81430e361824050870707d20faa050c43319b602847014143886e338c2e4412982aa055c0a1801f0dbe04a433e833b03e210dc766872483e31b7c27b809906ea0dcc21085090142380c30483df0c920f32094c4f70132021c1d58509084210dc1b940a9932205540ab814309ee026436f80a903e2114c09483ab07d61c9436a86cf186618741ba4453828619f419d845283e30f9436f856f0ae21c6c38486f703e23a2c784872715b502a628089910286136c27b80990dbe04e4054867d1c060cec229856f0e361bdc30444538aea12e426083810c460dd221cc59b0612264414e81751eb90fa6664870e87bf1b5c1f543759d161b8442689b1141e2154413884f1aba07fc4a343739d161b844278855109a209c50789b115520cac13f89a517620e640ff8111095a00060008be2865723ac474846b112107fe3d2827f134a2ec41cc8bf3198604442568be3005200e43d187c716960cac0ff860e844b13642cd409f8a12027c14f40618b361364390806106ea166c03f83090dbe2a2c14e80a9013e0dcc017843319b608945e884b30982114c2cf860c86e701841848a8b013e0dd414e813900fe166c38a88d105b215d40188509084210dc21783df07d23224132817902ae3a2c6b0824f0dc219c446c40618e7601fc18486f506e618942cd871506ea0b6436f8a8b053a01841108a291eba36c424d84970cb21cf421b84390b911cf60ae8e8b1df21b84427881b0b2624ea39dc07f0b36134438a837511a20c2436f86fb15160a74030854b0042125424c848f0cb21cec61c889b127a250449f8dfd1e0d1cee1ba807f061211bc21b8db11ba217243108439999210e41f54659805e10cc112845108a6028466d84c1056618362e486088b370b64468897500ca0c245458f01040e105c3c38cfd09ea2f7c1508b31091e3e44296833f0b361c144278a230cb209fc3064705990224ea32cca230f8e))) (q (q (ReplayFast.packedGroup 6 0x35645af848b087e2e7a052c6df12ee226c0a084d71276018449e8579012e251401280d3116e294c20184170822008c03184d30f0e020447e82e101d202943028941130e39dc42788e710363a6c5568e8081d3056408e86250cf102061898080814b1cec36f8a53012e25144bb8025082e008c269892d00c6226c0a084d71276018449e85790022034c45b88fd05c2029432386fb0e263a6c0798947132a239c3988bbd1ad90296201893d0af2173c4a08b7b130e00bc4278275103607740ae859480c31b7c4bb8097128a009444d814109ae24ec0698a530be6029420b802300c6134c3c38061034604dc63e85c31716250433886a5058e0762052c5f3002213d422d80630f0e008c54889a90346122c6ac8f9106fa0f8c0ee4097804a1b7c4bb889b0282135c49d8a530022034c45b809709ea012403180230f0e03a407e893d0be6116c26284cd092e122c4a08d590c66176447380a50006078441c8c1881fb135c49d80110af204942648469093e2e7c31284bf13e603f2092c5790b5a002c008843f19062e7c3028e0d20d625046ac863301fb2654546885a81d3002c27a804909ae24ec00886df0316068c0d0819f127a23442e78277059e029460a88fd01d210fc0188c8302723d340e883eb067e0eaa074c011099234645cf40a5858e0c4c18088fd193e234204bc0250dbe25dc44d814109ae24ec06988b714a6105c011806302e21e1c0088097016202bc7ca8301025a03a447e88d111ce000c3ed89c0812f1b9c04b812d0276029407488fd1f3a0b84443894111ce390c00182511489025e3988b8b1dbe025c18980fd024a271c1bf41718dbe25dc39d889b09ae24ec06988b70f0e062c0d181a1127a23442e7857904ee0b3c36e875f0f82209c15784fd149d05be4dc816f125904760d181a1127a23442e782771029009644d8171128a00840fd86df12ee135c49d8a530022034c45b8641125a009449f8d9b0af605bc08e81a7128232dc2ec8403102a350c145828910f9069e2bd801104da111c0bd88fd06a62aac432876704ee35a4468411d89ae366c49f801d004224ec00881a704da135c49d893d0b9e24fc00887e71046213c37082c7059e0b84721811d11a223f40c5862d1b760ebc3518c3e834f24f42e7857b128232dc20188151a860a2435a416f927e15ec44d85cb0c0a17cc4a0893d13ca1f9c4118839109e2b547868fa91cf21084113825f14ea367c3d5402582e2251436f897709ae24ec06988b7004a172c30285f3128224f40898633051a213c73c86e111fa0b1c16788d1076637243c340258c82008436f8a53002205bc7298c83004a11620b7c1710dbe25dc26b8a5300221e1c0d3801d004205bc70f880f16fa087465b8cd916f616fc0ee41d9928e2f642ec8a10834f00740f58e1f101e14045be86ab022505c636f897709a61b7c0b888fd12ee050426b893b03b2069c49f41d9803a008454889a9042a06043c341a78dbe034c45b82e112ee0074010857b034e21c40ec8941130e213c3e38277132a1e1c4688e9b03d21d8a0ecc0210cbe1c4c37d894717b23a6c43188e6834f00843a28767130e26541db894082e31cec49686df02820074529801106261c84135837712822a4449f8715128e2afc4388ac30df628a4110893b1bfe07642ec85f3031627120a0c6df12ee294c0b88313060223440d381e30a7e12b449d80d3116e09dc47e82c702821f243ee8213108221344c389410e2608be4a38bd91635084e00e802111fa00442bc857b127a24fc2f989a90426250465b898708222eb4427867911ce27e43d982151c75084e2f98011088e1a4c5df8d2f1ca6320a0a0c2770f6a1d143b38f45130e15e42bd858d128224f449f89970d26050447341e38e7623f429680d3116e251409e81bf1542251c42f8393161a283c27d41a78dbe034c45b8a5302e20c044688277062623f4163852d12ee075c4a28353154214e452d88650ece163426b893a82e314b436f8a530022034c45b897702e2069c0eb8023128a105c24a845b0b9617fc30285f31276250449e857910a218cc3748e1d10ca0a2c81f41a788861b7c4bb8a5302e2034c45b826b03c625040d3893d042617fc4dc893b027a0c8c11788d086470ddc39d892d0af2250413586df14a6004406988b70e2a251c5ec867b111a2fbc0c588e703b20e9c5b1422f927a15e413b82cf1325084e0088569005e18b404141a7928209ac01080110be6135c45f81a71bfe086465b893b11a2084c0b782210316100c20884f304ee0b3c19180b1006201c421a82af08b21ef425784b51036187c55241e388861b7c52980110c0a078c223817a83c7110c36f8a530c0a1b0c49d801103c60884109815d04f2062c4bb817101a622dc49e85790b9e1c844a2813d090a100c20884f30b2a08bc058881911a23f340388b20890b24f449d8011190637cc210843f149e208c40d89fd137e366a221c6df12ee294c0b8801109de32e20f1c60504da078a0b8c06301ea2e2a069c6df14a625dc069823f1135034e36f897714a601940de817116221ac47a9854910660cfc0ae84d31276177422184f50a5a2f7c06980c1128a366c49f8f250de1110e36f897714a606f40b884d31622152449d85dd09aa01947a98dd102ba1ac419f8403082e32944a2848510f905c60de86df12ee294c032800712fe) (ReplayFast.packedGroup 6 0x1b9c0df872b0102180c02d8c2711ce251c6eb80b1116e01f43de848e816328e4040cc2711ce06fc373872b068a01cc62b405b837e251c61388e70dce1cac5308c571b6e37da024c93d1282226c54b8f3c8067353418c8256804b0bec0d489e6801f1b7c4bb8a5301a622dc01281bd05ca003c28380331276106c02d81770dc2213c3d9841b0092018c51484ef0b5214a437d405b8dbe25dc019893b0836003c4a08025037a141c06988b705ca294c4a2809d0dc2239c4278a230f660204058827711a2018c024841b09aa016c26980c10c4a16a40ae880d052e0cfc3b140c193421bac47e833f05fa0e9c5b58e928163106c040806300921b8442787b3052605742d385a90bca32c449e8cd1127d0206370884f144613d429684d30f0e2b6c5768625127e03042d44033801e250401281bd0a0e1b7c06988b705ca25dc0b38081006602c44a2863310a2025c2cc852d142902c60198025037a034c2c588b705ca059c382884f0f660a3c05888e7068215b41a240b18dbe034c45b802505ca162c382884f006625dc04b80490f8e15e449e81670f660a3c071884d141e21543a386e7001e25040de8a5301021dac2838099063e02c438a86a511fa29bc5fd81d7056e13d431a900081631b7c4bb84d3128e2f64051cbe50f0d00ce0078941004a06f4069858b0dbe25dc45b82e50102059c28389730db626542c985950c4a18cc31a89450066134c1f8892d0e0a213c3d380a317b2281c77940a38dbe25dc0078941004a06f4069858b116e0b94040876b02ce141c36d85930c6625144ca85950806134c13b88d10e2a23f4467816909e902067c48940801f1b7c4bb84d5001d00ce36d827b04fa31242ca400f804a1b7c06988b714a625cc4bb8061006602c44a280a3001e196c5be893b010224fa007c0b1093a2f7c312852d05ca0074077800f11ce0d2437888650f6a0a3c422815d1276106c623400f837a03f449d866d1052003a07ec41b0bee169c406833a81471b7c4bb8061006602c44a28bdf0c4a14b406988b7004a0b9413b899511a2028c56d865b0bae03bc49e8787035e2eac7e183368163151c32e403380c214b436f80d312ee00cc4ca8afb0146151c02a87868147009436f80d3116e24ec0b385dd0d7a0b945298099128a14e456d870506b60d641a9863d10aa1d7439b87470f5e1d3c59d40558a8a075c29f8e9b1cca119a019c0250dbe034c45b89770066015449f40818af630743e7405585ca2bec49d857b10822134640403380c21b7c4bb803301021e1a019c061004a1b7c06988b712ee25140588786801f00cc35e82e50132028c0b385dd05ca0a4c14780e306b20d4c02a876f0eea15fc3d687530e7e003c31e81c50f2e164a058c2e515f624ec0b380a3051e211419f88e710522d6c6ac80ef0a4a225a051c7b3109e3202040c54503ae14fc0f5818080c31b7c529897700c2016c36f8a5312ee018c024802501a622dc04088d104ee025c6c7893a812f0b941bd40818dbe034c45b802505ca294c0de8977010224f42eb86e1109e018c0248097132a239c57489dd069224fc19f8a911289025e36f8977012e034c45b802505ca294c0de8081127a175c370884f0f66288c02483bd0e26028c4a28b6b067e0a5c37581670c4a2bec49d40978dbe034c45b802505ca1cec52981bd010224f42eb86e1109a283c42a882712ee018c4a3834511ce025c1c380a303162ac449f8b7d17822f9457d867109f2294449d40979a361c0449f8671178102060d780a31d0a29c47e18fa480c31b7c06988b7004a0b940de8a5312ee13d4201841b082e24ec2ee816700c21b6c2bc857b127a24fc34985eb0e0a213c426881b0f66283c4d885991916189419f89310102161460684410fd1020601281bd0e7624f449f85eb0d261af406988b705ca23440408947068a2cfc66188e70d2233040fa83870366186c6c08e530b8d02062f588ef14e1018601286df01a622dc4bb84f5083624ec0b385dd08061592012c0fd0dbe25dc44d8a53004a025c20b802300c6018426b893b127e100c04080d3116e23f417080e9082215ec3c38cf5127a173c05888d104ee20546cd8713128903f636f897714a6226c0308097082e009401184d7127624fc20180630102034c45b88fd05c203a426984110af602c411788d08163181426b893b00220c0405881ad0fda24f40d085cf03be1b840ae8d7481d3350c4a040978e761b7c4bb889b0282135c49d8061127e15ec0128a530022034c45b84f500c6008c0528941012e23f41708987109e213450784d3125a1e1c55f87c7128e09dc4ca88d10602324a04bc6df12ee226c0a084d71276294c008802509ea018c01180a512821764030893f01a622dc04b89451b361f9c3178823109e261c16788d102de00446418df308420ebc56a8d891279029630284cd08b5025e01286df14a625dc44d814109ea018c0118061127e135c49d801101a622dc269878709aa1c844a085d9012e125c5cf845b084217cc49e843f186e00b413b89950cfa1f8c46840978dbe25dc390889b0282135c49d8061127e15ec06988b70df61c541b289471bfa2f645f788e680c3009436f89771136050426b893b14a600440698097128a018449e8579014a13d4269806307fe008c54889a90c0a03a44ca837d0f8e1c544378bd9085903a626a878703ea)) (q (ReplayFast.packedGroup 6 0x1882025c3bd0ccd00d61fc85a2805319c45814017802a1c640638bd8802b23f402d8bd9125a1c5c01a889b1282005441d88651242155400b893b081e18cc12040178052016c49680170dce24842aa85591c2214dc29a801510ca1f7447e803511362f6438b894104ba22dc1a982dd158a28244d083d10eaa18943b0838f071623442ce88e68053016c00b86e71c2200d45ec87170b56004c2fd804a802f016c5ec871712820054432802911fa2a8445b8de9002d00a6765893a802f005443285fb0dd218940e0401580b62f6438b8941006a226c49688fd0aa61efc03a80c51242156406b893d005229ac338870f070e02142b388b7002a0d0c1aa83570182239c39b88d11cd611e411586311101005602d8bd90e2e250447e8035113624b403a8553005219c43878387010a159c45b80c501ae24842aa8559127a19fc3b0878514d6005408080170e861f6c09980dc8203005412e8737020218e43db401584ba005431d87b70201021602d8bd900ea031401a855301ae021401486710c3a07943878387125a24842aa85590e2e250449e867f0ec21e1453588fd1136097470885170a6a14dc39b835502021f6c3d283270c1a239a080c3d107aa0ba409a40298aa6016c5ec803500ea031406b8085005224ac70840d78bc61a9476b836117da2bf45c08e530c36203c3118eb11caa06740d9402980b601d40628bd90e2e250401a889b0aa600a42e585d5127a051c3528ed706c22bf45798e9f078a06ca014c029018a23f401a889b01ae0ba406ecde91101035e014805b124201d40628bd915861efc47e803511361c5c4a0825d0aa6035c06e833f0686030447388d11cb624cc49e86a51dae0f0474f40dd9eb60f4206bc92d0aaa15645ec889b0aa60e1c76b8ebf0e1e24f404286ad01ba00c44688c8d126a0554579864309e216a2014c05b125a24842aa855900ea182c56187bf11fa00d444d8bd90e2e250412e86fd0aa622dc1a982dd0ace2a841c3886710be21a476b883d0f8a1d2449e8fc107b21754211863b0c72063c06e8029032613e42dd40298eca1d843ad80290e721d543e987a304fa035c0f383a481bb2b2c1c788350ec90316490805b17b201d42a9803511361c5c4a0893b0c6623f449680c50dd2219c41e8b4d0ce21c3c1c3825d094a21a43a4885f0f8a182c2ac810101ba00541ab80df07aa0b4406b88d1033a239c1938325046205443cf8998820300d444d805b17b21c5c4a0893b0c6623f406286e910ce20f45a686710bb62c6403a881d0dce11e423f8b17127a0ca46de40dd80b624b42ac88fd17b21c5c4a0893b0c6600d444d85db018a1ba4433883d163209742528b4d098e1fe43fd87610e6e08c41aa8165041d031601a889b00b624b45ec8717128223f449d8493116e1efc2a9852d1c22248429a853701ba19c43878387018a1bb416382e911020194372868d01fb113c27a40c580b624b42aa8559006a226c5ec88fd067e0d54060875511a21d8465682350189037602d892d124215542ac85370a6a384401a889b17b21c5c4a088fd092622dc2ed825d1bea0cfc1aa80c10eaa23443b08cad03220e3c062c22b110101d602d8bd90e2e250401a889b125a23f407f893f0c5201d449d8b4d0af620e4511882b1b461ba203ac93f00b62f6438b80ff0f7e1ed401a889b125a23f431480c50a5a384449085150a6a14dc03a88b706a60b7468585cb0aed01d6373805b17b21c5c01a85ab0026220403a85cb009501d601a889b11fa0ba402d892d0aaa156449f862904ba2f6438b80ff15822d5441c8355018220ac3aa88d10c221d8403a86db190d031649f8035113623f43148aed10ce20f4339893d04ba1294434874910be1e0c3da805b125a24842ac80c5013236546008ba5116e234416383530ace09dc55183d9071e2fec06e810108be1472062c05b006a17ec5ec87170dce004c778804b8836115a01ac04b1276031402d8bd90e2e24b44a0804b127623f401a8865158a273c1398910806b23f41a98035127a012c49d85fd0f6a03f4468827715a61d9c0ae8581016224fa07ec04b16ce24ea069c0ed0085031662688b68163026c2d2404b806a24f40de805b125a2f6438b88fd0af2012c4a088b70c6617344d1835310ca219c814881d107a28cc6bf816112422b0c2ac8d790ece066c13e899b0b71012e01a893d00b62f6438b88fd0096057405888d1018221844a040c1867e0d0c03588e7077a291c5438a2c8163012c0ae8035127a06f402d892d17b21c5c47e89210ab215544a08633146602c440c881f06aa0d5c4ff8867018a1ba43b085350ea9012e1878035127a06f402d892d17b21c5c47e8553124215642aa89410096234455380b18b9a18cc2bc86eb2052219443387650ec220743b3883d0f1a0e743fc8b1714661fd420282031399012e2e68633050e15e40de8ab31eaa012c19f80f710821bac814886510ce1d9440e883d0f1a28cc0a486e703f636448098382810316dc6c88196806b353c02d8bd903962344178893f0e2e03fc2f885ad037a23f44a088b70c520d4c562886510ce1ed43df882d059237946d082770102357c3088615028a161c2c481fd055e05b401a87330f1102060ae893f00b62f6438b892d11fa1b9c230851508c62a3c2bd85891276169c2d28af10936008c0fd816d0f121ccc01a852e80b7) (ReplayFast.packedGroup 6 0x24fa0fbc5ef0fc107ae5e9889a83c313dc0638ef90f8e09dc3888bd90e3a251c6e58871158609ec41580ff03c2234416382dd0dca172c21285b703362984116889d13e222820f0c0c71df21f1c13b88d10e22251c27b8bd90e3a372c4388ac304f607ac1e8839503c21f9449d41eb84aa09740f087e514c222720f3cb61001d06363d486210c3a0f2c25d818c83c70d4414840af889202ba0f0cd051335077e0de85d7063a3fa455841dd85ee329433187ba800328dc13f800103fd07661e18ed3011215bc66d414b8bca052c1f341d78b6e16ec2c1842683a30e7c6c241c5932207d45af41c194ee06740f98bd480ab151c02a41bb81da19f20dbc4c11f1a15d20d9c4d1001d06b64c881af03ea2d640c641a781d633ea0cfcd55083a0fa20c8c18d01a7034c19e418386a6138413b8d0282ef0ea43344171874e286c6b18043134d05be6ef800e810315e4621808108fe1204263416d866a0cf41b7804282d3091c1258ae7066a034c162416181a60cd2056c3bd0d422e640d2812302c102ae18980570159018e20d8d670bca169c51e84d70d72134c0c1880d1baa19c403181f702ee13d4738849d0a9e1a94312852d17be03bc1a38345067623d471a88f280c7135c20d8d670bca169c35c81831baa28f4055841b0cb61b2c03185628157135c20d85e5147a02ac5f58661002632da055c4d70bca106c2688457002602ac5d2800f12850596310861d1f1a12ec6fd4163802617ec09ec4d10c1d03665508a5506a631cc14b851b0a320cbc06c84a9027905862ef8d8d0589054617683c6829306641c782aa828f09dc6434141860e264209fc6d507d5040603e8100827b2a8442f87830e060e5c1a981370efa146c01b813c82030a1c4a38787068a239c08086ff17ca30fa09ec3a104fa02fa080c2870dce13441a288e709a6251c47e887110de1efc5118aa1134214b4312848f0b3a114c6cd407d928e1b9c143805311be24443c384d1068e01f44738101023321c43df848e82032f9468e407d928e1b9c143831f068a01f446f886f168d03860fa8b5b09620602062c39301c100260049006816306dc0dc8c170496199a048ca8d154101b62f784370e2e024202dc46d0e12142201bc03701b202fa029c05b00da040405888b700b613940df8e1100a61c646ee88fd13b62a8c53088d080a702c445b805b00da250444d8053127a030449f83dd037503060df85b480a7016c2fd80c111a20314029893e8183016c2fd84e518ce1434778405380da2504314889b037e24b42728e11016222dc13b82cb0e3223f421d86f306a6159c00b805314b60e3c1c888b502c6117a058c05b00da37a409e801301622b3479640b1827a01b402d85fb02321c6447e84e5018237a409f88fb016104fe49e89411136175449f80ff0c52012209ecc4d00b5046602d806d02031b9c080872a8183388402dc06d12821394373893b0c6604642e586070bde226c065893d0226384409e813f11a20be438c88fd018209743748df510ca19c44f2881d14660574559805b06d21b5c2448de1048606d209fc4e5023217bc065893b127a384403686e70282044a09ec1190bde24ec49e857900da1b9c08986071136172c4a08633116e04f461288d0823301b449d84e50dce0464065893d0226384409f88d102831c6403689410b9a15e431988fd0dd235bc70e886510ce101c204828105060e7440e8ac3107a1ccc3fe86bf0f12131c3b686c704b61fd209fca69027b01b44a08633116e04f443289a3037504f645b881d15a2298444d4119818e1394708806d12761b9c08c813d18823cb209ec93b00da250409e8a69042e22dc44d8493037504f649d84e5018e384408c892100da250431988d1018a24fc2bd813d081e27446ca8eee827b353c5d088b6818b0bc4062411980da250431986e7027a1c6476086e911fa03fc433883d169a03465b0889a80db046426c86010e2e1b9c391806d11be226c37282f9116e0c144ed88811d7223f4272892d1c22273c43288050f6a13b4111840302ba059c6538a59127501b6468814104fe239c30081190dca04fc45b830f11361c5c27280d1127a29e44a3872311fa01b449d8d3b096e36ac1b4867117822642036c8d109ca180408c8717027e22dc06880cb1c221b9418789470e4623f41c981450c4a01b461f8fbc828b0acc2d2414189ca180408c8717027e22dc06880cb125a3844372830f1e0a226c49e8a791102251c39188fd11a20e4c1638b9105ae30bc3de8a230f8e1e6c72485790c4a24ec5c78990827f180408c8717128e1c8c47e88d107261b941638287047a09dc27089db1ba60914782411985a6139408c80cb1c221804796872318ce31ac6e988fd11a20c4444d8adf116d04664908119125a3bbc6ca8723116e23f438b894718a20e4c60088d08233139400b81bf012a251c06888e7116e0464437872310c623f2080c90b0dce1bf4080413d88161caa09ccc4b09d60a9209bc9ef027e266209ac68303222e42099c9711ec504962bf8594823b019c59941018e462e141ba40dd837e114c367813d1ce228f2062c1bf0d4a170c2e0843508622ccc1218e74810b06fc0428ab30542016c07b83bd1bc228b40da8043166d02166e88075191a1c2c311861d092219ba03ac1550369016e0df8ab3054203dc78e901d0706354435582151bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2020c1f31982185c064403980962644020871f00b21c740168095000a234404d80390a5a1bec19f8711128e23f41c98a7b128221dc3a480bf157a0f4412e889a817f251c46888fd14f621dc3a488710f7e1ed41c988b7091e158413b8ad305920ac418c818b02ba0f442f881da80731c4405b809b005a0254496800511a20c7c4a38acf006f09dc1648a7b0aa22c6c564887110de053c3da87a70a36146401c810907e61ce43bf803703c602fa05bc059116d026e01680950ce9010638f871113960014020861913ed010602589cb1352264438f871100b21c740168095000a0104017806701362d5a020c6f51352272c025802d016e07cc01880c301b20cdc020811a81b31c7c38880590e3a025400289910137234404d80bb01af09dc45b409b8862026a05dc2d911a102de016809516661004311409b99ba1702025c02d012a001400581f50136272c4d48b5b1052030c38f87110096047204dc02d012a2bcc0fa80590e3a001446881811ab237345af871f1a5e122c3388711128e22dc47e827707260b241228b910b223c140ea8a5e805b001404d80bb0ce21344269892d0f0e2d6c59b80ed016e00b438f87111352251c1a38d5901f21174631886e805b026c3c38b3709a62d6c05b833f125a134405d8945002e00b406c8719128e038406b8d5881c3189479c8be481af251c00b867108ba035c28f402d81361e1c5ad8d5503ea33342698b3701f603b405d8005005a2df424d872b0d4a13d414d8ffd147202c2016c09b0f0e2cdc2698d5916b603b433e802d1a5e03ec01580bb000a13d414c829b0dca3ff42de8a390371036659b8b5b01da038206bc7690dfd02ee383809b8f0e02ec26a833309a6225c00f867901ae1c7c0bb80d90d921a9c04d8eb681b3134406b83ad09a6251c05d892d016e27cc22e8bd90a3e1e9c4378be481af02ec19984d309aa225c00f8679024200140258b33013e019c38b871101ad02ee26980d90f0e07d441480fb020206046ac8dcd1e4e2d7c246848b02ee36e4258871d0d76255408188c90175040e0d185f10dca07547fe41018f0e20a41ed87871052272c312833f09a207d400580d909a60e1c29181011b721aac04f871701af3adc04d827301ad04064a280171eca251a07dc1f517be07c206cc4d501b20d7c7b688290081036602c894509aa0e1c002878709a220a419f8d5506d221ac338824d009600b41e089470e0221bc51180d91ab2067c246848b12761bac319894100e610fc7a1845081b3251431286ea80971f5c6744005800a134c025404f803a03b46ce404b809e012c181800519261e1a02ac0fb0709012e02783bd0e321c4402a80d900962d6c59b81f50fae03b47718a2d01c3148c07040d98f0e001202ac0050f0e013c3888717077a015406c82c512f62dac62980ed0fbe19f206cc04f0e2e0ef400280a31bc20c1406c84d10125036681081270339028e0ac80d316d50156027871701fe1c641de8005168a06bc2688de1191a3a5418281910ae2055c3718fa10b4a07aa027c0050f0e013c4a2800500aa028c268806308a5028e53080a3000a013c4a280550e3e016438e81b701773ff42af8f3f0311028e02789450e3e1c744968947000a062c0d7815903420d1c26880a3017603645f2816510de21cc31289cb0f4e20f45ad882905760ad405b851f08ba188c338893d06563c4418440d98176251438e894701fe372c6328eff180a2494439888d107a2e5205dc9450e3a11ac18489490baa2272051c04f000a251426881af00aa114a027c04f05fe292c74983a7000a1e1c0ac8b6b067a3b8c1b1867c809f1b9c39580bb009e001415380a3133a13446cd86e701b221bc51188c502e1036600a86e7118a251c37f81011c89028e00280d90dce167406c80050c4a05c442f8a0f09a200144a380150145036637388c481771b9c395804f000a17d45d28eb90279013e02780630009013e4d780050a7617a4027887918f9013e49689470176040c0b8885f0f06283c43287b5103a14ec2f48c6714c2263c18f816d002a1bfc45b893b113623f44408921127e0d4c0b38c851a2e1a242bd868b01b2165c0278137106214d41f88e7282e31bac45b835311f905b6268800482d322dc49d889b192e23f2081c6e71b6e05c439540bb800a18942908d9a800b0014034c945008b014c488400594c21c7402c871f000a03fc388806903d500160028c6702063bc2002c5ef14c202540818af31f6a02540818af3000a1b8c530809502da0af40f981b4800b02544968711128e040c5ec8af3008a0fb438e816914c2172c305871f00b20e1c1dd83b91e5200c4438886f10e621dc4a084a10f4e20f449e867b03ee226c002851b0a3e10a429989211276119447e89ad0fe61ffa002c89b0cf612841c3860b016e02ec0f2832d000a146429689210df623f431289ac81772d7c4e5833a800b2b0c44d88fd04ba063c560847d08ca1fdc3e58005017626640c9823883ef23dc44a88b1122624340b383ee82d3040c02c8a61012a2bcc497864d0dc6178c67582c1008a10041fd847a82071c4438f81030e3e016438e8a6102d206de07f81ea82d307dc02c871d14c202540db871d038a26446e68fc302d21c4435d41b78caa272c0c4899109b607d47fe8b5b1f8629dc15d84330a1206dc04f41eb928223f449d88b703d6) (ReplayFast.packedGroup 6 0x353c42d40299242251c00288e711fa0e342f880390132072c12b87bf10e2345c57b8029125900e64408dd300721c4402280051f4901164408d95008a00e402580451222032c496800511ce00e438e8941113624f42ea8881062223f412e893b0e2215e44a38c75071a19ec57b8b9700ee03c4438886f10ea24845ec8ac30ece1e9c2a0859b16120cac211818f084a0a14241863700e202e405e899b189e04bc08a40458072220410f8044809324f4222802d805a2fd2022c039000a239c38883448073220447e800511ce25143a6889b007201143ed893d1b2a22dc16e804911a20c145108c691282214c49d404991360014473881306e22502022c881128a014c48885ad000a00e43de8d4d060a319c02285cb0c022e944a082df02d1011663380050d1a0194647806b1cd203f201cc88100a6244447e800511ce288c00188b7062216ac372893b0c02299c4a04037868641b2016c67b17f1005645b80030f79001602e8723006e251402e8719008a0c5c01b8945005a00e400a805d0e32251c00b8dcb009221c400288d104ee3be43b34037806e2b3a024c0490e46017601b88fc809300dc47e871f0e3201245d1805d02fe01ca02ec30b0dca001400a8039128a005c01687190b96251c6e5887115863cf202cc15719cd01264a28053002a38c418b88b0806f02ec01b802d127d00de0248053128a00dc2c5806880932444024805905a6012401c871d128a005c01680370b16366c00288d107263d9451c8353116d0166024802d006e162c05d83cf000a1c5c69d4049806e02ec0168049128201e407f8015164600144688059128a28e42e683cf02e22194433881d15861d9c41e89fd162e09dc35f808080b301241e78dd300b200e402e4079928200dc2c5802d0e4e02ec01c8627124e01e42224049805a03fc05d8015006e2c8c2c5800511a211ac024872700b22a1413b8a1d0136228a024c015006e11ac01680ff000a012205dc015127902de269892c806f00dc4a38717006e251c05b8711127600e400a85fb01b902de01b8947012b2444029906c806f0f3c00a800500721bf404a89450e3a031c02c8037017602544a28059000a035c4684037800a23441e78095128a02dc01c80c70dfa2f64496831f006e14b405f8039002a114c4a440bf863e0014468802d012a2514063892d002a00e41c9871d1e5221bc37e8bd9079e02dc01b852d04ee2ba4229894a816f016438e8039002a00142d088b9095a114a03cc059005a1c741e78039002a00143128079150a168422985fb02f901e6312802d018e24b401c8015000a23441c9871d1e5221dc3a4886f10e21efc4a086fd17b20c7c03c80370a5a1bec19f845303c1025600288d107260f3c05b887110ee1ed43df8749012a02fc06180c9059203140c140c9805a366c3128afb1c95030e1e780b710e21efc04a80bf005a366c00a85ab1472058a05fc02d1b36014c00288d1002a245408288b100722cd204ac3cf012a02de00a8005007200b400b8d1c812b21bc5118053000a23441c986fd002a00e401686e90dd6039c1aa80b7012a3ad44878917121a3c2c19c853508c635b41ce8758816f21bc51186e90a5a00e400a8453127501f626c892c80e70054089403989a22444016893f002a24f40298945007201a6388800511a2014c4a2871f005a005477c894700d209dc3e3886f150223f2034c053016e251201cc06908ee014c01c406980e6134404a8015005a0014468806906f228e44a28053122e3c2c45888f704ee01f41a983e50e2e24643148a8e80d32e9403984d1000a0c6c02c806880e71a5c2688ddd012a0054016800511a237a4025894507ca014c48b8915112a22c447b82770a560f74828894680971c740b94015805a012c05f8d9b128a1c7407f801500e61c7c0f5409b8c4e2282025c0bf00961c744a285e900e6005400288d1127622dc44d827702ce0b2c04d8ae10e2e23f44a38393170d026e025871d128a24ec03988b7002a226c0b3800511a209dc41f86a88097030c388809b000a00b406180c717b203fc4a386ff10e620f44388073002a234438f89411bce09dc3b3810d128e00b407f8073002a012c00288d1160a17bc1638b9103162d04332802b06ce1e1c53185268187026c4a2801700e600b407f8015000a030c38c89470dfe24fc49d8871116e15ec22540c380e600b407f801503d5026e268804a80e7054c02c8945013601cc395409b80b21c5c01680ff037e24b44a28005002a012c468893f128223f444d862904ba018c49d840f16aa2d342bd835706aa20e441e875f04a620ac1418a9f13d500566a789390096134405f800511a2260c04d8945005a366c0b880c90316219440480150be224842e28421018613fa064c02d000a23444a28d9b02e2219416688b70f7e370c061cf99124102fe031804a8137012c4c184d100bb00143888947005a1c7407f80c7023203e2025c91100a62514388891100a6251438f804b000a23444888053128a016438e802d013622bc4818905112609dc57a805d11fd026e4888053128a1c7400288d1128e00b407f83930e0221c44888053128a1c7402c8941103a012c016805d0ed5012e4a3891100a6251438f88fd1222014c4a2871f000a2344016871d01fe01641c9870110e21efc2b08dd30316280c24740398e3e2512016c02d0072)) (q (ReplayFast.packedGroup 6 0x7bc4c88013037e00bc1de8191048e012a009c005077a007c19b833f002a06fc00e8039005207940518017002625b44a78c23114a013c375867110ca067440e8bd5034a0e041128f7f1799004e0df83bd002a00740518de1003e0cdc19f80390052079400b804305ee34fc0ce8671002600c4047805915e5004e00280131d2a1a8425f84b50c121162021c005037e0ef400a801d0146378400f833707c200e401481e90016015418e808900c2003200fc005037e0ef400a801d014637841638039005207940ab81e9002e047c02180ef1be2007c65480eb1d2a3d1c022819d17aa34fc2598af305fa1cbc27a857d0806172c007800512da25844a78fbb0d69011600b86710d421c9c0248ef91c02213c41586131142252c55d88bc805300a40228a4680530ef46e483011a7e067433881bf01462a4c01c81e502ae005c19f8029011e2bcc02780599d2e11c41e6850f13d22212027c00512da25844f4894e805300140144045800a0ef46e483011a7e06740df80a3152600e40ab811f005337c4350872e803b150c00e8160802b0ef40df82c5005206a40d08543002a1f7c023804f019d00561de8017057e0bd457c82c5034201640e681d3002a177c5ea80ad008a15ca02ccca916f23faa00acaf9077a0afc17a82c503520b1c00b819d002a366c0b888650e8a012437080539276173c49e401592a200544ad4049800a250a016c71b04361b62014c005077a0afc16382c50316005c0df802d036a3be40ac8b6b00520cf419f8123033a19c40248961129e256445283b50ba2209443240499df238047458855104e16dc49e402d877a2d144c887870079005e1de802d058a005c5b58a77148e090c5bc80590b520fec023404589661b6201ec00512ed005e1de802d058a005c0ac82430662150a00bc005077a00b401e8017057d00f61de833d01da00b4162865b007a01140248bd51a220b0a024c02d12f62642022c3bd058a0124022824b009719640ce4049877a0cf416281bf02aa00a40918d110b4901160da869b0bc2067425e85df006100f600283bd057e0b1418081a11322294a016c3bd037e00b40698334805b00b41de81bf003a091c0ce85030cb100762a181f9003a010a016c3bd037e00e40f7802c80733b8c014402d805a022401bc4d100670014342402d877a06fc0518de1005a06740028a5312ee0bf405380630c1e1b34397402d837e0ef40518de1024e2f54018809305fa029c00685f717a100a619a81bb0679005e1f0872e802b0014338896d057e0b141638a0c801b1cbc002c00d000a00545828719062a0c2c7d24015801a1c8c00a8315061600340028cb511cd00560068ba50e3201ba006c00511ce23f401c8099002a226c0068017128200a4490802d05f2234412b87bf0fba204c4a28711001a00b417c88d1000a239c01c80990052248412b87bf10e2251c5d88c3b17b100b600a800511ce0d1447e80150072026401480171282226c009802d08aa3bc2016c8b71276124c8364029800a239c47e8029116e005444d8017128200dc49e802d128e175401e8945092600cc060893a807b00dc00a8029002e250447e889b000a239c02488b6806f005401c8099005222dc44d88fd002e250400288e7006e251c5fa87dd0f6a13443774037801a005401c80990052023418d4029800a239c00682f911a2005444d88fd002e25040148947007a24f401b880a807b00a44a3800d0072026400a801305f201b2014c00511ce003417c88d104fe27e400a889b11fa005c4a0803905d200a400288e704fe226c1748244805324f47828a64802f1c744a280531222134438e8945002e00a44388717000a419c47340298e3a25140298911007223f400a889b05d21ed400288e7001a026449087bf04ae0be445b8a0102ba205c29e893a801b003401e8029128100f60068947000a239c47e838d0d7a00f45828f28807b0054025840f11fa226c00288e7001a251c12e893b008a24841c6803905d2026443888770f321ed43df8749102e095c1e888b7067e01ac559815d0386062c5028971028600f2025c00d128e0114490800511ce23f41c68039002a226c174858b18d224f458a894118123ca412e85d510e221cc43b8ac3107a1d247e086c507a20f5c06f8d7709060d0c098859f0b02109412c4045974a001447388fd001a251c1c68039002a226c174893b008a24f42e8807700522504604825d15ee21c44398877158620f43a487e51f821b141eb80df0ffe128c0988760808b24ec00288e711fa00344a3838d0072005444d82e9008a265445b834102ce28fc12e8a211281011601c809914422262006c09509a22c145d2893d012a0014473803911fa005444d82e9013224ec2e88579145622dc3888945032a2344022800d03561c5c0428032801b20cc0068d5a808b281409481328067250400288e7127e03fc32840298e3a2c4a00aca5f00522514226803901320c3c00280150052251426886ef0f621c744a088fd116e0c0c4688965128d00a600a805308ed005602580450e3a25140148921000a239c181830f002a00ca025c699008b298401489210072026400289f904ae1efc43880451e52251a022c0390132001449082570f7a41b400288e700064192014c0290e2200a438b894500520bc449f89210072026400289410c52072c12b87bd1446) (ReplayFast.packedGroup 6 0x15e408a40678092239c4a380d1000a03c401e806701f221c4073c7451c49035e0298f4481a3251c0028287011e03c42ad85570aba23f4488893b11a2248416a839300ce24f42e785790dc2039c427884d10b226643b2881b19fe1f1c4d887490f161de41ce840720063a042ca807b1aee065c6c9403f8bee036a002c049005a001432b80f1007e00cc01e8947127e012c04480c300ee016447e889b187e24f408c85d710aa2844413855314922ada01fc02d000a195c0788033007a251c49f80c311fa234461f893d0726137c38085810bae21c444d8767030a035a002c049128e23f449d800501e236bc06880dd1135001647e8005127e21345078b5d127a213450786ff14f619c401f88d0811f03c405f403f8242003a002c0f10246156c2ab855d11fa24fc49d8921011e24f461f85cf01d6137c068884f10aa21345748827141e3c3468d80ef069e062c0a6838703360b1401f800481a324ec49e85cf11fa36bc08e408f8246155c490893b01e2244449f88fd005a034409488d1024e21345078af70e02239c1c38991035e03b45a2808f1d99049e2888daf024e2202094c93b09be172c2ee84e31135034649d8557124223f42ae855b0ce21a2c3a087650fe2048406888d0824f050444d40d18b5a248448881271b5e0342093c57b109e215c3e3839d080e118c21583f4824701f40074121886e2ae44c8405f928224ec2ec891111fa14446d78f451102226c02f88d0823f23f449e806b1e8a046408d88d0823b03ac08dc04b11350016044800482330bac10040a3941e26c408a88c7055a0aac2d985b10b5e028a08aca0f136227bc661869080ef077403b866108323aaa086c0110871042674888fd05d631c2082c4370b91040e0b381388203172c521801681fb21343388e2680cf0dac07e8067132207d44fb40ff85aa2ca207ec36b0359019e5ce899100ce07d45a1403f878600fa076c43d0a0a03b204fccf7013d03ee49f89411c7e261a07cc8fd14f6234202fc30100bd03de0f687d714dd03c6268803481df3dcc49f40ed9f862d12075c94711fa30fc26f88d081d313443c3823f0342050a073c39f0d1e06643354023800638e2004c60500da135c011813b00110386403840c81bf07cc356861c81bb2d8401e40b58cb604ec1b1813e8013004450b80dd016a00c400480f711c103760438a1681b33f3c02440099b8e0022039c2790c0a09bc12580830d3a01ca069c2e51135033e46e801311e503360d88db5057d02e604480b90112264466d897b0d6e3b4c38740cb935626044fd40c985ee316c03b408b8bce2c9c36081a91312168c35783f713ea3b4c04582c4818f16942d1880d09321be405480ef067502ae2098187027602aa062c5f70289030e2f2899118c210dc24340c185ee133a01cc039006500fe1b58d61146200fc14f82a305ea374205fc07d007900e62688038817b01c404382af19c62c2a05dc991038a36e45ad40b9932225ec5ea40b1951a33e2056cddf04920f0a005c00b1321026e1d3809a8153144c2a540a78a2611ca052c3bf0055028e4ff82a881430e7c09a409f8db60dca04dc2fd177502560348f3c812703a402440858bd61612040c2fd165d012e025803c80f317e44be407785ee15aa039c5f302f500962f9802480df092c5f0406d8bfe1b0a035c5d3009101a6283804880bf00442f9805e80b322dc17082e710fe2f7402c80618282003a02fc1a9117e08646898b4e80bb1b641348020800b00140ef4059800a230202ac005073501460028f02809f00147794039800a294a016c0050e5900ae002872480430014394401f800a182200bc00512cd005601a8695003e005c35e80150b1e00b40108049009e06f41e781bf125a24ec01c884f109a216451189b10e9224f402a802b0c7e239c4fc88d100a20d0c13f82d50f5e0f440a4826080ab0054389858f005a0084024804f127600e4427893d0af223cc80a88dc809f1344025c00502821a12010c69509ba0082023ce8b1e750086002802d0e26163c1e780150d2a06fc5ea870f008e10cc6dc8ed3182200842e584d107ca012c10388e68097001405440218d2a011c00f858f079e06fc0258e530042122c5cd404b8d2a007c30d4047800a1a5400f858f079e26446e6804709a211b40448684808f2f543878e1908d900b600f804719821a5402f81bf082a29c42f58bb51b7234bc729862b091600b40e780a4808f007c02f86950c3a06fc5388c290042394c5da404391ce033445b401f837e192c00f80430da2185c63e8c2913d9010e01a801f0c96192431287130b1e005434a8037009206fc021808908da394c3118c29008b10cc76982c480870f3c01c884f144632644a24039927623445c4893c8057360c473401f8c922df400a8695037e00d44eb801f0da21b54369802b00721344020c43309b6107a01cc69513ae06fc6dc80310e1e07cc127809f0c4602c41fe83f9014100d6007804880570104541803080532f543868b6e803f06740e086f717a9007600282db11b611d448340179b9a264200ac645002a001457d8684802b001434a86450c3600543b889770bee06fc38d8017091612bc01a8472802f1b6411d821104e2004422c845b086634ba00ac6450d0d004e1de81bf002600ac00a82c512f6090c19a833d008e03b40674015802600bc1de81bf0322))) (q (q (ReplayFast.packedGroup 6 0xd6000894480570004015402581b20094069400b80160122014c8811a1e239a005c00b00b2036445b80d3003f00cc265803c8017244449d8001116e00a401e88fd128a0d4c0058947077e08dc298893d0b9e14e2005c001128a23f401e800b11362d84025893d11a215e413b801f047900a645b8029127a1c6c00085790b9e251401e8033128e1b84005884f10aa213444d8a23104e283c4d884cb09ce36640b588d1144a08ca014c001116e00f45b089450016226a00fc4e9012100461ad853901ca2772005c5dd02ce042c427881b14461ecc11484e71b32335443d875519660492000c0010091001600380328003001439080050e2a251c00280010072004400f905f041605e4132800b001d007e01c803f0023007c00880be803f02dc008c941036600e40008011068a007c473800506ca026c02b813b101a28a402785a9083202a200fc0d9005206cc00883450072026400088d1127e37f445b8911113601a413b800f108e02844108a11008e13dc427884d0aba1ecc1298c0313621d8401a87cd003e035451480c2805300441a2803900520364000864d036600441a288d1116e226c03488e704ee02844238821009e215442680c7104e283c4d881110eca1fbc2f2893d1e0a30240af81d6802306cc01c804101b20044468893f116e09dc0078b61008d0046000864d000a00e403685ff00222c9c2d180ab0826401c0074031875e0332000c0050062000401d820b00fe003c6ef850b00b702b403a8dde80af00141d38cce808b018401d4031807600040d98031068a01060a0803c8063000401d802991ce001400ccd0f001d00064a0803b000a001c00088d3003223a41cc80d9068a28ec0f38948800300ec00280070076026400c80d9164a261c427884d141e26c446888e7001e04441cc89a509ee000200cc941127600ec0028031005200ec4c3884d141e213c3d985d9063e026400283cf0dce234444d803f116e09dc0b380190d02129c5058635041900fe00380048033261c4268a0f0c9e26c442a87470bb200141e786e704ee28d40b380970ec22ce407187cd06ba081400c81c88053001401d80290063001c06c402991a2001401d8007001e261c45b8277109e2d84425893c803f00141e786e7009a21ec148820906b900160028713003e00a400283bf01e200c4326803f006600f4025808900b610bc022843319d605640aa862118b212340534031800a007c0788033007a023405c401f8092007c06c8029000a22dc0788041164a00f447e88d111ce015c018834107122504488806b023e24f44ee8b39109e213442c8e77009a1ecc4d88749013d015e01e803300ae10dc2f28c610b8a1abc6fd806f1785010600f80d90052001445b80f1006600f402080570c9a037c5ea89911b9a071405d87d71b720db41b78087166e061c6e38509022e02ba02bc8d104ee24fc023c94119a224f2020c00501e200f401484370186179463085c514521abc6fd836f16fd00d639a8034807f00a400f80050c9a1a940458320806b1ddc4cc807b028d00c601480050d4a3182014c049000a007c0788059005200f447e804b011a3a2c03b86e08053007c02c8005116e03c40148015006600f44688277127625044c3884f109a1f1c4d88579127a1a9421b80bd08d900b640381070f8d00a600f8059000a22dc468827700bd007e024800501e2007c01a81d90065007e00280f1005a00cc01e88fd11a2007c0c280670c9a015c06d85cb1e8a04ac426401f81e2001401688fd11a20b5400a803d006600fc00b8f45109a21644d88749003e239c1c48ab500e235341868011016604b44c88eaf07a5007e01f800501e200b401e8033002a0dac0f687d70052396c4c88031105227cc23480f70d663834797801f008100fe002802d002a03c446888fd007a1a9402381050202239c0c58f45136603fa016c0f1006a00b401988d100ce03c40198185127e00fc49e889b128216044f28a2e80cf11bc20c8ca5029500b600288fd11a20b5401688e704fe017e49d871301f500b601a80f111a200b447e803306d600fc00b8f45109e215440d8827127624f404a854d13fa0c346d9402d96c203c447e82d5127e00b449d889b0bba00fc04980fb00be102442a883d1276024c2a68941080e2d3458c839d0cee1ff4263405786d602ea023c36b03da00a472d8031008e26a405d404786d62d644c88155034e20a201fc713000900b60788910800b012402b803f011e00b4002864701e200f40258c0f068a239c02385f7018e019a023c04b11fa011c03bc84f1036244445b893b1136040c49e406796ea26ac74d40578092251c47e803f01e2015c175811a80af00fc002802d01e200cc01e804b05ee02241e18ddf04ce0ec46ad83c900ee239c0ac8e0101fa2d0a01fc049128e23f401f800500ce00b432380f1006600f446888b7018617dc4d5839304ee168c209893d136a226c593807900ae043407980f516e900fe051802d000a019c18f803e81470014033802d0c8e03c401e88e71cba2d240c64067811e00b400280f101a2019c0248fb9128e028c06bc8d105aa23f2051c31f0c161af401e88d111fa303c13f80d701462132068c049128e034401e88d111fa303c53d88710e8a035a068c0d90c161af42ab88fd1276234445b892104ee034460780d681a30e4c427884d0f8e) (ReplayFast.packedGroup 5 0xda020c03d001d00fe76c8000807b03040004039800200b40c285f70052003c00086e1109a26c40648d4c804700040118006805b002c00a802900a61b844278a23202100a638d800b8042002c007402380020bcc2fb80ca801700ac830800b000200140008295006600041798a1e8017002c007401189a20012005c035127a24ec4a388e7007e01f2000c001001a012400880230016018c01940278dd2009629889108047008c008800b001e006e2f2899118c210dc54c86af17aa2fda008c03b006a00a400083cf005a015401186fd077e22dc49e894100d6234444d8f0505c600941ef8277136a02744278855109a0044403882713621d7400d82af0faa1fc40878a730746057c2dd8027084d00b6011800f00160bf42674029806a008c45b806101b2002c000893d128201ac468827700220efc012898b109e288c504801b0fd61d64401858b001e1344488853101c20134016402380560006024800f0092000401b4003885e10cc1d7885c800322dc00080d900b2132c06940018092003c0008237001e00dc0008003116e005401c80290046000c00088b7002a0efc268893f11a223f413b8353127a00be2c0802e807300d449e80230006000400a805f127e160446888fd000222dc13b83bf06a600be05889108047000400188b7002a050401180298096013c02380410b0200e408c40238282000400a80130086213c3708009927a175c44d40038e360006010800100ba00241a288e7000600f463084371356030c34f8ea116fe196a004c0dd00c60172001c05d00c600060248003000203c4488893d116e00d447e889b06a6175c29c853100fa25ca001c94700020d1407886bd122224f445b889b0bae1b8442a884d0e8e209c50789b1127a226c2eb8035079e00f4288802911a23c140e88a3507be12ac3b08263038d00060248947004203c401e80f10006244418f826f00ba17e42888033000200a41d480828003244418f826f0bf2144401980290626020c03980b5005e00042668008800703c449e88b7006a239c001884f0dc2008c00f88d080bf135c02ec00b0091008e00187bd004616bc6f5400180020172009c0010025015e00082ee80a30004028404f8002258a025c0011211011e000895a80830004453403f8b9e1b844268a0f10aa209c427803f069a17b201fca230696173c2bc816b19a608cc5f48d20801b000400640398002213c42687c71ff209dc06740258c7214d456d402180020082005c1b30092244449d800b004a22dc01a803901b2034c02090048073000401c83bf02250096488893b116e00fc0128058807f000401a800b014a00e629888511281)) (q (ReplayFast.packedGroup 4 0x1600080030032001a001c003006600140088003003a0544163800a800700440018005058e008c00f897f002e133c08440178002001400b80238022000c002801f12fe008c01681088047000400f8005002225fc1638065191e20cc0ba8db102dd007e0028011008a035a008c0110075005e16385488023000400380010006295c044800e800700ac010800f00020044010800f0006001416380310d3a0482001c021006a000c007400b81d20002001c00300220002001c0030016008c01b400b806e000400282c71bbe0f0c044888b00b6336c4a383870972130414e85531d7a0cfc02b8f64800700043028003003e194c266841708a1001600580050019002e000800b002e00a4003803a805300a4019800110f237b2014c02d001d005e0158005800a002c11b800e800b0084000800b036600140428032801700ec01a8029001a000400b800b0082001a00bc0170052002c700884f144600bc00083bf000e37b452b8ba7005a00e401386251b36056c3eb80810986014201cc00100ca0ae4798402f91ce250447e8a671275005e000802900160efc03f823f030a005c370884f1446009470a402d83b20002014c035007600e4014802d00160054007800100160efc268803d127a06142eb889111262284447834304fe00ba01cc00f0072) (ReplayFast.packedGroup 2 0x1240d98033000a003401a800f000e004400d80110016002400383bf000600442688025000a0054009800b12fe2b6c3128001018a004601a800f002208dc0034011800e0054002800300260efc0d98d9b004e039c432400b80020c3401f40078042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440093 : (runProg 6 (evenMask 217) (s2440093,get4 s2440093 0) p2440093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2440093 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),(R u105 (R u65 Z1684 65) 105),(R u100 Z2690 100)⟩,⟨⟨Z503,(R (R Z4024 u48 48) u112 112),Z503,Z503⟩,(R u57 Z1231 57),(R u6 Z1920 6),Z2814⟩,⟨⟨(R u7 Z688 7),Z4096,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u105 Z2207 105),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z889,Z1530,(R u57 Z2499 57),Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3784,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z1746,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z555,Z4043,Z555,Z555⟩,(R (R Z1319 u89 89) u122 122),Z1958,Z2840⟩,⟨⟨(R u71 Z726 71),(R (R Z4124 u48 48) u112 112),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R u105 Z2307 105),(R u128 Z3305 128)⟩,⟨Z926,Z1553,Z2586,Z3521⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3833,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1146 71),(R u100 Z1826 100),Z2776⟩,⟨⟨(R Z602 u5 5),Z4060,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),(R Z2881 u64 64)⟩,⟨⟨(R (R Z791 u72 72) u112 112),(R (R Z4143 u48 48) u112 112),(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1482,Z2363,Z3328⟩,⟨Z955,Z1576,(R (R Z2641 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨Z459,Z3874,Z459,Z459⟩,(R Z1186 u8 8),Z1866,Z2796⟩,⟨⟨(R u6 Z648 6),Z4077,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R u121 (R u105 Z2109 105) 121),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z854,Z4159,Z854,Z854⟩,Z1509,Z2401,Z3382⟩,⟨Z1002,(R u128 Z1626 128),Z2674,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1710,Z2695⟩,⟨⟨Z510,Z4029,Z510,Z510⟩,Z1270,(R u6 Z1925 6),Z2820⟩,⟨⟨(R u7 Z697 7),Z4100,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,(R (R Z2221 u108 108) u123 123),(R u128 Z3245 128)⟩,⟨(R Z897 u66 66),Z1535,(R u57 Z2506 57),Z3488⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3801,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),(R (R Z1769 u3 3) u36 36),Z2755⟩,⟨⟨Z564,Z4047,Z564,Z564⟩,Z1336,(R u7 Z1974 7),Z2845⟩,⟨⟨(R u71 Z732 71),Z4128,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R u105 Z2320 105),(R u128 (R Z3313 u112 112) 128)⟩,⟨Z933,Z1562,(R (R Z2592 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨Z421,Z3841,Z421,Z421⟩,(R u71 Z1153 71),(R u100 Z1835 100),Z2782⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,Z1376,(R u100 Z2038 100),(R u128 Z2887 128)⟩,⟨⟨(R u1 Z800 1),Z4147,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R Z2376 u112 112),Z3339⟩,⟨Z977,Z1584,(R (R Z2646 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3879,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1198,Z1881,Z2802⟩,⟨⟨(R u70 Z661 70),Z4083,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u44 Z2130 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z863,Z4163,Z863,Z863⟩,Z1513,Z2421,Z3388⟩,⟨Z1035,(R u128 Z1633 128),Z2678,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3746,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1086 70),(R u100 Z1721 100),(R Z2721 u61 61)⟩,⟨⟨(R Z521 u67 67),Z4034,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1292 u58 58),(R u70 Z1941 70),Z2829⟩,⟨⟨(R u7 Z704 7),(R (R Z4115 u48 48) u112 112),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,(R u44 Z2239 44),(R u128 Z3291 128)⟩,⟨Z903,Z1540,(R Z2562 u58 58),Z3496⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3817,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),(R u100 Z1775 100),Z2762⟩,⟨⟨(R Z577 u108 108),Z4052,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1347 u59 59),(R u71 Z1991 71),Z2850⟩,⟨⟨Z745,Z4135,Z745,Z745⟩,Z1462,Z2335,Z3317⟩,⟨Z942,Z1566,Z2607,Z3563⟩⟩,⟨⟨⟨Z437,Z3860,Z437,Z437⟩,Z1163,(R (R u100 Z1846 100) u108 108),Z2786⟩,⟨⟨(R Z631 u69 69),(R (R Z4069 u48 48) u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1380,(R u121 (R u105 Z2093 105) 121),(R u128 Z2896 128)⟩,⟨⟨(R u1 Z809 1),Z4151,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1493,(R Z2381 u112 112),Z3353⟩,⟨Z984,(R Z1609 u64 64),Z2651,Z3603⟩⟩,⟨⟨⟨Z474,Z3883,Z474,Z474⟩,(R Z1210 u72 72),Z1895,Z2806⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1400,(R u105 Z2152 105),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z873,Z4167,Z873,Z873⟩,Z1518,Z2427,Z3413⟩,⟨Z1043,(R u1 Z1647 1),Z2682,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3775,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u100 Z1731 100),Z2730⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,Z1307,(R u70 Z1949 70),Z2836⟩,⟨⟨(R u71 Z717 71),Z4119,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R (R Z2297 u41 41) u61 61),(R u128 Z3297 128)⟩,⟨Z916,Z1547,(R Z2567 u58 58),Z3510⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3827,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1132,Z1784,Z2767⟩,⟨⟨Z590,Z4056,Z590,Z590⟩,Z1356,(R u71 Z1999 71),Z2856⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,(R Z1478 u125 125),Z2346,Z3321⟩,⟨(R Z949 u67 67),Z1571,(R Z2618 u59 59),Z3570⟩⟩,⟨⟨⟨Z450,Z3864,Z450,Z450⟩,Z1176,(R (R u100 Z1850 100) u108 108),Z2791⟩,⟨⟨(R u6 Z638 6),Z4073,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R u121 (R u105 Z2102 105) 121),Z2908⟩,⟨⟨(R u65 Z830 65),Z4155,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2395,Z3375⟩,⟨Z998,(R Z1613 u64 64),Z2658,Z3614⟩⟩,⟨⟨⟨Z493,Z4015,Z493,Z493⟩,(R u57 Z1223 57),Z1905,Z2810⟩,⟨⟨(R u70 Z677 70),Z4092,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,(R u44 Z2175 44),(R u128 Z3200 128)⟩,⟨Z880,Z1525,(R u57 Z2490 57),Z3425⟩,⟨(R Z1053 u69 69),(R u65 Z1673 65),Z2686,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1069 6),Z1693,Z2691⟩,⟨⟨Z504,Z4025,Z504,Z504⟩,(R u57 Z1232 57),(R u6 Z1921 6),Z2815⟩,⟨⟨(R u7 Z691 7),Z4097,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R u105 Z2209 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z892 u66 66),Z1531,(R u57 Z2502 57),Z3465⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3786,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),Z1760,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z556,Z4044,Z556,Z556⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1965 7),Z2841⟩,⟨⟨(R u71 Z727 71),Z4125,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u105 Z2309 105),(R u128 Z3308 128)⟩,⟨Z928,Z1558,(R (R Z2588 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u100 Z1828 100),Z2778⟩,⟨⟨Z609,Z4061,Z609,Z609⟩,(R Z1373 u123 123),Z2005,(R Z2883 u64 64)⟩,⟨⟨Z792,(R (R Z4144 u48 48) u112 112),Z792,Z792⟩,Z1485,Z2365,Z3331⟩,⟨Z973,Z1578,(R (R Z2642 u113 113) u123 123),Z3582⟩⟩,⟨⟨⟨Z460,Z3875,Z460,Z460⟩,(R Z1187 u8 8),Z1869,Z2797⟩,⟨⟨(R u6 Z650 6),Z4079,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u105 Z2112 105),(R u128 Z3096 128)⟩,⟨⟨Z856,Z4160,Z856,Z856⟩,Z1510,(R Z2404 u48 48),Z3384⟩,⟨Z1003,(R u128 Z1628 128),Z2675,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R (R Z1715 u2 2) u36 36),Z2700⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,Z1271,(R u70 Z1935 70),Z2821⟩,⟨⟨(R u7 Z700 7),Z4101,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,(R u44 Z2226 44),(R u128 Z3246 128)⟩,⟨Z898,Z1536,Z2541,Z3489⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3803,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R (R Z1771 u3 3) u36 36),Z2757⟩,⟨⟨Z567,Z4048,Z567,Z567⟩,(R Z1344 u59 59),(R u7 Z1976 7),Z2846⟩,⟨⟨Z735,Z4130,Z735,Z735⟩,(R Z1454 u61 61),(R Z2326 u125 125),(R u128 (R Z3314 u112 112) 128)⟩,⟨Z935,Z1563,(R Z2593 u122 122),Z3546⟩⟩,⟨⟨⟨Z424,Z3854,Z424,Z424⟩,(R u71 Z1155 71),(R u100 Z1837 100),Z2783⟩,⟨⟨Z625,Z4066,Z625,Z625⟩,Z1377,(R u100 Z2043 100),Z2888⟩,⟨⟨(R u1 Z802 1),Z4148,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R Z2377 u112 112),Z3341⟩,⟨Z979,Z1585,Z2647,Z3596⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3880,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1200,Z1884,Z2803⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u44 Z2132 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z866 u2 2),Z4164,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1514,Z2422,Z3390⟩,⟨Z1037,Z1634,(R u100 Z2679 100),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3756,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R u100 Z1722 100),(R Z2722 u61 61)⟩,⟨⟨(R Z522 u67 67),Z4035,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1293 u58 58),(R u70 Z1944 70),Z2833⟩,⟨⟨(R u7 Z706 7),Z4116,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,Z2276,(R u128 Z3292 128)⟩,⟨Z905,Z1541,(R Z2563 u58 58),Z3498⟩⟩,⟨⟨⟨Z368,Z3823,Z368,Z368⟩,(R u7 Z1127 7),(R u100 Z1777 100),Z2764⟩,⟨⟨(R Z578 u108 108),Z4053,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1348 u59 59),(R u71 Z1993 71),Z2853⟩,⟨⟨Z751,Z4136,Z751,Z751⟩,Z1468,Z2336,Z3318⟩,⟨(R Z945 u67 67),Z1567,Z2613,Z3564⟩⟩,⟨⟨⟨Z440,Z3861,Z440,Z440⟩,Z1168,(R (R u100 Z1847 100) u108 108),Z2787⟩,⟨⟨(R Z632 u69 69),Z4070,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1381,(R u121 (R u105 Z2096 105) 121),(R u128 Z2899 128)⟩,⟨⟨(R u1 Z811 1),Z4152,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2382,Z3355⟩,⟨Z986,(R Z1610 u64 64),Z2652,Z3610⟩⟩,⟨⟨⟨Z480,Z3884,Z480,Z480⟩,(R Z1212 u72 72),(R Z1900 u69 69),Z2807⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,Z2161,(R (R Z3184 u58 58) u64 64)⟩,⟨Z875,Z1519,(R Z2430 u112 112),Z3415⟩,⟨Z1045,(R u1 Z1659 1),(R u100 Z2683 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3776,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),(R u100 Z1733 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u44 Z540 44),(R (R Z4040 u48 48) u112 112),(R u44 Z540 44),(R u44 Z540 44)⟩,Z1312,(R u70 Z1950 70),Z2837⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1422,(R (R Z2299 u41 41) u61 61),(R u128 Z3299 128)⟩,⟨(R Z919 u3 3),Z1549,Z2579,Z3512⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3828,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1139 71),Z1786,Z2768⟩,⟨⟨Z593,Z4057,Z593,Z593⟩,Z1365,(R u71 Z2000 71),Z2857⟩,⟨⟨Z777,(R (R Z4140 u48 48) u112 112),Z777,Z777⟩,(R (R Z1479 u89 89) u125 125),Z2348,Z3323⟩,⟨(R Z950 u67 67),Z1572,(R Z2619 u59 59),Z3572⟩⟩,⟨⟨⟨Z451,Z3866,Z451,Z451⟩,Z1178,(R (R u100 Z1851 100) u108 108),Z2792⟩,⟨⟨(R u6 Z642 6),Z4074,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u121 (R u105 Z2104 105) 121),(R u57 Z2927 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4156,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,Z2396,Z3376⟩,⟨Z999,(R u128 Z1617 128),Z2660,Z3615⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4016,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1225 57),(R u6 Z1914 6),Z2811⟩,⟨⟨(R u70 Z679 70),Z4093,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,(R u44 Z2177 44),(R (R Z3209 u122 122) u125 125)⟩,⟨Z882,Z1526,(R u57 Z2493 57),Z3441⟩,⟨Z1057,(R u105 (R u65 Z1675 65) 105),(R u100 Z2687 100),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3710,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1071 6),Z1699,(R u100 Z2692 100)⟩,⟨⟨Z506,Z4027,Z506,Z506⟩,(R u57 Z1235 57),(R u6 Z1923 6),Z2817⟩,⟨⟨(R u7 Z694 7),Z4098,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R u105 Z2211 105),(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z894 u66 66),Z1533,(R u57 Z2503 57),Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3787,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,Z1763,Z2753⟩,⟨⟨Z559,Z4045,Z559,Z559⟩,(R Z1321 u122 122),(R u7 Z1967 7),Z2843⟩,⟨⟨(R u71 Z729 71),Z4126,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),Z2311,(R u128 (R Z3311 u112 112) 128)⟩,⟨Z929,Z1560,(R (R Z2589 u113 113) u122 122),Z3531⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3837,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1150 71),(R u100 Z1829 100),Z2780⟩,⟨⟨Z612,Z4062,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),Z2011,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z795 1),(R (R Z4145 u48 48) u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2372,Z3333⟩,⟨Z975,Z1579,(R (R Z2644 u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨Z463,Z3876,Z463,Z463⟩,Z1194,(R Z1875 u5 5),Z2800⟩,⟨⟨(R u6 Z651 6),Z4081,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,Z2117,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z858,Z4161,Z858,Z858⟩,Z1511,Z2419,Z3385⟩,⟨Z1004,(R u128 Z1629 128),(R u100 Z2676 100),Z3629⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3735,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),(R (R Z1716 u2 2) u36 36),Z2707⟩,⟨⟨Z516,Z4032,Z516,Z516⟩,Z1274,(R u70 Z1938 70),Z2823⟩,⟨⟨(R u7 Z701 7),Z4113,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R u44 Z2227 44),(R u128 Z3247 128)⟩,⟨Z900,Z1538,Z2545,Z3491⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3806,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u100 Z1773 100),Z2758⟩,⟨⟨Z574,Z4049,Z574,Z574⟩,(R Z1345 u59 59),(R u7 Z1978 7),Z2847⟩,⟨⟨Z739,(R (R Z4132 u48 48) u112 112),Z739,Z739⟩,Z1456,Z2329,(R u128 (R Z3315 u112 112) 128)⟩,⟨Z937,Z1564,Z2594,Z3548⟩⟩,⟨⟨⟨Z431,Z3858,Z431,Z431⟩,(R u71 Z1156 71),(R u100 Z1838 100),Z2784⟩,⟨⟨(R Z627 u69 69),Z4067,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,(R u100 Z2049 100),(R u128 Z2890 128)⟩,⟨⟨(R u1 Z806 1),Z4149,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R Z2378 u112 112),Z3351⟩,⟨Z982,Z1586,Z2648,Z3598⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3881,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1202,Z1886,Z2804⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R (R Z2142 u41 41) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z868 u2 2),Z4165,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1516,Z2424,Z3410⟩,⟨Z1039,Z1640,Z2680,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3757,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),Z1725,(R Z2724 u61 61)⟩,⟨⟨(R Z524 u67 67),Z4037,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1294 u58 58),(R u70 Z1946 70),Z2834⟩,⟨⟨Z709,Z4117,Z709,Z709⟩,Z1419,Z2278,(R u128 Z3294 128)⟩,⟨Z907,Z1543,(R Z2565 u58 58),Z3501⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3824,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u100 Z1778 100),Z2765⟩,⟨⟨(R Z579 u108 108),Z4054,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1353,(R u71 Z1994 71),Z2854⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4137,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R (R Z1476 u89 89) u125 125),Z2337,Z3319⟩,⟨(R Z947 u67 67),Z1569,(R Z2615 u59 59),Z3566⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3862,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1172,(R u100 Z1848 100),Z2788⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,Z1382,(R u121 (R u105 Z2098 105) 121),(R u128 Z2900 128)⟩,⟨⟨(R u65 Z821 65),Z4153,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,Z2393,Z3372⟩,⟨Z991,(R Z1611 u64 64),Z2654,Z3611⟩⟩,⟨⟨⟨Z484,Z3885,Z484,Z484⟩,(R Z1213 u72 72),(R Z1901 u69 69),Z2808⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1403,(R (R Z2169 u108 108) u122 122),(R u128 Z3198 128)⟩,⟨Z876,Z1520,(R Z2432 u112 112),Z3417⟩,⟨Z1048,(R Z1661 u41 41),Z2684,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3778,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),Z1736,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u44 Z543 44),Z4041,(R u44 Z543 44),(R u44 Z543 44)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1951 70),Z2838⟩,⟨⟨(R u71 Z721 71),Z4121,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1427,(R (R Z2301 u41 41) u61 61),(R u128 Z3301 128)⟩,⟨(R Z921 u3 3),Z1550,Z2580,Z3517⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3829,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z1789,Z2770⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),Z2859⟩,⟨⟨(R (R Z789 u72 72) u112 112),(R (R Z4141 u48 48) u112 112),(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R (R Z1480 u89 89) u125 125),(R Z2351 u48 48),Z3325⟩,⟨Z951,Z1573,Z2627,Z3574⟩⟩,⟨⟨⟨Z453,Z3868,Z453,Z453⟩,Z1181,Z1852,Z2793⟩,⟨⟨(R u6 Z644 6),Z4075,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u121 (R u105 Z2106 105) 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,Z1505,Z2398,Z3378⟩,⟨Z1000,(R u128 Z1620 128),Z2662,Z3616⟩⟩,⟨⟨⟨(R Z499 u3 3),Z4017,(R Z499 u3 3),(R Z499 u3 3)⟩,(R u57 Z1226 57),(R u6 Z1915 6),Z2812⟩,⟨⟨Z682,(R (R Z4094 u48 48) u112 112),Z682,Z682⟩,Z1407,(R u44 Z2179 44),Z3211⟩,⟨Z884,Z1528,(R u57 Z2496 57),Z3443⟩,⟨(R u6 Z1063 6),(R u65 Z1679 65),Z2688,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),Z1701,(R u100 Z2693 100)⟩,⟨⟨Z507,Z4028,Z507,Z507⟩,Z1269,(R u6 Z1924 6),Z2819⟩,⟨⟨(R u7 Z695 7),Z4099,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z896 u66 66),Z1534,(R u57 Z2505 57),Z3472⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3789,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),(R (R Z1768 u3 3) u36 36),Z2754⟩,⟨⟨Z561,Z4046,Z561,Z561⟩,Z1322,(R u7 Z1968 7),Z2844⟩,⟨⟨(R u71 Z730 71),Z4127,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),(R u105 Z2315 105),(R u128 Z3312 128)⟩,⟨Z931,Z1561,(R (R Z2591 u113 113) u122 122),Z3543⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3839,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1152 71),(R u100 Z1832 100),Z2781⟩,⟨⟨Z616,Z4063,Z616,Z616⟩,Z1375,(R (R (R Z2033 u8 8) u36 36) u48 48),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z798 1),(R (R Z4146 u48 48) u112 112),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2374,Z3335⟩,⟨Z976,Z1581,(R Z2645 u123 123),Z3591⟩⟩,⟨⟨⟨Z466,Z3877,Z466,Z466⟩,Z1196,Z1880,Z2801⟩,⟨⟨(R u6 Z653 6),(R (R Z4082 u48 48) u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u44 Z2128 44),Z3158⟩,⟨⟨Z860,Z4162,Z860,Z860⟩,Z1512,Z2420,Z3386⟩,⟨(R Z1027 u5 5),(R u128 Z1632 128),Z2677,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3739,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1079,(R u100 Z1720 100),Z2713⟩,⟨⟨Z519,Z4033,Z519,Z519⟩,(R Z1291 u58 58),(R u70 Z1940 70),Z2824⟩,⟨⟨(R u7 Z703 7),Z4114,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,(R u44 Z2233 44),(R (R Z3263 u123 123) u125 125)⟩,⟨Z902,Z1539,Z2548,Z3495⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3816,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u100 Z1774 100),Z2760⟩,⟨⟨(R Z575 u108 108),Z4050,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1346 u59 59),(R u71 Z1988 71),Z2849⟩,⟨⟨Z742,Z4134,Z742,Z742⟩,Z1457,Z2334,(R u128 (R Z3316 u112 112) 128)⟩,⟨Z939,Z1565,Z2601,Z3550⟩⟩,⟨⟨⟨Z433,Z3859,Z433,Z433⟩,Z1158,(R u100 Z1841 100),Z2785⟩,⟨⟨(R Z628 u69 69),Z4068,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1379,(R (R Z2061 u72 72) u112 112),(R u128 Z2894 128)⟩,⟨⟨(R u1 Z808 1),Z4150,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R Z2379 u112 112),Z3352⟩,⟨Z983,Z1587,Z2649,Z3602⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3882,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1207,Z1892,Z2805⟩,⟨⟨(R u70 Z668 70),Z4086,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u105 Z2150 105),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z872,Z4166,Z872,Z872⟩,Z1517,Z2425,Z3412⟩,⟨Z1041,(R u1 Z1644 1),(R u100 Z2681 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3763,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),(R u100 Z1730 100),Z2729⟩,⟨⟨(R Z526 u67 67),Z4038,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1295 u58 58),(R u70 Z1947 70),Z2835⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,Z2280,(R u128 Z3295 128)⟩,⟨Z913,Z1544,(R Z2566 u58 58),Z3509⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3826,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u100 Z1780 100),Z2766⟩,⟨⟨Z580,(R (R Z4055 u48 48) u112 112),Z580,Z580⟩,Z1354,(R u71 Z1997 71),Z2855⟩,⟨⟨Z766,Z4138,Z766,Z766⟩,(R (R Z1477 u89 89) u125 125),Z2339,Z3320⟩,⟨(R Z948 u67 67),Z1570,(R Z2616 u59 59),Z3568⟩⟩,⟨⟨⟨Z448,Z3863,Z448,Z448⟩,Z1174,(R (R u100 Z1849 100) u108 108),Z2790⟩,⟨⟨(R u6 Z635 6),Z4072,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,(R u121 (R u105 Z2100 105) 121),(R u128 Z2903 128)⟩,⟨⟨(R u65 Z824 65),Z4154,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,Z2394,Z3373⟩,⟨Z992,(R Z1612 u64 64),Z2656,Z3613⟩⟩,⟨⟨⟨Z490,Z3886,Z490,Z490⟩,(R u57 Z1220 57),(R Z1903 u69 69),Z2809⟩,⟨⟨(R u70 Z676 70),Z4091,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,Z2170,(R u128 Z3199 128)⟩,⟨Z878,Z1522,(R Z2433 u112 112),Z3424⟩,⟨(R Z1051 u69 69),(R u65 Z1670 65),(R u100 Z2685 100),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3780,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R Z1744 u66 66),(R Z2750 u125 125)⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,(R (R Z1318 u89 89) u122 122),Z1952,Z2839⟩,⟨⟨(R u71 Z723 71),Z4122,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R (R Z2302 u41 41) u61 61),(R u128 Z3303 128)⟩,⟨Z925,Z1552,Z2583,Z3519⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R Z1798 u67 67),Z2771⟩,⟨⟨(R Z601 u5 5),Z4059,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),(R Z2880 u64 64)⟩,⟨⟨(R (R Z790 u72 72) u112 112),(R (R Z4142 u48 48) u112 112),(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1481,Z2361,Z3327⟩,⟨Z952,Z1575,Z2639,Z3575⟩⟩,⟨⟨⟨Z457,Z3873,Z457,Z457⟩,(R Z1184 u8 8),Z1860,Z2794⟩,⟨⟨(R u6 Z647 6),Z4076,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R u121 (R u105 Z2107 105) 121),Z3052⟩,⟨⟨Z847,Z4158,Z847,Z847⟩,Z1508,Z2399,Z3380⟩,⟨Z1001,(R u128 Z1623 128),Z2665,Z3617⟩⟩,⟨⟨⟨Z501,Z4019,Z501,Z501⟩,(R u57 Z1229 57),(R u6 Z1918 6),Z2813⟩,⟨⟨Z686,Z4095,Z686,Z686⟩,Z1408,(R (R Z2196 u41 41) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z886,Z1529,(R u57 Z2497 57),Z3445⟩,⟨(R u6 Z1065 6),(R u105 (R u65 Z1681 65) 105),(R u100 Z2689 100),Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440093 ok2440093)
