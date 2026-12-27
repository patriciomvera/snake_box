import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 59930565189677) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 2031749) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136901614297241) (lf 8707854109071898132676)) (node (node (lf 9961593105864873607174) (lf 132507192107185) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 9298023808194401697948) (lf 14295793812)) (node (node (lf 47830433718291) (lf 1157563659344150720) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 139103053717661)) (node (node (lf 981871590655615122) (lf 3309881) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959840787) (lf 40136939708425) (lf 876643))) (node (node (node (lf 1089541) (lf 132507057873101) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 33539064487979) (lf 14966972615)) (node (node (lf 1187977) (lf 9445818463007429755056) (lf 1187977) (lf 1187977)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (lf 4228341815) (lf 1794139)) (node (node (lf 118209782161559) (lf 3244301) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 16644571200) (lf 4228243499) (lf 4228243499)) (lf 46734143692867) (lf 6510338079)) (node (node (lf 14832345243) (lf 3211601) (lf 14832345243) (lf 14832345243)) (lf 103916265447589) (lf 936859236700815496) (lf 130307497435301))) (node (node (node (lf 1368199) (lf 9298240007368015970476) (lf 1368199) (lf 1368199)) (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504365) (lf 132505178595533)) (node (node (lf 10403094675) (lf 1925307) (lf 10403094675) (lf 10403094675)) (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 860289795624386718) (lf 1810525)) (node (node (lf 252219172996694024) (lf 3227927) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 35737416622121) (lf 131955623329876) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 1008928926708973726)) (node (node (lf 6375596055) (lf 1187845) (lf 6375596055) (lf 6375596055)) (lf 279253416822489110) (lf 120410416455883) (lf 136904835899593))) (node (node (node (lf 1286289) (lf 909359) (lf 1286289) (lf 1286289)) (node (lf 2751782947) (lf 12483436602) (lf 2751782947) (lf 2751782947)) (lf 106115557187741) (lf 5839151123)) (node (node (lf 117108257235091) (lf 141304224653533) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691323553) (lf 68725718556701)) (node (node (lf 32437539397651) (lf 3162411) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030833321) (lf 125359358771296) (lf 132503030833321) (lf 132503030833321)) (lf 5302198343) (lf 141302345490641)) (node (node (lf 53328528793625) (lf 13422862408) (lf 53328528793625) (lf 53328528793625)) (lf 35737953542185) (lf 6241787981) (lf 59930565173291)))) (node (node (node (node (lf 548899) (lf 62129722662989) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 6376005711)) (node (node (lf 1302663) (lf 132507057856721) (lf 1302663) (lf 1302663)) (node (lf 31339370061863) (lf 2031761) (lf 31339370061863) (lf 31339370061863)) (lf 1564735) (lf 47834326425623)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 5570601027) (lf 9298167940976811278492)) (node (node (lf 1946378261) (lf 3178821) (lf 1946378261) (lf 1946378261)) (lf 31339638579221) (lf 360328107062231048) (lf 7181459491))) (node (node (node (lf 565253) (lf 130307900350637) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 13422878792) (lf 29139809902627) (lf 29139809902627)) (lf 279256166205636650) (lf 1712209)) (node (node (lf 1204243) (lf 6577340466) (lf 1204243) (lf 1204243)) (node (lf 128104984289447) (lf 16644243480) (lf 128104984289447) (lf 128104984289447)) (lf 4228309023) (lf 51133398212635)) (node (node (lf 118209782210711) (lf 3162383) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 119860189937736) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 6376087631)) (node (node (lf 12684861589) (lf 3277149) (lf 12684861589) (lf 12684861589)) (lf 103366442524836) (lf 1044949476249731208) (lf 129757741613220))) (node (node (node (lf 79790579942186610048679940) (lf 7584211051) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 2031751) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 132506252353741)) (node (node (lf 29138736029715) (lf 68726792364093) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831877675) (lf 100067638165556) (lf 58827831877675) (lf 58827831877675)) (lf 292768064666533936) (lf 53332555816989)) (node (node (lf 101715094462613) (lf 3244315) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (lf 125908377215173) (lf 1843297)) (node (node (lf 12819112095) (lf 10201636888) (lf 12819112095) (lf 12819112095)) (lf 104465954168998) (lf 129207314784459) (lf 136905372803241))) (node (node (node (lf 1417349) (lf 131957436268718) (lf 1417349) (lf 1417349)) (node (lf 3154436131) (lf 13422960712) (lf 3154436131) (lf 3154436131)) (lf 139100906021045) (lf 1744981)) (node (node (lf 99516339658901) (lf 141304224751857) (lf 99516339658901) (lf 99516339658901)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (lf 141300197728441) (lf 123709890977997)) (node (node (lf 50031738740763) (lf 3309867) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855234388183685070992) (lf 138553498501216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5839118407) (lf 123709890896033)) (node (node (lf 53330676293661) (lf 14362386518) (lf 53330676293661) (lf 53330676293661)) (lf 11511025036863824265240) (lf 7315628109) (lf 495455339820105770)))) (node (node (node (node (lf 1597573) (lf 68726792429645) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 10201653272) (lf 6644080675) (lf 6644080675)) (lf 136902151184553) (lf 4058707078566841499718)) (node (node (lf 1695903) (lf 141303419314385) (lf 1695903) (lf 1695903)) (node (lf 26940786647049) (lf 98966247473176) (lf 26940786647049) (lf 26940786647049)) (lf 4362592315) (lf 51682885550102)) (node (node (lf 84023517438318590189256710) (lf 3260675) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 4093911069) (lf 3211591) (lf 4093911069) (lf 4093911069)) (lf 33538930286629) (lf 114912455614661) (lf 59930162274341))) (node (node (node (lf 1613957) (lf 132507057823917) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 14362402902) (lf 55528357437477) (lf 55528357437477)) (lf 279255615845777434) (lf 53331750395977)) (node (node (lf 5570207763) (lf 17181909176) (lf 5570207763) (lf 5570207763)) (node (lf 128104984289445) (lf 102265856147496) (lf 128104984289445) (lf 128104984289445)) (lf 106115691372719) (lf 423388948615217178)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 131954818023496) (lf 12819226795) (lf 12819226795)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (lf 846777897163456660) (lf 58829979623499) (lf 7382777894))) (node (node (node (lf 6198790635083801870468) (lf 7584211023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 10201735192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311917) (lf 8855446076609906966672)) (node (node (lf 46731190542357) (lf 68726725247036) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994736874783114616866) (lf 116560312827956) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292766964886405152) (lf 68725718605901)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91882494582086001678942224) (lf 16644751446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412670170696942895236) (lf 53332622934096)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 104465886920854) (lf 981897982156300482) (lf 1117024664621449384))) (node (node (node (lf 1679533) (lf 62129722499121) (lf 1679533) (lf 1679533)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138589) (lf 50583239802948)) (node (node (lf 6641530511650192507012) (lf 141304224686273) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703013) (lf 125356540198966) (lf 3288703013) (lf 3288703013)) (lf 106115288670369) (lf 139103053766869)) (node (node (lf 87421711769747) (lf 3260721) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 118211393167559) (lf 1153045214564941984)) (node (node (lf 123705863954589) (lf 15033475168) (lf 123705863954589) (lf 123705863954589)) (lf 101717107974313) (lf 14832738507) (lf 1071986469458493610)))) (node (node (node (node (lf 1335443) (lf 110016824868412175078228012) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 12080701492) (lf 3422904355) (lf 3422904355)) (lf 9150449853405433594024) (lf 16040730831)) (node (node (lf 139273) (lf 9445818464107210014896) (lf 139273) (lf 139273)) (node (lf 216195324652584968) (lf 109961363914776) (lf 216195324652584968) (lf 216195324652584968)) (lf 4362592303) (lf 14899929238)) (node (node (lf 100615582834835) (lf 3211529) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 6241624093) (lf 3244363) (lf 6241624093) (lf 6241624093)) (lf 270246767524986900) (lf 128107132035269) (lf 59380406452260))) (node (node (node (lf 319495) (lf 139104127590573) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 15033491552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026805) (lf 101553310987325458780586000)) (node (node (lf 3422773267) (lf 2072811) (lf 3422773267) (lf 3422773267)) (node (lf 128105521225897) (lf 117659019165736) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299327662) (lf 14832853195)) (node (node (lf 18143619751945) (lf 3277077) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (lf 112713432342723) (lf 123710025162911)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 279253966913945638) (lf 58829979607107) (lf 60479716769830))) (node (node (node (lf 368657) (lf 7449960495) (lf 368657) (lf 368657)) (node (lf 8412526040113757855876) (lf 12080783412) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95507501207548606221221916) (lf 5704933443)) (node (node (lf 83418980732527781374738436) (lf 17249050845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744829) (lf 53332555767837)) (node (node (lf 828750302635278472) (lf 3309861) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783081) (lf 128657491050586) (lf 106114751783081) (lf 106114751783081)) (lf 43435608825923) (lf 53332488618016)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339772813337) (lf 5436448843) (lf 1925227))) (node (node (node (lf 647185) (lf 62129789599792) (lf 647185) (lf 647185)) (node (lf 783718705347707014) (lf 15033573472) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100905971885) (lf 50583239688212)) (node (node (lf 7822230220957885309060) (lf 141303956119745) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315234853) (lf 138550679928886) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545776) (lf 123709890928797)) (node (node (lf 120407060603027) (lf 3178809) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873587) (lf 16644964464) (lf 3959873587) (lf 3959873587)) (lf 963883583378350214) (lf 827491)) (node (node (lf 106113677893785) (lf 15704563818) (lf 106113677893785) (lf 106113677893785)) (lf 106115288719513) (lf 15906513101) (lf 62129722712141))))) (node (node (node (node (node (lf 548871) (lf 68726792478797) (lf 548871) (lf 548871)) (node (lf 8264866511433774596240) (lf 16912449541) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115288703145) (lf 1695823)) (node (node (lf 1302673) (lf 141303419363561) (lf 1302673) (lf 1302673)) (node (lf 26940786663461) (lf 16107044881) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401632412) (lf 120960574849172)) (node (node (lf 30238650343447) (lf 1157563658807279808) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 9298167940976811344076)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (lf 92484965266054652776169490) (lf 44535120437257) (lf 811075))) (node (node (node (lf 73733) (lf 132507057873069) (lf 73733) (lf 73733)) (node (lf 11476983971) (lf 12885426183) (lf 11476983971) (lf 11476983971)) (lf 33539064487963) (lf 16040714439)) (node (node (lf 1319057) (lf 811091) (lf 1319057) (lf 1319057)) (node (lf 128104447402149) (lf 125354526933016) (lf 128104447402149) (lf 128104447402149)) (lf 4228341807) (lf 52233044189211)) (node (node (lf 100615985488019) (lf 3260685) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243495) (lf 138551351017536) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 10805813397) (lf 3342673) (lf 10805813397) (lf 10805813397)) (lf 103916265447573) (lf 8560226109437932765320) (lf 129757943210180))) (node (node (node (lf 1630343) (lf 9298226494919463764140) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504349) (lf 132506252353743)) (node (node (lf 10403111059) (lf 1794235) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123400) (lf 131952670539816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1581121) (lf 53332555817045)) (node (node (lf 252219172996677640) (lf 3277079) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 62125695688745) (lf 16644735060) (lf 62125695688745) (lf 62125695688745)) (lf 125908377182403) (lf 1008928926708908190)) (node (node (lf 3468267126628559306774) (lf 1089553) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015777091735) (lf 129206509478091) (lf 136904835899561))) (node (node (node (lf 1417361) (lf 132507192090831) (lf 1417361) (lf 1417361)) (node (lf 30239724216359) (lf 12885426193) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472891) (lf 6107586627)) (node (node (lf 99516339626131) (lf 141304224653501) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944579064430763) (lf 102266795671606) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744801) (lf 105180088500219139439820828)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607917) (lf 128657893703776) (lf 132504104607917) (lf 132504104607917)) (lf 5839069255) (lf 123710025113761)) (node (node (lf 53330676293663) (lf 14227767301) (lf 53330676293663) (lf 53330676293663)) (lf 35737953542169) (lf 7315529805) (lf 59930564976683)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129722662957) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 1105937) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 5302214727)) (node (node (lf 1433735) (lf 132507057856689) (lf 1433735) (lf 1433735)) (node (lf 26940786663433) (lf 16912449553) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244535) (lf 51682885648454)) (node (node (lf 47832446984211) (lf 3195139) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 6644342851) (lf 9298154428528259072156)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (lf 33538661834789) (lf 40136872591368) (lf 1876069))) (node (node (node (lf 1122437) (lf 139104127639725) (lf 1122437) (lf 1122437)) (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 279256166205636634) (lf 53331750412361)) (node (node (lf 1543675923) (lf 141303956185273) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160359) (lf 138548666662936) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405495) (lf 50033349713947)) (node (node (lf 6715326495144419672198) (lf 3211535) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 123158724870216) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 6376087583)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (lf 103366442524820) (lf 1663051) (lf 1062977070777794724))) (node (node (node (lf 79791760533807327459983364) (lf 925807) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977645) (lf 132506252353737)) (node (node (lf 46730922074131) (lf 8389492828) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (lf 292768064666533920) (lf 51133398294605)) (node (node (lf 101715631349909) (lf 3277083) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446957) (lf 125358687682646) (lf 62126769446957) (lf 62126769446957)) (lf 125908377247941) (lf 53332690051153)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 104465954168982) (lf 129206509461699) (lf 132506789159081))) (node (node (node (lf 1679493) (lf 131957436039342) (lf 1679493) (lf 1679493)) (node (lf 3691307043) (lf 14227767313) (lf 3691307043) (lf 3691307043)) (lf 139100906021037) (lf 51132995625029)) (node (node (lf 117108525703317) (lf 141304224751841) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703019) (lf 117659958689846) (lf 3288703019) (lf 3288703019)) (lf 106115557105825) (lf 139103322218715)) (node (node (lf 50031738707987) (lf 3178801) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827497320592) (lf 128658162139236) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 98530627489893313900199942) (lf 141302345474209)) (node (node (lf 53330676293657) (lf 14630469637) (lf 53330676293657) (lf 53330676293657)) (lf 11511056563710617518104) (lf 3984911095072614334532) (lf 495455339819909162)))) (node (node (node (node (lf 1204359) (lf 68726792429613) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 136902151184537) (lf 14027448523)) (node (node (lf 1695919) (lf 141303419314353) (lf 1695919) (lf 1695919)) (node (lf 31338833158153) (lf 100065759117336) (lf 31338833158153) (lf 31338833158153)) (lf 35738356211759) (lf 423386199232135190)) (node (node (lf 84023517546404981246148614) (lf 3293443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 53332690034767)) (node (node (lf 6241394717) (lf 3227975) (lf 6241394717) (lf 6241394717)) (lf 33538930286613) (lf 128106595147973) (lf 59380406698052))) (node (node (node (lf 1105927) (lf 139104396091597) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 12819341499) (lf 62127843418185)) (node (node (lf 1812127763) (lf 16712007864) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160357) (lf 105564391079976) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372703) (lf 414381199000682522)) (node (node (lf 18143619768341) (lf 3178773) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 16644636744) (lf 16040452267) (lf 16040452267)) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (lf 1499191) (lf 50033081278531) (lf 60479716769830))) (node (node (node (lf 7379382255801213173892) (lf 7584210991) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412490009117514285188) (lf 11274616849) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311901) (lf 8855446076609772716176)) (node (node (lf 46732801155093) (lf 68726725247036) (lf 46732801155093) (lf 46732801155093)) (node (lf 96218878664867) (lf 117659824472116) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421881) (lf 68725718605853)) (node (node (lf 720660063086346376) (lf 3178789) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91882494649641645491191824) (lf 138552827412566) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8412670172895966150788) (lf 53332622934048)) (node (node (lf 12819095703) (lf 12214255621) (lf 12819095703) (lf 12819095703)) (lf 1515577) (lf 1053955576194228418) (lf 1080992018976014504))) (node (node (node (lf 918828892453732484) (lf 62129789829200) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100616656707747) (lf 14630469649) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472885) (lf 50583239802900)) (node (node (lf 7822122132367603810436) (lf 141304224555201) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094042157) (lf 128655075131446) (lf 4094042157) (lf 4094042157)) (lf 141300197695649) (lf 121510733455517)) (node (node (lf 102815008792731) (lf 3309873) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 131957099724906) (lf 3959857203) (lf 3959857203)) (lf 118211393151171) (lf 9445746397716005126304)) (node (node (lf 106113677910169) (lf 15301640197) (lf 106113677910169) (lf 106113677910169)) (lf 101717107974297) (lf 15906480331) (lf 1941613)))) (node (node (node (node (lf 1597587) (lf 110016824881924623227781164) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 12214255623) (lf 6644129827) (lf 6644129827)) (lf 9150449853405433495704) (lf 13893198023)) (node (node (lf 270353) (lf 8892402629997261095088) (lf 270353) (lf 270353)) (node (lf 252224121671548936) (lf 116558433779736) (lf 252224121671548936) (lf 252224121671548936)) (lf 4362592287) (lf 14430027926)) (node (node (lf 118207768879251) (lf 3227913) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 6510338135)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (lf 252230719546621972) (lf 128106595131529) (lf 130307766132933))) (node (node (node (lf 581639) (lf 9298240007368016167116) (lf 581639) (lf 581639)) (node (lf 88255274414894044026257412) (lf 15301640199) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738222026797) (lf 101553901283135817486237712)) (node (node (lf 5570256915) (lf 2072795) (lf 5570256915) (lf 5570256915)) (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299327646) (lf 14967070923)) (node (node (lf 2066179465188917542920) (lf 3293461) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 8781505959783715651750) (lf 123159530176596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 279253966913945622) (lf 12175256455500821782594) (lf 136905372803301))) (node (node (node (lf 630801) (lf 7449960527) (lf 630801) (lf 630801)) (node (lf 1368103) (lf 12214255633) (lf 1368103) (lf 1368103)) (lf 95509714830349899919622172) (lf 5704933395)) (node (node (lf 83418980840616371454885892) (lf 17249050813) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389105) (lf 68725987057741)) (node (node (lf 828750302635262088) (lf 3326245) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030849705) (lf 131956025983066) (lf 132503030849705) (lf 132503030849705)) (lf 47833655337027) (lf 123710025212113)) (node (node (lf 1318945) (lf 12885426181) (lf 1318945) (lf 1318945)) (lf 35737953558569) (lf 5167996997) (lf 61030211084363))) (node (node (node (lf 385055) (lf 62129655382064) (lf 385055) (lf 385055)) (node (lf 819747502366670982) (lf 15301640209) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100905971869) (lf 121510330671253)) (node (node (lf 1237015) (lf 141303419248833) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 105565599039546) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545760) (lf 139103322218701)) (node (node (lf 120409073885339) (lf 3211577) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405347) (lf 138554572243056) (lf 3691405347) (lf 3691405347)) (lf 963883583311200390) (lf 7181475939)) (node (node (lf 123705863938201) (lf 16107044869) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184567) (lf 14832738501) (lf 62129722712109))))) (node (node (node (node (node (lf 286739) (lf 68726792478765) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 16912523388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115288703129) (lf 5436465227)) (node (node (lf 1433745) (lf 132507192074449) (lf 1433745) (lf 1433745)) (node (lf 31338833174565) (lf 16107315312) (lf 31338833174565) (lf 31338833174565)) (lf 9298010295745849426076) (lf 120960574849172)) (node (node (lf 47830836387863) (lf 1157561459784024256) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 1286173) (lf 3309885) (lf 1286173) (lf 1286173)) (lf 1482805) (lf 43985364631620) (lf 811043))) (node (node (node (lf 172037) (lf 139104127639781) (lf 172037) (lf 172037)) (node (lf 93469629776035) (lf 12886007872) (lf 93469629776035) (lf 93469629776035)) (lf 33539064422427) (lf 16040845519)) (node (node (lf 1450129) (lf 811059) (lf 1450129) (lf 1450129)) (node (lf 101716705222823) (lf 128653061865496) (lf 101716705222823) (lf 101716705222823)) (lf 4228341791) (lf 51133398278219)) (node (node (lf 118208171532435) (lf 3293453) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 46734412128323) (lf 6376087639)) (node (node (lf 12684894365) (lf 3277139) (lf 12684894365) (lf 12684894365)) (lf 101716973625493) (lf 1044945627757707400) (lf 129757943210148))) (node (node (node (lf 1122313) (lf 1957999) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860085) (lf 123709085556937)) (node (node (lf 84672462880915) (lf 138554170359994) (lf 84672462880915) (lf 84672462880915)) (node (lf 8560118009301034107016) (lf 16644374568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 53332555817037)) (node (node (lf 88520954929301) (lf 3162395) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446959) (lf 138552693194836) (lf 62126769446959) (lf 62126769446959)) (lf 117111747322053) (lf 1008928926440472734)) (node (node (lf 10805829787) (lf 1187973) (lf 10805829787) (lf 10805829787)) (lf 101717107859607) (lf 120410282221763) (lf 128108474212521))) (node (node (node (lf 1679505) (lf 132507192090799) (lf 1679505) (lf 1679505)) (node (lf 3154452519) (lf 12886089792) (lf 3154452519) (lf 3154452519)) (lf 103916399665325) (lf 6107586579)) (node (node (lf 117108525670547) (lf 141304224522429) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944578930204834) (lf 105565330604086) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171377) (lf 105181121517887267174711324)) (node (node (lf 32437673615379) (lf 3244331) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607913) (lf 131956428636256) (lf 132504104607913) (lf 132504104607913)) (lf 5302181955) (lf 141302345490593)) (node (node (lf 35736342732825) (lf 14228168788) (lf 35736342732825) (lf 35736342732825)) (lf 31339638497305) (lf 6241755205) (lf 58830516477995)))) (node (node (node (node (lf 1204357) (lf 68727060930637) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1187975) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 6375989323)) (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 31338833174537) (lf 16912621692) (lf 31338833174537) (lf 31338833174537)) (lf 35738356244527) (lf 51682885648406)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992677) (lf 16644522042) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 9298167940976408625308)) (node (node (lf 6241361947) (lf 3342661) (lf 6241361947) (lf 6241361947)) (lf 33538661834773) (lf 43985364631560) (lf 59930162520133))) (node (node (node (lf 1220741) (lf 139104396091621) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 279256166205571098) (lf 62127843434569)) (node (node (lf 1812111379) (lf 17181909224) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402121) (lf 98967321215016) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 423388948615282762)) (node (node (lf 7895918115861830975622) (lf 3244303) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (lf 55530505183301) (lf 6376054863)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (lf 101167217803412) (lf 43435877294147) (lf 6644359207))) (node (node (node (lf 79791760605864921497911300) (lf 7584211023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977629) (lf 8265082710607389065360)) (node (node (lf 46732801122323) (lf 8389492796) (lf 46732801122323) (lf 46732801122323)) (node (lf 58827831861283) (lf 105565196386356) (lf 58827831861283) (lf 58827831861283)) (lf 292768064666468384) (lf 68725718605909)) (node (node (lf 101715094446217) (lf 3178785) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446953) (lf 128657222615126) (lf 62126769446953) (lf 62126769446953)) (lf 7822338331541218279556) (lf 53332690051105)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 101167352037526) (lf 129207314800843) (lf 136904835670185))) (node (node (node (lf 1417373) (lf 131407344681134) (lf 1417373) (lf 1417373)) (node (lf 3691372583) (lf 14228267092) (lf 3691372583) (lf 3691372583)) (lf 139100906021021) (lf 51132995624981)) (node (node (lf 117110136316053) (lf 141304224751809) (lf 117110136316053) (lf 117110136316053)) (node (lf 3020251173) (lf 119858981978166) (lf 3020251173) (lf 3020251173)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 10404224882845128286226) (lf 3211569) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827497287824) (lf 131956697071716) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 113812943986883) (lf 1153045214564942032)) (node (node (lf 87045020344130017658339344) (lf 14630821978) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11511056563710483300376) (lf 14027432139) (lf 486447590205374506)))) (node (node (node (node (lf 1335431) (lf 110016382146554406048989228) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 11275395112) (lf 3422871587) (lf 3422871587)) (lf 136901614182553) (lf 14027448519)) (node (node (lf 927837191354318982) (lf 132506789224625) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 2066251531580122365960) (lf 102264782405656) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356211743) (lf 122609976533143)) (node (node (lf 84023517546408279781031942) (lf 3326211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 3615931174303144902723) (lf 6510338139)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (lf 31339638464533) (lf 110514274869385) (lf 59380406698020))) (node (node (node (lf 73735) (lf 139104396091565) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844155546) (lf 62128917192781)) (node (node (lf 3422740499) (lf 140754200363192) (lf 3422740499) (lf 3422740499)) (node (lf 128104447385737) (lf 109962437656616) (lf 128104447385737) (lf 128104447385737)) (lf 105015911309487) (lf 423388398255423514)) (node (node (lf 18143619768329) (lf 3195157) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 138551887888456) (lf 12819226791) (lf 12819226791)) (lf 97926681079912863791333380) (lf 123710025195679)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 31339772698647) (lf 58829174300739) (lf 6577242150))) (node (node (node (lf 7379454313395251101828) (lf 909419) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526037914533249156) (lf 11275477032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810925) (lf 5839167571)) (node (node (lf 46732801187861) (lf 68726725247036) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 53332555767885)) (node (node (lf 828750302635278484) (lf 3195173) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751783085) (lf 123159932829786) (lf 106114751783085) (lf 106114751783085)) (lf 8412670172896167501956) (lf 436900847076114464)) (node (node (lf 14966579351) (lf 12214902838) (lf 14966579351) (lf 14966579351)) (lf 35737953558581) (lf 1053962173398221003) (lf 1117020815994978472))) (node (node (node (lf 253969) (lf 62129789829168) (lf 253969) (lf 253969)) (node (lf 100617059377319) (lf 14630920282) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472877) (lf 46734747664404)) (node (node (lf 7822230218758660702340) (lf 141303956250849) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7315267629) (lf 131953610063926) (lf 7315267629) (lf 7315267629)) (lf 141300197630113) (lf 123709890928845)) (node (node (lf 120407194837147) (lf 3162419) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 16644915306) (lf 3557187619) (lf 3557187619)) (lf 927851487757353094) (lf 1153045214564843680)) (node (node (lf 123705863954585) (lf 15301910628) (lf 123705863954585) (lf 123705863954585)) (lf 136901614297269) (lf 14027432133) (lf 62129722712165)))) (node (node (node (node (lf 1597603) (lf 132507057873125) (lf 1597603) (lf 1597603)) (node (lf 3615787041520735256611) (lf 12214919222) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9150449853405299277976) (lf 14966972619)) (node (node (lf 401425) (lf 9445818464107209818288) (lf 401425) (lf 401425)) (node (lf 252227970163589128) (lf 117657945423896) (lf 252227970163589128) (lf 252227970163589128)) (lf 34638576148527) (lf 122060220711062)) (node (node (lf 100615985504407) (lf 3178765) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (lf 111063963566275) (lf 53332690001951)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (lf 270245118056103956) (lf 128107132035209) (lf 130307766132901))) (node (node (node (lf 1122439) (lf 9298240007368016167084) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 15301927012) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026781) (lf 114912858317001)) (node (node (lf 3025491222364862709779) (lf 2072763) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8560118009301034123428) (lf 123156577386536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 14967070875)) (node (node (lf 252219172996694036) (lf 3162391) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 252231819058266134) (lf 12175328513094859710530) (lf 132506789388489))) (node (node (node (lf 630829) (lf 7449960495) (lf 630829) (lf 630829)) (node (lf 25841275035683) (lf 12215001142) (lf 25841275035683) (lf 25841275035683)) (lf 106115557187765) (lf 6107619411)) (node (node (lf 86321931657363) (lf 16980484317) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204361715875) (lf 131953475846196) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389089) (lf 68725987057693)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 16644784218) (lf 132504104607919) (lf 132504104607919)) (lf 4899528771) (lf 141302345490653)) (node (node (lf 35736342749213) (lf 12885991488) (lf 35736342749213) (lf 35736342749213)) (lf 35737953558553) (lf 7315497035) (lf 61030211084331))) (node (node (node (lf 647199) (lf 141303419363565) (lf 647199) (lf 647199)) (node (lf 819750800968704134) (lf 15302008932) (lf 819750800968704134) (lf 819750800968704134)) (lf 7084401006900703232156) (lf 14765695172)) (node (node (lf 17044108140563) (lf 1157563659344281824) (lf 17044108140563) (lf 17044108140563)) (node (lf 3984766962290204688420) (lf 109963645616186) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 9445602264933595480224) (lf 139103322218653)) (node (node (lf 120409073868947) (lf 3227961) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405331) (lf 16913465468) (lf 3691405331) (lf 3691405331)) (lf 1646665) (lf 6778806339)) (node (node (lf 123708011454621) (lf 16107217008) (lf 123708011454621) (lf 123708011454621)) (lf 101717107875993) (lf 15906480325) (lf 68726792478821))))) (node (node (node (node (node (lf 548883) (lf 68727060930661) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 139271) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 136902151184565) (lf 5436465223)) (node (node (lf 1695889) (lf 141303419347177) (lf 1695889) (lf 1695889)) (node (lf 22542605918217) (lf 2031633) (lf 22542605918217) (lf 22542605918217)) (lf 9298023808193998979228) (lf 1761367)) (node (node (lf 47832447000599) (lf 3162371) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 9298167940976811344028)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (lf 31339638579237) (lf 360328107062231048) (lf 7181459523))) (node (node (node (lf 303109) (lf 130307900350669) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 13422362631) (lf 1351717) (lf 1351717)) (lf 32439015923739) (lf 8781650092566125297862)) (node (node (lf 1712273) (lf 679987) (lf 1712273) (lf 1712273)) (node (lf 97318121824393) (lf 131951596797976) (lf 97318121824393) (lf 97318121824393)) (lf 4228309039) (lf 51133398278171)) (node (node (lf 118209782145171) (lf 3326221) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 117661166649416) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 14832378013) (lf 3342675) (lf 14832378013) (lf 14832378013)) (lf 103915996881045) (lf 1044949476249747592) (lf 127558718357668))) (node (node (node (lf 40134926082057) (lf 7584211051) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436579) (lf 2031623) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860077) (lf 132505178579145)) (node (node (lf 1220629) (lf 2072701) (lf 1220629) (lf 1220629)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 2398355985748246003744) (lf 68725987057755)) (node (node (lf 84122774184073) (lf 3195163) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416605737) (lf 119861129461846) (lf 35737416605737) (lf 35737416605737)) (lf 125907840344261) (lf 1004422578034032798)) (node (node (lf 10805829783) (lf 10200743941) (lf 10805829783) (lf 10805829783)) (lf 105015642742935) (lf 129206375243971) (lf 136905372803273))) (node (node (node (lf 1286277) (lf 131957436268750) (lf 1286277) (lf 1286277)) (node (lf 3691323431) (lf 13422362641) (lf 3691323431) (lf 3691323431)) (lf 103916399665309) (lf 102157552558725185994768402)) (node (node (lf 117110136283283) (lf 1153060608667254972) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944579064422562) (lf 109963377180726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171361) (lf 123709890978005)) (node (node (lf 50029859659795) (lf 3260715) (lf 50029859659795) (lf 50029859659795)) (node (lf 7084346957107568115856) (lf 16644833376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5839052867) (lf 141302345474257)) (node (node (lf 53328528777241) (lf 14362001413) (lf 53328528777241) (lf 53328528777241)) (lf 35737953443865) (lf 7315497029) (lf 495455339820105802)))) (node (node (node (node (lf 1335429) (lf 68727060930605) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 10200743943) (lf 3422855203) (lf 3422855203)) (lf 106115288604825) (lf 6375989319)) (node (node (lf 1433759) (lf 132507057660081) (lf 1433759) (lf 1433759)) (node (lf 31339370061861) (lf 92369177608216) (lf 31339370061861) (lf 31339370061861)) (lf 35738356244511) (lf 47834259308566)) (node (node (lf 84022336846697872777953286) (lf 3227907) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 5570617411) (lf 1826911)) (node (node (lf 2214830101) (lf 3162439) (lf 2214830101) (lf 2214830101)) (lf 29140480991253) (lf 43985364615176) (lf 59930162520101))) (node (node (node (lf 1351813) (lf 132507057823949) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 14362001415) (lf 29140078370853) (lf 29140078370853)) (lf 270248416591036442) (lf 62128917192783)) (node (node (lf 3422724115) (lf 140754200363192) (lf 3422724115) (lf 3422724115)) (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405471) (lf 423388948615282714)) (node (node (lf 7896026205551422750854) (lf 3260687) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11745452199) (lf 128656283091016) (lf 11745452199) (lf 11745452199)) (lf 55531042054213) (lf 6376054815)) (node (node (lf 8117414157133615939732) (lf 3309933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366241058964) (lf 50033081294923) (lf 7382777926))) (node (node (node (lf 110512261243017) (lf 7584210991) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229502117) (lf 10200743953) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311925) (lf 8855378520966094717072)) (node (node (lf 29139004497941) (lf 8389361724) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994520702001000833058) (lf 109963242962996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292768064398032928) (lf 51133398294557)) (node (node (lf 101715631349897) (lf 3211553) (lf 101715631349897) (lf 101715631349897)) (node (lf 91880723694654925561987088) (lf 131955757547606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8412634141899923931268) (lf 53332555735073)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 855785096552431766) (lf 129207314768067) (lf 1117024664621449416))) (node (node (node (lf 1679517) (lf 1974385) (lf 1679517) (lf 1679517)) (node (lf 88858040197222780681601030) (lf 14362001425) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138605) (lf 46734814781461)) (node (node (lf 117110136348821) (lf 141304224686305) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234859) (lf 123157516910646) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 10404368998033204142098) (lf 3244337) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827363070096) (lf 16644866148) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 118210990497987) (lf 1013431976714698912)) (node (node (lf 87046200935750735069642768) (lf 15033171973) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288719541) (lf 13758980293) (lf 495454789460115498)))) (node (node (node (node (lf 1597575) (lf 110016824881924623630434348) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 7084382990303170461848) (lf 14966989007)) (node (node (lf 1187857) (lf 9445818464107210014928) (lf 1187857) (lf 1187857)) (node (lf 252227970163589156) (lf 105563317338136) (lf 252227970163589156) (lf 252227970163589156)) (lf 4362592311) (lf 14899929286)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (lf 270246767524986916) (lf 128106595147913) (lf 55531914428452))) (node (node (node (lf 188423) (lf 139104127590605) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 15033171975) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1548349) (lf 62128917192777)) (node (node (lf 5570224147) (lf 140754200363192) (lf 5570224147) (lf 5570224147)) (node (lf 101716705222793) (lf 116559507521576) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 14967087323)) (node (node (lf 31338296188951) (lf 3227925) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (lf 97926681115943859833552900) (lf 123710025162959)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (lf 30239992635415) (lf 58829979639883) (lf 7382548518))) (node (node (node (lf 237585) (lf 7449960527) (lf 237585) (lf 237585)) (node (lf 8412526040113556504708) (lf 12080021521) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570810909) (lf 6107603027)) (node (node (lf 83417800140907063963435012) (lf 17249050861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421857) (lf 68725987057749)) (node (node (lf 828746454143238280) (lf 3227941) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030849709) (lf 125358956118106) (lf 132503030849709) (lf 132503030849709)) (lf 1630279) (lf 53332622835744)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 31339772813353) (lf 1679437) (lf 1117024664621220008))) (node (node (node (lf 385041) (lf 508967238280806448) (lf 385041) (lf 385041)) (node (lf 100617059360931) (lf 15033171985) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472861) (lf 414377900465750036)) (node (node (lf 7822230220957683957892) (lf 141303956250817) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009381) (lf 16644489270) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 139103322218709)) (node (node (lf 102814874558611) (lf 3277107) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 138554169589866) (lf 3557187603) (lf 3557187603)) (lf 963880284776317062) (lf 1153045214430625952)) (node (node (lf 123708011454623) (lf 15704342533) (lf 123708011454623) (lf 123708011454623)) (lf 106115288719529) (lf 14832771277) (lf 68727060930667)))) (node (node (node (node (lf 873787397950718084) (lf 139104396091627) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 1531963) (lf 16040714443)) (node (node (lf 663569) (lf 9445818464106941382832) (lf 663569) (lf 663569)) (node (lf 252227970163572744) (lf 119856968712216) (lf 252227970163572744) (lf 252227970163572744)) (lf 34638576148511) (lf 122060220711062)) (node (node (lf 118208171548823) (lf 3195149) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (lf 1613893) (lf 6510338127)) (node (node (lf 12684861595) (lf 3178833) (lf 12684861595) (lf 12684861595)) (lf 270246767524872212) (lf 1044949476249747652) (lf 128108474179749))) (node (node (node (lf 1237127) (lf 8855504637150434525356) (lf 1237127) (lf 1237127)) (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311931) (lf 123709085573325)) (node (node (lf 10134659219) (lf 1925339) (lf 10134659219) (lf 10134659219)) (node (lf 8560081976655523119240) (lf 125355600674856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144030826654) (lf 999920078253801626)) (node (node (lf 252215324504653832) (lf 3211543) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 26941189365801) (lf 128657088397396) (lf 26941189365801) (lf 26941189365801)) (lf 117111747289283) (lf 1008928926708973774)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 279253966913847318) (lf 113813212455107) (lf 132506789388457))) (node (node (node (lf 9887797121271134814212) (lf 909391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239321546787) (lf 12482723857) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187757) (lf 5839151171)) (node (node (lf 99516071190675) (lf 16980353213) (lf 99516071190675) (lf 99516071190675)) (node (lf 837765199746654370) (lf 16644472884) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744825) (lf 68725718556749)) (node (node (lf 50029859676187) (lf 3227943) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751766697) (lf 138553095848026) (lf 106114751766697) (lf 106114751766697)) (lf 47834058006599) (lf 123710025212065)) (node (node (lf 35736342749209) (lf 13422362629) (lf 35736342749209) (lf 35736342749209)) (lf 31339772715033) (lf 5436448837) (lf 59930565173323))) (node (node (node (lf 647215) (lf 132507192107217) (lf 647215) (lf 647215)) (node (lf 819750800901554310) (lf 15704342545) (lf 819750800901554310) (lf 819750800901554310)) (lf 9298023808194401697964) (lf 14765695124)) (node (node (lf 30238247673875) (lf 1157563659344281792) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 139103053717709)) (node (node (lf 837756402579759250) (lf 3277113) (lf 837756402579759250) (lf 837756402579759250)) (lf 3959840803) (lf 44535120453701) (lf 6778806307)) (node (node (lf 123708011454617) (lf 2031621) (lf 123708011454617) (lf 123708011454617)) (lf 136901614297257) (lf 15906611405) (lf 59930565189709))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ca000c9cf183e0f4c4ff88b30002044c1e988b301f6009c01184c3184e274c61b8bd504b6303c4fd8c4318ae272a607c7c9188900064ff8c1f07a6273c45980010227276c47c89ef07a613144e380fb138226f40108c0f1842316a000c9ff183e0f4c4e788b3098a03ec0138023000226ec2618c2713a6044c61b8bd5127a096c484897907d20a0462289fb18af0d3414c4c45898a271c07d89c1137a008447a87c700aa05640ab81a303920812613c3db18c9307e60f89fe98431f046064c1f9842274c60f88b301f6009c01183cd04b63112610cc271842273a60fc4c5138e309c4e78027004a100460f89d2984f315c4ed8c6f18ae276c26289c7081a03ec4e089bd004223e44f788b3184e274c60789cb18e2316e02a815701da316c4f14ca3881a22c2638c26718e1328620688b298af13144e3840d116603ec62b89d317aa096c0138023188b303c6224c798f76303262bc0270046303c4e58c5718f1327e0ed815898af009c0118c570535131626289fe993b093464dc7bf0f4932663c08c978ac61eba623c24d0f7e20743d24c2d8806313a60cc40318312fb6014802518592f7621b83a8926311741d449178102245c49844c581f62fb408389d3098a311c5ee4c93888a10aa63dc9d706e611141ce4c538c6e1d5a623c3d3116631ec1e988b3137a30dc5ea83351886272c1f389db09b20ea410f8278898b03ec5f68107188e1312624c65d0e221aba262c9d318a6312463989cf004e008c45883ff13960a7c0138025098a0e7a624cbe913b5311e4e98c9313de23e447589db140631244e78bd507ea096c6234c9393a6314c0f589db11da0fec5018c7d13ae324c4e78c271165324e0138bce984f0fec0138023183a2f5426c825b07520a8c6224bed93ce03ec6138bec98f7273c1f28c65981e272a630c3d31161316e014802518c1309e62d89db07a600a4011869b1166155c63287cd13960f7c1f289d3184e273a62dc9c1137a0f741f183e713a6273c4e58c3717aa09d434d86990c42075c04a4bed81f6279c5f688ad0d36155c01480230b16277c63d8c7118b6274a630c8ed185a280a5f6c9e701f631844ed88f713f623e44f7802900461a6c2ab8bed13be31b631b858698c3279c07d8c6113c6324c63689ee992b0fd44594c93804a008c641c1eb028531864f380fb137a009401186990d361884641814303d627bc3ae8c609923145c2ba4c838052009c0128023028607ac4f788eb11ea1d7450189fb0cfa15246414c59905e01ca5f6c69b0ae2155c4258bed13a631643db4bed87f62fb4459825b18e1323e0eb8335097932362a487a2991720cc4504c89905e2282634c83318d1321e4258c858ef21eba621c25b18852f761e98c73139e0f944e588af0052008c3e68bdc990727cc403879899031de463fc84b0f6131f625583ca98f7009c01188b1115a0ffc1fd87c71396276c63cc9fb18ef0d3414f4c75866a0252639c3f5116131c601380230f9a3112637c407116131b661289eb18d71cc434c4c69906a01ca62cc26713963164633c411116531962c589de98c71f1c4564c618aea145c33e4c5f90aa1ee262ec5450cf9316e62c88ac928b26dc4a24c578f92315a62cc7cd18af099c4e54c558f9a300a629c0250046050a4a3c9b9128d16fe2a185bf0a39314623983ef09f5313e1b284fe989b2124625c7f710e931260138025089e0e7a623c027004622cc6218c458536272a621c7c30f9a27cc4ef856318831de43da4c3f8052009461c4c3d849a1f143d24c3b8a9601ca61cc6550ce930de1fa83ca986b10fc4674c338a7e19f2618c83900e530be20888ae985b1b5c33c4c2b84420b82614c8f91159309e1fd89bd17aa307419a8279043e0ea426c88b0984b00a40128bd89847101c4574c21804e009460fc371073530761f783ca98371cf434f4c1986ca140260bc3ff0799305620883650585304e23a807298230fc41e64c0f8f8630364f98c098ef23022602c02900463012605c8ed1161302601480270f2d301e5f3858a980b18dc2c74c03881622ca600c78117ff21543d74bfd880611745fdc24d07512fe636388ce97ef15843d74bf58ef21e5a4afc9b512bd2fce4768bf187f622ba5f7c37307352fb64e089bd07f60f3c25984b101292fae013802507352fa61fd88b097cf155c34d4be58a9216a25f1c40717c323dc4574993936a264a5efc78111512f764ef85630b152f6e2a487a88e47197439185690d152f6632b867497af11cc2804bd587ea0f325e9c8f511592f464a589679366259a5e7c373088a0e5a5e6c7830cbe22a25e5c37117930f5c1cd4bc78a5e1e5a5e2c7790f292f0e23780729783195c4544bbf86e20e64265813307752ef618b82ce9777265c4db898897731e9c3d285fd106201ca5dbc7a70f4a17f42a64bb58ef61fd43f44bb38ef61ff43f34bb1821a042c5c64baf9542034c56b4bad818e19ca5d5c0c707352ea62948792974f041c1dd4ba584ce0ee25d1c7a90f461f0c1284b95801608d45ca4ba192562e7e02f890d921a247a5cec8470f612e6e483800a973303545cbc00b172b017c48389b712392e4e4038b91889e23325c7c52f16552e36135826d1717002c040890b137224aa5c4c92b01012e1e090869a970b039c3404b83847e0eb25c0c0ed0d012dfe07780ed00e6294452e83dd14c9) (ReplayFast.packedGroup 6 0x37d60a98a509bcf31fc05380a300c201946f34dcf8eea23d447c8dcf14c937ce2ab8df190961eba6f7c4890791373e6e78a849bdb23045304d8598fe029c051806100ca36146f3c7090eea2a2447c8a6511ea2a1454686c11b9f30d46e48a6111822a025f2c7c117c9361646c8de714ea31fc05380a300c2019436087750e0a373c6c28a8497cb029c0508be49b9f029c0528dce9b0b029c051877514f2212c05380a10e2a354453485490b42155c6c287ae9abf31fc05380a31bc22a1445c8a811bda1f043e18a6914aa1e044238df114f218dc6f988b1150a1f0453486370f8629546f7887914ba0d346af4df391da29941a688789be323ac3ba4ded9bc22a1463f806100ca22b447088eb14f21c143d18549141a021c64886971bda29c26f7c7c31aeb35d43d84ded8a3e15245348deb8ac637a631b85849bcf021c6f2808510d537966f08a889bc71ef46464de1905a029c05288e90f7622826efc5570d2d37763928d729bb7158c6424bd7814a028c2038bd69bb31ef44504dd7914a0ee26eac3bb17620ee2496c92d0101374e3888d2c9ba319743464dcf905a22726e6c4a11a71372e0418a0d01da039c0954dc98fee232a6e3c0fb0775371605180a1081a36e26dac2270f2936be32e8d5c9b4f1fcc3d24da1888a233a6b7c2271a6931fe6b78daf18fe22c45444c7f9b5e36d46d38a8d18fe1b045448a5d115a368434d85571b6629f43dd87c3150a29544258dc184ce1eda6d9c8cb100e2a143e48a550ef2344a6d0c8ad07a6297407d8dc114fa37146d08413194636ca6e2c7c7150a370e40388ca9b831eec3e18a8514aa212c13383bd1b7f22943d84dbd810628340a480bf025536be04380831b5d36ee31b884b10e536e6076815a9b6b36d45444db78fe6232a6dac087010636d44588daf8eba36ba6dacda7151a1b041fd83f51b6729946d8ccd914b136be35b87429b5b22b445983fb120536ae05180a11b53048420081589b4f31fc04380830de21bdc3a14da5908e368e3c087ae9b43020c5068065138a04ac00d80bf0a9e1a026cfc0fb17cd36761b883969b33031c6cc4d9b81ce0eba20cc41901da106a6ccc51f0d01365e1198bc498ff01940308c7f0d6e1c126cac7f30f25364e069839a9b231f043e68a7d14aa363e3bc8d8984ce1ec26a8c6370ea131fe6b78a6d0d821d743988a750cae2a2445888ad18fe29646c48a7d1aa2295420a87cd14a229a46c6c0d31ac714bc33c4d5194fa1de41198d63150a1f1c6a84d63850229f43bc886f0fa6358c52e8d8b86e222a26b1c84b014e02842008a5101a619dc6b187ae9b13195c3e18a551b1629742008d889b170f4c32b837104ce34ec53284131b1333845284c7f87a631cc6518c6f081629745288a6514aa31fc53e87c114d2011c6b44c7f84ce195c3bc8c7f150a1f1c6ac8a689b0f08cc1cb4d858f02360e45c8a809b0304846bfc3f902b135f645e8a609af7212c5424d7980c22714090812701e535de21c842a9aeb099c52a4d738caa33726b8c5a10ac629a26b7c08701061adc3a34d6d886e233a6b5c23317e935a63dd8a851acf099c6b2c34d0539358e28f85570b4135860f587529abf0fec5324d5d820e1a326adc34d10e9356629786709aaf19543384d558e221d426a9c77b0fea1e526a8cbc714d1353e20588ae9a9b19543394d4b8c6e352642388729a8f195c6a2c6c30ce5350e0f58c529a831dec3ca4ce5814e0294043808519c934fe2b18bfe898f0f9c0a18291098d34f61bc8ba49a77125c1dc4d3986f20eea69bc28310e934d61fa83a89a6718dc43d4d31814a02841ff82c49a5f0fbc2804d2d8cba3372695c3b905061322694c52d0f25349e291855b0b15349632f89089a4722f45464d218ffa234a68fc1071a3b122c1dd4d1b94f2346636b88ca9a2f23bc4734d158d82147c3414d1384ce1ed2688c6d91a1f196432d8b969a1b1dec3ff85310f25342e06383ac9a131ff44664d079412270404b80cb01a22e5a682c1eb0281340e1bc88a89a031dec67fc7f50f2533f60f280cf0279242e4dc890a99f707ac2684ba19742020267cc1070d1d33de31b887299eb0dc41dd4cf38fde1fa42ee85ba99e3102c1624cef819e0e6261cc0d3187133b642a8a8099d721543d84ce98872132a673c25b0f613396436889c923b247402f4ce38caa3386069867297370ddc484c9091735337e244843709f933762b1868a99b71ff44654cd9889e233a66bc0d3073133563bd87fd19a714bc3c94cd185920b3435786ad02c605ac2dc85b1172d333e069823307ca0e6a4cbc9b7132d120628c85ef0aa511fe240806d08fd333610f83c5075932263248c88982711dc6094ccb8bf217d43d14cc987ee0f22663c1fd0dfa1dc2662c5ff00e61bf44214cc38bf61532660c5fb0aa532fe05180a70eea29e265ec3e51977011c0a14cb9917632de38a8b5c996b071c0e984fc9967187c309889e9963103c657c1ff02b132b623983aa99571cdc3b64ca986ca13e2653c8a1065a225a652c271058131ee10f83a898e31cdc632c5710d39316e3f987a298af1d940ac4c458a921a12621c9f70ffa27ca613c84b192d307e20688ae800327fc60f800118c1303e12d83cc8003307c4ff800107a603ec01380250226303c4ed88ed1406309c4e98c7d18f5309e1eb8c64981f0f84632411387a6)) (q (ReplayFast.packedGroup 6 0xd4a1a8c09d06a107b604d81ec83df026c0f740d9804a036206dc02501b50d3e04e834e8477009c11d4237804e08da11cc0270471045601b8114821f00dc087426f807209ba2b5c03b0ad514d601485348a6700a42994537805214da31cc09f0c71012e011804a8093008c024463b813e18ea026c0230099035e01280d69dc31f044594e9386023a4a76fc40712612f5e4768bd69923010c6484cc38062330a660c031198115ee021857a8aef010c2bb4579808615e22bac0430ae91546018855080ab00f402a4653814e194a326c0a70c99194605386508c9f029c32740f1805a03c207ac02d01e903ce01680f281ef00b407b4369814a0da21b3c0a506cd0db6052836c86df02941b7420181460802103c0a3040d014601e805080a700f40294bbd85d62ef2101c0a3040504ae01f812a825b00fc096427d808209f2097c03f025d1536018854c81f300b407c436b814a0daa12cc02f04b10816051820484f7010413d427f808209fa13cc04104f1154e01885528a9f00c42a745558062155212bc02f04ad094e017825284ab00bc12a4251805e094270ac5ef1c2912060188480920f1de43c18785001608e448389b712a53b76452837b046e1e5276dc1eb07c6132a76cc63d0b413b5e0fc85009dab189430b889e9da7226430c88a09da3357454d4ecf87b22e9a766c04f02b53b2e12582c49d731c9459c492b833613ea48fcebd10b6020449589b9123e3ae4402880300bd3b2629e851c9d8f151c3d54ec58c921dca761c821104601ca734ce69168524a649480809d83212c43c4ebf8b1a163c28285369d7b1b7475dc457119d3ae646688cb08ae115436d805e9d6f033c22b83989d6b065c1cc492580be26b44924eb38e4a3ac632e868a9d5f1b1c59c4ead913217e444f4eab867a0b12754c1cb09fd3a9e2b18c869d1b0dc40838e8c9cd339a473dc411116139a673d88f711da23e45a08b45167639a45924ea58f8622ca751c80710e539ee73d841116853a860fe84fc9d3f1de459e490b9216002a74ec6c71b9124361a7805f121a25b24c5c9b513153a6e18d831907713a6606383989d2f229c6ae4e958fea2cfa749c22104ad3a4602781509d1f18a42ab85a69d1b0f641de4e8b809e0562744c6c711953a1e36087529d0b041c54d4e838fee2332740c26b0f0a1ec273fc56f0d3539f629e87a29cf739945a14e798e1e1a5a73ac5571ce939de0ed87569ceb18a42d04e738f9222ba738c7c3115d39be40388cc9cdb201c43a4e6b91461ec2734c8c11c722cfa733c7cd116939963e688b29cc7172c28e4e618f022cfa72fc65d167139764608b3e9cb723ec325889e9cb3151c3d14c5988ba13da41ec83118b120ee41d80711079263e4db898e9caf22e459f4e5586f212842154e5380de01b441f44bb83a6075c34c44b98976023c25c4e51914a1eba727cabd16ca2c14726c34d09221322725c13f027a07ac55e80471655392638086ff00e5391e37d86fd00e5391638c87570c0e1a2a721c4e909b20f22720c06f00e211f271ec401024238f40ac8e3f8b2e1a6a71ec1a3040a072c34c4e3b83ae12f271cc637108e38de3fb88729c6b0eb41d481a901e538ce259811d079538c6584843f16392ede5db8e2f80621e9a716c77919a538ae3e48d4e9c5315fc3a84e2784821e9263ac04118e9389601680310d01388e32b8d589c431eec3d54e1f86e60dc45714e1794920252494c9b71251385628c85d29beb00b401886829b670dcc1cb4d3f8e0a22ec69f4db1844e2f1269fcdb3150a1b043828cbf1b621b9c53c8d3f0f761a1c6e78a690ac62a3405380a50146028438d8db7114223dc53287a30cf61a443a980fb03d637d269fc6871b9e29a453e8779117e34fc5404dcf8f8e33926d9c7051b66373a701c34d10f5373e65f8e0314d2158c6e787049c0732fc5468db117ca29f43bc8807190a35c46f9c51f0f2535c605380a10aae35c26d8ca8d18fe36c26e7ce170f5d36ce4238e04997f380c54687050d8232fc52c88c31b42298265fc7051b9e1b9c53c8a8918fe29c434c8cbf0d8237146e58a510d02297470a869714ba2a346d98df31c3b23dc6374df394ba29940f583dd1186298421f84ca9b672a342ab8a851b660f4c203840b14ca29540f5834d099d36ce45983ad1b661e7c53e4dcf98fe2a245468db1814e028c03080650d82373c3864cbf94e22a243828c7f0d8236c43a486e7197e1a6447c8d7914ca2a34031806119b229641fa83ab1186120a6d8ca7115121c1463f86c10d2e37cc6d84e1b8f7622ca6d8ca8d14ca02140418a0d010e36c445888b312061f243e38575003a09e41e48e19918612f26d8c3f51b6137ce1fd88b111ee2a146f98e178f02381270ac4a11c21384e3c088551b1138464618a609c1f21547024e0d849a0aea705c779100e334a704c04714a9381e6e48e05917e2a02701c8bb0e0937f64238a809bcf18dc46ec1eb0eb11c1663f80a70146018403288dd0e0a1c2c46c87749b0b08cc1cd4ce5814e028450680870b4e16a429d857a91bb37f46f386f714f2361453e8a7518fe1b0438a88bd117223745308a8119ca2a1442487f50ef6282404b89c1190e1fa42ab8cd10d2e19745384d758f9235d2700c0a7014a211444e881f19d937fe3bc88a89bfb23646f34dfb8aae321a6fcca511b8a29626fbc8f51511) (ReplayFast.packedGroup 6 0x22a445c8f9b8f022daa7ccc34310f13d4e42a8b6a943b107c50e8f5316a22b7c3bc8f979f262d727cac4a509462e827c9c3731f2319744544f8d91722dd27a9c6691e863d4c5a98ab913ce29bc5178b4715a62d2451a823306e622e45a6877b115219943318f8d15d612841eb83b9077636cc1cd825f088611044878909124224cc36280d91f1f04cc3a94f8d97d22c527a9c6691ea627ac5198abb15aa2d7c51a823306e622e45ac877b1152197c3308f8315da12841eb83b9077636cc1cd825f020e110c7c5c0d91f13244449c4f8397d22c5a7bac8b107f6100454b4f538cba3dd47c18f5315c13e0e32e8f65155a273c50b8a571f0622a4345837f06f20e045648567121e26647c486ad0ea21abc30585d902c62fa449085bd1ea22b327c4c9cf142e159c4878a570d921b145f48921159a3e047a8c23108760d1c1648f509f0f1fcc3ca4f8581f60f2a7c1c77b1f0322e456d4f7f82d62e5a7bec93712413dee31b858c9ef322e45794f77813e026c3ab4f7596d22b5c1b988b916c61dec4544f73880222c27b8ca75002e004c00a899a9edf1a2c7aecf5d0ea13db629a8f6b801626327aec5110ce619c4066857f0bbe3d727b4c3d717493d9e1b988a89ecb19747a94f63882622c27b0c6551ea528767a18a1d160a2bfc4eb8a1f160e2b2c5818b010d86195c3388d4d0d5e14a406a80cd0d1a1de40dd88a902da0dd47afc90f12913d4640082fc943b3d0c7a88ad1155a2b5c56c89cf142e295c56a8ad30d86195c33886af0d5a14c4294816302d61a2c305877911520dfc4878999124216f44008a1c9ea30dcc7a88b3d166e2ce47adc65d1bfd3d461b98f431ea227cc51d8b6116962d5c361865d115219c46a686ad0a1603342ed8f5b1ebb14d44c4878512113d6e714868a9ea30dcc7a88f598cae37fa7abc1ed1eab24544a8497583da16f44ba89509ea70dcc6ff4f5186e62d7c5a3865511523d3e3bd8f4d91722d627a5c6d51e9314c43384f478b7a243c4cc4f45928e2e2251ac43914693d0e7a08b550e4a2d227a0c7150e362d1a79fccb916cd3cf61bc83b89e771a0428b869a9e732d9c3638b5c9e6f185c31085a69e6b122c21f84c89e6727fc5b38a47150e2de455487530ea2079c0f08f318c6a18bc5d04cfb957a2acc67d8a8e9e5f03bc23883aa9e5b041c3484f2b95e61ff45784f298396080a793c83d00e63c962a587a89e470ccc19b82249e43188430e851c9e3f01ac03387091be93c76021803f0d353c6e5538e3915313c660f587549e2f18842bd4ceb8f0233aa78ac49109422b92789c8470fcd3c463bc87fd0f253c3e3bd87929def3bdc5b987fd16d938be0178e2e9e1b18dc023858c9e17023c3a24741805e00b41d6473f8e82024439f4f09811a02243a24f0783aa04b2782c5450b413c0e29d85a09e03211c5b14eff8142015277ec15b0b36015277dcef9155e0f745474ef987ce0f6c5494ef78fee201c5b54ef594022a240394ef3958a2c3456f8a4916dd3bc65788a4915913b7654f810715d928865108edd11953bbe77687090cf93bb634081ab0cf93bae09383ca9dbb23342228ad70d8e2b52520c01914813a4e6d088cb100e2b6271ec06f02fd28a61108a28949b2a442008ac8949308cc5e74a4595e210045514a4181ce28f61d683ab061a094a51cc6371aa2158c36d86dd0d221d5c48e81b51251288651088ca946b0dcc1f08d868b2b22cc0908e3d0d36055c2ca86809463122c1ed84c88b9f173c28e4a2d83d60f9c2684a2986020942512c37909160f6c5d24a21960a1b1c5814a1d84622f1250cc3711db9007e4fe801e942b27a450e4a1193ca2862506c9dd1429282e4ea8a10940b281450649c593e2282a4deca01137926e64fc89b8936f27844db49b593a226d24d9c9c9136526b64fa89ac934f27344d349a593b226924cdc9ed1335261e4e2898692fb270c4be403d805600f2019c9bf006525de0108976812b00bc749405580560152028c02b00a1014e015805280970264025404981320122026c0990099012e01a804a809300d4024404d806a013200bc0170129005600a80948027004c04a401f948a007a50eca31003d2866516801e942b289400f4a11943a007a506ca4d003d282e51c801e937b292400f49b99482007a4dbca29003d26d650c801e9367284400f49ad947a007a4d3ca15003d2696510801e933728d400f4987941a007a4beca0b003d022e045801e8113022400f40438086007a020c041003d00f601e801e806700cc00f4977937a007a046c08d003d00fe01f801e80bf261c02f400b930e002a4adc98712b5244e4d68912927726b449d40819366020248ac9b3122924464d9891092eb26cc4cd4971936625c2487c9b5121d258e4da897c92af26d44ab4941936a250249bc9b5126d246e4da891a92c326e44b149559372255249ac9b91269248e4db8922927b26dc4b0492f936e24f2333c9a50ccd249e4d38666870725dc1c1492392ea0e0a040c92f0101017e493805e9243248402f49159246017a005c9150015244e489800a92232444005490f921e002a5dfc3d9177d35a61ed8d68976300dc5d84b8d80722e325bfc02d16fd241e013890699fb0f8c67e4ee9908e326262fc78118bd3b9e20a8e669dcb1f0c6174ee3882a3a2a719c3f91c65331e4798cc6822300dc0884353813a))) (q (q (ReplayFast.packedGroup 6 0x22c480090058cae2f7a800d00116253fa6248843907c23fa2801c6570d863562800c3fb1f822ba27d5c373158e2adc55d86571f5525760908154922f0dcc5ef47ed922e1fb45b48b6115ae2d9c458895d1f0322e45b1495d87a60dcc55e82330ef63fda3f6c91712ba2b645708ad51f022ab43f68ade9fcf3fcc4548f518cca243a3f6c71511620f4c7a887ed159a3e5e1fd8ac91f07128469e4f518ef6354c3cb8add0a3e318c33e8acf0d8238a45ff47ed8e2a3d4424883d30fda0de452681eb1fce133a3f6c22b07a61dec52b8a17139e22a47f98665121e1fb426484cb050607ac1dc8a4c8fdb1dec21e89210ffe1b142d887ed084a1ac24aec91712ba3e5c7c14817902e017c4d84f979f2e2dc47ffc8b916d53ff67a68b5e9f2f28d47e08f9716fa2c8c5f48af89f2f3e343bc823306e63e5a7c1c95d1fc62b1a50ec2d112ce24e24aec917143a3e0c55f8abb158a25744584cfb8fea352a4aec3d30ef6284c4e5837310aa2f7c33286631fee33ac3d7822d0aae242c34d895d01f63ea41e98aaf04de0fec2008319156610e467d421d859a08727c1c9171f053fee45883fb1f853e0e1b98f830e2a2d5c5ae877b04663e5e45883d31fed3e0e7c18f969fdb080c27e4f8384661dec3ca87ff0f2e0dcc4548a350cd23f04675803904c23fb45ae8f8315d93fb628480290cca24244c485331eee3fb27cbcb5716de22b44588ffb165a1f1c5b68fc115e229141fd8f9716353fee53d8a3b13e60dcc7f68bde9ff308cc7fb4d05808e34127fbc7971b320e6a7f2c0c70d01245e48b8fe516cd3fd609086989fcb3f9448b8cb69fe71e1c33188a89fe30dcc3c088a90cca198c7f787b110b224b448782cd045208727f7c26504c22e2a7f2c91716ce245c50e8b7d15be3f945628b5d150e291c5448a0113fe0dcc7c68bdf1fde3fb45994fef8a9219f472488390f453fb633186650f0221541b98ceb0f5e09941308561121e3e24484892d094a10ac2218441123a3fae36286309fd313246d98fe7850633aa7f2c373158a2d747e08f8d15ee21543c08bdf19d61ebc13282610aae3f942a4869b1dda1a04093812101e13f9633189ff148e199448789091eee0dcc3eb8b33105a15844968f89094a10ac21b84430882239c48e86c10c6318c43a84fe391722b027f0c8b916393f7e11387a49fbb1e9c3d1830f04a13f6e665864c9fb30d342644fd78cfa239c2a58c129fab0fe47e9c12107953ebe220822f072d245e50e88ad11621eec48b8b6915c22b1c5bd8fc115f20fec2008b2315563e5e21c8a2d869a28b248bc8ad0f76245c38786970aae3e5c38a8b651172212c6d18b629f2f2d6c42588b91b462d6248bc8ad0f821eec4588917155a2b5c56e8acf109618dc43c834d159a22e41fd8adb1c262b227c4c6650cc605a45c54d5f9526104c572491786e622b43e087bb116238947cb86c11abe392417488b91f121d4448b8b5b0c6e2ca27c4c3d3083e2af47e08aef07f62c6421c8e4e922f0f4c1b98beb0f821eec33486871eee1d443a98fcd114619943318fcf10aa33ac3d780390aae1a6c07d891707763ebc21c81eb03d20e646d980d904163e227d7cfd10c6e3ebc57a4fd196220fec57349178c0e00e425284a3122e2e244ca890b0ad6098431b8ac29f9f2dcc31b8b2e9f9b22a435686af17be1e0c2ec860502c616f47d2c99712393e5e45883d3115a3d7633f867d018e1e6c1cc843711cd29d642a8fa4943b3d0c50e878b14ea3d745a28b5f16d22b845258a0316a61b0c1b98f6f8caa3dbc4544f5d9f2e2d447a18f9715be2d745b383730f161974454868b0d1a00ec0008b430d863d727cbcf97166e2d1c569865706e622e45ef8b4c9f2f3d0c7cb88ac9f9719745ef4fc98caa2f7a695c3d306e610042098aed162e3c5421c8d2b1b653eee48889429f2f3e5c5688fbb1f8f19543454f978f823e5c59c8d7316513e5e3e0865d1f2e3f1666e8b2a9f2f19741b987c10f161a2c34680011f2d3efe0698d449f2f197401d8563164a1b0c7ae88a894eb28747a18f9714ea2d7c5a9865d1f7e22b27e1caf91f8312841eb8d3c9f7f1f047deccdd166929d67a18a7515aa2b4c32e868b115a3eee3e08563159d3ee61bc8bde94eb0dcc53a8b55169219747dbc8b917be2d8a7dac34d07c213227c5c413116d29d67a18a7515722d1c7c58b1509220f8421c84c9069a2d3c7d9c7bb11593e2e1b9866911722d345ef86650cc60dcc7c58bf115d612847b44f8b90aa28bc4f3878b0f761f046758b4f164e098431b800b0ea221e44c686c505163afa53ac3730cd23e2c55d8a75162e12441f08fb188720e642158edb0996061c05681b302de036449b894894eb22e45ac8bdf114629d27d4c4a1077529d642a8fb10f5e29d42ab85631f522ca27d8c7c10f5e158c5944f8b86e619747c58faa9f5b0f541cc4fab91722f7c5604f8b8cba0dcc3348fab09220f8421c88a91b660e64345868d08563b6c0138229015600ec28881631f153eae7d68faa9f5f0fec58f4fad8f023e4a7d4c5491f513eae32e868b0aae158c7d58b11163a15243e088250f453eae7d38be50a921f047d4c8b70b4a104c0284fa791722cba7d2c84b1f4722e45b94fa18f761e927cbcb7d15be3e5c5a84f9f90aa2d327cbcf970f023e327cec5430a39287650e8b7115b22d2c5ab83730cba) (ReplayFast.packedGroup 6 0x2d4208ac115211d0a1e063867e822b1244250811514c62fa452d41158922128424486a12132045401b80350072288c50d814107f6076c27f833d0539045622283730732032475b8faf1b662fac25184a1094a368446686db20fa42142178beb1d6e1b6c48e89290e3e24f448a89430452425c16888a9123e1f8c32f850f022a18443a78141050e1eca84cc6a1088a36cc114837307323ebc5f584a3094a368475e88cd0db641f448e8915127a24e406c80b1115210bc84bc7e105a142560128023098a04fa849c5490f5542460908156a11f36843608373088a0e64846c0c7211719fc5a150898b1e299a843c5490cf942166d98faf210708a45cb50818cc202cc346507f8a8619f283ec3731f5e0e6448a80ad129605ba333c8bf16e9002600280090ccd4046099866b157a2d9c83c8373088a0e640699011154141ee0df842aa0f30f841f29077963241d67b18aa0a0e70dcc22290231f5e368421586df20da251448e5071917e2d8a837c0d5073941b61b99023073203340b7506b8cb6033433950698abe4182833c7c7116941964079063869221d2830c72d0d15417e4098811172d41763358b66a0b70b44217466b8dae3682292c9290a4a2e22099c66b0266412282ccf310ea1415e0688142a0ab212c56e504991762b82292c91d0a4a242a821c71b1e8904ce335813311762da24b3c85516c504ce335813320862b1c4b38aab20922c8c829c491207d41265be80d307ca0dcc8248398a0a33fa4670904b8cb2196c485504981a60f9421b8bef04662dc482590491a7a2be2827c6551ab9413628f87a6a0930fec5f887c10f762cd45bd8637109632f48248878a09712242508af907f62fc427d87c103b632f459a4bef87ca034c5f7504983b60cf4280504784460b7a4b3cac712ce0f845be8f631645411648781bb129205ba4b3cac70d422df48228b23092225c44b350459ec62df2821c8bb0cd5410648d826100960a6a81fc4391db540f63bc8bc6a07714bc33888a3178d0c9618e8325052d142e28588a88a4b19642928670a07329745288dab14e140de7a28a7097a305bc5e882d0a06b2c6c3dd903390962c7a818c41307f62a4a817c7c1115940b67b189c8a0573ddc7ab8752a05321d443983431e61259e811837317d6124421c8a351db613246d98399085610a41a68341068e0a0c11480cd02de3cf44a4894b12ce0b44813890f1436283c51d8a4308021eec45750278cb21e1c4544f458caa1a324b8c43903c6132a2f5c107151d16b68118373092210e47a284c9085610a46d9839900fe02b4106816f1292252c4ab890f12e2245411c852906a21b542d688090c6a17aa812c6551151408e1b9844301aa0e627a2c373092210e4215842907321324056816f062e3d12099c66b0266408645d8b7ca03f072c27e501d802e004c020501b974a2be280cc7e90bba1fba4a3c94712c20b4421780ad02dd405e45f8b76a02b20a43d45013808e163a7d8c8090c6a21ca77ec1ed0ea91fb61b9849108721fb2372c2330f3104ce33586a111762b1c37281330e1e1c6c5a98699116203ec77e4fa98ef23fda77ec3731e8e2c8c1fd8fa915f104ce56381331dfa2dc2372c3d707c21b927d5c84b16f53d1e1b984911f613bf645688b10f761f045bd8b350c6e3f044258af910f20fec1a68b2282672b1c51a813307ae1b961f28f7515f104ce5638b45146a2c8c11983731b660e6c21b844308821b940ed81330912128427d83fb15f104ce0638ac7151a076c0998aab08261a0477e88b68dcb280c54587530eae178409cc05f13561b92099c37303b604e409983bb15f20fec280833d053d1fb61cc842b09923b6c26580ad030e0d0406c8937125919ae3f6866b155a2b7c5688ad715aa1b0c38a8f4715b222b43e087bb159e354456e4f478e2a295c50b89cf1e8e0e041bf86c30cae19c435786ad0ea214a4298852f084e058c21186051212267c48e863b0462202c1a482fc9e8f1c5450b89cf0d86195c45486710efa1dfc3bd86af0d5a1d44298816b0c0a3d1a335c7ed0cd62cec5aa86571f55404645884130802403e58c8a2515dd40361658430a0171eec804c84b16c93eae5b483731f6d19ae3f6866b1f553fa636c86d5173d3ebe1b98fae92770e6c337c8a30cde1e5a335c66b168a2d7c5be87150d86195c5018a4b06e622a467086ad0d5e058c0b5816912762dc445688b120121eec1e98491087213241a68b7a9caf08a41178d0e8cd70dcc3358b4313fe291c5438b5d0cae1b0c38a88a90d5e1ab40b18bff82d605a47c6833f8a2633443c485b10b6e1f7c4858909123a2e24220822f067e0bf249dc513146a1dec3bf890b0016253c4ce81ed0eaa176430285bc8cd70dcc33587150e421c7c59c8e5716ae22b47a68a73146627ac3e08b290f022ffc67588a90aba196c7f7466b92762ce472b8b570cd63d327a7c6590cb62422695c6d50c6119ae1b988ad11621eec3e08d2b16b62ca454f8bdf0c6e3544023866b0b1d395e1b98f4f046622a445883d30f2e19bc1cd493b9fd224ec72b86570d863384804c8b11eea40042098fc1152540067e08ae492770dcc248843907c23b6c2158db30732132c21484c917d6058c0b58229045e026c1a082d112d2259449d892501b21b1432b86ad1152144c48788b9147d3fa67f49000a00f3544553500186e6)) (q (ReplayFast.packedGroup 6 0x13dc3fc8437073236cc1148946a0bb3ebc1b98beb1d6a3c3609c90289c2f2a2c5258faf06e62fac25184a50cd233bc798884b205204e43a84cb99dc22cd265bcff516a52ffe09888f711da177c5bd8af916a61a6434b88b3024e155c48f86f301e21a042c98f0d1669247e33f867d21da03c428b86bf00de22fc30d85d28bbf0fec4768af88527177c149905d16850a4e2ef829321a11fb640e87a285272b142ef8115118e24043f683d716ce0f9448f866907a6130c22283731b423af436d829321ce385c21542938bbe2b143f68b670cd20a4a3f6cb67218619a484745df96ce1fb45628b7d17fe0f841f28cb91686291c4ff837311762d7432b86c311523f3435686af20d6177a5ffc7ed16862a1c52389ff16fa2b141b99023204232dc5ae86570d8622a43568bff0d5d149638f872120463ebc1b984a10772097c1318b891fd241ac2924e6b8cf219d436a8e568fdb43ac3f64a1d8c6e404a3f6c373022a40845628b7d16ba39ac7e08af70fda0f8459088f122111fb67e08af7150e291c5be866906e63ebc88488f11642124421c89710fda10ac21484c91b660e6403f816302d608a414180d919d62872884caa916fa2de4425910917be3e32884c8a30cba1ebc5a891018aae2e1a87dc3f902423f4c27181589f9b1b2487d4f55973e24745c4890910a216cc3084f338ea61d440da81ed0c6a3d52735cb5d158a04548298b2111e239aa5f3cbe70f5d39ae1b983e519de3ebc5bc884b02622a1c4ff9107166644043608f330ea209947358fcca20f0f9433480470c6e3fac80987511242147c360898b0d063afc882c0c71b09440e3108742a20319f4843851f1ad62dba87fc3e11e8d064e31b8d5103261d5a09cc5e9027143f631987f910e543ee0b186aea1f321545bb50f7808e162a87acf311df93ea61198fa8a1e707b4040c08112a143c63ab85e10ea543be13b83c8a1db067406080f0a1d73cfc5be50e991762aea7bdc03b006a3dec5134eb586e63ad2870caf51fea2d3a86fc4a11fea2bba75ac4431d6925865c4896105a1436628d861b0ae933be1b9844319dd3e5e04f809b0eb104ce45d8b44822b04cc08a8aad15ae436456a86c71f2e2b7a86cc1150266295c50b89cf15ae2ab435090d91f2e1b6c36e90df15920de425090e7173e24744a2893d21c20f7c1dd8f3d020603fc860825f04c610ac218890917122324168878710b616d43f350e18dba1b6c8708a90a1cf111c46682ef0851439642f8e80a1c312841bc8a57139e22b47b188b121c22b341e9891d087e0eec4a290c11ca9437e7b98a9121be22c27ccc8531f31438e25284a31711438622388cd1026203c56c87bb15b9437e1e983fb21b62b3286ec3fb15913e5e61a8acd11620f4c7cb50db8922435a86cc11515bd435e21f90d583d6132a869ca590026005c00a89b4a19b22fc56d50c98462204c5e249759e7a2b222efc1690a261d4c3a881ed0c0a25342ef87891211045608a8133219a43241f283d712ea2bbc5b38f73154125d686483e507ae04540998975218e2bb47b98a9e92eb04cc08a90d08bbf19c43a987510bbe25d2757c6d71d5d434679c8da0a19b2af48638abaa193045409990c9219a42cc59d50cf8d8219fa866cb5521971b346d050c9822a04cc859866b1672431e3638da0a18b16f44ce805f140e002a861c66b168543060dd80b302dd42fe2b1858ca0ef18ac2af858ca0eb06f483e5011815a02c421788a90642425a08ad0110d4204cc08a8abd20ea42fc1f083e520ee2d9a85fca7713de42f61b984451b4223342f48faf2177429485ac18d085541d62488b19216a0f9483a8b66a16b124458c8a7713de2d9c7b18aa121630dcc2228da1119a17a47d78eb7214b1b8c48a89a8822b40443508133022a429485a90b0a17300544d350b587a622c456250b19396294c1b984451d7a36cc1cc8da1085610a4176820d015a1b6c4908925122a255c4b4894b047205bc684807b05a142961b98445214a0f4c1eb83e107ca42d4215842906e611146d08ebd119a1b6c17788b11c2f1a8457b89ff148e2a1c5908aa91242245449b894b1c2e42c45a84e1795123fd47e9873d0e7612c470b50b7802a26f285ac8b1123f2bdc48f8aa8a14b4294859cda10d820dcc2228e990cfd42be07d8140a15b3af485750a5968642b41f083e5214942c684080d902de0e740dd82290d221a34287890ea15b42b45748ebd14d6278c3508373088a0eec6d0842b03761b6c83e50ad94d6278c3508373088a42b475e8f47162629246d0842b07f62cf436d907d115e06ec0d981410f82011c59250af8e420dcc2228da10db641f42154f7d9efa0362856ca9b0d423d8c7a38b12822b12842488115155e2acc5f48ac4a157158c34846318db618c2854c8bf1581427e348868b016e043a08ad0110266045484f84a107ca42a478a8f63152542a62488f74a14f2e7c84d50a596263d8c54d50a38f762fc2850c85516e9427e0999011022a0a4e2508af70922128c252848906e611146d08ebd119a1b0436d8292a13b08bc1ce509b929e2e240f68e458c561d5a149c3e515522a1c52389ff07a63f4c5a882930466204c1ce8b9f122a253c5c4893903da03643308e4485272d0c5438a4713fe2dbc8459087018e19f4599839d0a3e08bc1498b9f0b1e42663158b88923f1c3c38d87b39fea) (q (ReplayFast.packedGroup 6 0x1a027f1c8bf169939ae0128027073931b64068872940f283c50d8ff5145d16b625084890e361b743878a070e3e16b48714a07949e296c7fa8a6e937743845534993813a21e248fc6990cfe02fc48f40038526045447b8669027211146d08ebd119a1b0436d8e6b101e201c4c9803b1376281c001803514762484843898b144e14dc6364993888a23344078da10db61b0475e83731fc642cc215867f018e0e740138285051e08a442587b70f6221e43c1809f0c5e18dc4908993121e42042b54fe3888a23344078da10d823af47f1506d818e0e641ce828f1d813f8e25184a5088a0dcc33f80c707320e74013828f1d823f0e04f8f309cd70dcc4fd8a830cfe031c5ff8399073a24941428233135e33ac40a4933885e08a416845ad8d821b6c33f85ad018e2ffc5cf45ad93a6279c7e989c68a4b0f94859433f818e433a09cc29306e6045409c8ac711da2acc248833f156e1494387871b157240fc5478ff50d322abc07d83d5077514964768ab3087212444748ac31426272c52983730852149455d86570d8633447f14525956612448298a8f06e610e4214842b1426272c52986a10a4a2ae42d683d307aa2abc7fa812112661cf477f815702b2068c10245ad86e610e424884291b6625c417685ac926710040908ee10d3637ec55f452588720dcc32a868b21023d1445485110376086c485890f127e252408783d520d90cfe09c8ac7067e1c54874433f8cd204e408a8293158e23b455988e91586284c4e5837320a62a3c45d8abb0a4a2abc200833f1dfe2ad431b90eb15723fd47e981210d3612ec881452586e610e4248842b02d6058c21483d51a7636cc1cc831f04260bb4499433f94aa10047708595157e3d6c55c41398526045409c833f168a1494591890307c2124481f8aab087228d45b887bb1b6613241418f3d196f2be42efc4011165149647b8b7b14062a2c5258e6b0e1e1c6c5a985df166a18dc7e18aab196e2be41eb85249f870dcc1f280d319de404c65e839b0a561d3472b8ce08bbf23dc5bd86970aae212c64387b716e2099c2ef8ee09cd7130c5018a8b14960dcc7358aab0826212c87a8eff166a18dc6a88d2b10f21d5c36c83430692076c5cf909b094a06d47a28b5302b204847e18af8a1eb104c1b98fc115f23b845b88c870ef2155c4548655170e2d4a868c25b190139ae5018a8b14960dcc1f280d319de0e6c11382331cd62dc428f87a90f4e1fcc3e08dbb16690cfe47688e91176434482e837316262c5c4ed8a6314461c5432b86c311523f3435686af02d605a419f8fe0a1a30dcc5a08b5b148627ec5418b1f0e2a195c3618491087210a46688fa29f870f5c1dd4e178242056250ec63710f104e61b986690272385c5258a0316be2874591849108720f846d983991f5e10a42159053099208a40b1816b068224ca50ec1391c2e2d7c38a8293022a23dc5bd8a1d1556104c8688eff166a18dc8758b5321f63f0a875c65d0d1a1d5c07d8c9ea1a30a4c09c8e17022a2874555841311ee2dec1b98ee116e208cc3bc884b21d63fda85ac56316a528761b98fc111ee2dec2ef8a1c9f530f946778e779f5e2e7a70bc6690526045447688e91c2e3ea473b905d89223ed621c8fb49cef19a447688e91f520dcc58b8a9720021c5447684011096417477f8b110c6e21e473b80c7216a0e6c14488b9218733ac58e50b585061edc2b18557170e2c5282ec401116629942ca87c1162a3d6c58d4e779cee056a7d4c37316b6290c4fd8b1f092210e41f084cb09920e646d9842b08523ebc0f48341015a08a4499c0d9126624f44848ff305a1385e08a829311d223b4098905314ca2c7c028884b20a62c5c38a8b1f14c60f947d78cef06e62fac70b91071621385e82983e506e6385c3e08fa89c2f414c58f83e506e6385c3f98c8d1f533ea458d4e1790e618a42d4851f0a92385a786c1e11741251e30a865082730a4c3348373022a1a844a388bb21fe2c8c47b90d11556104c09c8f6915f104e65bd8a0315161a843348373196e430c7d5905d1e1a43ac59a86371aa221cc09c8443216943ae5018a4b0cd215f47708b710ef2321c7d88c8111521e5c282828904c214cc43c89890c5e263c48486610ad5430e65b8b7b14062a2c350866906e63ebc8618fab166a18dc6a888731d6a04e2868c37307ca406c5bd83fb143b0f944598a1d0d82430c59a80470c6e35442c6870f0e36155c34b8b52a1873b847d48b70943b0f9433f867d018e147c1cd823316e21f0450e8b349c2f1b9458d49478526045424484a50942128c248894707ca22ec5918af9155623dc5bd884b1c2e32de387871b196d385e78683d306e6385c221839d018e065c0c786810eaa147c31b8b351dc242765fa8b709e1b0f4c1478233218621e270bc3d320ba280c5458a4b06e6385c786505d869221e443a863710162cd47708b709e1b0f945558b2314062a2c52583d31e6243d443c8755129e0cf414781db173e13dc7d8843716e20e7477080c71dfe056a70bc6a10cd21b04786867f018e2ffe1b984412139251e08a82930922128445d8b2315f223dc2ef8b7b128e1c3c38d8b5317fe3fd4555494789222c8c5458a4b06e6128c25284890d4219a470b884b20ba251c22183991b66063c119875521872dc431b8cb8928f3ebc1b98beb1e6243d481488790eaa253c19e81db173e) (ReplayFast.packedGroup 6 0xd2416487fb05f9440e3bc8b6ea0df0dcc221906ea1ff14c440486e4a1eb0dcc08a90f5168643ee45d88b916ba40145ba50f58dee40a433e8f8d16de43ae28f8d00a1d33f2c5ae50dd91762d6a0c9c1150326429a86ac6cb0ce1429e84f8b79164241de2489076a13f0f84590507788723f62814c6f7210d1d3e5898a3516790a3651a8b56832723cc5be41618dce421a08ac1150272058484f819311ee2b34248843f15ae2ab461a86c10dae1b1c5688ad5051a2b3c82c867d0a3e41dc3a788b30f7640a456c509b8ac61ebc451868aa0ef2154866474f87a6293426584c91e7a1d3c145858ea0b30f9c86d428d91ee2b3461a86d715a21b6c360843f119a25d42488a57139e421c56c867d1026147c5cf828d20531de45fa87b105060a14264428d8922295c50b885f10c22fd45c481e309960a3c2664193a13e0584463813914ae285c4e78ad7155a04544818add03261c3c390871f0e362b4c1468acf0c6e3e6470bc92914733e3c4ba891d0db6203446549758dba14de22488ce851b1a5c2ab884b190e1edc56c826721ba3b820c9c11502c2231c48184c302722b7484f8a57139e2b5c55689750afa18dc77f90291f1e415443c88730686203440385371522104c0c98ad314ae285c4e78751051a1b7403e90a68327273c52b880d100e14dc1a18a1703262e7c84d807d14710a365488a57142e1d443ab86c10dba1b5c0ed90f315a2385c0da8ac90cfa0de41dd83c10a3e0a342c74f0d8c6e354431887570dba3c32814c139155a2b5c0b0909f022a231c4818add12ea18dc2618a57142e273c24484a115920fec8148f8f10e62034403905915a614dc7e98a908a6f18dc02390131aa2163428286dd0dae14dc4c58920a0b3128c25281931f2a2e7c83b8047213540a609c90549f1f111c798c80f119925d65678f31109640a456482671a6e25d47c7502990960fec7c78d379902201c69b8bc492eb0f4c1fd89749e63295c50b89cf094a12842518ac907f6212c8328f310dba40a44038f8f9dc22b62798c8cf08924162760cd4d1f1e3d120b0c13915ae2ab408a8ae1213e23b44748acd15ba12441a681610e1e1c6c5698ec1159e18dc43c88e920a93b061a686970aae212c64387b721662b641338a4d1dc105865568acd069a2b5c86a8ec102c11656087868c82c32b341ed8ac907a62b5c248834d21662a4452b8a17139e2b3c7708ad9109642c464387791f6232046ad8879050a0994405862f17ea14142ca8ad102c2078c266843d123a3d3c48483811151058631782651e623fbc21e816121bf0e042154595959e2b3452b8a1714b2273c56b86690b2a14cc5698989125224240f181650212070a86acaad069a4354760c6371d8143562488aad069a133c0f184c9087610f48598a57142e273c42588790c6a3cc45cf89190096099414e50b387ce07ac26750b18f0a09843d850ad8a3217bc2a7509f82722b7a84bc49121a941d63e085490f4d41b62b18584a0b7246c4904fa98c6a179c4394bab8cae19c22adc55b0a49250606386828c2302ac0884293844e2eaa09cc1150526000c4f78a77157a04e45b4861111ee2c6424889411f522cea040c08103dd3ea61f0844506e6408c6d0842b09961b3436f81b320f925061f090b28c23000c08a829302722da45b2861112822cec2228da1119a1b343fb907116a93d5610d90968d4736841b986a308552506334844514ee27bc51b83731b422334873842b085220340c690a5123a05ac35388a904361e0c4844611822a0a4c001813912062d945b48abd09422bbc1fd8611167625047a38aa10e1e1284577844514ee27bc51b8da1119a1b7c370880f1f2a3fd43968b489e8f111473bc37317fd25060018293022a04e45b48373088a2af459d8a3713de29dc5ff8aa109422bbc25184a51b42233436686df0dc2203c3fb880712423e545b0894110a224cc7708eff165618b473b887916920a3c090839d018e055a73bc55f213d24ce4928969088a0dcc4994611822a0a4c001813916ca2da455e86111b421c3c2228e771542437c7a188cd0fee41c273bca7713de28dc1f28f470e521b4c3688e7721c53d1e1f2866914ee27bc8584611852619a408a80030272240c2508aef07f6128c5b28b69088a2af453b89ef146e0dcc6d088cd101a203c3fb880716c62d847708eff1656393c55088b3201622fc5aa90fb0da62d247ca891d0abe18b44dd893d0c221e14354905a9c9f128c252844506e60f947d48eb7179e0e6487190a5124208a4064862d121e15647aa4139957a107c47688e9163210e41f08e4e800704e40018f470cd62ada7a3c00302720a4c08a90c720da2b0c47b8ab3157619a42228f4707a622cc3dd8abf1a1242a2836d0c71576111446687f72151000e09c8293022a000c83688f70cd6431c87f8b12a0db11146d088cd0dae3abc5a087f7117e2cfa818c7a50f521f042a64bff87ca335a499cbcf20ea24ca001c139118e0a4c08a8003120619a42228373218e43fc6d086c1216619fc1e980c7073a08cc45987bb163526ee42f8bf68e97152434045258cbe1a2a001c2930272045429280028b5b0f5c1cc452591ee14942d689bb0e963682503c005015a2ffc168474b888a0dcc360874b20da19fa4ddc71b0e2a1c3c4fd8a8313760f5c85645ad8e361c3c2509031140e16b46d050e19922))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2452189fb15061a8c6d088cd21ce10a421587b307c20f5c2ca47b3831a17a449289af124211141b98a49179e0e6440a8229015a1f844878fe7204e4292351c4a10922165657a8b1f0a2323e45f442fd8326045417e870f0a220f941eb8aa915ee165439287b28b2b2de45ae8445119a1fdc33345118a22165422286a28b2b2a1c4ff844506e61d2485e907b20e514465bc8a87148e27fc2228da1119a3e3c3fb866716ba1ca47c142fda14e064c2228373022a1d245bc85110b2a36844668f8f085210ac3f9880d100e1fdc4ae83e507ae2a245a88b6f15522bdc88881ff0242015417e8c6b018e2d741ce86cd044e2f6c5a1495d831a0dcc2228e6b179e0e641148a8712872e7c48e8915134224f449c82d100f601fc1a18f99063e41f431c829d0d9a011c4ae4595891212842ca83d307ca2d4457b8fd315511656251844506e62fac1cc8faf018e36844668a870d823ad440687f712661b348454511822a064c5bc844506e6354c1f283d713fe291c54385951b4223347c78429085620343fb818d173e24745ba893f1de619740b4816b1152043c10d86930a2224222cac4a3094a354c1f28a87148e27fc1eb844506e63d745a186551b4223347c7900d0dc21b7c3fb8851122a24944a5894312d2165436690850739165632a80cd0b2942161b98229051e0b4443c842f0c0e4304349500d9b423e3c7ebc6e10dbe3e527aecd5307ca2a1c52389ff088a0dcc3348f5d16ba36844668f8f0da21b4c3f988071f06247448a8b6f10a224f449c8fd7073a036400290109faf089c14787a910f215243168b329f071b443698f949ebb3f84063839d044e08cc5b78161119a1fcc3eb87a49aa711141b98beb07323ebc6a98f5d1b4210ac5438b430dc21b7c33686cd123a1a344a290c09ebb3d746d086cd16853d762518faf06e62fac2228da1119a2a1c5a186e10dbe1fdc4994ef3917e2d726a9c44506e61d245f58399018e3f846a98da10856291c5438b5d1d6a1b440b586a7210a393e3c188a89aa70dcc2228399018e2f3c1148faf17d619a420f8da1119a291c5438ef316ba1b0475a86d10d0a247448a8549127a24e459990111c9e03624aec16b02c603624a6c09102590bf61fc895c832704540c982fd129a2b1a663c1ff0ee131861f18cd6929b2b0c6638ab3087212441b9842b11d61d2463083990996354c0638189015a06cc8878ab701a62a3c0f78f73129a2abc49781110775354e5618cc7156610e42488373085610a450983991b66031c05682ed221e2adc32a89071151331e47588b915820dcc5f48aaf0942331c55c88b107a60eec07d8c6b1576354c8028ab69aa723ac45883d30dee3d7433e90eb157d1d3e32a8ab685fb064c08a82fd1aa63f5c7c188eb1176318488688eb22261ca43959125220a1d3c83b837317d6298c5118b1b046640341cd893f21c6034c06681111eea0eec572510586e6441421c8399018e443a882cb1b220a443a892d125224e195c83b837311722f7c58e5127a0ee2c4a892c3731ebb23ac7ae88aca22741dc58b510d8e4a417458b4f83963e23ac45683e108720dcc51a8b6d1eba2d045ff8aa71ee6289457a4d539f06354a87ac67f0d021bd481ac5932003145c2a74ffb9f322e227f0c6e70cfd3f462218af29f0723e4630837317d63e0c45c88f917d22bcc50d8a5b221a22ec57642fd8326045417e8fd11faf2dec82e8b229fa33f5c82e8fd11636110c7f04ff18ee21ddc30b864e9fa3417480088eb205e1e2c1b983b3115a22c41e98beb20ee3ebc5318a231eea3f4481a804721623d7458980d3197a04fc45d88b9036a2c5c58e8ff30cae3fc42db91069ebb1bdc7ae4fd7963e124421c83e11b6613241418ceb1f450bf60c981151fae0bf46a9c8f91ff5110e1198d5285fb22ec45c90f511f20dcc5f4911310920bf47e08bdf0f0233ac8588a1b15ce274c52d8aed13763f9c13290fd1fe224847c484a5088610aa87ac8f920462fa487a823311721de43ca87f522273f0457950f59f822bc2811c8f9205d3f5e47c88b107f63f0457a419383262b1277ac0c70ce9331e45d88b915763f2c5604193a14e43d40c98b7916fa3bfc08a8ef50e1e28045448b332226331c7eb8b42a01b3ebc81190ff173d3f5e5a89111150e291c4ff8373117222ec5ba8b5d10921ca43958657204e22a417e90230f1243f47ca8b9f1242243c5c4816b2019331e37b8fd7198e1dc43b6910f0cfa07fc07885f50036153a4c9c09f13253f5e7eb8cc7186320dc61851218a5e340288cc1ff07f213ea77ac11516663bd488c511187ca0f5c554911b15ed3bd645c8b7505fa22e45ba884921fa22ec5ae83731fe62a1c52389ff22423bd45a1865711521e248889107123a3e543f2890902d610c277aca8914021bdc8878fd70fe620dc41c88731dea18a4891c1a30eed44865448a0111762d7445c8b75150e291c4ff862d0b6e21cc3f98fd71686195c883911f8f1222a27ebc6f71fad44461b9844302c610bc3f286b498ff31fc888511d805a00c44f286f70d0931fe05180a718fe1dda88dc1ff1b0144665b782331172354c5ba51178d2e44562ab8c00a2271c9445d8b5ca223028c053877493db22ec4f6510f8dee19fa886c7290e563fc287acb7921ea2df2885c6392213017c4d151078d6a1ab40b581630d962e5a17ec441045e) (ReplayFast.packedGroup 6 0x32a64788ca893db27b4816c011001e00344de49ed801a003c0089151140a27548c089b522ea27c44f6902d1f7e465e7128a10a32b195c670502d801a003c0089151140a23b481649ed801a003c008915113da28128c9c65523231c6c66e518f894246361bc8ba6a2eb27641bc91751152003c00680110f02462e45c89b8a2ff104c8c65175a23a195c4f6515193b227548ba915122fe27428adc6df11954546008800f001a26f447c918b070a0de4008800f001a456c20889a700fe462c1bc8c29088a45428adc445116e45441c28011001e00348ad801ea31b00b40159084a31700b401583d307b242144e4517593b20044007800d13e245fc4da91751b4145fe008800f001a45fc4de5189875a134c1d751878a0e16ea8c2c10d0d19260e48a898308b1460e06990a8a2ff00b4017917ea30300b40178473075d45fe20383ac92e3123c4b8517d899e0644264517b833206546a65179845a412a8bbc27509620f3a8bac011001e003436086d71bea28428b9c8cb11521e343385171805600bc1b282c4a2df23e4637516d823e08128afc233138626fc01090ff22be2f1a8b5c77d0efe24228b4c069005600bc16082c506520daa8b3c011001e00343e48d6b134d459620a88b0a2c70d348b0c84b10e94246016802b2121457e3be877f172d45463dd915113e9456e8ad8192a2bb0d34518515b8f86456669b89f4a2af056c0ab81c70409251e018802b00d616944a385a8a2ab099c4d351539a6e007a8a8c011001e00343e48d87134d453e2988529172d453608e8150a29722ec4cd51498396081246ac81308a223526a0c2351a81451e414882700e54516206914381da0eaa8a0c06f00da210a89fc5630f6944f62b18cf8a2771f1c2d451398ace15a45c5513788f211ec0394fbf8cae3efa89ac0d30ce944ce32585a6a263145c2bd512f863e084c167512d849a1e92895c44f07c208cc8925129a01a1e4a893c45303ca1342892c795223322941cb511383960802888c5db0a6544361268829104e0ea41d681a900e5271653c8015002627125cac22d1729441622a90fb90262332874c77f06ea22a285ec3f5079134de4258779100e2f143c98c09190234dc46588cd132621d417b820b0bca0c640cc8b9f124a25b44ac834f172208da854c4450731429e2028930a1470734095508f81920ddc1cc5089889e0f8c1cf8397019e032445283750f2a1e5c40888130a462e5a83dc8f7214530ee33f8681035a30ea5e1cf2f17852e763c08b9c9ff71e743cf86008437005400b803e80ab064c08a841f0436231c83d847f11f631fc25084891ff62bdc02a8aa8a10b07fc0ad4ffb843611141b98bff1ff541f632e828ea0f7124425084890326045483e8b2111f641ea83ed07d1e8e086a83ec4911642064c08a88fb094212247fd907b95ee44645544cab8c8632aa839c69b202318846484ffb87ca423c10d428f8e4a337210dc193022a0a3c10d46a397fe2aaa147c28f11ea128457c849117d22c8a147c6a3051e12447d7843711ea44747fd8f151eea22b41f287bb163608cc6d9500d8a3e19f27fdc8f518fe304c324877709ce22c2147c49109420a3c351c8f509220dcc3518f151eea22b41f280d30f76361458d46a391ea1244250837317d222ec45c86a3200a2bca147c8f518fe4474147910f0dee239c63488ad03463f9e44487769faf43a45a84fc1813e02648444faf8dee1bec375870513ca304c5894f838a3e25027aec7251695086e1b9821b21f62df202ac1ff07f213fc1848485035a06a43bb815b0c960152735c6490eed354e32b86ae843712442508489032604545008a8916fa2d0c57b8b2111de1bdc33f821b182611dc324877709ce07fc1e58bdb817e03c210dc8ef11ce086c634494386c6227210dc1a309fa223c3bb4193822a064c03f8ac31286086c2228da1119a1b343fb90a91575086e3a4821a940f083417682d084372adc4e58a53088a0dcc6d088cd1f1e10a421586c1031a203440390a5124a1a9c4ac88a9043608e44b0c2870739250e2508491155e2acc2888ac48abf157c34542fd842208e203fc193022a01fc17e4933844e369a428c84b13251ece45f8b1c8d472c5c2888aec8b2b23e47b1428f96261444574407f888a0dcc3a4859520ba0a3c7358da1119a3e3c214842b101a1fdc0c68851122a24945cf891d0f66252c4b489a107ae1a8c49986cd00fe250c1688f4f00f6214c18f816f019a1edc7fd86390afe19d24a1c22904360e7433688a880ff01f403f8a0702dd24ce82e83d70d460634428891d06e61d24852884b216224ca428cfc117b51ece1b9844507322f3c114818d1cd61d244a1428f8b2a128c250905d088a0dcc6d088cd1f1e20343fb86a30f662f6c14786d31f06249448e885112d242c4168842f126705ac3538e4f12110a3e82e84a1088a23345ed87b30d461fdc4068f8f1b4224cc25184a512c21b847eb8915124a252c4b4885106e642c4168842f02de03341ce8285051e354a4b0d05d17b61ecc35183730e9242940cb818d10960e74858842f12c20a3c14288511aa721e430387b69267128482e893317b7298c2888a5a9267111446687f7101a36847c7905d09421ecc35184a306e63ad4490892512d22f3c1cc893304524044487895d8cc6393a3d9c9d30a22276a351ca230a22286a2cac44506e6)) (q (ReplayFast.packedGroup 6 0x27844ee802f13ca2742017c02f146a27d24f2c7e500420044007800d13c9000e0068011001e00843f2800313a227961fa89bc80070044007800d134e27844ee8021000600bc4fa87e5046640b42008e2513662794069839f089e45424f0c0210fca0044007800d07f626f23a0c457019e0e7a010c9e1005e27d4008800f001a454c3a0802120ce28024f0c011001e00345028021181628023a0c011001e00343a089bc936b19744f44741a076278401080030022003c0069197001e00340088741136a42444d3802f13ea14bc008800f001a459c6c286e5003e0354066880b22bd424601789f50a5e003c00680112346007c3bc8e0b231536161198d85114a2f1a81dc02114022f84006800f0022008400f9091115d3a36291877d0f2d303e19e84c893e303ec60749e98e4a1a324e4c1eb02790086008800f001a00844de40678aba162a010c011001e003401089f100ce28144dfc8eb1161019e01089f1001e003400888b111ea456400f402b8dae3a32010c8b10e92008401589c8805b03ec821402b80ce00b40159156804340ec4f4871b1c4a2794008800f001a46f450288e9003e1d044da89dd0006034c0f58ce30db21d5c09e8011001a003c3a089b50fca000c07d8105079612240f589bf00423b6c267844b068a3f0a81dc9dd00220034007903b136607ac71289e50e8226d406991cd001a003c00891bd140a38944f286c32295473600187530e1e1a648e5c0fb027946f6007800d00221d044da8e2513ca27e44ee4e8d9d1a229c67051a78ef21ec28bfc7150ea545c632e87110d19000e008800f001a000c8cb51698cba1c443455159805e4562848c02f13ea0044007800d11da34dc502503ba1221f92001c00f001a00441e98a010e8226d401789f522d2269c1f083e5046628344e4917f13e2000c4d2915122fe27c401789f5234e1b5c81d89e0a2d328041e9802f13ea0044007800d237a45c400f91691a6e28148e4c8ed115d45c61e9917113ba0044007800d0e8222bc4da88f511d227c44fc8a04a37b00bc4fa8011001a003c3bc87c90f9a007c4f08e0b0a5e462e50287930fea462a717c6550d1d01ae1fc812118f901a60908c6a80630cd413c402f801e00340088a0100d626d4018802f237a38bc3e189a700fe269403487a8a37b46f450051c7866e09e2035c7e5005a00bc1fa83ac80d301a403588c1117a21028e2c3f903fe13da8e1c1f70edd46fe1f883ac86470c8c8df51c1842a082c1cb51bf863213228ddc37d0cb622a26fac7790f2518263ac86090c7527b60558b9693ab14845cb49478caa44f23f2c7e513a200b401783af086e2754006800f0022251c1bc89a513da281446787e513a22754006800f0022251c1bc89a513da28143608df513ca1b344cd8011001a003c4ea8379237527b6016802f08d20eba4a3c9ed13aa251c24b89dc93db27b43f289d107a61d028dec031005e1eec3d351558d9a233a4f6c9d5077227b45004f1f8cae1b3433949ed8fca27444ea802d0022003c006802f075a102c8aa47e5928e27744ea802d00560044007800d07aa0dc44f689c90fca125c1dd80fb02a6076c8d58f1f134946ee46189a49e3f0044007800d117a230c5028f1f133646cc4f251b9869a28728d4c44b072e447617884c893f31b5c66c49c3a0b601223f2c94713ba003400780110fca281422789ed139227541b883d5005a00ac24b83bb01f6054c0ed84ca8fcb0034008800f235228548dc87311336447432b870f128e27744ea849706e20f544e189bf004222f445c89d913f210e47f988a91b6610a43c482ed0fca441a8dcc94713ba275424b800d0022003c8d48a1506e20f548dbcdc70d3146d6227849706e20f541cb83b9050646ba8d9c6cd19b146a64a389dd13aa125c008800f001a27b44e4902d0d0e46a420a89a723630dc41ea8ba4a35f113c26451ad84da0ee224ac37107aa125408683baa10708bc84151ab87aa122c67451a9805a00ac006815702b646960e3812ea33314a4487505f8dce1a0a746c44f19ad1c6638c8e4499bf19743888d5c93db38944f280d313aa0dc44a389dd07aa27b41cc49fd916222b43e1841693db0044007800d089e10e450288bd1349251e008800f001a27b44a39150939b034c6c24947801e00340089197001e0034008802f13da280476f89b513aa27344fa905f1366034c4a389f111f227f466f89e09c43099c7464cdf8022003c0068ee5134e011c1ec837104ce32f414e83990772076c19e8cde93fb00c401787c10f4d251e007800d002200bc50089cd13ea00c401587491c4227f44db87c10f5616a4456888d128d38864f68011001e003438a919893fb1b5c018802f119635443f98e2113f9417e4e689f5140245fc4f886d7140245fc4f88413001e0034008802d0056056c7b181db11ee007c77089e10c6e1d624e6c00f001a004401789ed14023b7c4da89d5234a272420991a713c2417c4e691a3003e370c36b917f13e1417e2978371138626fc01083d704662f1c6c286e50efe1df406a80cd20bd469e2098011001e00348a9906791ee419a8d2c9d5001e0034008802f13da280476f89b51a6e27f48d089cd0822468e3e49170a343034c1198bcaa33f216c494519d90221b942f288caa33702b40b651999186266a798c4551e614606254917582060eea8a8c8bd1409) (ReplayFast.packedGroup 6 0x21c04186870e8e3f84063843f010a29741bc926b1f5a434a935ca5d0986018c0328dc516fe491c5284ceda4b231fc6f68a6d24922a340428083010e2a2447a8a8519da0f4c92b8a511b8a434c45983e124d533b60518705014e1dbc3878ced24da426c538526d8e0a37b45368a8924922a3467692590afa021404180870cfe031c9368a5d24e2499c86952718e0a37b4536867f0cfa021c6e5926f99221a6a936cc7f11ea2a149248a8d11822a043fb8b9114b20fd44598875069a49ae52a87c3245149a60438085010637b45368a511b8a434c38290390cfe0dc474c5267889e49961b8839899db230467647059bda29b437387049bdb37b492cca6524b231fa931c453206f1b844674df78dbe14ac3384ded9512028c6fb80a124922a343348d3f014e1dbc3879263081a056407d903718fe23d454280a31a7e029c3b79249151a021404180870e6237b47b892311501498e0428083010e434c9288401082a29748da8a54a4a3028c050806102b6056405f80f69bdb028c69f80a70ede492454680850106021c3988f710d9a30d46f652219412025c4e08bc3868a2f0a702d1730a6937de63f92510caa29449248a8d010a020c0438df70d9a3dc454488f911ea29945428e0514ba498452c925f092e0f7446687f3100e29f4910912d1fb22952910d2210f8229a2930c3dd06e2491a702d249151a2a2447c8a6511ea2a140418085010e37dc3668f71109634dc53e925d14aa0d347028874a4bf10fc7084e059c0a2a3292ec3ff1d49496e2b187b6a4af029405083d307ce0f8c52a8a591a6e29f412687c30589381e12383ae9bef381c6fb8a84a45348a453e4e078106021404392571ee249247038a8c98ef011c1f38c76a44334fc9108cdca4b323e45445257a4a2028c3508705014e1a1c04380830e8e1dba92ac51f0f4549465289249151a029c05180850106021c5388cbf151231fc3b788f50e622a147b8925114fa195c36692530f821f0c5348a5510963c7c33890b120ca14ac2908d06a4a719c44658c5b8a3e316a928cc7f11ea48a45424e058fee3812927c8c31ee1493645f8f70a49710fc466524998fe23ac5445247892e2e9a922c34d09a1490e3c087e8a4830eb405f8e34a47f07843a9523d85ea132291dc3d105560f2a91cc1df099548de3fe8794a46b20444655109a21218ea919c9a10c7548c63668dc8a45f201c3c9522d8d9a232a915c6d71b9148a64758d371519489e5428d3714f9489605180a10106488a12ec34304ba0a721c1c9110705488e0ad8159017e04ba910c0a701461c3c38d876f14f135c60428083010e29b432a868b1ae2147c33886d70d862a3445d8f70a43f03b433f521d8b4e44c42d4521b951a34dc5424c59814a028c62c4c2b89560fbc0369219033a068c21a84f711820c9c61583a8a4330fbc1d55217887e2b8a90ac3651131484e1ff88aea4231fd43f3520f95c6384c58449e593ca0f32906c1ab1986482e00d80f2a4070eb41d481a9240548261d4920788ca119c0395205875a0ea43d287a7035217f4901c31100e5480646588cf101a112448e51ff8816103402851fd8bfe06b40394f518cc63d420cdc6bf118607140cd817ea3f7239c3d0c6830f420eba8fcd1190f2d47de325876c9a53204469451f591ee0d8c27c51f38c621d443a9862b03222e828f8ca5d002a004c00b8a0aa3df23c41b288a0a3db192c47d8776a3d700a40138798a3d3017c4d88814a3cf039c07781809367294400a8017002626ca8f2c3711bfd478e1b883d50771478631a86d52075477e0f486d90ea547760e9812ca3b706a407851d9959e337456951d79a7a2c025e1c34b1741149628285248007000c5e15137800644da10dc003043530c60018c30a28f000c8a3510d8006443261dc00318754076001901c9e4f000c793408b8006022a784c0031e1102260018088807f000c01f408d80060232020c00300813c760018f1c8087000c0214e498006392241ec0031079391e0018e469d87000c7614e35800638d2662c003198931a60018c689827000c6094bb980062ee25d1c003174501ce0018072a3ab282404b89c120a3034c0f58a0113b2050c82889190099474e2fe854ea3a3147c6fa51cf8bde17428e6c30906d546f60cf817ea2b30c0416f4987930e23b44de4987a2b246f44c384730006022c1d4830706d20ac445789bca37b000c020803f239a0f3400191bd0112022c8cb51cd800646f4044808b07de465a8afc47309ba457a8dec47322b213e28d1c1a309f9465e45e84c0a2cf069c1014987930e456620389bc930f000c4c388bb133623c42398089008200fc045916706ca0d8c8cb88e7117a392445c89a522b228441e889b90cae3ee45055197905a462e12983a8a2cf23c423988bd22b213e28afc1a3075545661e684c09c1b100c706509187560ebc2058252a0771c6c3a84b958a6214a45ca502d820a1cbc346432584ca0c943d84e2590c21ec26c2c23104562e5a500c22d06ea0e6a4fac3f7079d27a6083813c93cb00c41e549e181a636124eec12907951f961ff8e7280431f245e94011839a04b2007c87f0ee5003647588ac800700843f28011001e003400183ff137927662258235073d274612d80fb07a11c9e08287271e8900be2b1852f21ed000e008800f001a269c001802e80cf011c033402f93b2))) (q (q (ReplayFast.packedGroup 6 0x4036363924e9c07125c8f14d3f951200bc53e8a551c0634fc70d8a849a7f04d453c802f14fa2f94534922714a234fc31b900d2025380e52a922714a200bc53e8be514d20214041808707a648843dd8a851c06299420383fb21a629746c8c26706e204d453c8637008e0a7414d83bd202616341a182290a0a15846c84e03826a29e431b8e02a443489c9149221150948a60178a7d014e029404280872452299447b88a1113e20744365229826a29e41e98a55005e29f45f28a69050f294402381eb050d38467088f70850f34fc1438142a44f00bc53e80850106021c6e290d324422a143dd922517222992912c8f71f1548860178a7d17ca29a409a8dbb14f1486e0768682a3ab09cc1e451d1803203da69cc48b1a7143ee20480ed1d9942ae4038d968637132c268831b06a13eb600c821f1c69383e00e85529b9f0dc41de4dbd88a223326c8ca09012e270408180ff171533963bf820b0f29286622390fa8527474433e402f805e2a22032c3711d9d00be50c878b005e29941498a6d19ca01926bdcf6318de03c2032cd3f00c2019433f867d1ec631bc2a78d71803603c2672c02f14ca23b447b921a94330a4c5368d3f005e29944e68a851a6e212c54688ed17d2297450c88ad0cfe19f44588dbd0b261a6a50ccd9119c9273647b8c628b170f9481c4293805e29940428083010e162c5468bd721a627341e983fb0822104c14949cd810a020c0178a650b162a3447680a5014613fc280846317d213022c5c02f14ca04d453c80850106021c69b86d7150a23dc03183d3080e0fec208841321a60a4e52e8a5514a20dc44e64063814a028c6b68500805f029c05282931ae2211454490ab15120a4c0178a711b5634fc6b884c30f16018452a858b0cfe35ec07883f510aa286454088c100c535ee09a8083010e049c34c8e0f0e85162e5448d710f16029c050806514da212c542858b14d21f1c89d85a70a2e154a2c5ca891ae221545408293076600bc81c8a71008e14bc2c58557026a020c0438697117e1d0a017cdcf14a235ec53491d514aa3eb40178a6ca3ab2a246b888450526029c05290ab90961de454287c91a62226c1138f869f5b2a246bd8a69026a29e46e78a5103d634fc52a83e7008e158c0a18f830b1535ee3438a891ae235ec09a8a791b9e29440f5871b1ae22a24536813514f2286454686d70ea5391609689e49b9f0a4c5448401026a29e438d86871ae2029c050808710962a146e78a6d1ae629a43e38e01a27644c42d34dcf8d0e028c0508dcf02b229a407d90aa9af7373c6bd4df985ea0bec2684ded8bd2178c3ac4d838e3e39126b8cd710922360c530402b87c600aa6b8c13514f21de45448ded14e21c6c84d87af0aae29a409a8a710ef229e405380a11ae229b46e78a8519ca16843e6851f14aa1e5c1a68233216637e26b8c13514f21c6c3348d709bdb2a243bc829307661a1c81c87b104b637b46c1c8bd1b062a326f6c13514f2130c042808314c212f482990bd14b1372e3fe877b1a121e5421b82270751360e09a8a79010a020c04388c111862a047b886c719b5018e042808300c6018424184bd07520f24438c21f04a50a4e52e829314aa21c46c74d7590162472438c871151228664258a8511d23802438ca5d052629541ed81350986029c0528a8d1432360c4038a8510e2226c44e890111561f1c534877904ce35d442f8861092e282405180a1012e270469d83bf0f6a0dec1be80fb0aba05644878a51020624b26c1ca8d010a020c09a8a79010e3a247b8925f119933b64248d5a94332a343c5806300ca28644214c7f868224a250cc7f3026a29e40418085010e3a249264871908a363a382c2c50586087c12b429395121c1454287c914ba125c05280a1010a0a4c52c840b058a0b0c11f827e852734fc05280a107aa0dc48f1887104b629b415f82930cfd21c605280a107aa0dc48f1825b057e0b0c11384151b262942382ca8910de04d453c84c30f161c144388a51082a49446518c55120629a44258cf70fea360a438cc7f0f161c145368a5d092e04d453c80850106021c438870f0e2a3dc452e83dd026a29e450c86370a5e16142ab869f01f60eec1bc8e10943304d453c828114d247543e68c0314b121c61ee813514f207ac1408497012e27048ef87570996133c31a862f05e621c491089212302255c50c4c7f8f161c145368a5d026a29e4538871b0caa33b46ae8a5096ff3fa448c470590de04d453c870514d218dc5bf8a7118fe2944676c415244931fe38d8c0783d61d5a5bfcd3f014a0284042806300ca19f433f854f003a145c34d8dbd1b96095c13f82ba8e0b34fc52e8497098604d40428083010e31543e690d3115a22cc1ea8371120610545288ba714e219fc6de869911761d0a09ad249151a37b45368c7f026a29a454488f517ca489a09aca8924922a3492c8ced14c210fc3828ded14da12447d68a710cfa19fc28f922914ba0de45bf92690776132c07d8135180d2dfe52e84c3010a020c031808700ca2dfc1ea90d2a4533eb46768a6124b231fc24888f5150a4924546843f076648a481c8a5524ae3f627d6cced14c2496463f84911bda29b447a8a8524922a3421f8fad245229541a68fb50992296492b926b9b8a2942914cc7f11ea2a141ff8ea524513eb66768a6124b2028c38280a71bda29b43b79249151a) (ReplayFast.packedGroup 6 0x1561408054951b009c6c24a89804e2e52542c03b22712a061b990a883270e140c94a7d80723fba536c373230529a604d90f294c31dec9084a5d87ee45da52ac507222129461778f54941b0cbc82349c18442456209ac0c3214502862d286150b51025e01780150026005c506401181860042043c02f18e9021600a901c81072d148218b5280c309443d4402f805e29f40308a691b8a04d40438085010602848698a5d012e0f8c6fe4097805e29f40308a6915122f945368087010a020c05090d314ba35a452880d3012e0e7c09a8087010a020c05090d3087229844e08d22812f29740178a7d00c229a411387a70a9229b428f8a89010e021404180a121a6089c6b48d3114a22954069809694bb2a2452e89c1151a04d4050806114d200bc53e8be51bc22a1454082270f4a346c5289251082a29541a68d069a3704c40178a7d14ba2a0411387a5026a270454680a10986235c4fe4a8193822a3404380850106028486981351b3a10e46be49c1826a021c04280830142434c0178a7d1a36113c3f987a5044e27046ce8a5c9383346c3f989c114da00bc53e87a5044e2a046feca51151235a60308a69005e29f4678c4011dc12a0609a8087010a020c05090d3089e0f8c069839e94cb0f4c7704135826a0f4c6784135810e021404180a121a600bc53e806114d22a245f28a6d0f82299467883fb082629745288371026a2a3468d87f30f4a089c6c94135950222f453080a1026a0452678ca89005e29f40308ee114d12a060178a7d00c229a45448a6514f310447704a09844e147c3d549c180c229a40178c8d14f9025e043808501060284869813514f2282404b89c10cea19e445386d50db2395c1cd40a1805e29f40308a69151202845328a59880e3b822c5c4a11e79029e09389e481432a246fe8a5914ba33c452a8267005e29f40308a6917ca29b405380a10b52169c28f85570f6a1e046b4858b150137f60308a69005e29f46e2c7c1151135a609a8a790dae021404180870ce230d432b8e109a0f1fcc6838dfd10e929c625e83d094b300bc53e806114d20a1e1fa8ee080c700641238e3480c300bc53e813514f235a45328a7100c62a243dd87a5044e018452e828714b233c41fa8a551b8a40e60f583e7008e37960a089f1053537160178a7d1512018453887bb050e29646f28a8d026a29e452890391b8a49d2143ca8914e200bc53e87bb02260a1a93aca6d24d71b5c806c65524a50a1e6b48a651bca2a342278a8914e2018c0178a7d0f761e94113813514f2021404180871b6633648068a6080c32a245388063005e29f43dd87a5044e37945468d6914ca0214041808700c2434c052c44f1b3901861438a6d24d62a246788a5514e2018c05280a7005e29f43dd889b108a018428f867111463622143cd6914ca2a246788a5507b604d453c8dc5050d49ae6b48a65151233c452a83db092e04d453c8de5151a346c46486d7099629b40f5926a9b3b0f546ce4de5805e29f46f28a7180c215f409a8a79010a020c0438a851922212c93a8a8d11763dc43a1871521361a5c5385275950a04d453c80850106021c93a8a81117e3dc493cc71524ef1b1c6a8527391b6240a704c7150d861d426b4c13514f235a4544802f14fa029c0528e090f7623dc4504e0980c22a2428f802f14fa04d453c8a850c6e49cc5409275151a23b470452758fee346a939c087010a2a1409a8a790c6e020c45f88b91ee236ac5464e098b1e3d8c7728e0914a149c61338781227d49b64ba8f949b571c5436387509b230e5c1cf837701b1018609a8a79005e29f403087a31ad3018c54286371a0e2a043f98d689af3011c1f3829e9ad335245424061805e29f40308a7115121eec3e18a8514aa158c09a8a790c6e212c43c858d05161eda683c02f14fa1fcc412926c997f03ec38d869080c300bc53e8061150a1eec5444bd7914a34ea2c5c8b9151914ae09083f30799028e00c80f080c700bc53e87f3105a49b2030c13514f21a1c65f8a890cfa29b40178a7d0f86295405180a100c214ac1e9806304ce0f6c1ef8a6514a22f5c546815b0dae212c06387b1114619ca031c3d314da29540178a7d0d0e04d453c808514ba40e46d583e718b229941238bd704f227945468d790dae0eac72180628a572a240178a7d0f861a1c65f867d00c204d453c8a6d14aa18dc2c58a5d20720fd46d58047202614ac2908c59044e091c14f829b13ca0d2413080fb1a0e04fa62cce35248200644f2458b8d0e32fc33e8a6d005e29f43e18a5504ce162c52880471ad20a6c532822717ae1ea454687f31a35162e0178a7d0f86295413380a3014210340ad8159018e03ec1de83bf114a229c1bc84890f6a19d4530858118b235a4532406194da2954343857d01460284042808300c2021c869858b24e20dc41338d91077a294407d815301ee1a6c00d8574a4e3295404380850106434c2c5813514f2297481c80d3197a011c0f5813f14ca03ec1fd8c7d027229822c5c3d70b1549b668d8a8c9a7f1eec5f14d1b9a7e29b409a8d1aa4d3034c1ec8398a4bf10fc8ae52598f86489a910c497177d34fe0438085010634fc5448cf121a6232c926922114c133c60178a7d0f8602940508cf0a4af03b4927c409075933c61268cf0a49b11144665249849a48a620183a8a44f10544595221826a29e40428083010e)) (q (ReplayFast.packedGroup 6 0x102c1d4539f96e62db45a7938b22214e765b88d6b958e35ac570539b96a61c6c5b4537fa6fe2d2a9cccb4f0e362d929cbc7b7165e4e562b18b4ca7272d4c7748b76a7232d3c9c7d38b0d154e366758b72a717158c598538999d62daa67fcb7b16ee33fc5b84f9b8ef23e6a9c3cceb16ed4e165be8b7916ea2d0c9158b66a7072d4438d8b66a7030d7c189537f8e362d829bec6d716c14dee1d483af081203ca9bccb7b16ee34045b8537796922cdc5a7922b16994dd65738af515e638e4577537386e22f7a9b8cb9111962c4c36b8b18a6df17d42a6536d85e642929b5d29b0edd454e8a989aca6d301bc0388484a50b056c7528efe893f23ec942449d893a127c5c45367849a100c1d8485984ca21643d84e6b91f639aa9b2c5f50bf61dda9b1c4b109fd2e665e3906b0cf22e64338536189f213f41fc8202a6bf227444b832705fe1efc1b345ed8a72168c2f6851ca61301cc9819308a6bb17ec981535b8c961dd29a4c51f26914d66063815aa6af09045db4c5b90e6316c2c25355970203b433f85fb1c9244dc9a9c2490761270e0f481eb138545de8bb84ce9eff058c7bf53518fee356a9a7c12107f20f3a9a6c4451d054d2e3408eed01e14d26360867ca68f1d7433e534586b20aea9a1c0d315f62a045915341889e132a99fc7770e6e193a99ec64f0eed4cee195889c868f44741a3829ea0af079482b533986be0b8a99bc4b3010e0fbc258933584360f32999c0cb15194cc611d932f92ae2482996c1a50401285600b8013002a2852995c1ab01e54ca616182c1060e0daa993c3f11b094c8699081ab255603ca990d32101e64c9603993238a9619f2990c06f03464c7298fc48300de06940d6931d8c9e1dba98dce3501e601b41295319860e0da298bd2ab0cfd4c5612383ac9ff70eb41d58a3d1ff64c0a989c24f24061ea2988c40f03fe0552987cb57167a2d2c32b868aa61b0ca41b4519f90ba467a985c3f918f94c2607483aaa60f14ac0908fd31c6631c404353058d9a1aca981c47108de01ca980c25b04ce14ac57852ff81d601ca4f6c4970f0627b297ec8a90f06375297dc40107fe014297cc7cd25ef0ffc45952f587e2480a889c77722261db2979c273008127b622783d506e20ee41dd8cd9172246a41cc91c1032e17a44f652f186060b8a977c7f519ed4bb61a690b2a5d708fc1d451d795d6475c55c52e991f222c2973c2470f51108645484210fd14b963c08b4ca5c701442d052e185ba005296fc2730fad2246448877088db118422f807288d711b42358072a5bb16c45d04419875210641d752db908e2d3a96cc4ab079148f617d923ca23b0bdc88e425f87b60dec12f8d3aa3fb2d9c3618b5c805f00bc8fe51ff805e47fa901c02f240548260179208a40b00bc9024003805e000a89bc02f226d30c60178c30a28f00bc8a3510d805e443261dc02f18753c9e0178f26802b00bc00a4013805e004a00bc02f002d39260178e48907b00bc41e4e47805e391a761c02f1d8533160178cc498d300bc6344c13805e304a5dcc02f17710146017805080a700bc0294073805e01ca96bc2fb13054b5601786f30dde01ca969c1a522854b461f992bd81da4af291bc77b246d4b3e1868256a59b0ff47e952cb87c6423a964c30f075d42de0178017216d4b1e017824d225a1e9c2fe9202a58b125c58f52c384ce2bba960c7710eea17dc32752bf91ea318a903c02f240d4af60179143075a000c95dc30d035a120a95cc311061e0ec295bc0e9080a0eaa43ec6d719b5003e43e800ea17300bc00b90b8a56b00bc89b882d1cb14ace12683aca5631a64957c0bf025518ae2b0862b0b194ab61198796a55700bc37a86f900e54aa601780150026005c4d252a786620b7a952c02f0a92421c3d187a71dda17fc1878072a51710447398add11623a94476928a9ce7104447b8e72a547186c28d85d0a543049c1e8529f803604b27aac1cd1ea94a763b8888d0edd4a6e0d18200a5331fdc56d529783461dba94ac5710d2d4a4e46784230d5d4a469458adca51f1f2c691528d809e488a945cad91a6e2b82879c1d721e54a2621f9154a50f255c11d528583fe1dd28cdc6b30d5a06fc8cd52838f962282940c3630a0149fe0eb8772a4fb00bc44c889706c619247238c1311cd04960928088a2131fcc31488969c031b5c38d8d730caa355c6a6868b1196233c81d8531032a15a44099108856f380401782b700a149ee2508379078149d608a8acaa4a300bc3b181fd1d862272923c2751991484605c816ca3070624862517783c63f0a8acc621010d44e62b1911190aa3212883c85515b543ce39990d2a15721546c74caf882632ba854cacb06f22b2268ec3d51a39428e5858b0721562ac2823cb0704662ac2778cef1155d40761ea83e1155d3fbe5858807160d3d56061817e9e672b345648a911596395e1ee8e118916435a6f4c52f1bd1086e0178013043537f67578b3b0d9a2d525ccc659045a2e626f0c5f70e19371630985ed0ca1361613a83c89393034c1f189c89afb00bc00a8017002628126b4c57b1a8316942d385f50aa534c602782c49a47013c1614d1b866e0212683c1290d310216017808480ab0e1402a407f850201fa09cc385027131d61ee924690d320046a04867805e0674039470790ce024c43447038e0601bc3834be58cae441a5cacf771e65) (q (ReplayFast.packedGroup 6 0x2dc45918ae1146a2b1a725c51f28321d1444e89010cfe1f1c3e480c719221a6c07d8121098e2c8c5638aab07ce392a263d4131e2238c4a068f1115822c745b18aa503d6131a3e8c0910fa150ce0158093011e3854a12c6bf25be19faa0cc5990bea19329e1c47f062500ae461802a84ab09541894ffba2a6281271ec017002626e44d68d01003d12061338b9c839f2bdc1ea8b20805722ec01594212832120412c93c3039e1af4a118e3d0c4e3fec3e387069ff71af40e792df1ff61c1a71ec017002638f42a94ffb897a13043e58031278a189c441876d284a0fbc7fd53c5843621b426d83cca78700ac240851f0d7e075c26084bd283e4f0c01584810d7e075c25e84c104b2507ca10851f0aa2155400b80710e761ccc31293c107f623dc3e4889d04a613541d493c4a8630dcc812542f91e22272a13c4df28614b7e06092dea7f70de47e4402b9176509c01593fb096250baa18c4dd0eed50be28f940908224ba49e0cf9b27814fee25c8f9b1176147c67f9417285a4fec21b8d6ea85b3bdc466402ba84e22ec19a83390656023c0499421090209643e387c9113a1554a1188f711ea22ac038941b0d7e12e41e682530e8a0ea4090811515fe2bec5878b05159600ac54a542b9a6e2de2a14d41726f15006a0082baa84f22eca0f54258f964f92a11c5510aaa006c71e54218b3217d42aa541f8a3e4eaaa0ec32b06724c0c26c85f51139506e0378071090550662c985170aa109664618258a82f3bdc3c988cd282b2c6c2278ad885c7090c189425985c61f4400a8331010e09643cf8224a7fb2b945798c4d155d4eee5618af5154e38845a747d183ae073c9fe86be84b322fc19883350a3e096411282270fa21f343e388bb1f361e5c5b88f5316da2afca028ef710ea12c49dcc34d16354c0625883c32073240c45847d1866a0cc4112851f280109661718e15011e4c0400e80190a3e153c2ba806f00e217d40bf86bf0fa24eec113832b0672023c9dc822711763e6c00c87310cfe1a6c12c87c9047e0acc458890325161e5c5838b6d16d64d345b84259844e22ec3e98259113a03b41d288f7025640e4a069413960e504658d8b61281f2afc82c8aa2a0732cd45638b2316d240e4555540d9f361e5aa03cef7280e2dc2980c8c32601502e16d8224a8133e6ca0287931dee501e5bb87f516f5501655f8b6b1c262bc2a01cb3f15d22cf45a08ab71092363a980c2e326021e7c3e893fd917e385299cc07f15bd4c061719339003a147c2a98481123e01bc3e88071003205fc35f88bf26014fee7cd84b127f54c0600a822700323e6c9fe84b928021f3412c840718de23e426c8745075603cc3cb9300a803089c9d253ff91f62272980cb6b157e4c0467553fd89623e6c45d8227274a1f1c9fdc797160e2dac5b88b1b16da4fe63fb924aa67300742a8854d0f3e17bc3e8c7d1123f075c0e786be8fa30054043833104490b8e46182e3123e166c2c985490a8a22fc0488093098212f40498091117619fc9f187d10e761ccc99c93e50f8e4fd23e8c67f27c622ec34b93390fa21f1c9fbc51127eb4fac9f9c11527e32c1c69b8b0a8fa34fc43e85339803209cc1fb83cd267208f497f812ca7e31f2c9f288fb23ed4f8e9e980ef048601ca96fc19d02fd247e04888c30126130425e82e327c61e7c2a593d3123e1cec39988bf25be4fb63dd87c327e14b7e96f87bf27c9247e45f80910126130425e8019123e4fb496f87c30a224fc608a93ef95fa2c045848ee916154fa62e68adca5bf1f5c96f93e907ee0f3402981470cfd4fb60498091097a1efc3dd93e50c8623ec3b9819b09c2187c44e53eb822a2c3a48fc091012613047fa891f0d2d4fa63eb92df07ee4ce6112933905754f9e30d8696a7cb045458653e38122230c04984bd003a006428f854f00de17bc2fa817f0d7e22fc45d873b0c4a4eac9cf84db27c323dc45853c5822a2b2c82393b899270dcc64945cd95a62b6c7748ace85c7230c0498091003a4f143cf82e30b821734309861d206215343de84bd11764e149efc76d09c61dba9eecac516422dd45be8c4d869a31329edc15702b2068c07b53d78f021ec29e6cb0b163e2b745b2903f154d4e9e5a08655169d4b0e9618abc85c74f143cf88c30126024400e851f098212f49d387bb20620fec03893cd0e1e1cec39988bf05c6089412d88bb0f821f0c3dd93d7075204549eccafd16024f3c66e53d7a72610dc9b49315018e4e349ea86751d0619545a653d599d62cfa9d3c8c3274e4f3439988bf11764e129e9d30327a30fbc1d453cf9602195457f53c7803a153496f93c6a79b024400e8019117e1afc383817f00de15342c985990c4d4f2e00e80190d7e05fc037854d2793164c34b53c7844a01c417153a791864f143cf801d0f7a15340388093117e0b8c112825b117e4e9a9e2c8c30126024400e851f0aa2130425e93bd27871f1c45f88bb17d23e6c47c93c199fe3bdc9dfc79311964df69be8b3ca77b147c45f93bb91764eaa9dccf9b0f2e4eca9dbd3b3276b3e6c9d753b396d62d2c59693b18ac630029d7c7971e222b6c1198ac089b7137c26d889ca75b10148a153ab96ea2dbc7888b7ca74b3e6c9d253a98dae19c29d3cceb16e94e963cb8b6ea73f4e7c9c952eb88164baa9c9cb3527262dea9cfcf9b1dee4e7c3c98b6b27472d2c7748b2ca743) (ReplayFast.packedGroup 6 0x4c0c6cd546d923e13040498e150d7e030ca34c69f28a1507601584db0a9205fc48f941d28d25142a31c3ef00060ea2a2ac4d90625507601584db0a92518ca284e3d965e2b045a694551549136e0bf802b0f3e38f426d87bb0f861f04a0e946d28021cc49b7546d8a3e101c1d484372312031ca358731287e4e4c33a88cd24df4e9c32a926ea8d71af4a2d946796ee2be47098ac6a8b7233c36b8b3f1d062d02a0ec91f0982024c6488e150d7e4b7c9fdd1890d2e4dbe9fd936f15a54fee70f819327bf2c249e78bdea6df2b2c5648adb27f62b4226dce3d02fe00ac9b784db283a4f7c9f287c5289150763df93e527bf1cc4a1944db84b200ac0bf8e3d26de247c26080930f3e136ca0e85990a8e4f7c9818745284e0ea2a0ec32b066a1e7c3eb84031c1a0ea402993030a82022c06f9188a7bf1e7c2c9853d1e3a1a6c05f918889b7247c71e84c101260ce40bf802b0f3e1ef4a0e83a909b650649e2c73128a149c65ba8b33158a2bdc9388b50a6df247c260809326de4f7c9e287c52793324434b53c5a7921f5a9b7c7bd1922483e34b9450a1e7483c5584e3d82fe12c448f802b0f3e09649b787bb0f861f042f793c51c7a516c87993eca8b70fec1d48c5909b23dca71ec4b10e621cec6be93371c794f161fd87c10f3e1afc96f83ad278a14449f653c5a82e516a9b7c17f0962247c015879f28ce51a4a36936f28d64e14879c73321e6064c9545339961a4ce4562536f80561e7c0bf946704b251b425887bd0f7e09e448f84b127ca1ccc00b936f278951b699b83ef07521ccc312861709aa136444e9384a8d312c439d90b6a8cf05fc258891f00561e7ca1a946728d24f7e9ef946b8f8a51429efc7d7270a16649ef54698f7a1efc9f288fb0eda17d432180170a99519e015879f123e05fca1a946328c917be2f785190a995196a328b7ca82f1a64a0b8696a8cb2c345ba8b79269a2b7aa24d44916f9518e015879f123e05fc12c943509621ef43df945b27ca190c47d877309c207f426e93ff13ca187ca30cf550d7d516e10d8c910d3d50d69e983ef0bde0eb496f86be8d7b2d945b18aef09022af21e1d303075d05fe45d891f097a0964195833100561e7c0bf85430a96022c33f80e701ca11fc189807282ff05fc387891f097a0cd425c802b0f3e147c1e187bb0f861f0435e945b286a517e587819315c150d6a1a945d0caa4e3c34585cd0ac6064c57e545d9602064c569545b97aa0fd407d83ad0752031c21b9301168a51665a994579ae62cd2980d301286b2cfc57f8b1327f22d02980c6751e8a23349d3926f8fee2d3235ec33509721cc49808bd528010f0e35e94330d7a05fc12c891f097a12e401583c30b2614f4a1a43c38e62247c25e809306560cd425c879f078649bc09083cca8932dd45998b671c722de2937c05305764f921e1c4b9078649ba35ec17f04b2247c25e832b066a0ce404984b900561e7ca2486bd07e60eb406f808b0a7a514235ec91f097a0cd4049874509721af43cf9453078651442cc87bd0a7a23fc045911301c60312a2ac56321ed512625c87310a565064480889d2892514e92083cca89312e424483f1289105fe48f84bd0126385435f88bb25be19fc0bf545196ea2ccc9d88b50a12b42544e3544d96121fdc585544996422d9c5628b7925da2aa2a22d3cf16022b8c57e913d152950fe59f8b37164a3ba45a0531d962a2c447748b1e923f024470a891e82ff12e4015879f04b212f404983351c2a1afc96f817f0036030c0bc83cd263a50fc3e0903117aa4fb445585f50ed950fe3cf9433075e0fcca0d82010a9a16643de876f270935de1b98d76a63b1a7c2c9857482ff12f40498e150d7e4b7c3cf808b033605fc28b853d0a82067c1d7869728661eec98e93eca8672d0c5868b7516a22b7c1b98fc8a827054c1e1815aa8034fac71ece3d03262c2457e8b0b1c722c1271ecadd159e2b5c71c8ada8057230c01547d1920222743e741479c2a1464046402b917600ac3e882592826500471e84c12866051ca0f88f911621044a1385990fa5051e3e88e3d0982024c3a2941f0cfe511426080930e8a19fc1958335280e147c3e98c9108221a6c45892af028e13648a282bb2516089c3cc8b07249a2dc271ec7d10a3e12c4a24943f0e6638f2a1fd4490fa2513428f93ab07f619fc9cf853b0f9a50fc784544fa08e2b2aa26c4b1288551263e8851f27560feca24544b8f264ecaa24d4250cfe385428c90ad011a1f34a1fc0bf13c95006a0987d10912147ca0088fb287e130419c832b286622743988599283e1f247b1916f276e511a89ccb6f16ea2ccc89c8b50a88f2be45708b5300ca2aaaa00d41300561f4412c943f0982024c19c832b2866506426d889d11ee1f4426080930e8a19fca0094458b2614ec34d80bf0115500619583350126147c64887d50d364abc0a39400a87f50fca0950b7802642daa21c73b2883005c0098f1ca87f507ca1ec8f717d150de34c86970436505e09385730085504e01587d104b2147c25e84b9066a50cca0994370e62505c7cd94290cfe2f5490f80e70259505e28f93791f361f3ca0b853b0cfe039c04554378126240c3a294370f9e50ee3e9943987fe22c2a1bc5930a7650d634d81270115504e01587d1097a50cc1958339012612e4244851f1c961cc4a0f87c70f9223d463993b7161e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2baaa34c49715f5470e0488e1523861f149c280910aea1cd435f81cd28d14f1e0e686bea387470c3eb41c58e6a071435f51c3a78e1664a7b91c327094f1e047879f29861f149e38089024648eaa61d4c30fae1e7c2a39517a7a64ce2a61c7d711fe530c9c241c5838a1dcaa8ac355062527d601f804113e9544e1f883a8a72b0c2424251c38e6a470a2c2cb2f1f9e4e542c25511927a542aa87cc971655543643c82f510e5542e217842b06420b42a84cb0129e63682a80c44f15f524ae5738aef15d618dca80419f833e24aaa83c5631a2554165808aeb162a122c8eb550399ba2b9aa80d06d15cd53fe2cc876ea9fb2cdc66e8b24a9f72e745b151a38352468aa7ccf7714ed53de5868ac5164253d65128af6a9e72d2436b8b36a9e34cbc11b54ef963e122c57a54e5a9ca2ba29dcd3b9157d53b61bc8af6a9d709b4a74c10b1509539e05f803ea9cb122c58954e388060eb2a70cb3d299b53345a25153802635f400a9152a9bf09c411254dd96a62d145708c391555536e11e8224a9b32c2c6d08adca9af201c92654d584920ea2a69c7310d2d53465788d3715e94bce91d8cc9017e4bcaa67cd37163d533669b8b40a99748ec1f883c9054609cc02080bf237d53265b08d3716c9531e30f8e14a98b2bec24b8ae2a9871cd4a5842e381de039c981807305c60222a60c445085d52fe34d80bf1e3952f696f83aea153387c85454bb84ce2bdaa5cc3cb079200fc13b821aa96f128457454b5966a325c5a954b3961e128457c51a582b629048d28156a96316643b654afa7c6039c01f54ad960e2c24a27877b0f2d52ae35f876f038a5092a54cb0709222c6aa53cf9b0f263caca4e8f111192395458454a5961e124459154a39612124458e54a184662b82a4fc6e719815276a3a88cf19b638c2a4dcf3315ad00ae461802aa92f212ca4b549996622d3c64c8b72a92f21545b95495880e0eaaa49c7330c4d522e34b948b0d3552463dd87c70a9d523e198832b062552365a6871b16c5522e39d821aa91337245be548783a6086aa26cb75158a2de42408af6a8272bcc3fb8af4805722fc015520f822a2b8c5588acb1602388454a40f9961a368456f402b80561adc07c51898dda01ca269d481289a232a07cc4d30f3e00ac2fd86c10a3e03e400d85170a7a150c45d9413241e1f0c8c4869728fa355ca2e51898d8249c48c484b907ea51ec62c84371fea52164679392a9070cac15d54819b4251fe56e8dc915b551ee1d783a907e603caa09c0f909a614f428b87bb241d46268c4930301e610141d45367919e2df2938c1ab28f503e6269879f005617ec36080f90dce152433d86f124e24d9ca0984b927f646242ba869727d9504e3cf941328e31f0c08a8b09161e37245855413a8c6504a9b3c6f10cf615243cf85fb0fae4d9c25c86b928c94fee0489470a6cf46fca325271805603e433d84d30dce1e7c3df87bb27ca49c48c484b8a4e31b9c9f285fb28c61b9c3788549241e15d4048861524e135fe580810715291ae6981936681f3134c3cf802b0bf6330c818859b0b2616643e287bd117617ec07c84b90d7206ac38686971afe4dbc9e1d303075135fe26e84df0ee91ae69fd84b881f317ec35c81ab0e1a01cc9e193d301ee03e405f81ff1afd4f0e47f877503924a6c25e833506620cac189847f01be089404546b98e0e17ec9c286ed00e64f0c25884b30d7151f657f819315a11ae635c91890c4e4aa40c990d2a78723fc3ba81c9040212f4a3c833106564f0aa3dc1ad075d51e61f983ac89a722fc2695477888a10fc5665475960e30d458d5473961a2b1469e8af689a7134c35b802aa6774c0c1d85271897a2404722c3392675134e01592710de219ec37385fb0d82391426987c70f9a4e94a09840728ab4c0c1d5541389721f464818c7289a739143e8802b0bf640d493886970de24b5437386c10a9e00742699412a88f0ffc3e944d385ce1f24018944706c623dc4588c6f09a60952a23c4bd0972074c5ea93a5822a2c245838cdb161d391601592710a3e1bc49d547d1805617ec81a92710de61a5c37892d50cf61b9c360851f0126023c19c833106565064a23801b003a14ec3e88e45274a504ea0388cb27254e9647b89429c8b12e41028e450fa6240ca1c4e458f92227477f88ab282639123e8c7cf0fa24e944a1822728a9511e01592710dce17ec81a869725aa1bc4244851f0a9e166c9d587c70f9a51cc25c94751ec631bca23547589720cac198808f0912136427184df0626488ca2382431482022aa23d3f3288d51ce7cd832b066212c44818c7308fe4fcc1898b71044e1e5aa38c093098151be20587d2a8db2c3c57c8b23144a2b1a938c8bb24e150be4768be8a85723b47b1542786c650ba6cdcf9b1b3549c601585fb0aaa147c3608f9b283e1f1c6cdccff123f501c465402b917e00aa26dd207075d09665b7942b16f900ae461802a82ff282c4dc801f0902269a015c8bb02fe247c015879f04b2136c2a185490a96366c3dd92710982024c0458e150c9e15d4a12941d0e8a23e4a1388b0a83b19fc05f869aa4e312c4a31851127da510ca1b4d9b8056136c2a5854302fe247c3cf825924e25074260808b1b365192a0ec79f0a96518ca3252718056136c2a585490a8605fc48f879f04b21efca0e84c10126022c2ba946d1b364f9439892709b37) (ReplayFast.packedGroup 6 0x444c45588bf280e1c1c7cd8f29292652ac39a94b90f2650122a8c17f0d7215443e387cd19864fd466186b902fe15443e687c7284233042a990a391f21ddc0ff851120ef42a4a59953d2145154e66186b902fe15443e687c70aa601bca108cc119ff00ac45f907726ee22fca304cc38d7205fc2a887cd0f8e154c0158cc30a3e01c467f933b117e501c7cd93bf28cd4cee203851f217a21c41d48437117e3c06a16937899ff240c63988bf28ce500c67f891e99871ae40bf85510f9a1f1c015851f0aa6330c45f9408998701c41fa90bd22de21c4a0d83a882ff22ec0bf45ad955e3ed457245858d7a16146008ceb0b5a24ae9c58b4e8b5b24ac78082670ac62ae20bfc6b90f821f0c3dd879f1986152c0bf867b0b5a4ceaa59d0a9158e2b8457c94b31ed154f60c98aad15222b24a38c26707be4f0e25083b8a6771b9c3dd86c1117e51c22d6c5ad080e4cea2d6c6e70d82240c63988b107a622fc2bb86b70d2e1a64a36855701f6525c2d6936b9562370457145ad9b9a4dd22bbd3dd272505fe661854b0d721f043e187bb0f3e00ac0bf8577117e19fc063953d26d64f0c86d953b1e3603ac0708073286a3c7439d873d002a0d541698313086e16b278dd0ed1e361afaa9dc73129554dae33f80c70f821f0c3dd93ed11f216548768e150e1e4fbca4b946728ba54ec222936a9c2b1afc3b686131c2954f63e0851107f64fb41e58eeb1fa64f0c09490ed0d7e1ceca5c45ada15204545588acb0b5a2b8aa9dd0a928ba4dac0c9839915620f5c571536ba1362b3a2bbc17f0d721f0c3dd88bf0aee41dea3393e71cdb064c5568acd144a2b222bbc6b90f761f0c661817f0f3e152c45f847f005619fc736857726d6240c45883d32a762c3c5bd8ac7164641dc570553b822a4f9e5588b0b15f6313458453c3a1b21aec34b536b98d604a49f345778f761c1c3e093ed0aee4daa736c0eb01c21004a938073008243bc1118e6ca6d719fc2a587c10f7643b479490db0d7e524c39a929b0eee22ac1e580bf29713ca670a86bb0122184c9b5417f9986152c35c879f02fe253620393c282ff330c35c87c10f761e7c015894d1e5222fc3e0867f243e03bc0bf9539a86a3c6e39e873b255e15d434d417f8f761f042a590db243e1f0c0bf8f1aa1b7193c0488617284905fe2a5867f01de01cc073921f0f761f043e1879f222622ac9f783a9060605fc112825b19d640c658e8af3144a2b02794c02b0d721e7c3dd87c1198625343e190d9117e3854048861d0c261a5c33f921f01de08043b78f1b92064e4c45883d32a0a1af487993752a5e3c541bc8ba71e35253661b83f5075a03b407388bf18e6240c4a693c727ce04b24a6c8bf0d76436470a86971299330e35c87c10f861eec3cf802b2062330c2f7806f00e217d445f90db26d254e479494012a7a1f0c3dd936e9e531f043e187bb07f60f241e5930d1eaa13dc27c86bf11f24fb47e98f28aa731f043e187bb2a7254ec9b7553d8e6250d2a9cc7bb0f821f0ca9c953ba86a1cc4a0055398f761f043e193ed26ee51861e4825b19d654829bbc8ab0802444a86dc5f50f82330c3e187bb0f3e436c20383a9086e4ddc8b7946aa86b518434c5377880e54b49bb8c58a1b701bca0d91c3075e0ea406f83d311560fd488994670d7a43cc9ba952f1e36436c7098ab2a6ef30dc85e8e3301f6096ca1a916f0e1e4e4c9ea8f4526ed428e8518acaaa6f4eec56e55359aa23c065978481156939b61b6831299ff3e6ca998e6d0dae33fa736cb6916c22af458c8f01069a39b2a79d4f316a554ce5bd86d716c9470e1d783a9081a03ca35cc8bb238617ec36093bd0f3e1ae43de87bf198619ec3738b0d16fa04541e19473986a2c8235cd1c30bf61b049de9473198619ec3eb8b7d161a1b0461a8b210d7254c645f9464a8e72df4586879f0f8a4ce461a8b2126064f4c57b84a128e60f4c1d4552396a62dec5b48deb1669540646793e5a8ee540456553dd919e232c71887f7161630d458f51c391764ef49ee91c30f7e22fc9e5cb75158a384c57b51c3a77a4f743df87bd238622fc3cf802b2a464f2c9f393e5277a22fc8e1952300561e7c9ee87bd0f7e4f2c9f3854b27a62c345ba8ac516fa2d9c5908ceb20b2096c2958aa8aa5f2c245bb8b63163a2b0482c8aa4a79715349e587310e7615d49f2806f2a5a0fbca0d869b024e51eaa96cfd318b14f2e2a6806f0bde4f2c35f8f550d3e0f442ba809304f1549e1e4814907a1549657e84911621548e9de93dd0f7a538e45f9450a7bb470c45f93bd27ba5494a9394e32a465192a95c6992a5318842ba5523aa46152c3cf95290fad4f9e398942527ce3852a91c8ff28ca525ca918b7516662df45bc8b671c6f18dc71b55239fc203b4a9154e3aa4e54943cf85ef0a9a54ac3eb94490e621afc96f94e328c954ae2fa944911fe1cc43b65529a60648a2a93d4512a4b1f14a2653dd917e4ef401593dd0fae532ca3255239fc21cc4a8bd29b0ee14f763cf87c50a8e545c9ee8b78a6db2c2c0c98adc8bc31fdc7418dc9109221d443981990bc24db2a90cb0903262b6a061c0c3007d4a6694c8adcaa37045458251c3a77a470c45f87bd2a35547e6758b08aa37024470a93c72a3554765878b050dae2bfa8e1c8bf012238549e393bd0056470c2a4951b8aea546660d9450a78f07549e354c38e36)) (q (ReplayFast.packedGroup 6 0x38c421f8b1f1c722c42661c7c32801247e28f8731123e35ec3e68f9b19865024a4b91f519ce42f2661d16f198535eea03851f2709247e2f0944b0036147c3cf853d0a82024c32787c31dfe1cc4387808f272635ec98e8f01123e0fd461b83ad075203ec06384372601247e8798f15087e41dc4558765123d41de3bb8ca303b63bec2654f01a7264fa40c993e69af71cc4387894d0f8651749f4947d032633fe32a8cdd15f91786a25808f0126145c00d851f0a8614ec2f087450cfe1a6c3e98d7b12063c0467f4d7b916245941ff812a99ff023c208924706b241dc0954cc3a80e33fa2f0d44b012614ec29f864f0a8619a4047851f0d421d243988d7b115623e49e28cc3285a38c46e589f314f617845b64d7b9af61ddaa25c51f2896522ca5394a32781161628f94a326f200742c28279217a4fcaa53c73b0e7a005aa51c01d0f8609e429e8585217a4fb2a45c5170a3e150c29d939f0e7a522aa25c7330e6a005a98ed31d163950ce29d939ea8532bbc36b8ae8a77f2ddc59a8d4b16d14ebea148b628b0b147ca338585280e3e6c9df45858a3e14f42c253859f36512a8fad4070dca2dc48fa8b6c8dcb1b947878adaa3eb2dac56c94cb16353c0621b8f008dcb3c3c3728ac0a31711b4a8a80729c970b5403944c79176131a449c35d09f9220e981840723ea462a263d493117e230c9c287cf0f8e1f243dd801d0036147ca5384c70aaa01bc038941b04a6470c08a94ac898f1f3c0159493003a146445f93851186529c3e487c70f76145c28f867f018e4ebca198c73243e42f461b8883112609e49e380931c96131ca525433a97a1a6c9f58121098f131ca1994a2a97b4edc9e253af9f365014a338f29243e4ebaa53c7c911ee529aa5dcbe918de519c08a8b0915fa2c1c66a8afea94f22c45f49449880e500e45f9402a70b22eca4988bf00561f3c4619384a78b2ddc9decb3527622d4a9c2c73111ea1cd43e487c70f76006c28f93bd0ec635ec2aa806f11624e141009377081a4bca9c2d16f17d24e126bdc01b0cfe22c40d18d7b029608029dec73111ea1eec9de94210eed4e16a3390a927094ef647a87490a3e1a84334867f0eee22549de87c70f764ecc7cd87c918f21e4c3cb82f9278a31cca3394a71e225274408818d14fe42929e2d3b3276e52829ded1a31af54e167cd93af167a40945a547cfa9264f1445f88bb277a51249c287cea893006c28c819b29fe1f3e3e78519117e230c00d85170f3e22ec35f9449278e5462a24d1bd28c9507e3fe924aa37b46f4a5e53bda83e4ef2a19d4a91e225292448c8910edd507e01594930036007428c8517278a22fc461879f0a861efc34b86bf283e023c9e382792aad507e8de92df075e50ca9e2c8bb29264f14a0f53858a764e129d5c8bf2755507ea0f851f117e5532a0fc8bf0a7a512429e873129c54f16a4988c3117e4f1445f941ea78b1e7c29e85430a821efc9e294bb161a2df45a18b212aaa2d9aa5dcb0d16ea2b1408a8ceb27a652eaaabc3d12795555636b8c34aaa72b441198ab6aa9b2dd45b78b790fea5532aa8c44f1b0d553e1948312aa9b2dd47878b6eaa2b0b54a8a554b95ee125c59055498c2e189444e5547965e2d34a4b8c96aa8b2bcc5a6904f1549550e7098a0a9e133c74784554195e6125c58e553f909221d2a9dc2d7044954e6597919116c55286a508ac6a58b4b1457a553391f61db2a8fd5331681532e2278e82a48b2dcc58e92451581524e46182e2a8c311749d6543596361ff458e54298dae2cfaa05c01504ee154a856cab9169a42ac5754f1b956e2cfc8558ae8923f488c71a4553a8160052171c8bb05c515469e3812c85c7154c35c855102fe00ac28f82e30f8e1f24a4890ad00de17ec48f8f1aa83b096c6754f1b8cfe22fc78d94350e7615d434d941d01e20484a01c11521e53c6e45f8f1b25e74edca334f1b917e3c6ca93825b022a547a78dc0f121da006405f86bf07a209e4785c0931e15247ea4887c91c3a01c428f941b117e451448f8c731e51247e45f914511560ea443890bd1e510b8e35c855102fe00ac28f82e3215a153c03785fb123e4da466187d3082219fc45f92f3273e3c6ca1a873d0e76454c2ba83590d3641de0a284f6923f42b42a7806f0bf6147c3e9867f243e22fca659539273d0b8e2a9817f0d721f349fa891f0aa2151435c87cd02fe101c9818a4105c619ec96a83b104863fea171c91f0aa2151498186b9080e154c015867f243e03bc03983a906020c1c27b82e30405247e35c87cd0aa605fc9fa855312061ae43e6817f18e641dc360933b117e247a99dcb7116f62b1c57c90a39096363a83bc5530d721f344818c730aa205fc28f921f117e3ca6a33952f1e22501267fd521295a3c3c660c19315b1154e35c85511fc205fca4f851f0aa61f1c3e4949111ea42b403785f50eee54ec45f88b11f36052c889840709e24ffc42293b72969154e35c85511fc205fca4f851f0aa642b42a787d30bea52ac399873522a6330466188f91cf5330e45f8f9b28513306073916f0116506c97545538d7205fca4f85990f9a154c85185530d721f342cc85511fc205fca4f802b198203ac07281a30eee1dbc45587330e6a454c04590ef20ed33060bf86b90f9a154c2cc949f19fd154e35c916f0d7215447f080e701de05fca4f921f0f9a16642c9802b0a3e) (ReplayFast.packedGroup 6 0x48a622e9228973314bc5cc4d0f8cf219c406a8d0eaadb1194a6a556ba20a2472ab4c8fb183108f611e82d90625559e20781ff0a01559606f924eaac706ac039417583560ec2034c8bb00d22dbc3508b7d117e05d2ab0c6c119b505d65ba8855150e27fc4de8174aabf217c2b487aeaabb096caadc3ef079112de25b84b5216d5566025829eaaaf0e04542554f8136027426750b9802642e2aa6c6070f5d545632386008a6f1b8429b5451a60613eaa26c86506ba12b492884fca46b208401592349b7b204c6de542187de15c42b793371dd652e2a0dc71f0e422e245cf86dd2797114c46752f584ca21848d352df8bd21e4a91ac8210b921ba4300517b807600e43da503788ae40da82fc6db2469365628f8d9500553e96370917b119d2ece29888110f2526f666d92371e2234245d985e505ee06643058fa5230d154647d81ff26b50d1e23188e685171b9c8fb4289846648da0b2cabf1b122bc2034c8bb118622fca428b7d16ea2c3442a806916f21fdc0b287c5158a51340c98adf26a22c841f79313068e2e0496a8aa90d06031ca9f8ceb05120a2c12d813f01f60f321a3cb7d16ea21545bc935116421fdc5a18d190aa20d1c5b3455196ea2de43fb88550f022d4432a842188423a0a1a3c3ef260e1cc4635869700c6049c0f2c56f0085059645d8b7d117e2dd40348b790fee230ca4286a10fae5194a10824d0f5205941f89513237e506c97a931308e200bc2f986bf1eaa4b7c259923a82cb2ccc5ba88550f02291c4ff945115ee21cc316863302ea4f5c74087e90fce155c2ae825b058e16ac2dd869f044a14744ce803f0152002a034c8c3161a22ec45f94850f7e1ef456293cb20be07941f7931300d23cbc96a95150d0601cc79380ed048e27944de8f550b8a3e7435f86950aa101a6a4288bf1176230c58687bf0f7a4f2c82f8ac503ca0fbc5998b7510aa1e045be8a87148e27fc5a1806916ce1b5c858885902ea4f5c4678d1912ea15742b0825b086e111c4018921079a0eac5cf891d121e03ec0638b891e9e0e040b280bc80d322eca4288bf11862c343df87bd2796417c56281e507de4c4c47d954d28a246241f780690e62018c3b989e503fa049c03989bd0b8a066a0f2cb33117e2dd442a878111862c3445d8b7d150e291c4ff8b2128a210fc248885902ea4f5c2b0825b0a562aa402383e7068e132c0ef81e517122e7c40188cca0bf2b145be8adf022a11141b9905f28a1553647d83ef0c9222543219303266e13e2a8cd33707954c4e0389312a8374bd4a0d9512aa2b039c34154ff96e62d8c7e78872a9c70de46bb8d1d037602cc5c654bd8dc21b7c48e54bb849a44343d454ad823200fa901c79d104e480aa53c7830f5d249e0058926a0bf01a455483e517fe0e645a180c720bd528e22283730851524e0f28ba0a9171b9c90f54858f3600aaa39d44b166951ae2b18cdd0f6a1954907544b964a1b5c595543386e22b3ca838aaca16b42d459a54238c822272a10cb3316f22df45ba8ee91c722d443988b66a8132ddc6d28b7aa7571db4277876ea3eb101498451898dd24622449c4ad1125470e373867c9b3711544674cc3849e136a386cabd16c6384c57744c787ae0dc46c942e3928601ca0e2c30d090d05d66008b74805722ec17181750bf600ac0e291f50a3e22fc3608d9a838b147c01593aa82ff2c842278ade805722eca0487c302ea17ec17191f5118605fc29e8517003a006c3cf81c500561a5c45f8cc30e1a131c28894212606470aa10c7c326dd330e37692711985131e36080730e1a131c8e184372909131e23f936f098e0f441e488ab080204b404881c72581131e2638278a81322fc461817f0a7a0714a2885170d2d4f0655c8b4d15d6099c9eb53bfa8e62c329d2cb3b0c6e2c92979c76909f9483e55b826715d13ca656d8cd916391ae69eb87b70ac62cba171c1750de207142fd851f0d724bcc81a8697117e230ca1982e28d731ae40ba86e70de219ec0e285fb0d82147c3dd87c9292240d400e8697117e230c90793a5147a10341fa8f28a41f23dc5f48f631c3a483a35cc175038a17ec35c92f3273f40d434b53018ffa2c6a89cc043007e1a7235cd2f3117e230c35c853b22714bce2a19492a3eb1eec3e38554a37b2adc574826727a93c065618af51837099c9c6488395fa35cc57f47cf89fa22ac27b459995fa2ad45738a25162116165828c351631131e197954e838b1adc0bac02b2926006c00e85190a2e1f3c45f88bb098e1afc4618175038a166478085170a32006c3cf853d0f86330c8de808f278e306c2c2459991861afc0cd876f0d2e16642fa864f28420244049879f0f8646f413c936f07a20f242008550838b05d428b851f0a8614ec34b939e82eb146400e88c30d7e006c28b851f0f761f1c3e4888328461554a10808f02ea4f1c03882791836094c1e881c523ea506c8e192f2a3eb1eec3e387c911ee52ea83bcb0f16a62be45a2894d86f240920e2c8f50389220e3e487c70f76146400e88c30d7e006c0cd85170a3e1a5c29f88911106509404793c704f20f44794921f25e5220e3e487bb11ee3d8c441891fa1da19fa2f0cd5b158d131e46184c7292622fc3e7802b2896024c04785e1123e1d144a68f018a3e4f026bdd407277e2dea4a6c79f0a7a1f0c2a08cc3129a35ec1fa952c9af7519c35e90f328d6))) (q (q (ReplayFast.packedGroup 6 0x4ecab0acc732809584e43e93f1117e3e6cadb806910fa55d2b08c0fb0d1d56de69b95c0aa4721f403495b716e22d14a9187cd2c222b1aa91cb350a5e548ab08c77916d22dec42580831902362407d825b17aa2be2adac0132b69583e5128b129a17089c68555b790fa22fca5c95b6aaeb0fd4aba55b796da2dac9be8dc8aaeb34dc6e58b72a973561ca668d3713f62a0c7008b6490fb22fc43e51a581da10348d254b587ca361aa35cab715a2554c54d8445283f0f946d953b5a83e0ea29c2c21f008138f6588944b186931e657f8afd23262c123a7c7c710de1d3c4ef8a6716562c947008b268e9f1f243bc874f110f2af45a4950715dd1d3e71e8c791a521d3c44394f32a0e50a2443c9751432221a3a7c74f1571221e3bc88870e421d4ca3581b515d6099c93d48878ef245ec97a88870ac615845378ba09c7b22a41bc8ae928523562444d3372971221e8bd8d130f5e296c42f8ba090fb01a43dd8f9b0f8e222443e8887005601a447a88f70f764ed433e86c1293921f603487bb1f361f1c43e888996ee43e488b94b490fb01a43e387bb0f92222443e95b71f361a84b079577270a2c244fb8a3f14fe2d345b1871b137655d408a921f169a1c6c2b18ac114fe28fc4fb8aa51c7a14b48648975123a1a4497a810512514e1635080690f8e22243dd87c92b6e3e6cb0795770ffa2154b0893852496325c58a538590aa01a43dd87c9111256dc7cd960f270a584664b8b00ac1f1a5c2ab8c01161204546398e1d2c0956de583940518e6045243ec0690f7622247cd87c90f8e21f4b0093b516ee2cd45b890f928ce4fac1fa8bc71bb656dc113960d9fea31629dac0690f7656b243ec88900d21eec7cd87c90f8e21f49da8b0eabff35cc5a953b5958e4ed457c93b71ec62aaa9dacb71166a2d147b183fb2bfe045243ec0690f7622243e493b510fa27cc51d8a7b16d62c1c55f8b6126fa3d4ca02811507f6582668c88cf086e0eac06388031a3220144ba891d0ce642c47a7487d80d21eec3e488890f8e4ed4b048b2f10fa2caab04c0690f761f2444493b519aa2c246378114abff3164a0fc227178d4ede25083df1a794ed657f8b3f167a4e1608a84071b95444670a9111165e2cb4a258cdaa22344445a5937f1ae544462979111169a464c5b151118ffa4e1270acb37164a57ecaff48899c2a1b9c3b6867d111200aa70ac0690f7638543e487c722224edc34b8c730aae22c41e99601276a2c3c5b88ac716462b841b984391b0d4ed6b0693b52c114ede9db8b53166a2dc42b190f919094ede9db8b2f16222bf4a0f8b2ca76f4eccb00852f18e64edab00cb4516262bfc59f941f1679444603487bb0f921f1cb0086970aae4442b04cb2f1622507c57e5111a80a4444b02d031161157d658995f515fd5806b0096089c2b01a45f4960500d21eec70a87c90f8e58248b786970aae519cb06960b276a580ab06cf9b1ea61eba9dac52f2769582e59f8b3d156e0a2456856099f3e4f02b03c01b0255385637385950cfe45bc33e90ed1c29581603487c90f761f1cb008be900d152dea5b8afeac033e6cb008c972c072ad45978e1315cd5806afe88550ac62b046898af2abff3e6c64b55fd90aa2cbaafdc855167d57e664b8598abef2c4cafacae9144a2adaaf9c307061a13f2001c00329a957c65d88c40abdf0f5c56f55ed820e0f7c1de555786fe555aaf5c48b207d57a608583baabcf40945a855e5849e1ea2af1cb0b1562356c57d55e196262b346c98a96abbf2c1457f8acb15f6272454a55dd963e2bd45128ac2abb72d345d38aa4abb32d8c0f58aa4abaf09348df55d588f25732ae9c84714c12f4626484cb062e06cc5e855d195d22b246708a92a5bf179496f55cf8ef22b62ae6c2492a25572e58f843915b957260fd876eab8f54245695473aa3e51cca798ee92b61571620194ba9e271e0478955c38392074c0ac4fefa8ea232c4678fef100e10fc58f545588065152ae0d3a71a062bd2adfc35f09ed56f657f920f2b773cf457455b98dae233a85fd0bf14cd56de59b8b4910fa2d4aadac015002e26b2ad7d5af165956ce2b3890eab634ebc5bb55af967a35cc5a555ada93a54749be93af0ffa492c589887d163156ae55f95a99636289457855a783fa1dcaad2d4771199568e204815b056a0ec2ad0c7530b09567e5a994f3162a30d4580559d823600faacdc84f234e0c6443a559984d2469a5cacb951e89565e3bc8bc515121e4aacac32f044609faac9c30d06120aeaac8cff50a563f4c39d873d010d4ae695c92d4ab1f22fc77b5585a43e03b45c0958525a94d765c0921f26ba4eb2ac6c6c10ede18a4439534584e24d1204ac0950575562e0d181a50755562654a8a97186a2aaaac3cb4f1a6e2d4a058c0b101b1491e2589246ab0b4ae4015501f83ae407a928c35d10ca4942971c1ff25c5560e41a847511cd271600b89c4ab0311b425684fc927724ec454557f803203ca688c40304920aea5ccc373045a2e6468888a8a2f322a48bc879693eb0fdc8ea8eeb13e955f6580837315a555ee582837315ad55e6593871b165526f65a689e714de26f2abbc9df14ce2cbc4dec855137a3002abac5630d824b54174909b0d22233c3a98861036a47ca85fc09f013242fc53755738ac63cb2ab8c38f0ce949b650c926caadf0d9420188fb260613e291ac6492469) (ReplayFast.packedGroup 6 0x2b82b32c3f508164ceab1ad6532cc64fc4b1a949907fe1054b098d372c1158d61e983f50816597cb1a5663a9922da2b29c40708224fd2b26d43116a5536674994d8a93b594cb23949d16d22cec5828b19087e593456b957b022a318420a8aa0ac9b0fd420588bf21555276b239653293a2c3c59194a52c9a2b849f59661a07e1054555564d87ea102cb26565f8dae30d478a965d95ca34f4559565bac6a2bfab2ccd0315dd595e36b95009ec32c3c5a28b7116a63d845705601ac0256b45b88bc7166959561868072a93b594ca4e86d72c915276b2988bf2939594e001910991ee22b2836c7790a5e376c8368793108a4422b28c0c1033a03cab27cdcd155d593645f9466ac97229cb205649917e5802b23c003116559165708c351599464e8c98aceac871b04b20cbad075558fea808b0ea8af2d4c9cd9456ac7b000c456563b917e2c22b1ccaf9158e4edc5555637a76e2a5ab1ad4e52b7958ce61a8b12a1572d8455e8b6321562bbab18ce01160d58be5a28ab715364164589562d95ce464c575562b8bfe17dc450562999c22a52443cb6116561de444356278ac637a2b12d5dd1615588e5838ab11596110c584562195b21fd456d40039176000ab0bc439177d584e96293ccac132c6c5838ad916c2414c551560395fa50c459354ab91d631caa2ec7f519d951165838ab121462b8a9f3cb61157a428c57753a387b634ea86dd0db295517361eb83e51525000e00185cd00d24e8c3e1887d0d2e22fc2ab936d1b4a54827a3d3e726da525ca9081930fee2ab46ad8acc8b9b01a49d187c1290a000c2e691c3117e4fb22e6c06927461f0c001887d28be000c03493a30f861f0477f887d2c061734a228f472bea4db4a2e884b2c12064c5588ae315fa5846133925aa88b58140c99444ac0b42a4a9e8aca9e8f23e40ff84132582024491145cd90fa000c03493a30f821f0cb0194852c2223e47b988bf1e8e1734a3e945d0caa58140c98bdf16113d1e7a38adcac231f043e1947d26da517432a96092c0a58345588afb10960f8422788a91ab61fcc3d48227223158363e18192ac1319545659055155a2b3456789cf142e295ca3b8491249630d42b18e51101e203437088a912421a3c8588783085602cc487560586e62bf442585631ca13d1e5858b4115863d1c5535603822a31e4a2e54e38916538a9d1c87d27461a5c45f85572bf33e6ca66900f0f5d5336a4b8c84a74701a4a6687cd10fa22fc9d155479f5632129d1c577292e551c5b593a316d9551eac38d3727163212a31c8bf1af7518ca8f8d7b1a6e4df2a66c87d000652669b6945f27e2330669b8cc0a8c7501c4658d7aa8970cd413f500f90962db2534cb0f16d22aac5918ae1294a40fa2bbcb7b16e22cd47538b52838357e49e040038382000ca42867d201e01a400187c310fa0704a4288bf0f821b0496a9313080e29a42bb400380d2512c20581c110fa22fc41d802b238619f445886ef25aa000c481544b90fa403ca0bc8bf280a584c99d500f838201a41fa900f290a4c4c96a867ca01f01a40e0887d07ea22fc41d802b2386403c97c8b810cfa1a046398a410dde240c9f189e5264204b4a108696a643023c259931f84f242f2807c8bf107600ac8e187d30cfa31cc37792d512060924a31458da01e2af20e0c8bf03822ddc3c0887d16f6212ca4c8ddf0f5d0706a4c88bf00d253343e187c110fa16340e0916f14d31a5c2ab8f011b4a58120e0cf012896525c78081c11c721af20e0cf01161228fc56095b116c62bcc61a88cf1f9e12841bc826708920f0479e87b710f235443ac81c107be15841a18a688b1b01a4a4c94cd0f861f0443e83f51fea5834031824f13ca049c2c68ff507ea45bca0b931f26420eaa2c6c87d117e525c03494cd0f860fd43e095470b1a512e597944b1b91163643e8069299a1f043e188bf07ea5264a4b95471fea018c4f281270b1a1fdc46688cb086e1b041d580f3033a1afc86c86968b1b3fd45608b63154a3f3c02386970aae1632aa3cb0b16e627ec5218a8316822b0ca8f960916c9526645f8069299a1f0443e9393117e01a4a6687c30f82521443e86a129324e3cb0190f3292e551c9e08ee922de40c2aa3cb0b16e61e04ae0538fa71e551c3c087f72c2e38e44435499a92e5264b088b2515fa2c9c59786552c3f1e04b0ec7f708415846a399499292e0fd4b08961d1602279c5178b3715722d343c084210cb6196460090b11e2643f44878561133216eab0ec5632c3a3694584561d8ac6492cb0e80fb1dd238bc59f561dac3645bc58e56118fe61fdc3d48b3f169a091c93785632c222792a4cd497293151ce9c794732a8d586e5ea825b173951cea398dc8aa8f551c5a688a32a714e3e5a793a727324e3ab0cc40d01d207ec9425617a896232ab0acb3b166e548e38d909aa99b53345b8887d16f6548c42586970aae3212b06c3f52c195336a91806910fa4fc4a668b6d2c2a1f3459688bf280e2dac9258e39163645bc5b0561590fa1f4c45f8699280e501434b924b0252508458d5575a9ce28f2a66c87d00d255d43e688bf280e34dca668e2d166155d643e88bf2aea584e69b8f00aaeb21f445f957500d1548ea91961316a62dc443e8b7b00d2212c6ed8b350f9a2b1c45f940716ee45bc6768b22ac27548c43e8069117e501c9f8961324962c6c47c96150f9a)) (q (ReplayFast.packedGroup 6 0x2e529efc65527be2c145718a950e3635729efd3df06f22a4c577942928b54f7e32a88a924a649aca148aa10942041c34787ad07814ebe9358b64a32737547708b249bab212cb0a4c7980061a8c5f187b38f662c3c5a28b5315c20dcc6ea47b38d46000c3d98bf111f2571c3518003029e1ecc5f888f9275e33c463c8ad123262b5a63cc6a30006053c3d98bf111f241ec9d78cf118f24f7c3c588bf06e61954a9c93f90f023ba4b0153dfa7be2bfa9d7c6a300061ecc5f888f9275e2b4456b8a910dae516e38d8ec0a75f1a8c00187b317e223e49d78aff2a3a4f3cb1453af8d46000c0a787b317e223e483d878b27be22fc1b993f9088a368474193aea7f32d944fd8a432a3e4e647b753df888a2cec718c8bf28b51ece351814f00061ecc7c58e31161e2d4c5708af915560f648c74ecf84ce373a718c0031f1642a445f8e31166e2c045758ad3153a11149344e31a1524f7c0018f8b24de19548548e3117be2b6a718c0031f1623e42228e3115262ffc7728aae9c6319540018f8b09423b3c718534d974a2a3a3d9d0a90f662d145a98dd58caa2f7c80b47b38f6622fc85493df1baa4fe45688b41269a2cfa9fcc65517be56c4a4047b3917e1eca937cad115d252dc0328a9a8f6742a43d993de9bab53cc532cda115a51ece0a786a3022a23dc77246a380061ecc5878b230d46299464a8af894cb28946018ac68d471ecc5a98b23168a2c3c0018ae106e610e43518a650bbe31845554a6596462c3c570843906e62d1432a8a4b15f2122c1ea95e900fe22a46d991a9120d1a8e3d98b23161e2b8421c8373168a299400188f51baa1f942ef86a3158d375653288f50f662b845a2800316462c3c21c966f15565a14a3647b38006375464a8a652c7a1ecc57f8b01279e2b8c45f926ea7bb099c1ed8dd79bae3622937cafb1616212c9318a1f14be275c9ee8b090dbe1fdc7418bdf0f021fa4228837d06f6249448e8969121244bc2b38c5e8f6749bc5898b1515ca19541bc8bdf0f6549be001814f14ca3754b1e88bf2d1a49bc4a3d24b0fe6504c1bc912d2c5d0706b3c81c116262c545728a97128e2c420e0d6792bee3beca8293f90caa0702afbc24d081648120e0d62f2062229442a81c0a7f338acafb4dd5829e000c6ea85df2d124fe454a8aff15f62b2c1f1844f2d17034c61c904d073d4fe60018dd52d165a449fc8accad23000c6ea968b117e4fe4b47526fa4de492a9fcd2f70325375645f8dd4a6df2a4c4e38a0f149e27b44544dd5a1524f7c8548dd516262c547e48b1c9bab5a2c9b78dd5169e4fe45a64dd58006489c6ea568f95ba4fe456d568d96824fe459f568bac7a2992b44cb3716022c54569967715395a1e8548b3716022bac58a8ad328ee122c63083d5153a475cb42c415116d4116b3583dd152137568548dd515962b8c9308a949bab51dc6ea90451592318454950458caa347c718cbdf154937565688ae91536041cb394a65829e38c45878b4516d22d4c32a939b294a464459a868b0ace15a46ea8a6515f137567188b6916a6020c07d8b450caa464459a9045029e000c1fa8cf1186e2f5403192c7006129965458a4b14060de45328dd4a08b38c45a28b530caa2c8c5b48a4b14062c3c0a7878b0d422b841b9939b294a3dbc45486d901061e0c3c28d7701664112b41cc3516295a06126924eac5f22a43c090309c63053c00196752c5e38c4a8e95b3a79e494a718c0032cea3284001814f2cea58bc71883f500c622fc963900d16c627944f78a3714ee2d2458c878101f619549258c351152201440186e106fe0e0449095b30d1d403636b9555201959fe36b900da01a2c52718c003029e59d4b178e3116922bbc32a959f9a061e048384e31917e1b5cacf88cf186a19547188fb915c958be6508b3b15fe3304b17967d87ea4b1ab3ad6752cf75474a80567580060454913958fa93a563cb2b9665aaf651dc58c8c6115ad563e5509555152d527659d8b1315a2414c54d506d881a3b82826c22720993d8620a8ee0998353945748b1315360f7415bcb3b1626435c54d414fa93a33040a786970aae2dc40018bd32a8d053e660949d0006053c47c88b7080e3d820a7ccc1168a2d4c32a8b710ef22c3ca4e8003029e3d9c57096651165053e5a98b7111ea053c8368b34829f23d445b814f056d527eac7924a9983330434b8557293e22fcafc567386f23472adbc3dd1b993306a4f949d000659ccadb8b0716da23e445b8407082233027c5c8f91f1559ceb3995b7169619545838b1b087e527c5b68a7b13e6000c35094a9249630d4406880f0dc22454492894b12d259ecb3a8af0acf70de472a88a908524304528826d24f556dea4f95b727e159e61fa88aeacef10fcb374d1f86f20f7468f55b7a93e000cadb9675acea22ca9d3cd37274d59d61ff83f5293156de3bc949f2b6d59cea4f94e0ace3071c100566f86e63182a4fd63d2939462685488a8829f23d4325935b0eda053c89d85a70a2e527a15bc8f50c961dd43b681a723120804048808f056e228444f882310d958f647a963cacdb0f944f054b5a96a2ae2b35c3d507b22a5ab34c8f5115d599e5898a9b29ca2ba459b837907ba2e9a85dd0e72175335e5918b0f19ae2aac20a840128d9335e21c837307a6335ab1acd8915615276a4e96472ca6598cb1a8b0f16465294b3294992cc2) (q (ReplayFast.packedGroup 6 0x22a485485df1dc22a541e9968aa1772bec5878ca7204b1fcc5c84c2f91760dccb4e81330e661cd41c290bb24de30bc8128b52a74f468c3e3949c985f0e1439a8733217649bca358c2f274e064c3e19431169530be47c8c2f03254e9e1b993a7115151ae2228385217649bc1b991a328d640941b98a9d169641ec9348aeaa93b192c73980512439468e47c8f8b03fe104cb5387c91dfe488c0ad81590232086c07b835d0962468aa35c44506e650c454e8e73296949beac78b45166e23e4a3594e128fa1f0c5f8926ea8d72cdca358b3d20f61eec937cf8b24dd51ae1ae88f90f165274a358f8b03fe104c3e484ff1dfe12c4911546b9ce651aaa4ec35d0f8e396c73988652c1542ee1b987490d4238c4a188a6f13ce28bc58a8b53186a124421c86df0dc222a432d86590cda439c214839d124208344874ca791ea1f1c3258ca69ed72c6c6308aa29c630dcc5898a6b13c62d1421c8c350922492c2f490ba82675a740998781117658eca8488a3293a1de43c09697070a045471887850f0622943878f6b1dc656bc3e18fbd24d63f127dec8a31f793dae83883850cd6280c5258aab19ba3dbc36a94dd208614d40808f6a9c6338c459d5697870a5a943e39696ad4b1c3c1c295af0f765a5e08a8ea991ee10441b28ed50e8a075c754549d8f0258ec3c088a311760e14a4e88bf16ee19ac5b1549d95fe2cdc59d8115293a3b8c8c88b24ab8f2aac8278af882675a741c281332d2e571c45d8b52ad2f5a5c38796a52d5222ec441c655161e54749f888830f82494ab54d4312d4b5a5c57f8b3b117638c67188b44ad2f22ec3879697279e2bfca8e8ce1152a5a9c9ec5697870a5a5cb5256a78826419ab4bc41311ee04541b287c91daa1d140eb9696ad4b0e1445d96a528625426a848b52ad4b23dc59b926f2d471f9408a558f8026005cac74ee3809e1f3479b874503aa072c77149b78026005c00a89b6ac9b1054738558f802a2842909c7cd242504ceac7813311762c3a099c1332b1e22ecb2656a19a062b92b4fc43906e6318451a8a8e8267563c099567b8bf21942ac7c8c7070a59ec45f958ead07231ca799682ab1f0e1408a958f082a231cad683851d4a0452b4ec14f0cce5a7261cc35f049634c2504c0d3187228241ce569d829e2d0c58683732bcd5a6e48e89211212255c0668399073a0f8411c46678f02199a645c64719155a6606a86d90ce55a5e0f984fe9fd33d2cb4a8b9f1fd203543395695901608d45e25693889e3182900cf8f2401029e00c80a6a8871cf4a2149c38136270a95ac7bd25694ade23892b6a6ab10249aa53058cae4c12615c467185541461f19050a3e73ddc8f953ed8f824fb24f6c03913d9587e1f7961ea8672294a19537787f64ddab48c3e51b2541862b49060a5c71d8c971488987de22228a9c01722a5270e01189c2a50b3b84942407f870a01fa928c76524a121663c08858a60f0fcc9834d558d86355293ec8fb24f956461f995909a230d7c6885427906a509aa60c373298141162619044ab0723c4ac1568f8de219f2906c3ef1959461e2ed9186a39f19ec90645198a32473a017c311005d09a65cf891d171209a44844d31881e34c27d4cfa90a695a3604d809d09a15a2641287a4aceb1c74b32c1e30ea509a642782690f61598642783230f61595e4268b889ef70d442664c05815a542a0a7c8bb029d2e66425877919ee2024405852f180a2f1c7e08f7b173158f6a928b2b16222b3c81f8a98ac2f10e46ce536ba6d62c2aa24c4911aed4ff67cd88a8a32710348c948e391c63b1c89b536b963e12449e64f4791423b4c3264e858a5e2bf268ecac915de40fc54946a39d0a2cda0a7c0030d46053c34b8c290aae22b4459869911ea0f4c07d8d1d07ea102c45f949726d6373457c93fd15e93476001814f116622b447a8c291a3a0ffc45f8f4728bd3476351814f0d3203ec00188ad11ea22cc61488bf21520f4ca24841528be4db4a908d1d0fee2bec5c88acaa89351245878b2315c25294555961715f151268548d1d15f62b2c58594cb16113476b17968f24963474a09414fac8e053c1fd8411289158be6e68ae4829f591cb17840b07ea22fca338003029e58bcb2383f5117e56c420583d32c7a580eb018b18ac7b596c36b959e99af2d1466b8ae0ac5f591cb3a8b0f16d22c8c57093eb294a5982b14d275027251dc57f561f849a544c27682c4ac2b481412682c505820d6413f5603abee57a65778a25157956c6afb90f2ab3f57dc818878110aa30d45728d8915653aae57f8b3b16262a6c21f849103d6132c1f38ab7099a09347554e31888a38c2a3bd657160a599455053af95fe2cec5898ad1153651dc63cc1eb07c61ece24884ca8d47000c35187b318f2308e47c8c2299732bfc59b8a9b15d2483c083927a98f3053c3d986a3080e31e45a28b532736195466e8cb898f331e49d7951fa9e62d3c6e48fe2a75f000c0a78c79275e516c67888bf28e5516e2108655117e525ca2d926b16c6587c58254819ada592aa2dcb652a3e4e647608aa6a75f000c0a78c7908424ebc9358b04a75f000c0a786a318f210849d793df026219542618b952b3e2bba9fcc24d2a253b467688b3688432d044258b37167628ac53589e315fe28e445f8b3f1cc21fdc3f482cd084234963308d24a40b091c9024b959f1e1b5c38d8bed12ea) (ReplayFast.packedGroup 6 0x44b2673c8bf0caa340c5728af92826492a660ca452be907060a7873311ea1eec60f8ca7117e0702653c8f50c9622dc8ff921c948b102c45ac7c3258d220e34488bb11062c545a98b4b24961ff47f14883910622d432a814f0e1e1d2452288a91ae60e041bf8ca71406292c5918b71166a2dec7d595470ad2159c62a890b158e26841a68d5b10f2202431c4ca7a93e30bea678b1a972b22fca164a45916a053c39987350e1e1a8447a8b9507ea59e47b987e50f8e22fc62c8227148a4f145e39576972b19546818ae523e22be49258d730fe6329c57348b591765922344c689029e1cd439990d3062a2b4c38788b515a2195452b89cf1a062b246b98acf19e22e5454848b5829e2b4439a873321a61c3c56c88b520912e56454868b205a555a45acacd249634dc3f98add194e1d3e6b98ace8107020c5a18b5116ce01a43a7877916de22ec9358b7c8e9f020c5a88b0d02f22b7c3a78b6711762d0c32a8b7d1a061b5c57b83ef2851221e3e292c68e9f020c5868b2116862d9caaa90208ccf09349028421858a0b04194827e8107199c0bc808311761e0480b81790cce020c3a787811146220c7f1842120e2221c45f9538910f1f04935474f82f2199c041874f20f6220e45f8f9a8e9f05e43338083116a1de4451814f0e1e34fc5a58af116c2464459696a71aba2a8a344c7812199020e0a7870f116a22ec34480831602220c57f408391761a243a7888716d23eac04180fb19ce2f52443c8bb2a3e22ec44392fd117641b43e0945a910f108445d9663117e501c68c474f91761a240a7870f0e9e2d4c5a28b6914062a2c7d58af90caa41840418f850d151d3e34488bb2a3e053c34488bb0e1e1d3c21088870f821f0c45f938e910f19544438cdd129b340c5734887a0da4f7a3a7d4b929c22534578468991761a2469f8b0115fe2c145878a5f13ae21bcb18468991ee22ec0a7870f0d121d3c83d8bf10f8e22fc88894588e9f053c5ca87450c4a185c34488f7117634fc4438b4916a62d2c3a788970fe63462443cd3f0d1219545f187c90f8e221c681962c972b1a2447b88bb080e053c0eb81d5039630dc27d8437172a2d4ca7988ce972b41dc32a95b92cb11a2647b88bb0d1241ec5f887c7117e3852344c14f0e1e2ba434494fd2d4e3b42344c14f296e2ba41bc8b37172a2cf43dd88bf1d522cfc9078c5f0d120f025cacb45296e2ba41bc8b370e9e3aa490783c10d121ed245ac4c3029e1c3c5658ad315ae22d456e88bb15a22b845ca86d71d8122d608a87c91d51199e61787812c7630bc0bc900d198222ec0a7877911461c3c481866726de37549c988b516322c8c8c8926b0f8238f29c9d6790f824bf645f9473272522d63bc8dd512061e048388f15114a228caaa8a031516292c57c8fbd20c21f0497e83d3116940363bc814f1e1638ec66088bb0cce37543dd936f201a0fd485e9205258e09e29b7d68316a540363bc8dd50f76403458c967f164540363bc8dd50f761e0445288a326de44b4af48f150f7640345018a8b14962be4563906107b64bf29b7c7f3103a492c5bb4dd596e22c6caaa8b6099832b4445d8cc0985f053c0bc8c2f159637545808aff160a3c2c71d802d186d37565808aff160a297c4eb93cf029e1c3c5718dd51616212c821868b0ad23e162b38bb10f6137565808aff160a297c4eb886f11762c3ca8e8e01160e1eecad94c2f829e05e4617936f1e1638ec6ea8f8515a62d3c85e884b19cd3e169b78f85022a31cc8c9c8bb12053e160a78f0b1c763e1461b80fb0caa1c3c3464f859e1638ec1ff8ad71f0a410a771cab309022b926eac179185e22ec9b7814f0e1e240c66091931baa103477188b70f82505aa14d48111514dbe0a788bb1e1638ec3878cc126de30dc07d942901062da2a14cc3701f63d14b41536f8e1e464c6ea926f881a468e3e388b29bab3754a2b51939baa571c5a94dd5ad0619546818ae5285230d2660cad715c21b5cb224c2f82f22b4445d8667968a199c4818b4129c2375459287c12cf2464c66046678cce2cf43dd8c95168a2c4c6608ae9081a28947528ab68ccf1e2cb24417982662c345a18b510caa199c7b34133ad3a04cc61781790f0258ea0bcc7330e6a1c3c0bc88bb070a1de43c0926f26de468c85d88f91dca064a85dc779114642ec5a551a3870a468c522907b117e55129b7c8f9070a4e9c946c1931ccf10447334179917605e285dccdd165938c6492896914a105e6350870f0e9238c43c08179117e2d34749cd73165d29165a582af9ae62cb20bcc7790d421c3c3a48e31070a11fc45288a30e661cd415781930f9a29143b2875d0ec23a4c0bc8b23087231845558cf1082a4a320bcc385088a56943f987a30f4a151c898853d044e092c12085a7073a01cc01e80c702f206ba749c7850f061de4452838516e252a458d8a7b147627cc5b68e93088a40dc87386df2d3529163e68385116e3b9c1e983ff148a42ecb438b52a177571c222968b26de2a5a522cb71088a3daa157c781070a23d43e388b7148a0abc3f9881d16ee492c58e42af91ea1f1c45b864b194e22843d28015060e0abc1284a4587a61de44528b71163629ec4f99677148a27b64f68d3a9c3f1f24b424c2fad3a04cc39987350e1e30bc58093cf255242ec9e785111c3e22a285dcaff117633fc57d8b0f089e0e1485d93f10f82))))) (q (q (q (ReplayFast.packedGroup 6 0x56b49f553718f924dc29b5c8c302261eec45d937127d64dac6789628a6d7230c9f580831dfe505c9b55371a44e29a49b5d477275d0cb64508897065a0d9a909c7fd15b5464e094821a9cff3c740958e7ea23b2da45558b2315f207ac1ee911ca2f32bc45738f2b1c59447624b84ca9ebf2a645528cd51545367654d8b4515a234ae2278bbe97a32cec58c8b6915de2a8456b89c986e25a4a089c113242627244619625109609a4ad58d3711764cea4e4c1132426230cb1289c90f822f4268ec5a70b4a17d43284cd7abc621cc31b858c97a3464c45649c99186484c0898599117622fca3386bd21e638e4818450f967a483c640426995622c1c6c78ae28227484c46180830a1e1f3462a90a9128e584c49982692c12044c4e442699186484c2878c55128e053c3878ee113fa0f4c1348902939342a42208c870aae1a6c07d89c917330eec6e6946884d342a41348933960a2cec58c8aa115ae10e463042698f16584c14086a1117209a4220d4b716262a6c568903f15fd09a684a90a9126609a457d8a2315ca2c74566962f2bc23c541dc902724d203fc13589090882254c11c4269998253e484a90a903d643c43ab862f04d23c548298d1d099e285c8c08bc284d307ac3ab862f21e23304a7c90952152287c5658b0915c6577c6c990270f02125c8c080ff223a09a2499d09521522a5454b8a91141e2a4c5528f150872395479e967323be409c5ef90c1017609ac7af450f91761a8404188c3029e1c3c909850f00a6518c48187c3138639c41e98cd72a02526ca8e8bcf12664dc2287c90305021a1c098964d1946598c6bd87d90a1d2dfe5898a9b07ba2ba24e1c7c30816199a493d63d15f9143e2878afb16262c7c5888b1b17322b32287c9c313c628ac59e8b4115d22b4457f877919023d9c1359449190e143c05d8926938742a44e18b0b16da53bcae58a83148627ec57a8b3115ba1de41ea852f137645e48f1897106462e224e1d0a910964dac4c98b7f159e2b6429786371a56163ca8689c30ead2dfe248884b087251242148b7f235659cc6ce8e8107aa07a4059911d17a12dfe4258af11436274c5bf8ae6a6d7212c4eb8a1f14be2bf45658b0716ff1de45bf5213918622ec481921326d631cc8179498a6d7484c77f88bb1206230c0418c73282e22fc9b552139176240c9d3921328c551660f584390f65515e24d8fc29c7f048420088b31c7e505a9efd3df17a9510e3e988b2a6d74f14a8d936b292e0454a18cafd23722ac2a0bd5910242100405393daa7bf021c61b53cf810a4ca29e2c11515f54ed678094670dae54d29d3c3ff1ce14e4e5bb8ae116f6110c563538f8e761cf400a94429b0b12d46c2536f87aa0f6c55652fdac422b7267ac3d519e949ae5788af30fea2bd291ac24b0f5527265648ae515de272454951999566384c58e44878622121a896c7cd1159444604383cc9a1f00fc02083cc96ff14bc31b8cf71012202c5e3858f045a01245bf8d0e8107230c04150cd8ef24ed285dc6d71a9941de9b98af8a093104c7705021849a4e8280bc8a90ce20df41bd9198a01b2c6c55f8ced16d53fa61be890e8bc32c8c2f08b7a9fc720bc72c4f8580de01b44204ed180da093c5dc4eada40e48241d5824f01d201ca754c7a900561e9271ec2cf2031124e1ba8f6c868b124c1a284ce9c2b18dc70a4e3195f233c459a4e15978621e26eac567294d33fe3dd87ec93db0dc41ea89ed1b15339e38d86550d16159c2b4969521fe3fa4b4c904325ea42c44908b89021304244874cc18db2309e0f38752983f078c3ab49bd90163f0a192cd97101620241a683e10ef21e5c1928c872abe14142998989131a24a402f849b089a13224a3c7cd244d12561ea849523c60eeca75868a8cbf1f0445b42af829e1cd4399851111761c3c1579153062a22ec32f8883ab0e2d2a32fc76529c2195432f90bb1a05197e32a88f91cce197a3b2d4d115f1197e68187790f0a29ec4f98abf201e099c67387b7021a53a2157c14f0e66144432f814f0e6622ec20388f90e6a1a841578b53169628544de835d10ca49442809303246a3ab2157c14f0e661a2438787650ef20aba3b2c6551a0635cc573465f8d12144459e8b25166e1c3c57485630ef2278c5358d031376197c6208bb10d211d3e0e088f9029e1c3c5698ad10e9e1d946b98acf0f82399c2888f8b2c091d960e08ad115a641ec45f90a91f922b6a3a7c14f03821ccc39a870f15b21d3c56e8d3720911d3e5688ad3274e1d3a0e0c14f0e6a1c3c0e08b0115964f3c57f8883128e35cc57e82870e1e2c0457d8b0b109635cc57e87c115c6357454a840d183e1d949118c27009e22945588ca784ce4e8a613d2c72c69251e44188f50f7659e445f95b09107053c57f87330e1e22ec5808b0f27e233fc344c7c7194d070634488831176053c3878c270f0207044a383f51dc233046ea8d731fc533061fa8ee1114653f24a3cc270382053c45287330e6a3c54660894714de279c58a8b53142a30d4925843f24c6439c18a86df1c6210a24a3c70f0f02228c6b988bf128d339e45186930f5a49ea4a3cb2f163a2ddc3e08946984f053c38781c119ce0fd47708c271baa35cc58a8b53169e10fc7418fe29bab2cc459a8b11087e3a0c45f8b2e984f2cdc5a08c271649339e0e08cc119ce2c545a98aeb249628943f98ab90f86) (ReplayFast.packedGroup 6 0x103c027812f2d165a6c62a8441043615c42b6967f00320464656827f05860d9412c4441ad16103c02783591a620b0c11f82750af6046c2b78695227104be207804f01da037c0748145194a539cb4b85a50ada15bc10d812f06b21102652c01d047e481465280152cfe15c46a05697a9ce14e4981807306be5a5ab4dd5d70f8a5852b4ccdfd0d862d7ab4bd693058613dc1e3827ead27024c04783590586021c27b568b881e013c76685a70b4a07e42fa9687a6064d4c039457b84fe024c047857aad072d0c7a28b50acff00fc0979237847e09cc160457b8af6006c097448d868212348594869a46e08b4434877b19b6342496f838b08ae22a44908f51214959de30c86250ee959ce0578195172d597e07783f5192a0eb41d5879f035a1a12b2dc4071e5d596692c8eff25a703bc20692d302b51a3e453837d06f61a3c8c28a84aca70c3c03956498cd204cab22c44f1fb158f647791f6836f01a4a42867d026506d60db81b50775256e31c823712b6268ab1dd60b168558e61ee8aa8830f093c3d240818366061c04054bd90062014490515b901a456a900cf8f297a4802b1ac84f1c5d58c659d8b1315a240fc54d562f9a62087c13f562d82de10ba8bbd17d22ed0c0618082e0ac53093420483a8ac430d2c3fd88749c5f09b48d34a2f807600dc7178a2ea0c71fec831561383d62a62b05cb330a5e2dba5c7cb3b171e2d82b02cb1122422c6ab01cae523722b9a8b9c37922e558065dc95f5849601ca8c2c71d230957a6aa78bc3173e10ec26455e188762e7aaacc34d2ab1577e27c84ff08da4c0c18881a50909571e5478d5d155d56ce6818af6ab63263c2b555ada74a2d02ad5cb3b165635cc5a455a5967635345a455a189fa052c27c559fa2ce13f2ac7c3fd009e0d6aac3c04f24394b2601792c8ab0332145b841cf839e2b7aabbcb771e262deaaabc24b05793a2e2078e8aaaab29545dd9186aa8b2b6c56e8e8315c113a627484ef2445320e5778a9319062b92aa1cafd160e376c5805539849e4052a9ac8a70855547e12d8c4092ab25545c44ecb86be3b2aa8ec36104920b12a8dc2450f490ec607683b0aa131024963539589f64e5427f54f396ea2dbc3fe8b7ca9df07a426554b996f652e458f425585ce0952898d1311a3953ae1f08a8ea9d308140d181a70cfd537685c94d18ef2541aa67c0e10d014ae690f80ed081a4ae42068b81005622caa5ccaa715ea2d9472b8b0a9a67201c69954b5881655b2a53d5070ac6228c67c549f8a863f729a8cafb16162ac45849351161d4c6e98d8a3c9f0b3e14589549dab160812a4cc8f717e14e4e591849715f145e65708e031645348e9c98b7099732b641b88af08e9f1f3420a8d228d1311b427d414f829e0abe10d9178838323d470f414f87fe3612099c08302661cc4461814e8267020c65c88c30266053c0e0874f0e6623e420388bb0d12197c1578e92a8ef3d7c555546996f62b1c57c848116ed500e5b88b7b16462b1ca2e8b76a8032c8c57c8ae1158e4dbc9ecc37117493e1658a8ae5209e2a5a243cf85090d32e60418cb9118604cc0a781c10e9e1c3c69f82af27b14c067959541092e4c029dac309114132e604188c3026607043a7851119720abc45d8e93960e2c2c69b8b0e9973020c09981c10e9e053c39a870f276a014c4e18cb9117e525c9e086551d26540c6ae8e13151d0d561aa9580a76b3e2c20981ff24461f0c77f533583461402934d1650fa622b28bcc3ff182e021c1e54e939d262cfa806c37124d13d7e5538d37154538fe3fb8f289b8b093c1d74cd5a80e40345b646bb810a4cd2041c0831186053c39e873b022622fc35d89cd19aa22eca7091532cc6501c41d96531cca22cc01594691c7e029c258805121de3fec2b785a11af7371428e4cd58226020c35d89cd1186053c39d94768d7722fc46181130d421aec47b88bb1ce63d8c6bd93b528e646f4a0291791ebe55dc66a8b09276e2b029dac113287a1aea6bdc1130d7639cc461907b1a7e500a35dc8bf0d7622ec6bd46bb918622fc0a7870f022622ec35d93b51113104475246bb822622ec45f80831186053c39e873b07f65264053940111124f7c34a88b30d76521428e549987f63a92a3bcee120921f041fd840708224db408a805110962ac45718d1d04ce155c3db5473ac722c3aa35c0d3073951a668c94669373269caa189b8a76b1af4a339375276a46f2a2dc9f7147e29fc5d0541793e628ec53d8ba0a78b2b8457c837115c22be4555935987b2364a888c27f05853aae090840122223f4a1adc35b088309d416141139186053c3878113088222ec9e2941726b21eec45f8ca11d560f4ca2d965aa8c7099c559545b8f7656c4a2d94669d5701443dd95b128ce3aaca2dc7bb2b3e1b5cb015359a8c61f1c77f859928b61034a36858d2bea1b5ca3a95a10a5e076c9ac8678a8c73284a2d458d8b1a2c12a2dd45b296e2dfcade545ba8da516c57d8b1915ca2a5c55983df2cbd516ea3694630dae516cac45463abd22c12a2dc1eb2b41505e089936b08814f1608984411176020c46183f526d622fc9d78f9b2b22316411388b30f8e58029d7c3f51c354dae3e48c028883230c089936b117611045e893eb022a49d49e28ab1236a2b8a5e8c7c9244d11065348bd12a021b5c2205371822a4aa29b5c8c302264dac45f88bb26e2)) (q (ReplayFast.packedGroup 6 0x75487d48e186d622cc1ff922723fa3e8c470854920e6236433f9111255d23861b591fd0cfa392447092349f473e8c89c869b0aae22e4afc53459616321c58352fd83aa4aba89cc0fb06d6489c60188b307fe0f4c8fe88eb11da22f45ccd0a928aa2e645648a9315ca414c571436ba3fa23ac4768fa30f861f34455836b26aa44e40908ff5170e41cc3108eed2d1e45243a18da909760ab41e7513991d623b489c8e490cfa4bf4839513991d623b489c869b25fb03ec45c9497268a4e14a2a92fd16362b649878af0a8ab2b5c58c930f15dd4e169628b1f15ba33d457a52fda5fa33da9a2cacf16222b9c987c49719e94bf697e87f524d6550467a8b1ca27301c481a913886d747f41b5913991b219f21b5d1fd11561f343e1907322720dac9878e4911ca5352987d1fd11da1f344559073024e04a4987869711d619fc0779345226e4deea6a8072a68b17f429f802b117a343c3a191d5012638ea987c5171922010c04991d525d722f425e436b8f9a41cc3e19139024e0dac34b903500de1bfc078867e86d71f0c3e688bb20e644e409491fd115623ac4768fa30e86024c1b588d90cfd0dae093805301e201bc036854f06d6007412b82bb04b622e490ed389292e469a8fed12d115a22c48b287c308160ffc8a2cecd227241ce8398698a27343ec888c09103aa4f2287dd2af025619fc00d86ff0a9d3e8e3e48ed991d222b2766c681269602fc00d8e598d3254a434d4e0d8f9222ca6bac8091ae9138e6d484e31fa5378612780729af720b46f14d118aba15845c546518b4a16a430a8ccb0ca1309e3648c269a172f1443a8ce505e20a0ca784cb1a3fa2d0a652cb3d16ae1b0c5b04c659bfa2d7c5b486c31689165e2cb8efe930f22a4874839f06ee2424226891c8e8b45ac3c388148a3743a41ba911f1029059e388874902ce251c59882a31ae62d02151c401228a3dcc076925711660a8c15a83c91c86146c0ad416782ce10043a48745003200744c391451ee603b41d693851c86240a4c3cb7b0d8e10045a08d4d018e0eac3a7c43722a91d163c5816716f61b1c2008a3d018e03b46a68b4082cf059c7d145eda28a03b447285c1a26e15ee2a2868482cf1974388868702ce2b0c4a3939082cf1dec2e08795194610046e58b7b11da15ec3bd822704620ea40b385d7226d15ee32e87110af517063c587d9280e1ffc400865d0e221dec65188ed02ce15ee7e688bd1615059e58f83f513f62a0c3ec891d12421c444fd8a431506525c9c6825b04c209941e483cd2abe375424480fb1252243c0f181670385146eae1949c89eb342c33a44e98992132c1a09492833701cc6188e58825f2d0c8fe86950ce5046e4038e88822f1f14a844083881e013cb1782c28083045c207804f02ae32c46528e8b018e03b406f81f3023604bc020857b09d2066c28d808300d213d228dc5c109eb48742d28d1d0bea5474039419b822e013c207815701be04bc74581f3008215ec274811b01da031c6528cb10086146c0cd84f50b831f343a244f5822e3a2c027840f02ae037c6588ca501da046c097804103e615ec27480430a36066c00b8a5d03b6487421096150c52092403986471e861d5cb31419b810601a40cd8de1243913a634e856f22710106097811718ca04bc027840f022e055c06f80ed1d16329465884e9010601a4020835f00e618f42e085a90bf6066a020c117009e32c4207815701da020c03480df194a0b0c698821f008209242b685ed00e513a604981171d1607cc207804f0e9e1f3497c8ee709d213d497591108e9f046c08b804f081e055c07680c719621d165b38cad168504be08d804f025e43ec79b41e59a6e2d6a097c1171d1607cc027840f02ae037c65887450af6079402781171d1607cc658812e8af708fc9a28014825f1a6c3a2411b809e103c08b815701be03b4652857b130e11cc74581f3023615b400b8359117604bc9478335195104be08b804f081e055c06f80ed194a15ec4c38e8b03e615b400b83590ade155c658812f010e3d0c706874f261e321c5bc412f822e3a2c027840f02ae037c0768ca50af6261c0f9856d002e29741ac856f08e622f4ad088ed025e093445c8f9b16861a54220d5b3161904be027840f022e055c06f80ed194a110208dc04f081e045c0ab80df01da32942bd898708e632c408d807304924dea08dc5390b4a16843e58d7a822f045c9ae811b194a51542bd803f0ade1a5c09787cd00d2045c9ae8ca528aa046c2bd803f0ade11cc08f8121009e344410d874306b223ccab34d118126185c13f85a11a2214e40394ca5881e03a40fc8ecc828b2de45ce8b74822f013c207812f022e04646a08ca501d2051487d84730af651eca738249056201cc27b8539266e15b476c5455825e43ee3e687cb0f8a09626b4c56d0b41329609787cd00d203ec2078ca51d99045e08b8d4181da1a0490f85fb28a9045e09787cd00d203ec207804f022e488c652c1ff1949045e09787cd0f8a1f2c207811703e63b3407481d304b211cc27b82b126f532966528b66995b1a54b4c8672994b2d748b88b508d2b195c32a8b468af708fc220c47326f504be207804f025e024408f811d03e6585487d8441003a35a2220c12f081e07cc76694e7009e03a4b4b85a50a36024408f921d023a108412480730bee4f1c32290fb01f631547a19682825f) (ReplayFast.packedGroup 6 0x4cc6aa8f70980f005400b8013008600f42a689b7207227143e38c15012e3c742d38a150c521c6c4a38c071365153600b801500261534ada92551366537492c89a6a9bb004c00a80171e3a28542b18a7123e2305404b8d1304ce0f6c5eb5255802a005c0098f1d142a29c48f89255294e42e22a6c013002a005c78e8a1514e247c42a689b324aa5372975c65d0e4a357292ac7c9182a025c53891f11a1e271447a88b7081649848694d0f8e363a5a2a6c78b1a1e23a46be8bd10026005400b854d1e3a305404b8a7123e200f485c91a5236a434a687c7790026005400b8f1d142a158c53891f122ca344c85c454d802a005c0098a1124aa04cc7b8854d135a29c48f887c92172305404b8d0f140a22f451289a49a1f195c687525582663dc400b8015002615344d68a110a5e195c33886c317a627128bcc6c30ce1343e29789b98d9a19c22a6c57d0f76343c86995f70a9a33fc5388017002a004c4dc454d802a005c0098a1102663dc460a8d0f21a61eecafb854d1afa1b34899c6571c43147c338454d8f7623a441687a30a9a17d4038832c9a1f005400b801302663dc43dd8a11182a0e1468786c10d9a2814474882d117a239c720854d0f45343e00a8017002628440998f710cae1eec6878a05105a49543384d0f982a336404b4c15810a005c00a8013007a305485c8a7123e2343c3e387bb136e26b4a688f1d1429343e0428017002a004c01e8c151a1e2f8c8694c158f923052687c8f71ec626cc0098015002e3c7450a90b914e238848f84a71802e00540098a7107f6343a538c21b010a2f548698015002e004c021897d007a25dc0198097226626cc8bc88f520721f944db88ad21721eec4d6823314e222f48448d7c94e3086c0428a70a2f344cc4d98097138a07ac0098015002e086c0428bd521a60f8c8bc8a0525d60f428bcc3d109124d02899c4010d7544761ea9266a0731f1c8994f098c8a3c1271ec64b0b4129a6b6488b08b5f16bc0998b6918ca5a6a2d7d6c70b5e25ae205936b207116be2d78b691e122c8c55581eb15f20f7424b8a8b14062b8453489fd083e240c43787bb1166105c140917919ea09ac13680fb2d9e2ddc87c911d0f02112c22684cf06a225ac4b6893d1c7a2e7ab67c7bb19fe4a9483956cd91822dda2d7c5af2d9710548b296c991661f2448145af96e21de457c8ae116462da45558a69083e5b24135826d11860dc424b8a8b1496280c5af96a511524c3c5df80b71ea2040c225844d129224b4490816d0d8a16bc35856c9a2f22be2b63d467118251b2b62c6810bf619fa784c7491e122d4ab61c1ad0e155b062fa85fb0ee52eaeb178bab16bd5afe0688672a2db103496980ed2d5e055c0ad88ed22d952762068da91fa60724a4e56bd96be31946e156bb80a216a2982c76d0eea069c10051db8c46169a702c6f7221e476c47347458b6e215c3f3451b91f2399a003c65722aa232c33882fb032a179c48e891500be24e44c689b1260a001c06b838d0a361d144544007800e02bc70253058cae19c42f3852f0a42205428d80d7015e02b445487df2609146e33885e720d6146c484460d800e02b49828d530c1a16f2b5cc67f0d02152c38456b783d2062c26856b58e2a1d42a91c84b2a455ace83e8aecad6352148e156afa5a64ae45c0921f2d5b17ec38456ab80da1c22b54c2cb0851578621e95e0ad4b1c545af55d9abb22c72784cf0915555a7658c8aef1542347c5824f0996463c2457c531b947a02fc98d4f09a7363a5a0a3c1471e12022446194249d2f3a5c63a509191d2239c41a8c69106603bc3419091003a153a84ccb131536425c57f504b9e2a5a5c51989eb15da2d5c5398b0315762ca41bc852f0ce23cf412f91812026412c131909898ff2fb493188cb0ea61d647cb84cf0bc637e438a871f0e4224745198c7f15755a6e5558b232d332d7cb4bc1eb22fd2e3e59d8b8f0ce153165a486551675485e3928fc69cbf2b9490b8af88d472ba459b86a3136a2ce234ace5f0d2a2cda78acf1529893cae7958af8ad173cf46bf83bead072d5c5af87fd16b159fe76e8b46ac5f2cd42978b70ac2b192419640f381e606ac47355f98ef6334aad9caed092e2c5a72fc6951cbd547654e8b491ac22c52a4dcb230d9a2c4aa49cf151e7951ee049836691a310fc4685385986a2b8a91ac7390d3147f68398c9101224aba79dc2670ac221343db4cb99196233c2ee818b25ad160e577871515d904f68fe80c70cfe1b04a8040f181e219fc34085fb0a9e006c28b8f3b0256075434b40f1827a1c3c34b8699017e4d2c078851700de153a09ec8e111660f4c20880c723fa04f42c18b23152e2b9458d8b1906e228041cd83991d6e0bdc91a88b308222c444708b2313b6288c53186310ea624740f08cb9094e47ca91ac6c711862c5a65cc8b30822276c51183d3077603ec07f86990d36242431085030ae9160e47088b307a6104445680c7027a240c43780530502160c2278b6915562be40f58371092e0e6c2678227067a0afc12d8d3a8b075a341cc839f06e232e411a8a1b15ce2a4c57781eb1db60c6c24d849912d6360c494413d942e273c52b8ad9159e2b845668a9115ae2b240f58497099611442298143027a1d5c3a990f10b0603fc464891d22d61e4a8feca692152526c89cc399089e111457d50fb8e2a35427d1c69b0d2e))) (q (q (ReplayFast.packedGroup 6 0xd2412d83cd0792390c99b83a90756091c3cf94e70ae63c8434b4349880e029c80594fb0f6e480c2ab8349048e1e7c99080890a3a173c34b85cb0e850d2662c8f2527a50a6685883850f1615f41408eff14ee28dc1338f3b1b12228c452829906860d242778aa1008e0f7c14d918112aa08ea277c407181631bc8b6813318ca2cec5d68c6f080e4a1427783aa8533099c3db8d89114a228c2038c0b16d231bc2be82811dfe429c1ef8aa122da04cc6328b3b17ba089c14c85810ce12f765ee88cea14f099c14e8ba5052e011c25082271542429c5824d79a0160a044378b19069a35e457792c317af0f6c5eb8d889af32c642be82811dfe527463983f5154235e411392730751275632b8f1f0ce237dc06880cb13a9452e47d95a6a24722fc95187f0a1a7135c99650b9a77e2df25c2c54f170a022285bd2ab264942463d287a3049e152c039503981de1be433f4ffb8bf220fa7bec71516753de638a8b2a9ee32d8438a8b569ed747ac4f94f1d895e005a773d5c3010d3b3e5a889b516b93a6e57686c315dd022e47981f724fe13ea044c089011502362018f2f26064dea045c08d0116005a74ac46d095e13f272dc1ff1d1539365a186cd16b938963928b5e9be30bfc1b44dd787e63f4a6bec67d0cfe15146afc0ef00e534761bc887310ea18b474d849d22ea2e22627c5751922006c9a54c1da246444a100d58b0401305e4168c9c982b03b48874c07a43e2e042fd92bc976308b40028a01072e06547be4a158d8e228c46587df0d59284601b80391b9e286a505c40f189d22be0698f1e8b5b18dc70443a191d60e8445d8aed11722bcc45687c70b5a2ba437b910f11620e8c84845ad95ce0e8457887791bba2bac5058c00874323ac2d687bb105a3b443d288af1c8e0e8447345ada2de003447588bd15c62bd44258f150f821f0c57385ad142a2b243d78c970aae2bac5088ca315d2443c34b869b01ce1ce40954a1191d615f445687bb142228563c08f7894232bd46f88a0b91d622c41e988ad15ce282c57887bb0f862bd4557884b117a2b8c5088ac9080e328c5728a931ab631dc8588f7913a6296c726843d08761fe49984a1191d622f457188ad0f861eec0c94a0b95ce15742ab88eb116222b43c58a0b117a1f245718aaf142223ac45888b915e622b43e48aaf07a6296c50d840719462b9454980470d2e1a6c39c812b01522f1c686905715192846564966d146a357a505cae715e214bc3bc88b924d61e4a502cae51cbe3c5426449c591f222da3b3c7c11dc2152481791ff0b521d9c84349b795820ffc57949b3870a10e41cb89ad2d3e554a146cb17051a2aea4d6cf6b1679081e10381ae934f101c60545fd8bfa19f24bbc093097d15362978a98855f0fd41d5421b9e6e34720a3d25d1385025e650949d0a56048415685970d39021659687f5165d010e74a8b3c807b22941ba8377121e29f4712892c8067307408a401f9c8e239a00bc013216d00561b287cb1cb5004e00b8015002600f44d68033138a0abc50288eb0436021486993df23e2051c00f884b1b1e25f44d3403d8066271400a801700260abc50288eb12ee025c10d808521a64f7c8f8854d142a00f445d8f710e4a3a5c4d9840d02ae197c0768043136d0abe4bb80970436021486993df23e2125c00a8013002e051c00f88c7055e42e44d2c3db1096266e1338dd6855f02148698977028e005c00a8013007a102c9e787c31ff502162a68a1512ee025c01989c5002e0054009803d0436266c4758d7d010a0abc8f88371223a31d406389b3082a055a042c033138a266c4758d7d12ee025c00a8013002e051c00f821b010a42e41a683e1236a282c1e88489235d266e4bb8097002a004c00b8147043602144cd90b91422282c1f0801f069a41744d283d1091246bc8a84a11933625dc04b90b907c20dc44bb8097092e2e9485c499b8a9a285400a8013002e051c15791f1133626cc7739685136e1f0c83e914b22a5266e4bb8097092e15340328a1492fb102c45849778066271447c854d142a25dc7c588b713660f4c20883fb080e42e48f890d3020e3b3a4bbc54d142a00cc4e280150026005c0a3801f10964ba420883fb082642e48f889b312ee529c4db4977802e005400987c11b1e26b2021c54d142a00540098017142204cc32a828f1ee100ce00a8013002e051c00f884b180e26dc3a480330a9a28540a38015002e004c021803d1146195432e8a11133634743e089ad22a63654b4740338a9a28546ea871b180e26dc00a8013002e051c00f897d12ee00cc10d808520c21a3478e87b11762282c5ea90d3182a26b47d890e92d2a3d9c45489a5016a305c1e883cd121242e425583d3080224741198097130e033c4d94c158e92051c00a80170026010c01e8c149e3b26dc3a48147002a005c0098043007a1de4ada8c158f823472603c54d142a00540098017028e548c00f4a718d861d622a6c0152881051e00b801500263c7400a80170026010c01e854d136e40e44e287c7182a025c53891f1142a49542d28c07133653a49b888bf028d4dc600b8015002600f410d867b02a6343c4d94c07802e005400992550a9a26dc3e3803d008616942a49039138a169c3148a15180e29c48f88cdf1b5626cc50291a5117a4dc292aca15002a005c0098a11008600f42a689b7207227143e385a70c52) (ReplayFast.packedGroup 6 0x22ec7f38ff711d23dcc71a83e501e659d44538b13117a26cc57f40f391763f9c47486951ee638d476c87c91fee59d4b6d88a707f6029c07996c907ca2fac66788bb1fce2ce45158a6b1db21f247fb96752db608cc1f287c72dda229c451886f118e365c3cb8397073614b417d80cf117a2bfc45388a3102e24847a882610439333e4538cce9efb3df459c56ed9652195c59256db96ae195c59e4ff79576195c55b4e359536195c54f40f3a41a222c0798e349fcf23a4b6d8be911d25b6c7b98ed90f8e5bb46398ecd20e6049c0948ff71c0b1bdc8878e0525363f9a7fbd6db11d259d476c87c918e622f445883d3114e228c08a8acb160e411c7fb56ed91d25b6c63996ecaddf33ac5a656ed917a22ec76c87c92cea5b6432e8b5715762b545818a35162d5b8e0828a7cadb75b6cb7196eb91d2328c7ff56e391d23b643e396750f9222f4b6d88bb2dc65b9445c88b107a63e8c2ab96eb18022bcab75cf15114e2e94b74cc0115813e8e34b869b1f460754b73d2af0d015b9658a8aeb1572289458056db91763b643e387c911d25b6cb7196e518de2b4ab72c8e91ec63b643e396751c3a4512b71c8a30cba2ca455d950715d95b6e4748f63117222ec76c87c72cea0e148a296db2dc32bac32e8aecadb722ec76c87c70f925b6cb6ecab91c262d32b6dc65d16522aeca538a9eadaf2ad466e8ab89fff3b643e496752dae2afc5788e131ffd5b5e76c87c92db65b5c5598ae504ce0f5ca4988bd15f55b5eb6d8ed90f925b5c45e96dcadaf3b643e4901d2dae0dc476c87c9092e33d45d280fb11722b04b6fd1150d355b6e76c87c9155a2b245668a25117a2b2ab6bced90f8e1f2445e8599117a3b643e496752dae56a655f95a9160d5b5e45e8ed90f925b5c45e8ed90f925b6cb6ecae515922abc51a8ae2adb73b643e488bb0ac61de46898abb155a19748f256d996965b5e5808ad3162a28d455c56d1965a2b3c57e8ab5146a2c42825d6d1167940fe78a8b0116922a74569903f16293a16b6a8e85160e5b5c5784e85adaa3a148258a929d0b5b5c74296d8a0972b9457786c320955b66b6b917916095b5e32b837927f95b5655d8a9f16064edc57656d39ea22482b68cad116262adc51a8afea2f3195c8bc509996262cec57f843921315b2656a865715a15b1e7df8b1693c32b2c57f8b071562278457e54d1a9a22bf2b5ec091011e21b2b4fca97159a59b4589569b962e1244581568595822ad49d88ab8818b0314044403f824600fa7aecf5d16ad361e5648af11b0e2abab3ac7bb1db1598656b96139ac22b32af4c7f51ab556d6567912115a156ae0ff88fb0a013f8e3de8fe2908717fc1878ec3107a210aad3c3cb18a2071c1a4554d822a2ac2a95c8cf0d5e10dc0ae843489db226c2768896a6172b043fe8abe85ff13dca95806d05fe10d44618e33261604640c0552ba61a0f22940d2811c8d4d8e00c8278a50311d494051dd91ce1354aa450b386ba4d8a1cacbc7072a19d26aac1ff0eed15362a68a9a9a2f42f48ee8bd4852b1bdc68b4263892242ca025c3db09160d346aa96750c5e18d4af489191712012c1318294a9bb0f7c5d2544188e64f7e47988e6a217181488553cf8e362b4a9dfc8eb2d094dee3888d728437086c34b5371974a2aea9acc7370ae903ce1d380f2a697584c58853378f46150403953358f86353a995cd61163d222e2398c6911164cd41d540bfa656006c05f952b297d007e127801ea66303a41f983aa81c7038c04448399072061a992cab715d2483c9d1532191da3b9298fcb13153604cc59c8b3b2b5a07ac38a8756a5d337841d44fa1903a3e8295ec4fb0a020cac1b4419b8f82066a951c9c10fe1410645988b10f8e240a06dc141028602ac06d486590c6219400b49d993b20e6c500839f06ee11348a74c8f924241048a7498787c208cc3bc8d970f2e27641cd85e70a52229c4c3409788023f4c2958c8f012d49fe4758f72909b2134aa68872a4e72a9c57a92eb169d495646786cd16b639bc5ab4977812225da927cad5245a2b428f8cb91162d149e4858527173d47ae0eb8016a2eb0fdc63e51538bf61a028a8c0eb035a19fa4c9c4131165257e048809309790e2e3bc85290a6200a432b8c811096321c454917b042a354c35689930172182c4878965133216f43fa953f176a33445de426f842a1de436586cf1a1624848a7895f0f2e53c41c5826e9a175a544058d0a84df0854a788371070e59841374b9b85021de432b88a9181245ec2978bc70f26202c4048e23041e1b0c3678a7729e2248464383770aba243a0ddc6570a5e0a04437878b11d6280c5458a4b1556212c3bc88a90f261e5cac0820f101620242ae81bb0d9e35d45cd94f0837714bc3c581bb25221e5c33b8227018e493a853cb31166a34dc5964fbb96b65af45ab438f9cca014a0ddc8a9178e0e3c33b41118cae338450789c70d0e399497c83d32ba20dc49878d3b1152085c35686af0a2606ec0598fbb0221402e5988f3b9c462db2792c0d30cf1385e5a48d5d154135e656e8a9115ae2b346f38ace995b42dc33f907f01cb03940444bdd86e24d625d6c7211c2d255669b938b1881173e34a95ab195a53f22e5d479075628f412184828b032cec59c95ad1b5513be1fa89e5011e074c98f4349ab16080a14cc57d05023bfc8058d79080e31bc14c8aef09c6)) (q (ReplayFast.packedGroup 6 0x230c89c53a391764cfa9b1c90311594d5e85393432a462db29a1d4971bb54cce45d9663280e3e6c999533f915a4cf6459841112054cce5b888bb0cd21a845bd90f916ee3404426957710e618dcaaa532595420f645774b9997322a4c56483e315c94c7e24b8acca61f530c57751678a0213e40e49166a5bb2bd49878adc9707102c5c1447d83520c341d3847c983703cc60d8ac2a5430cd413e51459c722d6284cc749022a4db457e90fb1605412e0798b6524fe2bd2822c86f1a76064c1338ab0a07b2b345569055092e266a7ffc3710766407424b94010772113c9078267119e1b3455d4fe79bfa336276ccc6515222b5456b87152cc13a169b484e72d864cf273fcc2f164538d65668add28ba2b62704c80f22c138167028a9729d62a42702ce0507ca0f8c5594e05959a0f9c5564d798aea1854048930498b72aac6708b44976f2c4c5cecce1152d249e4938b6294e32c8c5558af915c22da4af58b0e94832c4c54b93431599131e54f8b3915aa2bb42638aba93672b74ada8ad8924f249c59f488b96c62b5c9b98aee902f4cfc3b842a197be2cfa088c7c3244e0a8440b88b90221205e00e801b1cca15bc1ff86970d36075473f411191c203cc99087c3244e003498f80f311c21f0c0069227264204cc1508a450a0626cc0888e350cae5bb45ad89eb146629cc58b8b550c6e379c36a86d9108e195c3c08c5b2c422e742b0891d132e3d3c1098cf282231f0c91388e1001a4c840798133148a26cc40b8a411116044454f4a4195aa1b0c6bc488b9f7e034c5ad8b290cea211c31b851f0f461fcc43948178f8600349139321148a2a8458c8ad701a60f8c33a851f0f4e089c56b8d93117a55ea150c2a124ba22f453842a18f8623849ab8e0526420a843e1922700a649741c788e1001a108411388bd102e2902150c88b11c21f0c1508bb69c0b222c12d80f30f8600345b288b929f5222e47093210f86489c00688bd1c0a0e3c44590a91265381691380f307fe399402982c326520cac87792a10111222e45e88e102661f0c913838f1482222c5768a931f7e2b22445c7c3244e4c841c78b99117a290447080f3026629c44458227176d2e66822966b1599222e4458a972d8e2b32445c88b16b62a9c474cfbf15b9222e85488e91b26222c567481781e604cc78a8817279929c61c78a4126421f0c913800d117223840998e6507a62e644d980fb2dbd0e3e3e192271386102c1c74a418f86489c470932116fe003484c8ad08223238407986c31f7e2a5c55387151aa2044454c49b396c6249e5528b591f7e2b6a474ca931522585c54a488b8c6e42a40f58d9314e22b5240bc9270c6e382454f8ad517ba2bb21d0cb0315fe2a547df8aca850716dc96e40f3874223a45f483a111d231cc45e88e9074203cc7b988171db21f1c3e49675209622c476683d30a3e41cc0938129117238144458f9b0505222e56c8b0715462c6ca2c8b60850755343cb944f04662a445668adb15ae33ac141826281e722f407988bb111626cc581828f160126ce45d8ed90f9259d452089b316ae2aec58b8a3515a926ceb3a8ed90f9203cc44589b3148323a463983a091170e8440b8ed90f8e1f24b3a88e9164a3dccb6883f5148222e468b941d165d0e8644596eb0741222e1d088e91ec50e8644588bd01e622ec76c87c70f9259d47f388b9207a3a1457383a115e6160c66e8c012dca155c7d14e85911640f476c88bd0f8e1f242cc88bd1db259d445c80f30f923ffc742503d91d231ba742cf9b1d0a3e6c81e85631a062c0281ecf9b1a253ffe76c96751fce22e47cd87c70f923e8c2ab8d132dd13f9e45e881701e659d459e8ae915fe3c1e3bc8d02911722f44458779215203cc4544ccfaa0e2b4a445c8171db21f1c3e49675157e2cb459e8af115464514a538b4a902f205c66780f32cea22f445c90a927f9205e76c881701e623a420384731116590c4734ccf902e23a45f44ca787960f249b18f0694571bec60948179db21f243e38817156a2c445158a9907ce59d447488bd15fa5494b688c731a7a2b9a515ced90f8e205cb3a87c911d222f465196d093c331641138bf4902f19a440b89e10a5e3b643e496751456329c1fa8c59044e22e4a064ca79456205c4f088bd01e63b643e488e91e2a1de465383a1117222c41e98ccf151e34f454a4ccf999e3a166818ab0999f4edc8794ca7945622f476c87c9194e2acc572963715f5329e45e88bb14563b643e387c92cea3bec45c8e849457205c4748ca293c322f476c87c92cea56a44748c72902f19a476c87c70f9259d44748fff1ee628ac56c8abf16362a8c1f088bd102e2782515ced901e61f244748fff1ee614bc5158aad226a2a3a515c66911d23ffc7b9969f14562a44079903d142e295c45c8adb1a1a0f9c023852f0cea415c0339332945759b451a88bd152926ce14796d8902f0dcc1f189b28a5b099c69d421d86e2329a079c8bb1db21f244538fe71fee03cc10e865715da099c296942b27462c5a296c21d0cae03cc76c88bb0f9222f4b6a421d81e63b6445d8fe72cea5b6c3e4852d162608741139553080e11cc1d4452d914e4c9210ecfe71db21f2445d80f3241e2ba43e396ed1fee23a47b18e3507be011c14d40f391763f9c47480f318e65b22079c8bb1fce3b643e396ed2cea5b6c3e48ff7114608cc5e38ed90f92) (q (ReplayFast.packedGroup 6 0x99c20a8ac2a1bb165c86e4f659fc2031c88e88bb16f5165e5c18add02ce2bd42e58b1f07aa2e141b88119150627ec8d292dd16ca3d945a7865d0b2e2b0c9df89ed16f54b768d28b8315ba059c57a85cb163e0f545c28119244e2b0c1338b311b9e374c07d9073169d46962e58b851706059c08c8b1f15ea2b741ea83711eca2d3c32e859715861f0c6ff8b6c9ecb41cc07d92dc8b97059c5c184131166172c3e18f64a29341f45a74b85970a2e0c0b38f65a6da23047804b8597062b7433e925916da1de4360816715ea0dc45c28b7b11c25a3c5a78f9116b52e165c18add0b96336458f4b8381da1a0408c816712aa2e145c14c7ba5a601ca5c1c0ed081a495c8a18b830492022429f915100e52e1600c801b299e559490f824d0bf62e124aac0ed081a3bfc9698b8106d646942a591432caa0eb21b5cdb91945059e4aa816717022b720b3c95518f62d3c7768f7322a63fd420088b30232059c8a489031b520dac77f416792aa31ec5a78f7322a6048420088b30766302c63e816716161f0c09c4c7b870a10044598c7b0b961f0c7b2936c98f704645988563070a255420088b31ee62c7ca06927f18022dcc63d88c10f864db2a06c68712064e64b478b5b0cba4e424aac4011166255408c930d169e52145ad865d0e4a4e429a1c0ed28f1255608c930d169e0ecc59889552096374c86e495596da04649868b4f16624d0c08c840111662dec5b6930d169e23044aa530d824241ca4aac9550e1e1c94ad449559662158c8ce865d0d2627c44aa4c7b96f619f43608c3518f5454e9a38ff48b972db408c942b16f6264c3e985cb00da03ac0fc867f0d821bcc95581ad16b62d94ad18add218e4fc47fcccdb2819172e08c87d30826172c076968722a6487a2e5cb7b023216545b285cb1ff2467645f8b5a9ff316545b28add218e31ea2e5cb7b2986501c7448b5a82cf2bd42888b651ee604643e9841302ce2d3c09084e3055a0f320b3cb7b26ae22fc4608b5b218e2c2a08cc1190826059c5ad81331dc24ae42e58af50a224be460588c327e9172e08c816716b604cc2098ee116da4ae456e85cb17630dc43bc83d71ff1172e4a38ac282cf04647b1811902ce41245b64167823223b45bd85cb0262059c57a83711506290c4fd8779128e2b0c1eb8233072e115422b88a9127646745d896d28b9704642098add0082059c57a8ee118162db45bd87791e02172c63dc8c127e1172e681865726ba2d0213dc21f04f5059e08c841319e22db42e58add1ee6251c2888b6502ce2d3c090852b1fa6279426c8c7a8b9733c497c83850232104c6058b7b0b964fcc7b2c4ab0792096c460938c8b970464678838525f2172c5a7841318162dec5b688f903fe3d949f884ab05fe0f2427f845f26194fde0b48ba08b97104c605812118fa4fda08cc9471586046457a8267163e4b142e591e320da2b722e5c11915862bd42e58b6d1b1e2304a4b555187b60dc4aa841198b962b0c08c8cf12b0a2b745b68233163e0f84227912511823bdaadac6af0d5a06242838b96ab0b04642e5840119e22db46e5940d91822dca2e5d6251616064c56e840d192a172c5ad95850265172e08c88c719e22c2c0c98add192a103458f8c350d821b345a080ed0b961a142cd92d282332c7c5bd940d169e251c561811915ba328c45e88eb1616025c57a837907b6165aad4c00316b504665bd95a911d650345a7894715862c7c1f083852b6a0dc457a8121080233c408c8205079a4f6c5b6825b008a08cc14d55b596f656a4475940d169e251c5618b1f07c2165c678820516da2d043bc82331275165e57a92c5174908160908401170e08142cb88b2ab532dec4a38f7329d550365bd9577281a2b72abbc68720da22f46518b6d161623ac3bc8b650bda04ccae0816716b550361c2940d25f222f49b64119803204644f254eb917a5892a06caf506e250345b687791f224372a06cb1f24b233c45618af5258a46c29f6c0eb0d094e3e23d83aa840b0f2c0ac81572b8603ac1024db9881a487c8b6876b1b714d3e22783969f9f336419f911c977b2ef44a38b4102662d6c361925920152ef65a08aa702663efc5ad498991c24cfa38bc989131a24f4494890900be2ef438b8efd8cca3f32269c1331166521433e86c1117622c4b5887bb12063b84752940d1dfa230c00193ed271e3b34258934f04b6134c9c34efd8e1a1eec09994850cfa4b5417486c1098622eca758b7314fe27dc5bb8ac11f9e2bcc5978adb2a460f5c1338371169a233c1dc88cb1d9a115c25484a7101a04c4a2d89150e3e254477e54eb8d821eeca7555558e1e55364618002a9d722eca338dc91e01503609988b3290a19f496a88bb116250343dd890308de093c1d454c3a6661f4aa06c1332d62345c47a87d2a79b03b48ab4e1991764ccc7398e19082a102c1ff85af220e0f4c42a95d92a824d0458e4e199c1a4cca68bc0212665048eafe88bb1ea643e499987c91f36215442f88610246441c9e692271549048eafe856310aa4ccc3e48f9b0266102c95c8053154a39cc58e8d0f15e60d6c3da825b1a2e2f5485e81231c314f362b1871b1d7a44146948691020a516a9bccb2f192e2d32999c133117620ec9bc802b1176470ca039333274719f436088caa6f322ec09988b307a6102c20883ff25221d941b893a31fc2470c063851f26f2) (ReplayFast.packedGroup 6 0xd3426189d7143e4bd4af18879184e4bb440594569d27302c74948d58cd204cc46a8b028367275c32b86c30ce6233c0ca86711196179c52f82fb123a251435780ad02da06cc3a956378cae1b0c33888d515fa14bc58387bb19422f8c54a8cc59ac22bea46ac74901e61f1c46a8b07161e195c58286c724a523560798b0f0cae2c1436386711e3e19a44eb8a5f198a3d2c2948afb19b6498c46a891d128a265c32b86af0d5a18340b6807d0b79585e38a92bf1609331657f81331606130c3668657070a275c52f88cf1196204496b81950ce5207e1b2864b0f960054450881f105a20d46348cc5229607f4312901f09fa0ce400b523f8e4248fa003c0071e3d57f61bb80cd073557ae45188a7127550968a39090a78f31ac39886e7278e5092adac0eb18621e8c2a585432b6a01caaecc7a52122093c077867f0e024b5446255c183ee1dca24ec379121e242c496849d2d5156ee88786f701d641fc61890b72b6b546c070417182e20312ad4c64f0c2a568e39b86969cf3155c73c558585aa10d2ab2c6f525561d743af8354a9872da431b8b7a9a170094ada44e987ce13a202ec05d1a15380669b8e00909b1de44265493804a59ca66ac8c719a924ce1d994928e8b55ec4994181a98601a20bec7810e89039e37b963c8113039c044417782ee02220b8c1710111049e093808881bb037404440e181c2022206fc0df011103de0be80888183030404440a98152022200dc01b01ed03d600d81808033006407a54eb80320602095c019025504b600c812ca99f2dec5638b2318ee2cd2a39ca9b153e4554555540d95761b3455b51f1a9362c5a803c6c32cc9205e37c867f0346205a7b2ce33002d311607586f918892a067448ad68b3306943e18599228e20747b28a81244e3b3492e907313121be433f91fd255e1ce434b4a81834a49640d28f650b3222fc8a38827104a20743f991f1299e1be433f925d018e23045cc9273215244e454090070cba2b4a8f8c1a51eca22fc412881d0fe649cc8f88e8921b947c65aa91a5965641f45a450dd96b62ca4a918b46a00f401c5698b911629401e9cc872523e22b527b2c7c3254906960d2881d104a1fcc7b28fab0bc13da656a819316053d9646081a50b321fcca0641a5a28e069443383fb1dda1e6c4594867904a166440e88671d0b2304a2f4867834a22fc2cc8829228e209c40e87f310ce2d04a3e8b39156e212c6ad8e8916262cec1fd88f903fa11b495e4867903a069441288bf0fe64374916886694430464553486796b62aec4258d5b0a222c5a1b4ca991542469480341a59eca0694a3c88250b32451c413881d0fe60da443388f911961b047f84369834a20942cc836910cf2b8457c8f69158d0da640e81a5117e16643f9836915ae2bbc7b48abc86d33a245ad8dbb1651069641288bf0b3220745108f65034a2304a7541a5834a30a4a3c41a590ce3d9451094790b3222fc4149147104e209440e87f311821224ab281a529d607f43e783690126193c3bb86c1119651ca0d2d565086e5b0c0d2958509fe3a1463288cf28e53a1674287770c2e1dc2ac2c33d22c24db2433c81d1eca288424494790b3222fc4149147104e20943f9811903f2104c43395652bbe0cf48b0556591f253ae632811521322c12433c41308da13dc1b48327086a219c9424f65944251e42cc87c1104a20743f988ad11f204544608f65160928869cd9479104a22fc2cc9147104e20743f994cf11822884a5954cf91f21be47f8c1fd1fe152e6a0094b9159a2acc5728f6986e23da2a5cd4b915ba2b0c8d88af4a97352e48b18aaea9734dbc5c8903c9fff2724a5c9401299e3ffc5648aaf203a59127ffd4cf26de3ffc81e54cf962e526c46554b9a9724e4a98fd31f159152e6ad994b7245a2c4aa5bc84b092e356c55749c996f6046456e8aa715ea2c7c4e48b40a8f320942cc87f3118251b4a06d3e511994f6e58b865716254efe5b48b2303d62aaa540cad515022c0a9cdc7c125494e66a81868d19ba041c54c4efb8df232b270bcefb152e2acc1ef8ae499af385c5774bbd848e089215bcb45056e2bfa2ccc8c1228e2ef4b2d8bbd228e209440e965f0fe640e44819335205e5964a5c884b19ae166296ecabd0e2a2aea8d2caa10e2a2a7a5dec825117e20743f98a45177a480c8d2527396a62d7c83e8b34a34b29145de88b2a29310dc4664bbd87a6101c1fa946d11962ef43669148977b483c5de514996b62aec8b18b1682cf14040b384faa1bb3194465504ba4e62d6a7b2cf6528bd3ef608a8ae29ecb3464a3e4eeb9dd647540444f3ba7363eac5a98b351f7a325a6cacafd160a548c5804c1ba40a038c1d54bbd95fe52dcadd4b858482537a5c1c1ff0edd0c2e2ff84fb09f2069c18580728b2f1d249cc416786564c6208cc16702662d6c5a0811916622e0c2cb8af520961b0c5c2925d1e752e165c1859715ea1004605816702662d6c08c8b3124fe029c8a445979706059c0998b5b1682046459883b3170a23b447592c516ca45e4297859716da2b741c794ea970b2e0c8b288b918352e0e0b3813316b62d045bd86cd0cae04c45418a4313f62e0a053c12108023bfc053949d27b52e0e00386728b2f0dc45de8f691585059e5c2859716b6059ca428b6d0ef236520b3c16715ea2e0c56e85cb163e165c5ad8f65258a437448191e3116e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x10449f2825f082a2a5443ecafb15c63c545df468f84be197c20590a9082a2a542088afb18ea2b8a32fcea500b9097e92e805c83c71a444f88c5e821b0f8c5c893411bf212645d04109a0e61a0202ec05d15c6078c5808109021a2c1447a825f0f9239cc0e088b715f62a5420592611595097e084810d160a23d402e8ae303c603cc5878ab104ce197c3e3825f116e2bec78a91b507a62b2c206968a8cbf2c1c02e8ae303c65344580425f91ea1f1c45b83d315c6099cb538c231afe373c565410d80ba078c583810910fa2bf45cd8ab115c6099c58089d714be4bd434796a715f6197c12f810d02162a14620468f84ce2c044eb8a5f152a35fc1ef868f07792e6e5718b011ce6251c57d8d0f152921f60f18b010e3601745718b070ef2275c52f856313761a442ad95f080bb078c5808b0702121de44eb8a5f00ba144447b8e731ec627345828ab1152a2bf438d80470ac626ec69380b78d161a4462080b72dc5017608480f3173623d474981e3160204245cd88f5160a03cc02e8b030cba2f841fa904123222bf202ec281021201740f18b9b11ea03cc5878cc525720fd464a887d1e1638ec6534cc595f62c1c1408acb289e4f941f091f91b320e7a5cdc0f315f62c3c58389d714be287c6398f730fca22b4565944f152a1f1c8448afc83c704240798b0f160e275c52f8a1f03c62c0c5cd943d15f6331447a92bf18e63dcc3f28afd1596513c8448a949d272ac4733c3ff14d133165878b050d8e1c5457d8be1012e358454a4be1961e2c143639500973704240798b0f00ba04f45cd8ab0827b03cc5e8936b1ce61f245cc8bd302792e6e5718267160e2e6c07d869b0aae31025cdc10915c6099c32f88f718de22c485483d30779197e571826715f63c541ed83be86d7155c34d81ed81f60efa0f1c05d160e04240798b0f0ef222fc58487fd2ac244a2084d3f1161e042445d8b0282134fc45878109160a23ac45688b111722c2c02e836b11c21f349f74109a7e22c3c585884b160e042447688b916121fd467b8afd17d2399c87941098e2a2c2c42593f1161e01745838afb02122a54a2b88e11602550c74b92f915c504265838b0b27e22c3c38a884b03c61b2457d93450aae3ec44eb8a5f143e2e6c55882692bc60d3497a90b1170e202c43c8b011f8624848b88dd50211078e57d884b1f62275c52f8a1f0ea61d440f581e903c618bc54a8bc3173621d4558880b25ea3f0a02ecaff02662c0c0f68a950cbe2c143618715198a04cc581865f160a2bfc361805d15c6195c58383fb17c2356457e4be1960e27648338b0a93b31c543618657071619c232fc05d15c6144402e8ae302662c0c57f865f13b24fc458788eb2876003232fc65f13b303cc47a8b0f18e61b34a80465f96164fc458792f9295622e4b11405d82662c0c0f68b0715fe2a5432f86570ef2275c52f8a1f13b20174079916f161e2bec36688cb24c636f440890171241017654a8aff0cae2c1c3bc89d714be287c585884b1d262bec85188a923763204740826f0ce619c4068805d229d27661d986570ef246224decce11595197e582877913ae287c38a86c30cae405c8dd89491aa6330491f816c83db04cc57f8b030cae2c1c3bc81ed0cbe26f458286c32652362c5588acb214632847118b0b0f8e2bf24dec7792c8a2ac48518b0b11ea328c6c58aca8cbf197c0f68ae3080226f458793f11ee6468c5e888f5014d26f657d80f3173649fc053809713b22b2a32fc13315fe07b457d8b03160e275c50f8b010e4a377457e865f15c6100497c91a315622c2c9f8884b069a2c3c93f8b0525ea578c43c900723be26f232fcb0715fe04cc5818ddd15fa07b432b87790766362c565840d0cbe2c3c0798b9b288a55da32fcb0713ae297c9f88e010f8e59a4582436b9612211c5838ab12c46363c1fa8ae283db104c6058b0f27c24fc20d9c413036606d63dd8be083672c2c0da8aff02662c0c36184130e2a354457e865f11da06cc58741b59616104c09884c313ae297cb2a8ee115622bf477f8d950c6e50ac1b58b0f1596596458187150d8e3a243aa88cf101a203c0ed8191173e36a44a78ae3215207b41eb81b4acb322fc2694d958e923652b2ac4131ce63a949f8942b161d4ca620a8e0d226359545cdd645160a59645818b9b02222c046e9894715f92e6eb2c8b032c8a03cc585884b160e4d14640855704b644c44a388e115fa2e6c57f5131ac8a1054aa1804f0f9a1694898809326515916b228b0f2cc323ac8b2564583825912b2cc41502664264565965915f622ec5878a6903823f849f880c724ba44745715659917639ccb2acb0f2c8b49649f85099a57204ca3d6c8a50f5a0ef22bfc13324ba2b2c57f8b030cae03cc2bf8b050d86338484c8cf1152915fe5588acb15fe03cc58588eb1ee622e454a8b090afe2bf4b21c7c1001915fe1a6884b17b221e42bf8da497b3034c5ec53778986411c58288eb0dee3dcc45888ad205e19f4887879b0a96239c0d493772a2f193c04886172a2d411e5858ab1069a212c43c94310c521f0467885492d7541161b8852c93b32c2c1c289d9128e2c1c5588cf107c22b8c647d0a92089276657f81310afa2c2c3bc878b13ae297c50f9695128e2ac482383e121fe57f43cb8c8f01aa2762af5c22d2bd643a2b1ec1ff07f213fa749c4071d25515e585884b1562) (ReplayFast.packedGroup 6 0x527464b8b4a93fb4c2c4eb83d3280e1ff458e83db07c253cc7958a0b23463bfc59789fd167e2a560768f7325a623d48ab49fd8ffa501c33481332d06328c47a949d1bba2d324ebc9fd261627141f3943513ae3caca79943d280d282e9098ad893fb275c7959407158e2aac1f283e715c22c8ca7988f718e5275e4eb8ac707be2aaa4ebd30b07be271655287fd154526fe47d930309f613e40fe836300e526f622e8c2b07de12ac63e83c9039a10d41978223060224c20e6c9bd039a53aa4dec0c3039a03d246ac361250522360ff88fb141521f61fd89c490a7089c83a46bb8f4a424412782471df515fe1fa83c917aa074c94f43a183a604b212fcd6f0f3107b68b7867d2072444c2fa95a883671c8460f410d8c6e2f0c70a887b10a624a46ba405d80ba043457f8133160607b43e081b30d9a1b0c587800d160906ce0868133160606cc54a83a115f6097cb4b8b0484bf0e8457d81b3152a097c02e81ed0f82212c2bf8c9515c63c541ee899b18062ac22bfc3a115f601740f687c11596003443e43a180ba07b481181b3021a04cc582857f080e0e822bfc05d1dc207b20d9c05d03da1f042bf8f8b03662c122bfc1ed04be21bc02e8afb226215fc8368aca8aff2ac40f6805d19e20874571425f821a04cc5818aff13ae297c50f8b0b01e62c3c366825f0262001a12fc10d02662c0c57f80f3161e1b340f696170cae2a5412f8b0519c22354565425fa57e07b60f6825f15f604340998b0315fe017435d86cd0d862c3c58294ab0afd1aee35d8b0b03da097c57d8afd021a04cc5818aff111a2c149bd8b01137a44c405349bd9bce2a52446c1ed021a04cc5818aff111a0fd44de843722aa26fc58749bd83da22341fa86bb1616097c57d8afd021a04cc581805d1a6a408411382471562279463b8a95024241f4580488d83da097c57d810d00ba2b2c2bf887d99b22c3a35dc05d0f761aec5e98b048d7704340998b0315fe1aec38a96368d77043457f8133160603cc58786cd04be54020f6c25f021a2bfc0998b030d762c14361887d03da2c2c079963e83db1aec58281ed15f921f635d8b0515fa043457f813316061c542d6963716151aee571825f15f61aecb228ab107b6017436d8b0b10fa323c565487d84be2bec35d96451562017436d8b0b069a2b8c1ed826715fa043457f89d714be287c65188eb161e212c69d8e090f6e0df41bd926322b624742ae89088d772b8c12f8afb15fa017454a805307ba1b6c58586bb13862ac40238d668d77017454a8acb13fa23ac43e93e5161d097e02e825f16161eec614805d04be2c2c086813316062bfc0798b0f0d9a195c58281b3152a34fc4de425f95fa097c5808563021a2bfc09992171605097e57e810d15fe04cc581865700ba07b458288f922de3b947b18acb17d22ac454a83e501a642a40239691027e2f7c11380fb16121a6c34c886720221ea20f6c10d15fe04cc2d68b02821b01740f6810d0a220fec83d8b051dc22c2c5cd8afc821b01746628599021a1f04646410d80ba07b408686db16162bec12f8ab1198a166457e86bb160222346118ea920fa2c0a611c2270f3e177c63b8a94911b1aec5808afd04be2ac457d8d7f15960f840868c2311d62c3c9f2805d198a166436d8b0b10961ea41139119192d1aee611810d03da1aec98691528d772bf412f8ab115f635fc0868c2311d611fc02e8cc50b3207b436d8b0b152a3b342a5854320e656a444681290d761e941138c768d7722fc36d88ab0f3e0db495590b70cfe068c3b787370d7614649708f230fe10db616c8313044a0ca41b64d7f80ba043461181ed0db6097c1fa8767192a597c57e8eff2d622c0c83e8b011b7242dc038824f262656a469a83ad0a8641cc181867b011204a4112820104ee1dbc39b92a8998b017408686db1616308c42588eb04be4d42611c10d00ba07b445696b1160640bc57e8f73116231cc12f86db16162bec425937726a241f45808ecd0a96150c3cf9073102e01cc44683c505b2089236dc7bb17a5043657d81ed00ba04349d78b0504be07b4823805c8cbf150c446410d95f6097c0868b0b0cbe2c144259430821b03cc58793e5159601743dd825f15622bec1f0865f15fa2c140f688b308022a5402381eb021a2c0476690af20e5043657d81eb07c2275c52f8a1f0e361d4c36e86db0e32132c24d810c911b049c839465f83da097c02e8cf1205e15243e080510b52169430a8651111a3232328d67b191907b612f805d03da2c2c32f8c231afe331477085490f8247fc3284cc595f62ac457183db04ce33126bfc1ed1616097c5588c2315f62b8c1ed865f04ce01743b38cc595fa255454a80471ac9308e32f916f00ba197c2038ee115fa07b45858b05173718dc6059659161e36ac581465f80ba4e6c5cd8b0504be2ac457181ed16162b2c10e8afb0cbe2a5457e8d950c6e3b345f0c51f20252e6e12f8ab115c62b2c10e8afb0cbe2a541eb826700ba23e48178afd294e2c04583cecd20e627c607d8dce8cbf01740d98595160907b612f8ab115c6197c565805d0f76099c0f68ee10a9247fc67f85a516121a3e2ab8c5e83db097c5588ae30cbe2b2c34788f715f60f6c78a826700ba2554b4590f303da5b3a347cfb300b9197e02e87bb04be2ac4571826722122b8c57d8f1523c5097e32f840b15961a3c58088e1161e)) (q (ReplayFast.packedGroup 6 0x2ab2791c1f7002d3bde1f38fd89b7322e457c45cd8b9a2a441ef8ac893ab1b344ea4d99953e034c59c4d078266493a621c19315992c2656c8c03192a501257ed43d149b2bc4579877b024627163c9934911950816091820515e22714b538ae5234604c420a8aaf081a44ac52649c5840a2bc40918b0115ca2f444aa8aaf22562b22102c12308023dcca1e88b3234623d47cd87c91dfe2a544e28afd14162c7442a8c97040a2c5257ed107192e08145694a0b82462e424e2cb2d156a2c448958ace8247231c77b812315fa53cc58489c51886231ca798b09138a2ac40918afd1e4650d46838a0b2aa2251c9854d07918e53cc58489c502462bf49378ef698871f1c2ef8f2a9613048c57e8ef7118e53cc3e38f23286a2f0c47a8b0903d6341c38a96831886231ca798ef7178623d45848f23286a07ac68387152d063cac4618e5700b9341e0918afd118e53cc77b87c711660f4c5848f23286a1d4c46486c72d06310c98084ca98874be46cc4bc3918e53cc77b812318c62bf2582d1db10d92bfe39b92948aab1ce4683413b8c4621b2091c8c7014a53ca078c3f3228502962be8f23286a231c0918b0501e25a0c09d80a50aaa282c2278c430cae2bfc5e188ce9887231c7958a0b0ffb0dc49fe45559dee4dac2be8123160a04ec052855517863c8ca1a93cb0ff92f0e3608acb8cfe19f48fe907325fa1a5a3fec8c702763cac98582671e4650d405289c507ba36e43fe8b6b1026363c980886110be516c08183be8ffb04ec3fe94048aab231c078968315fe1b3409d8f2b1886195c05289c51ab229ec7cd8a3b16d6201456540a5918e04ec07896830afa3bdc55880a514164dac651895511ea2bfc8018b08814b2ac4463813b1e563c8ca1a85550f2202922aacab11f363bdc3cb823317a24c2a09dc123160a15f483a930d1e4650d48038a0b089e048c582857d20ea3e6c6dc8ef7138a0f8c8798b0911ea447c2a7855520e644643f280fb02521cdc9858017008e26ec18a9131030a1be45e1867f03be031c09d51319ae219fc36088cea23f01bc32485fb2225446634b85171af143ce8038a0b118e03c4b418f23286a42be3638cd8a0eb048c582857d1dee41d45e88ff5080204845c38eff02b218840e58eaaa0eb401c50588c701e25a0c0918b050afa3c8ca1a8ecd23662bfa803c8c701e25a0c0918b050afa3c8ca1a8ef718e64dac47a8eff1612527438a86c71ac2271270cc40107ea3b321b5c8b3192a100476640f18fe63bdc099836b01e1366664a8cf9822a275e461805c86d72f4c0f1c02b238503c60788123160a15f47919435118e2c24733930b13ae078c6cc907283c7231c7918123160a04cc0788e6713ae4c2c58494350cfa1a0436080c719b2282cac889c503d632ea078c13302462c142be8ef703c6345c07841e39e46231c9808f2b02462c147cd930b13ae099c1b58d1281e31f249b58bd101e1048e79194351f36231c2b181231e56078cb418d132616345c5848d0f1c3227146ed8ab083c7231c0918f2b0ac63e6c0f18d132615078e6e98b090cba231c0918f2b0ac63bdc0e08cf91389048e2b188c7200e2c2409191692d05048e8038b090e36048c50583f50ac63e6c6218133257227140f18a7f16d6325c4dd8e19261602dc0238d26a00f048c5058ef7173723d46394123a00e158c343857d1f36231c85787fd20ea2c249bc8b9b02463ac4b415075a00e3bdc811c8f50fc9401e98590230072401c4e29075215f3e6c7a98c96a0eb3c8ca1a8c430ffa08cc53f9088a00f4c2c46389d71e4650d42278ab104663dcc8038397208f229c66e50238ac63e6c3da50079dee23d45cd4f23a046401c50588c729e63c8c77b88f71ce62fa498589d71e56099c8238b051ec62c1a823c8c729e63bdc47b8be91e5639cc985902315fa529c7b189c4a047231ca7989cd1ded405e47b8f73244a1f244aa50079dee231c70e94f29e47231ca798f23080e2bfc09996830cae1b347cd94289e47282c46394f302665a0c57f8f9b0cae1b3446788a9071a3c7a75dce1d1d99055e07081569b03013cac78d8103e63fd479b80169d5323ec1b2864b25053a4e3698eba9c77250c9554e15a556331a6dcc81110062daa6ccc0fb024234144e24d9591323b4c4364d7f91660ffc09e4d678dea19fa565c8a906f62752558c13114f627cc51d8ef710de231c5589405038210546b38aff02664df4003968295633bdc46384011ace2bfc09996830d9a2b2c467941526d631cc8d18eff15622bf2565c8c70802359c099968315fe3bdcb538afd159637745824acb9ace2bf477b88c702422f4477f89e51b52055c0d191d11c3a2b2a6b7c6cd000d359e77b8f9b116222cc8d188f511ee1f2457e8f53280a325c1028b4a998b0d8c9554c8f87f631f2611c37b223d307e2fb864c96132c245b04bc397862dac409945a978720143fe941697371a1c38d8b0926fd2c2e98184d528452c263fe8b62960b2d343fe8b4a960726f44624b0191ee3d8a57fcb3f0ffa2cf257ecb2f0ffa2cb24ebc9d707a6501c9f094f295f712c4259801693fb23dc65149d793ae0f4ca0389fd158e2c8c1ed83e129e63cac57091a31dfe2cd454a8b450266328c47a8b69293a3d04aff49fd93ae0f4ca03930b13fa2c6c1ed83e129e63cac50591a31dfe2cb4565cca315633e6ca0388f51ea6) (ReplayFast.packedGroup 6 0x4060828101171547c6476840708e613e428081c922be080a8edc8bd00b934560638d14a2d32c745978b631bce2a9227ac4f50f2d402e361900aa2af28845ad8b65169e337c57a515395aa2a4466f8ac8a1eb10e426450f3ab4e30ec2598348a1472c5c3638b22a07b103496993cca01b078c459500187ea372a7ffc44520193b9e0638ee697772eec2de4ee7886e0aba76ccb871fea188457d8fd2987711cc0b383a8980b0f841a08499235d21ee3e08ecc8ca30eb41278c3b07550c76439887b05e20c74486400581b2001460245a58a921f042d485a50c2a1942499c93315ca32543e087c7117639fa499c13307664ae462a8e171566099c49989d68f431e846e7ce4908f2373a3d0ced9186203bc23d87a09db319f433f80ef0a9644dc03988e7049e20e41d488ab1641373e724824f1b9e0eba736c5430f51373e724824f0e0230c433d87a89b371b1c6cd4d85ac062aba030c071106e01826b3cadf082e36146b38ee1159d359e6c28d6715ae1b6c71f4d6795222b345648d6715a204cc56a936f03d61b0c6f38add01e62b8498f8c7e9b0b359c20b8d85026622cc45887d311ea03cc76c4d85882e2b246e78aac9acf2ab45648417159a4dbc6b38d851b9f2b6445987c721462b726c2cac9155a2b349b7826715222b3ca538ad31d9a41cc07d931f077d359e1338a911dc22b3c02388b30f76359456e48e996b623a45104cd5889e3a0c2278b3f22aa2d62584ccd9281a145c3668b5b189a2d6228bcb41189a2cfa0a9c14f02a62c2428b875d0dea1be434c869717b64004340451782a6053c33e867f19aa145c2a7806f0146539c8394cd5829e054c33f80c70cfa147c58488eb11f21a5c34d87370e72005c9578d8511660ffc948947719aa2dc45bd945f1a025b3266acdcf19aa23046b34dcf9e2234dc5b988c126d9361606388ab0fa6361494894771acf01741b98e7f08720f8c1cc4b09829e2c2434b869b0e72373c3b592af1acd373ea1d88ac99db35c405194be98d7053c33e867f25361ddc9b295a8961322c445690f5288e053c8fe8153029e3b320a9c153115a51bc458476b8d2e1a6c39c81bba55e581c2a7868082a740e40a7805302a61a5c34d87370e721d749a380170cfe4abc1fa8c950fa609d4993832b0576092411f80730a7e049a0a9c8eb22de053c0a98c95180606ec360876b118223ac601916f070a501c5848f9b138a500a3b5c05d28da30d473f41bb8cfa47f433f4153829e014c4558153268e19f495581bb0aaa1f4ca6a959304ea09cca1b41bb8d3203ec95588eb22de1f4ca3b94b500ba1d94adb8e7e82a7053c81a85170dea17d49ac903922de1a64b38876e829f053c651840d1942054c90f8b8101da1dac3ae86f5250a4e7a0a9c14f1942328c475840d0b2a04640dd92592c323bfc0998c6b00ba33b4a368ab102a6373c123824f0f3e567403985c70a3a155c425946d0f6e483c736843f28c6397a736c8cf22aa50348f8925f15d9373e2ca814f194623ac0dd925902663bfc635805d19da51b46e7840d0751373e21b88cf281a47c451290f299db10340908c370a56257c7734c6ba4b2328c475840d023231ac090815298d704cc46094691563525c0fd940d23e20d3455886cd23792ac66258b5883f707ec5728aaf15e6504c67641fb83f6125c771954083f7525c46587f7163a4f7456041bb83f604cc0a78ca1194623ac08c81310fa6538485381bb18d62d5c36688cb11822ac2635cd37023107ee02e814f194623ac65087d329c204cc2ca8119026239fc85381fb037723ac5b881bb16bd07ee21f9254829f052c0a788eb24d1053e2ca814b03f631ac0a792911cfe1d941ea837117d6125c08c8dcf2a9e39b20a7c5551fea1cdc0a74e6d99b227b47e7911d0cda53826e7ce7f16e2321c2ab869b170e03ec3b2939319e931ae0a585952522046402e8c6b16e22c8c5018a8b166a551c2ab85610aba2e1c64094e30ec931ae0a5859525224f9463587650aaa3fd439b8eaa98d7046473f8b91100e3f3c0999255167907ee0fd814b0fa507ee0a5800d244e177c99d814b185200342ef8119244e07ec69b8ad916362e445b841fba5221d9462b88071636087455f414b823249640a585df11660f4c0068c2922ae23040fd94b92a8252dc771414ba4b23bfc08c814b11d623e4455815301f6048471f8c6b15662b9413383d71b9d31ae62b81c518d62e4271fcacd15924dbc81e4c6b918207ea62bd393280107eea34929928261fdc560821d16390716736805c82a7315c34c414ba4b23bfc08c88b11ec63dcc1e9915318d61a6491a869b0e6e32442ba8017003a45a40a981fb02961d7c07a8681038a1ea45d18a29061a239c7ff9157118210d4a349299282612243fb8371090f2e9456041c58fe630c47ff41539ee604640a987770d8206ac07a801b0dee4aac8ab82d5038a1fcca3c84872972122421a41c58f520714460843528d2122471f94b8a2d3193c2fc80711745454e45883d31ee63d8c92c91531ec6046492c8f7301f622c48b488bd07a6476c1b89213877a0eec24b9462a3b72b945578af9189a2304579516991620f4c8abc05d0326454e81e8ac8a2632d3496d93c0a23f1a94789484f909e595a88cc07325561db42fa867ca20f155c6d250f395da1b3457450758672521a803c8072495333e5648acf199e))) (q (q (ReplayFast.packedGroup 6 0x1b8a61fca7f07a60f8461f8e1b157d30fe53f83d31c1929fe66c8491192606345c885e929460dcc873809d088a29fc01280ad124a248448e895912d224dc4a28c3f1ff22e4c7c28db307c60364944866d02de01ec52888a89f0b08347c282389ff32d046308a209f0b12441c2841f05023ed49b64c3f972233642f48491192606341b990e7013a1114a51833f14ff0e641ce83e107c6009c1068a21124a2e4c61f409d94fe298c04e809b088a12442664a7f950e29fc47b8f85179e39cc52982331f6629ea53fca87150629fc52d8a83150e49343f9880714f63fe45e782272c1a1e927fcc3d707b2294c92c8a4e94ff11142888a7717f23a0c53988bf14fd3e167c28e7302713e1647b851114b63d8c1ec8a4e9eef1de4285c6a711510bf63c782fc8a13142428545e58bce17944694f6f86ba23ec0ff95ab09fe00bc72240318a5600c47e94eb98a7635c43404e85917e4cca389c67b0ca118be31787130ea117de5c0867d0d023bb4028808900e615bc2fb4d079b9e486a66ac8e723f603bc6184cb98ad6183e305860f0d5930fe4ac823892372454490894b121e141c8cd445b924a24844c2891b2ab2116a584cafb23892ac618681a900e508c611881a51562240c0998c65194631cc2d78e7f29c2598c3b294771c2e125c0f58c7e95631d2411881a50afa04cc73f94e115622c244258c3f1406292c5458ac716e22d7cac0834d1ab64bd443c88091016181c31c899f134224a45cf86cf02be354a61fd26322b634dc53d8b5713e64ee4b6d86cd1c1221e488586ac9613538473f813316b62dec3668b7b186a01747fc8b6c95630694a7082311cfe04cc5588a4313f62a0c5618b6d16b62dec86487790e561ca43668bb325ea24a49e5891c95631c3c0d2813315622c240d294e1046204cc69b8b570d9a39fc61a805d11962304a034b09834a2dc46ef95469563220c7ae872514b334dc5af4231a2de08c2502c1e516bd08c620381a5026628c4a70966318ca20e450287d9046229645b68b5b0cae1de4a144a598266130c1c28d3714f62d5c55f8a3b13e65b6c42588cf086e525406390b122b61abc35690650cee32e42838f7e8463280c5638b7116f62d7c7d586570ef222a41c5909d2b0242c433b86af0d5a3ec4118850d0c1602bc8c14a05834a04cc5188a049073598c7b888391a6e5a92518c40711da50ac8f88a2f88e630ec1d48349011e4c62502d40729c2598c63288cb16e22dec4ec8b5e834b09ec52c81a48c331c9482741a582660692172cb411b922cfa0d2c04b034a09ec30c8b4516be3b8432b83fb05c91866025827b205e23e463281a51a0e1864435cb41167e2ce474e8b3a90732d6c38a8b648c33249c6e488e916c90b96570907716ed069613d82e50f82101c90281a50f4a1e8c12785470a7a4c0c980807285cb09ec460904900ba0b9428cd0a92a790b963e092a917e109ee025827b05ca381428c8e8511820174292d36d27ca064c9428acc8a33012c172827b00a21f04a4b81330a3214945638b7b16460d34a0485570b4e18a443c45258a4a2c2458f45258a4a18649188cd51625186666a8b168a4b335458e451995c22b4456a929924590b9609982e489732a9c58f8af51a3e2d3a172c2e50f82012c64a8519097251a49348b5a8a3351a45588b40897351a432b86cd24a5124e32285470b510dbe75c8b3685cb230413d804b034a1f043d287a3049e091c172854700a2124c1b787f12246184c2d3436f8c4618642d342e582661464460805d05ca124c3f8833706720dba249c05d02662834953836fa17a385ca368f152cba589421f836f281a30d21b7c34d14622812172c86b254509ee836804b1a0e33c446081c4809722f4025421b90b2418c5d0419b9aae30fc8f0852520d6124c7b7404b80960174b218114809722ec3e0804b03361e92025c7c1009614f43d187c10337235c456404b917a1f0441c88b9048e0b940cd847b20da038ca4a83ab055e0dbc1e9800d0972089c0c2805d0afa086c82586951e86335c84a96671f0a28bc02586c3168e2bb46ae8a9e843701443e0821b0ae209ec383833b002e05c6092817080973d0c7bb87532a3a07acae38a9300962a7a2fbc5f70b4147063dd883d21210d4e18c881110262484492897306a6113c84791c1121d4c7e45f8f42a61b22e4481530b81da1942755c6211d5505260a49072a603038ca4a52fda2aa3b9c78f52db818e0aba969c1eb07ce05020ddc6970d3607540dd4f8b8c923e2a957c8c100b942163e98c949f171bd4889459d9f16104c0ff84ff09f64da41848073035a06a43bb90850b3a3bfa954c8f902294a1624881931fb22ab2941cd37157d49be0c9805ca4bf23040fd4e318d82421a683cd070cd238c492f90490232341c3348cf11ec249a60998ab0a4bf04cc5af4d0799e21f0492f92691f16341c5a287671dc2105462b4d078f82497c9348f8b2736046459f8b130fee2e448368d06a4d3493c59d525f82321d249278133168a2ce474e8b3e9c6315f432b92690d86497c9378e3126e62dda934d2690d9a49be6788119128e41240fd5269a0da49a432b857d1c624dcc57052698f822d8c5bb8f8b0d9a2c74467844f20da2b6a92fd06d15c24a64744525591f23b92927d02f242e41244815217a05e3b84481841123fb01442d2414d8f821524459814d0d01) (ReplayFast.packedGroup 6 0x5e647d864302f20a34523860301220014013807f013a111492688cf0fe617a417c806916ba1b4c7ca8c3f16ea47a44328233113a0d9456241798c8623ec0028227051a11144638373070a107c554828b1686034c5ff8fff07322b1457b83d306ca0b1415e88a100a61fcc7bb88d3078e3934638817885170a34554864311f60014113809d088a0dcc1458af71caa12841ec815d29460834176832105fa2dbc5248ac506ca32cc450889f0fe6218c4698b750d821afc24e432195521c3c399873716ba36bc5a8428b8c8623ec113828b158a08cc5b782fd0e66189439b8b5d112e2d4432e8d7e85fb190c47d82fd1da61eac1b1854b2556452c039428b8c8623ec1b283f7058a3b5444f805310c62bfc1458fd716e90bf6418883d2556452a0cbc1ff001e56aa01fc36515f613fc7bb81f71d52005c029835a801f190c769889f1daa00bc007400586e60c8404e807f088a233c92685e9073a0094002878b032e3e141b98445073a233c0cb924d1b660a3417790e7085e06f4056803f0d9a51ac0b7894912c6128424882fc81b323ecb1e403f86e611141ce924d05de10bc05690e7119e065c6d9828d16861284248803f01b224d44bd82fd80aa0faa01fc2fd249a1fcc002828d1bc60dcc87384911642128457b84a3088a0e74177842f015a05740de8321018e36cc1e9809d02620f940298ac517d61efc12087a306b6150c45487850f062e2c0628603007e005a190c373088a0e74467828d0cda1b04846400586e611141ce88cf0d82031c14680050cda422a064c6a71de500161b98445073a233c0cb924d0bd20094146809d115200140648a4716de45acab5400586e622a492681230fb211141ce88cf032e17a4012807f013a001451d91e905de439c21780ad0f0a1e0c4888913129624e44b484a522aa0362002c445119e065c92685e9004a02741b9910521d22454492894b127225a4002950b0d9a26aa17ec07f051a2de203fc28d088a0dcc4678a510d4201fc1ce80c71fbd01fe528844510de3a0c79888cf249a17a404e86d3004e24944b483210d4e25641b988a900fe0bf2825c7492149294620f8385118e0a34437953116b926ae81b8445119e49341b9866d019a22a40b781bd1355129625184a514a258b24d5d4a3192626ac5284bcf888a233c369924d0bd202741b98bcf2095413e50394a2864311141b9842b29820c84503504b8b3a22a27efc6c10cfe3932337c09d088a493446786d3297a17a404e844506e619bc5e788a89f0b2f7c8f4466f8f1220143374f7789f24da4aef4ef1967a1b345ab4e1b8ef22d2a6bfcfd716ea22a440e91029717291c4ff8b8a893b291c4ff8b5d15ee3fcc0b4816b1efe1274401817c98871efc90a4c3f851a27fc523809d2946324c165816327ed2fae3df836507ee0b12337cff30fc219ba5e7c6a71ea20834a60466f9efe10ba2cec2f9265e0bf2146c66f051a23e42ce88b10822064a146c59d051a2c7c92688070fe62c6c5e783d31d4a064a5e7c385179e089c3d28b958f86310a2cec66f051a16745ca86db16352e56337828d0b3a23d40108ab314920f941eb8f7515c9254e3e488ac8b3b19bc2ce88f5013a11141b983850a2239cc7b18961179e0e640638fe112a6292436d8b5712ba28ec7788e550942528c2888e7311ea3d8c4b08399015a06241148beb2106243c368896511a6200c503831f0771254e222837312c20e645e78beb013a2abc5478a131576395425080c912ba528c176820d1efe2424368895311a6204411c4961870a173455783d9151d19be14684450cde258458c88f7172a2d8461f8db320f22af43e487e5244a4c9261fc2331ce62af25cac66f051a258458c88f71f652586337924d0fe62e543dd8fdf088a233c360859d06e625825cac445119e1b0492685e90fe63af45fc866f10de1674146809d06e6048c3ec8b9516362d5c4f988f723d20be4873839d0942031c578868300562fc25cad24d02461f6422288cf0bd23af45fc866f0b3a0a3404e9105172a27ac58b8925122a23dc4b48939187e08cc7398aba987f19a422283731b660e7400283d907ca2bb43f28aba972b493445f812294ff0f646e6466f888a19bc3c594d7285a2d945fc919c935701ec0b7466f918e19bc4d58b608cdf19bc46389ab82721f0c99f466f888a2fe45ca8b568b3b04cc146844506e616743378b3916ae2c5c4d588f90b2a2a7c7ff8bff15da4e9c55d49ab918e31946d0466f8b3a0a342228385083e432c5898b3d0cde1eec8638c29167519be46388cf28fa4954632459d851a11141b98d370ef222a49ed859d16722d6c3378e731fed19be119866f0739167632b8b411b4223dc32b8445118e0dcc1c2841f18ca1a9c2158e730912554ca06859d1b660f9454d428d86e6124466c8c9314fe26ac3c58c3f051a04cc3bc850b16710a365c889ab0f16048c45f8cd9092226ac64984c31afe1e2c1b98f77051935fe53f841f0f9235fa61fc4c3088a0dcc334866b18c245540998445118e0a345aa81c128e526ae53f886f19b21244649818d172217a41b990e7013a111461f8beb073224944d78815135619b45ef49ab972229fc43783730922439c66c85e9013a324c0c68c3f17d624944d78815179e528c3f08959041a08e4140805f13561b8e66c8491192606345c885e906e604e445487490d4e)) (q (ReplayFast.packedGroup 6 0xec8bd877914761edc4258fb31485129639b8ff4836f100c5fd87bf049a11c45dc4037905e3b1a01aca47006a28ec01c803b188100d601a85e5007200ec2c38a430f762f4c08a805d18be230451f4035807200ec01a8a4b01e6129201ac039007600d442886c10d8e28cc0db8036806b00e401d803510a328dc47a84a4806b00d45198133006e06dc455948525aa54e42694037807200dc4598c9507a6101c50d8a23092e0efa01ac715006a1eec3e08851148500d638a85e5142600d401b8ca1141e25fc20392d3144525fe6508a0f0bca284c01c8ee1144e35446758a43147e23dc4608a2320b2287a2f2c7c30bca57dc50b48519aa2289a2f2c7c3116649741e98a108b3b424c1258e488b13015c3638e89119e1ab435782fb0bba062c8f444a5894a290a2c3c0390076129642587b6893b0dec7f4432190aa300428687e682372c645b28abd2586359204fd3cf15ad026e3e5921481332d6c0798b5c80f338945a94077933a16f203ac11b1659016e36f8f48809b4a4462a90a68047015c011905b0099016602b8023006a2e8202bc05900ae016c03a807700f212745298a870b3a2a2c04d8a730266129404c8a670f9a05842f289a88133026c5398a87026612948e1851f064229bc04c809f0ac6161a252c32114de29dc38d94f881371674545832114de026c04f84a50b1229da2f2cbd3150d129654384a510a22f4c54144a5950e127452987c9094916762f28a8686432a1c24e8a53013625fc53189ab08160ffc52b8a5b06422a2c8d5859c864312745298a871356102c52b83d312fe0c8453149ab92fe2a1c24e8a5313562924527c8e114d129264d58a77150e29ac0998a730d863e5a4d5c9ab150e01d403b805900f2015c02d849d14a623ac47a8a8b15063a9469b9416935722c454349a9a82e34dc541497f92fe2a2c24e8a53150e10444d48e73150526a6543849d14a634dc7528a7a92ff12745298a8712cb10446054963905a304c14a4949866e020a49ac6431daa1db2488c6f51cd5227e6e786830a9644dc1d7488786ca221a40fcea9103e20cc6094887881e4a3a40ac3f1110d1e3e126866c8e2320dca2046e38f7e3222337c0ed24ae092498b449d893a2a1a336c47327a119ae53a88788c133bfc81e895511da31ca0e5cff51b52072ca74449d893a2a2c2f2c0f30949167645e8a5e8b131b1c3888754893b1274252c8511505127624e8a6311ee026c2528a57139a299c7e090bf0a3e3d8c75d8a4f14d6034c65e44a5893a3874531449d8502130c24e8a57094a0f4c1f383db149e296c8d18a671dfe2a54535813314e645541ed8a5b07ce293c1e98281086e34d46ee8a6f0062087c29544a5893a295c140968d2a9e10dc21f848914be129424b8a5a894b34d415790bd186e087c13c84ef29ce0cbc21a88c3033a03d224ec3e10643113cb4642fd8a7619f2176cb5b1d662d3a145d0f92b0108bea5680c4845318243a941bd83ee1da443293fe82f305e436986d1124905e646788cb08a62044492416f80e64aac62e40c98f461e942a5824104963bec03940bb8f2a233411384372741027645f8d1680ff10540769143243e4ae434091512d5901a6b0f8666800b0a3401f924d088a233c2f4800505f2009c03f809d06e6291c59084912946324c106818d124a245448e89af135202ec45486a71e9e01a414086e281770be43c787e11029015639c8016807f0a3403f8a47007e0014013809d088a493446782f90bd202ec02a94a3041a0324140823323d21f840028027249a111446785e905f2027448e8373070a19bc45481151e9e412a064d24d088a233c2f4800505f2009c04e8921051a291c1b9859d179e01a44544055800a009c9268445119e17a417c809d007e02ec48a897f12720a3409884c306e6128402a859d07d60e64454866d016102ee146807f16f211144638373070a107c0c286dd031a3ad45b3842b07a623ec0ff8489272901a6002924d05f2111446785e9013a009c49289691242255c48a894b06e608e4684950b017605bc03d81bd209d00fe03f828d16f20a34463803f249a111446785e9000a0be43f98027044e02741b98aa91e722d9c35080690cd63af45a1892512d205e4562859d06ca22a41148af707ee0b14029909316de53cc1168d090192542a114c005004e493422288cf0bd20be404e8915129639548608a7e82f30e141408114807f0014146844506e608a401f8aa9044e08cc5b78bff16860f941cc80c71b4e433c469403f851a2aa41148179118e0e1420f8ac5007e2bdc1ec822e807f23ec1fb803e845f11141b9809d051a00140bc822915523adc847839901a62d0c57b8e550942528c10682ed045e0cfc469422f958a0d9452388fb044e1fcc90a8ea900a60afc68d81b1045e20443d28b6e845f009c48a89210b3a252c48788a90cc605ba114c005004e0a3404e844506e6291c554806916ba08a456287bf0f962dbc5998235045a25743bc88a91a523d447bf89651242542c3698d2084530a34002806916ba0274222837304660f945b78eb7211e1ef41458b330bca1b4402388d30bc608a42b0858884530a34002806906e611141198b6f16ba02741f28eb7211e0a2c36888d3100608bc0138a470452257448789652a1605a448587bd1666011c8718a7d1716528c18b829c8517291c013895d2105) (q (ReplayFast.packedGroup 6 0xcb61968f4728f61932417c54b105d3e5692c84111dc2014c772961f138534165498ae715ca34145574f85915a23d42d74f399d9e270a77ec0ed07e61942767c7bf07e24b1a6f0cde127a5355e07795e500e532c623e87a88d731ef484946138a9618022e9c0eb035d13ce3c0884b0f5e182c789416182c20c1418791c30a860c441d78089117e0894038948b075213cc39a8733002e09c413b873104b60f4ca4b85d30d72475a2e9d48b061e0c14188807102c222fc2a183af075202245de825b09e61cd4399801704ee3c54203814489e71b9c65885d30c2602443b6876f09e64a6a658c6e721b500de12683f1006e4822417c82f0f5529de11f922894eb048c4654a3bacc64d5c4414995879a096c8d34787919625d40c8c80510062472097c787117a2c343a48f3f16ba27fc09787e920321fbc59987fb0b7216dc0c8837f1aa21b243548a7508611e1e3a48f3f0f0e1e240978191166504be3a48f3f025d06465ae8b670c6e26545be950d21fa06424cac7f71e72232a0c8c9ff117a2c345cf884d0b6e26543648fcd114e19943aa890b032229dc2154995923a29d448483810861213635a86b1152a1b24490412f90de2d9c6d2855719d621245ae857d025e2dbc12c87f52ba62ed47d8884d2a7e16e410982eb1dfa1a5c437812f04b222f45868b6719d621245b78bb504262d74ae985b90fea2134acd89ff16a23e5432e8a5b1f9a1b046588a3b243e2b7a097cb671b4a33ac12d8b5d132a2d440978ac51aae2aa466f8ecf15ee03ec1e683d118220f4c1fb848915be2c840f58f849aaf1f143c5857d2a122b7c9528b67168632c40cd412f96ce21245a88dd516ba197485890631f2e2d0c658812f1aae47846a990811a153e5e4ff90870d821abc35685b1173e2c3445e94889f2b2d444ff8aa902023b3a4cac57d0aae1a1c4ca8549254a1a6c3e2869703aa2b143a182670c2e2bdc2d08b8700a126565ae89ff168632c46a986570d5a2f7c2dc80b9042a32e400589949f132674224805e9dfb1c3c5b389ff117622f45ae873f161a1a1c2b5899112163bf45314f858996113c8298b7d117a2c327bfcac52bde2bda7bbcb1b1a1e2d827b6cb551eaf343c58b4f5187b20dc48c08d9b119e2a3425391ac9e9f2ca480b85631e5a2a7a7a4d24f03493c36487892c9e0f291c5934efb889a53ba779cad30cba2b52178c69505e22d1c5698a9d0d9a3382763c2811d8e54da28cc51900b90bc63928b29227a2a7a14ec267008e0f7c14d829d1d020bc44ea4ed5969e3b1e42581789d6f242448e4eb596da03cc5b84e4d820e49844da8ad49c1f09bc6404bd7925224724d2c11910962f5c24b89a497af2c5455996111621269642589a51572099c5eb49a5934a383a712cb1520fa2c42707cabb156a377455b4a239de2288a032cab9155a01945474e0195a62b546f8d07d159d1eb63e4840b2cd1127655a8ab920fa2aea0bcc2670f623a043db88a3114a4e644f38b27153a0f7c1dc91810f5a129c07f8d10806b00d424e405780ae05e25c5c057171536a602b91e89b4f015c7ab491b806a015c48d445b80ae116a10dc03500ae086a0cdc035033535be01a80571add040601a805702010c7602b831c86a700d402b8352909f00d402b884e8e2f00d402b87168507015c01a8282821b00d402b810c816f015c05b4d0b806a015c6854007806a015c0034d7f80ae5782137c03500ae09ba6bac0571ae9149e02b80350a4d2eb601a80571759261e01a8057130d344601a80571a21347602b80351a39275601a805713a9357e01a8057292500f602b80350079349601a8057229d13a601a805709d121a602b803510d1020601a80570101348602b94f09a2f00d48bb4ce780ae4802668c057297932f601a8d24892b015c24a4cb3806a3db2486c0571219310601a805720a10c9602b8035064930fe01a805719cd27b602b89ec97d7015c01a926c97cb015c01a95969307015c4c14bcf80ae538a5d0c057006a506a5cfc03500ae3dfa5cbc03500ae467a5c6c0571c012e2602b92d6952b00d47a84a8d806a47ca545c03500ae2a32544c03500ae2a22543c03500ae422251cc05714712a1601a805717c92a0e02b8a8494fb00d402b8f0c94f700d47a74a77806a015c8714a7580ae00d47ca4a7380ae4292537c0351f85244e01a8912801700d4005490b806a242a535c03500ae3e22487c035121d242601a890894cf00d402b8b88925b00d402b892c9253015c01a8928922b015c48a492580ae249202fc05700bd248602b892094c7015c5cf491d80ae247252fc05714f9241e01a890694b700d402b8cd094af015c5c64a539a1e2a42528c3df157e34dc5614a4b96321c6c58a4a49822a0172523cb111a1e2a62521d5731bb62a8a51fcaf513a62bc451dc057006a1de442588a921d25a546ea83771f622e5a51bd01b158d28ce5698b1519b22d4a513cacf166a33645884a2395b22c6c66c8b70870700d41c14a1f8fe217c489143a1879a0e841e44a1ba556357c33f4a1794424bac5ad4a13a9da2c32508cb0d16de3c1c57b4a0faafe482ca7345e583fe17948f649ab83e6047c0aa42539c1e094a4d4c0df2b3a05524bfc0df07550c9e1938df090a32d6c3668b408bcb192c24f8f6f00ab1cdc02a458783fe47b201dc24f0e261ea201cc3631c8d00d652380350072) (ReplayFast.packedGroup 6 0x101c77087c3244e014c0344c7f898e020458b88f916aa31fc38f8853080e3b8459488f716b618dc02e88ed16be27ac55d8f99175931fe34784c701022c5c47c8b5510a6101c7708b2911da319447b8d5116b5214e02e84c701022c5c47688f90d1e31945af8da115a91a3e2638081162e23dc34787c318fe230402e885303262b5263fc4c701022c5c47c88f711da493c5af8e371651214e2638081162e23e45aa88f711da493c34790dd11561944077905b153e1f0c5948b5b00ba214c5768de12112231403888270a9604a43d4867d048e1b042f88d5121e61c3c85e84b1286d214e55d83df22791a3e2638081162e23e447688f7249e2ca45af88891166101c7b488c11c6d0efe678925d1dfe072c053408181022d6c3dd83bf10a62aec65085df0d1e2b52040c3bf10a62aec10e8b5f0986131c4f5886f069a240c425808107a60f847708ad51652053c82d8b4716721a54704906919ba1cbc2b18df71f4a1edc48e82651251020626184c7043a21bc48183bf10a6238c67884011652053c5a385630f6e096c6f7821d16be214c55d834d0986131c4378903077e238c6788b29029e2d1c64b8e090ac61edc132825b114a228c6ea90b10e9204c44f588791ab646bc26484cf22fa178c3168ad5086e020448e8bd5055e242407d80c701792fee47a939b04f50efe26384c3043a214c55d8a9f07ce0efc47a8b5b11c6212c1a68b5f13d642c46ad90651896449c4068b59124a25645fd838511823da25fdc4c711ea2d6c3c58ad504760fd463b8ee11651238e4258abb15da56cc1338dbf26e10efe4718a9f043a0efc5af8ad5204a131c5aa821d077e214c55d84c3022a01744608b590f02215448187bb1bc61e8c5948047192e2d1c8398b0781f64b4a347c4c315da56cc8d843bf8986131c10e89030f76325457695b31eda2d1c4298abb04ce0f9c51283bf00ba03ec460869b0d1e2d624cdc0fb008e0502471c85315762a7c1f38b550986131c10e890303d62ce46328b5f13f22b543dd8853043a2d7c2618c952b6631fa429c853148a2b52210c24d0f86102c16082c50652473469a842090a7496442987c3043a2d7c6cc911d25ee2bb2429d25d10a64964029821d16be238c4e18ad491c73f3c5764853843a2d7c4a38a9f148a2b541f188e315da0dc488e934f10a63662471c3ff1dc10876263821d160e266c3e1840b049a3ecc4718bfa9f671f0c126968916b22d1c04c8ee91651266e26384c3043a22f4b4d88eb16aa026455d92ed153e41b4594899b23712c1e261821d098e23ac04c811115762c1c594899b23722d52583c11101e609ec6e79086843b131c4758b550132130c10e81111576266c0a691b91651053608880f3029a09ea4cdc84b0131087626388eb15aa2d5407980990986212c4cd8abb069a087450e8aed165209ec67891fc9337266c92e8aec9337131c4758b4716aa343c92c8a9e898f131c58b8fb30766125c8bd899b22ee044499a967f19ea2b524cdcb07098e2c5c5af8fb322f62a7c1ee84971096266c55d93351a562b528bdd64d1576131c58b8fb3092e099c8f18ca315a945de58b8abb07b644f48ed4fb395da31cc56a8fb316be2bb49d384c7162e026455d917720ba01728bbcfb3117a2d7a7d9caed18e62bb49d38fb316b6131c58b8ad51ed2532c7d0455f980a06442af8928a2d724240c84e3796b22d545ad94971c6d131e2638b079f662d6a263cc6f1ec645ac8178f6315aa3b9455d8a9f07ca144457682671652131ca538b07168d45ae772886f16aa2aec54f902f21ba2ca426388ad10f618dc5f044c796ba3d8c63784c6a29f23048a2d14516bd44f61bc84a126e1131e5ae8ee5098e017408a8c290f763da2263cb5d1dca2aec263851115da099c6758fa191822d62263cb5d1dca2d5445e8c6517d22ca455d8aed15aa0f5c1338a9f1b32131ca538047027e089c5a380fb1f421c3c34f8557118230045ac4fa199d635445ac8fa116b5444645e8f68a21706ac9c75103a7ae4e5a87cd5c50a960232879ca0d238e1fc2030c06f0a9601840518682a1c70f7c8c750db98264f7a867cc132701432e16582c9050543061668908a17f4a7c04450a5a53607240e383ca856303cc1fa866d11da47c415890f2a12b302c1e9918ea12703ec909427f8122023c2ba801d04fd423e54b852d15254236a678aaa896b005c25a90ed211a03940d482db086942362ba8ceca1170fd41279208a1131a645ea8c370d36075c8ac45d9990254342ec8a1ca107049c4f25079811213bc94f5077a22241ca81ac5fb206a06ea835c67f0cfa031c8e5907297472e8c82dc40d261531ee70e91a31dfe40f24d7c40d116615142cd8c7a925703cc4708c551255206649289af1031263e2f68ca291cb1d0c9e4414d91c203ccb2185a5029a01422ecc319121916763e2870118621672204c0ed1c922394204415f8a1a182c42588752b3621cc1a585d90c72267c4d0898f1252298c2b5815f03be126c08281c2a0a301c4b55440988124d4a827c0890cfd412e45688e1116623b420b501b96962c5455c945d1699350e54e8b151a862c9a529ca53159940665cf86aea02f0e9c3414fe98d06152c9814fdf859a2e7a529cac914a62b4a7ebcaa116922bbc0839454829b05342d24fc38dfe20cc2a295149f8331a44738e4906c6459a7cbc0ed2d01))))) (q (q (q (ReplayFast.packedGroup 6 0xd4e144809916be079402e80a516aa079c55d84c716ae45bc2888ad515da11141a942898512131c5ab88070fea3ff22f6c8b914b10a2643781e500ba02945aa81e71ed217b454f8ca322de23ac58b8b5f087e0a222f6c13103ca079c4378f6900ba02945aa8abb22de17b458b969b11d60f9c5af843f1fb117b60f281e710de3da402e80a516aa2aec8b78c73162e2bb477c834d1ab63cd4a4b88b916bd0d4e119837107ae0e5a0f2c8c103c90a262638b5716be02945aa8ca311ea39bc5ad41e585122b545ac88bd03ca2d7a144c8bd098e2d645af81e715760a245ab431d898e2d5c45e8b5f03ce0a2455d429b84b60fec96c40a58e92079c14d805d022a02945ad802d16721d240f3831d153e103463d431d814a02645af829b00ba079c55d831d20b22c5a18ec0a51c3a2d6a05bc9bb1a4e02da14dc0a516b60c7414d8e1d15a90a6e0528b5b139a2ca40f38abb11ee3d8c54f8047098e2d5c04c8b5f13d608cc1f28e8d05360a7c3a083531b2d0c76052809916be131c5ab81e715762c5c18e8ad511825a0c895431d814a02645af8fa103cb079c55d84c716ae21548008d8f15d902962638b5714b2029447688bd00ba31bc3a481e7022902960168b390e922c5c0528aed063a22f40f2431d83ce2aec1f383e1153e2b547b985ed0c110796b4d81e715762c5c1a684c716ae27ac42592f51ab621e44058d16814b2c5c0f38abb07660f6c471402d805a029445c809901e61d240f38abb098e2d5c5ac945d14622c5a052c31d005b2d7c334874918ca00b457684c716ae079c55d80a5162e363c42a88cf16b210fc95740a596be131c5ab81e5005a2d7c0f384c716ae273447b8b291ec65b5471688c1014900b63a48669005a1c745af8853153e131c5ab81e7157622dc1fd8e0b139a2ca4297966d13c22b524a0cee7119d22de3a48669005a1c745af8853153e319458b8d63186a2b5402e83f5098e2d5c6e58fa090a7079c2638b5708023dcc4598d3716b61f1c47b80a68e3b00b43a4831d117a1c74a1580968e3b22f402e83f501321d2438e8b170562472238eca9f03ce2aec38cc49125d90c7607981e7222100b65a384c716ae27ac0168b8d16bd00b604c884b03ce2aec2638b5713d60c7456a83f5005a265218ec84b187d079e18e8853001a2d5438e8b5503ce2ce45948947153e1c6458b84c716ae0a044f58c4118aa2b52429c7cd16520c7404c81e71672131c6cc8b568e3b0c742638b571bde026238cc31d0132079c59c84c716ae10448e488b90f9a2d648908b28863b079c4298c6516be2ce42638b571a6e2d6c3e488f50382353c54f8ad501a639cc45b8b1707fe31d20f3c1e7153e489c3e48b5b082a387c2638b571d4e34dc5a388e116bd079e63f897d18fe50e42638ad516ae31fc8968b290ef2281409888530d820a044f58aed12a62d6c31b8acb168e1c6496f8deb0a3e25041ec837113d20e6c0f3879106391c660f5863715da0f643bc81311dba5a5496f87190eae0d1467e81410e3a01624a9c95318ff37a463f8ad510a61b042638b570ef238348df82270d06147c3cb4e0d98fe2b540988c5500a6102c70f8de91c1a2d1c2b184c716ae38dc3e492370112547c2bf4e37940a31fc56a8c5521ba38362638e0d16ad37a663f8ad518aa04c442986c11bd22b2c5a34de998fe2b545768a0518aa1a1c3a48f431eda3d3c86e4c7f98fe2d1c6f48b5b140a131c5ab8ea71652387c97c84111eae2bb26f4cc7f168e131c5ab8a0501e623dc5af8b1724c2113c5768edb07fe122470f83c90ac6547a63fca050e92214c36088e10cfe2d7c0638e3716b623dc58b8e6718eb44745764a05898e2d5c5aa8c7511ea23ac5024c75898e44b445888ad08220ffc20587c9162e2bb456a815306e231d45a34853898e2d5c63f8b3910a644b45948de916b63d345aa81531cf13d364298f4d1cf62c5a7a6c85322ca2a7c8968b291bd2379c5ad4e799d4e2d1a6f4c95310a737a456a8e7901e623dc4298b5e9cf331fc59c84c716ae2d6c73c8b5f11d623844768b55168e2c5c7d28a9f082a3d327d2c4c716ae343c57683ff1e9b3a9c70f4e7996b638de2638d3716ad387e7328b289bd331fc59c84c716ae37a4706c8e126d628126f4c40b1c1a2d1c5ad8c551652131c7538b5698ff131c63f8a9f1cf238dc6f486691c3e3eea73cce7916b623dc58b87c91bd22d7c63f8a9f19b2328456a4e799bd22d7c63f8a9f098e2d5c4038e2d128e2ca26f4ce3716aa31fc54f8099128e2ca42638b572c4e2d1c6f48e791aa138de63f8a9f2cc231fc54f81c11c172d6c2638a5916ad37be67d8f4c98ff37bc5af8099098e2d5c63f8ad5081639946cc8b289bdf31fc56a8def18aa2ca26f7cc7f15aa131c5ab89eb1bde2d6c7398e2b162e23d45aa8e2d10261de45d981eb0a5e48fc6c186790ce2032c0688659123a242449488612b3137be2638e0b16ad358e0698b1707c6113c33988a7073131fe06984c716ae31fc6b18b289b3344847a64c7f8f9a31fc5af8d99082247226cccb1718fe2d7c3e6857d098e2d5c14089eb001a31045aa4c7f9cca1044429c8cf089e2c5a263c081162e31fc2088e6510a623040408b17098e23dc5ad88f916aa2ca4476914498ff131c0408b1711ee1a3c0d28b2910a623e45aa8b5b11da453a429c4c701022c5c4298c7f00d3) (ReplayFast.packedGroup 6 0x280c04c88a92d2a58d47408a95143a25bc1a7465f9bf62e1a2bbc147244e1f248b28947064a240c79d8e331fea3aac5c34325828e489c3e489470102053c2bb4147828e3dcc32f85cd11860c922e6d45f11ea4faa192c08116e2197ca508ae10b9a2c8c0a38f730802177c33483251fea2e1c0908fd310cf18841e6869383ae021a192c099158e02045a9865d064a2cd43e988f523222da2192c08116e2280c2be87c7064a2dea32fc5cd028e100404092b901da4d0c04c8a3d0486087c2958bd516a601e407d865d0d2642d482089af0bc34aac34245cd828e1444a1e8f73080202045b88fab0b9a4fd40769143147a390c66689948b9b50f45bd840101022dc486892d8828f2b1c0408b7115f2099c0a38f6311ee32045bd4147828e020462b89550f8e4cea0a3caf911661034570837107a6264c9c985cc810302040a385e1117e49ca2f0cb770102051c9de45cd876628da1b5c0792bfd0846b588c28828f173456381470f76084465088b3244a2b841e984011646411457c4211828e1eec8848aab0b9a2b1c0a387bb17a62c8c9df8f8507ce084464a8ae111860174a528ce88423051c3dd8bd316d2020459a85cd158e08441b5907301f61c72108c1470f762f4c1088b688b9b051c3dd8bd11ce64bdc7c2421198ca5a620a3c081166a2dec108814705372da4099829a86db2da414dcc652d4a35420a3c081029e2aac0298211168a04cc04c865705360a0492e8889028e2be49c98b2317322b841b88bbf1152112c6c98cf501fe241a14dc211168a020459a8fab029e2aac3c58ac7008e0a6c1c2916f16460f9c82b8ac716f62c8c1a68a03211a42c42f0887905f2178c943892082830f9c09f81411aca032c0ef8a5e853702040a78aab166a2b1c0238211168a2b841f280d3053603ec09f429b810208445a2814f155604cc04c865715c2034c14d869b0aae2b1c0408fab029e08443db940904ce219c57c87a90a22089c846429b8a3e19d2108c08104222224563829b22de30a4288814f15c221ec57c85cd20e6099c4f8429b96f6020459a821111122b1c77f8b6929860db414d865f15562f8433e86c11aa25554b52465f9ec65abc20984e32965185680993491aa10a6e460946705364e1a1b6c211111222cc4c983fb080e1464460946684232dec0408b35164608445b48903115a1f0c7d591b9158d084610887c306da51b4460946886db08443e18081029e0db423f865f10f511fe81c83f5216e420c2a1931286db2c8c040814f155608443e18ac707ce2dec1a6836d2072091c85b8d3500e2422c21b94a509910db630a855504221f0c5638081029e2c8c5bd8ae110f6152c3cf95a906da19fc852876f0e6e4174a058b0e86db0844040814f10f61e7c3cd861511621f0cb58875d25561a5c2ab88e308fe0db446248e39182502230ac55504221f0c04088ab07ea3864635879f20e64aaca2f83c52a750846040814f16462dec45988ad11c60074108855507fe0fd45638ae10c2a1d7439b867f096a0174a528fb48c2b22cc1fa814f0d321a5c1e28e19189e152c30a8953255601cc94b931692a70914a8d830504490846040814f11660f4c57c939312a61a6434b80fb0aae08424a9c8ad0eba2b2a471c081115a238c3ae87370cfe41fc2ba94be91c722cc34c88e307fe0fd4a4f812691c71a5c2ab869901f622cc1e98af9272608467d58e51077502063e092a510a6238c59187c111660f4c3c58a03168a06941408f6107fe102c57c939315c20dc4099808112a6195c36786cb23524f1449089570472084445449538f8222cc47181a507fe102c5708b451ec22aac06988531646020432b8677209a4f12471c8530f8222cc5e988e319e20fd45558ae127362d144a9851f022631947924953a736214c3e08bd311c633c49df88b325f62da42d481330c523194b52875491c71f044298af91f0a41b45708371128e2b1c4298b230f8222cc1e9852c916f20f46f148538f8230a44e688891e911d0610f82788e3b011c969463d80e64c0c0d583aa8b2f3b9408a403f807e03543878f430b1b101caa688b2807f3d0c04f80d5118600fc02e453b87ce07ba263c59b0d0903562638f42819b033406a8eb6898f230c02e84c7051a027a263c58d098e231c48187c9244e14ec461805d1496315402989c3117e048c925458d9186017429d930f149628942c6453b8a7622fca46453b8a76163452588c300ba10fc38780030bbe1e0442a80051a12027c9bf83f51dc24814abc89e509de325c94f8c01216221644f38b4901521c84688453b898e231c4818a4b1186017421f88bf0f9252340028d09013e59f49bf44c78b2e14ec98784c71c26163229dc4c70a7659e467c8f42898f131c71591650fca4c3c52584971fae1c6c9e78d2b1539163655e871b1571131e52584c700ba16349254597a63e52322c6c58d16ca1fdc98f8b628b1b165c3fb871b263e2d3229dd5551e85131e4618f428763163420a969c86a710141d843078c662432161c5731cc5079e3808c6882af211c78992431f6221d438b8a548143013c1fe81e700e6028429d828904e652b40ab428985820c1c16141e78a8a18f42d441e596ba02660f2805d03ce2aec2638b57051202645af8353162e1c7456a823306e60f849a7471d814a2d540f3828916b60d4c58b81e500ba2aec5cd8a2515d9)) (q (ReplayFast.packedGroup 6 0x22e458e81c50fea1dec6698b130dee44a20e2c0f300ba00345ca8b1a837723ac458841324fe03cc8b28ca3117a0712040c06711d603cc00688b10f821f340408ca3082649fc08c80f31c7e03cc4258193117a09a2040c067001a1f340798079295606ec0408aac8377019c07988b900f252ac00687cd037622f4a9041bba85e52ac00687c101e638d400687cd01e6020645e926e80f300343e687c101e601e44d388b9010222f402e84a124d62b245788d97155d0206079800d0f9a22e4780800d0f9a23ac45883d300f2269c45c808115822bcc9ec8ada810303cc45d800d0f821f3447588b107a601e44d388b9292e3e6c04c808113962abc5568abf151e0dc43fa88a9234e198c332826d04d6242c8c0817d14cd020600687c1010212045784081934e12042218ac880f323ac45883d3001a1f343e088bb013215f43a480f3117a22e402e949700f244c4040870f02ca5774a028c872062155ca2e869d01f6593a0b2cb1d02bf3b8c58f4081ac4a40c47719405299a574c3fa945d1ed6057c54740799f361974b12903102ca1fd47718d5b1a062aba033c06701024afc03c813318ca2d1404c865700ce0a240dd8ce1128e2aaa0ddc289070a01e40998b450132195c9f581bb17be5b320ddc28900f204cc6328b450132195c0dd428980ce02043e38ae1192a38746508f848377019c04087c700f2316c1b88cb68103019c03c8b4501022dc45bd81bb026620e4144809918ca08c4a50838b17e90a260338c5515c20a2497c80668377019c0dd92f900ce06ec62a8ae1051301e45a281330132195c040828916e106ee03c8b4500ce04cc04c865701022dc41188ae103760a268f28af8837701e4033823115c202045b894a116f62b1c5a281330132195c50190e9213a5a5487f8529019a261c2888b22831303ec4da41478d9e19cc0c486ae80cf019c1448401028e3bfc0dd81211fa62e1c7fa83cd2b8645620ddc1bb00f22d141b58b34828f0a240dd8099166a01e45a2829b028e37740a78b5285372f44144c079168a06ec04c8657010258bc5558289226a2b82144c06707ea01e45a281bb0132195c040962f16e21de427a41bb80f204ca0a3c36d16f5019e57c8b3500ce2b1c1608ae126d62dec14481ba80cf01e45a2808100ce58bc140939d00f204cc04c8081168a58bc2068ca311661f4c47a917916d1019e57c808100f22d14b178b3516e22aac0a38b2307ba04cc04c865705360df4192804717ea019c82b90d515150c9657c8aab05822b840a38ac726d606ee03c8b450266026432b808116e21de45918af914062dec7d588a92376383c5d54147966a051c5bd828903750b061b8829b80f22d140408b7102661de45e080988513104403c88b111f20a6a0ddcb3501022dc40a38b7b00f22d1456391a115c245bc14d414780f22d140408b711ce6387456391a115c101e614480790376051c4e687c71f090a2603c81bb028e020459a828915960a2c7c287c901022cd4144814700f206ec565828b0b5e1bd43b5855716e22be43bc8d13158d0a2e47b8ebb206a22b2144c07915f202045b8877916a60a24a838ac6851301e40dd81471ce61f247c2407981022dc40dd828916d223d45cd8c630fca528459a828b16a62fd428f91c3013201e4696428b83760a245b488f50fca02045b88c63173652840a38ecd0a3e2fd2144c28901021d240dd943d1cce051c02893bf0f8e318c64a85cd058223041458e8f0ead0b063a481bb287a399c3e38c9518c6173446196a485130c945a98749037650f47338ac71646051c5558b35008e0a243878b070d310a260a38aab03760c945a9943d16461d247338ac707ce4efc743906a84af0ffc34383a105120b0412b8cbf17a90c960a38aab037650f459187491cce2b1c1f393bf0e361a1c3a987570d8218a41928b35216a011c0a18f8321ed0c960a38051037602045b887c72276325428f8d6a83772dec0a38aab01022dc45018fab0ef206ec04c8325158e17645a98c8104ca098435b45d9810217641928ac716e23eac30a85111b1e2be230ac0810c2a429c2ec8147064a014456381bb16e22dec3bc8fab190a3624640855715f2096c34d869717d20fec96c812927ea1d0c30b8e431e063c1415793e3024d18561928ac703762dec0a38aab010215f4939815316d2530c41c86148bb30c940dd80810bb215f493987d302a64d8a2ecc08116e23eac2ec8c848d6f557c6ea810113691766040814715560c945638b2307ce2dec1a68b711f56280c6ad88791016501c404860711820174a52826322fa15de31c805f13450c960dd809901022dc43bc8fab064a2c8c2bb857d25f2013457c939306e23e445a98cf51b3e32122bbc3250376051c040927302a6399c2d74325850206ec04c808116e22dec7d58a03098610447328b3524e6054c5b494c31072354436486c50bb106ee04081bb214e0c942bb912d0f9a4cf22bbc5771186517a2bbc8bf0102519c41d8c950056230c33e86b700050c960408325117e20ec806933b07ea348a192c0811d0906ee0408b711f5615f40dd966302a642d464241bb8afa02043a481bb1d0a1f4c6d641bb8afa1d2479d814701022dc43bc8fab15961bbc0dd85570f5d051e04081470502251c9139165166a1f242bb8af9064a2da448184c300fe2b84742837101022dc43bc8fab16f6) (ReplayFast.packedGroup 6 0x14b446589f3119e0ee4407880d08ae129c2548da714de1d520cac8c70cae1b5c670947682e3032c33481330132195c0ca81710dae3efc66c821d1ce62b948f28b1a843b251c7af42078cae1b5c4fc8b9c805b04cc01641958cd204cc3e68c670132251c06586d718aa05de38a9613152105c606586691ec205c4739811302ee04cc04c8f610dae1c548aa8d61086e408454841779ce60e3c5664113819619a436b81130132195c4fc8bb682e3231c0b88903205d05c64638852819719a4065817116ca05dc1038ad7034a3d845d7819515de447410e8b18832b05dc06581710cd206947b088c716ca06549d3420782ee032c836817116ca19a44638231266a065610e890282ef53240b8c6690266032c3e389cd02e222cc1fa8ad7163246cc04c417195de0a841bc805d01961f1c459829b15ae102c0b888c1215505c657782a106f20174463866901961f1c0ca829b15ae04cc3818dfd139a3b447f1920700e636dc65088b30f461e9429e8247074a05dc0b882068543032c3e3829b15ae22cc20592c3139a2c64577849707a60ee214dc0cb139a2c645778497070a44748f18baf128e4b0a0f6cc35255d06563348133298a00fc06587c7032a2a840f688f717e2335a0f6c6691bfa02645a48b191fce233c4da8ad7086e041c57792db2b4906563e396a70bbe468c4a38b1915de103455e91b515ad032e0f680cb160253240f680cb082619a445981330f76065404c41ed8cd208ec0f68195832a2d920f6c0cb05362b5c3348d3f03d90a6e334823b115e2a8211dc1330131032e0658ad7163219a409986691fcd032e11d8669026602640ca8b650f76195c6fe8b19165627bc6508aa105360fd4a148df71e3e19c44659263119e30d43c280cb05f6246a14dcb650f7632840298669154204cc04c8dfd0f162cac4f78aef13860f7455e825d808e415c32b8df71e3e19c446588cf186a032c17d891b184636a211dc66903db04cc04c8dfd0cae19a45c7419583da2b5c0ca86cd19b22c620f6c8c710de06544818ca310de1b3459589ef1542370c5b08a45157a40240e24195832a21bc463966303da195c4c987c3234a045402e806b1182222a0cac4070d9a232c4038b61165622cc3348133013237f432b86730f862af44379009216241943348133013237f44f786571bee19c44678dc90a420654490891d121e265c306421d918e214c0f6c66902662d5459586570d9a370c5b089ef10de402483e8b4903da19cc5d7840700d22af414c88b283db3b9455e902f16563d8c55086cd0cae0a743398aef18e62eba0e2d0b120ca27520ddc7150d9a195c4258d5115322ad433886732162456c83280cb1a1502064658dc928262a94597829d1581003603380f311d602040dd81c5098609a419281ed001a1bdc33e867f003f30742fa9516801b0174475800d159e22e445d8b2f2dda1e04639894c801b007c568821d001a22ec04c400d91d622c432b800d07fe573c8c4400d801a03cc3e9421d8376007c5488ad1139e22ec10e82171172044456d8aad008e30042ab855d0ac21a6c07d8140842f41f4569401f91d631cc47588b1117203cca4b805d092206ec1e9840b003e2bcc5748a9313a62abc1a6945d008e415c6ad87fb0ff224945318879099e256463b862d03be08ec12e8a66803f102c079829b07a6017407988b9292e34e4000849106f20ee420588bb0132130c0dd836d1152085c1508aa515362a3c7f98d5b20c643f400f42a180ba22e420584c320620f4c02e80f31172525c69c80ff000222ec04c83791fe6102c1b688a90f12242c2618d1d2c4243f400f82a086db22ec04c80f306d907b6192826900ba020403388eb01e62b7445c88bb16e602640f68b410cae31cc7dc8af483db23ac45d80f303761bdc0f68c73169e285c57a432584d2019c192805d01e658340064325838a09a402e843906e6019c4758325090e1bdc458867f07a63a62243c05d08720dcc26181bb135a017445c88bb01323e6c200c373289222a432b86ab2ba62cfa192c1c504d2017421c837300ce020445c80f316da22ec5b980990ef63fe40a98f91169d09a645e8066838b019c45e80670102071413488eb116210441e9805d22de144485488bb013222e4079832506da10045ef8af2880312845ef848686db195c59f8ae91fee0dae2408b40864b06ec37b8aca84d3019c04081c504d222ec04c88b901e60c9432e8b4b0a224954898432580ce020402e81c522de22ec45c8325169a55f45ef432581321c948ec8373051e2f7c59742c183120f2a134d16f0f1622ec04c88b900ba06ec47580f304d2054c28888b1215210441608a9115a6425456442c181e60b0432e88a90ef62bcc84a8aa485832d345a78443157109a63c580f311720174475826916822cfc021877b11621044aa9879484d322e40dd80f304d22a94553854d1a0109a645d8099117209a45678b2f06e64012134c8bb0132195c07988b90a5e44d4134429b8fa60032134c78b13662b6a0e2c8bb00ba23ac07981c5117209a458d933518e6059200fc7f300ba2e7c00f87e305962a14359872b0e521b3c5eb401f80ba23ac2178431086e3c5400f8d34851316e42d8828884d322e458e80f301322c7c3c582692c0a2c4a144c2c91d6d09a647588b9163a1dec3c580f302a62c54639865d2d4107160798b1f1622))) (q (q (ReplayFast.packedGroup 6 0x538412e81c11536408c14ed22115d1097600388c729c22cf40998b3904621b443698b13089e278c1c28ab72aa64afc1f090c9164a245449c8a871b2108c60038cd9162502064878998805b0d2c7044007805a02048b78006805b08c43348133005902ae05583ba805b0264366802d14ea23047f74231853a02041188669005a29140038133013209740a789a515ce41f4575429d8cd204cc04c92fd01010976334813301320204118802d148a09745598a9716222b944ed903305390976118802d010219a452281330132385c366878b07062b0c5538b3113f6097457a43838cd204cc04c86cd010200b452281ed03f507d661a805c805b19a409980990cae1b340168081000e45bc0fa42f180e258520fac0070cd20204099809911ea31cc9168669026602643668657118e048c460805d22aa51d48b98e5e835706ac3bb41c583ea04740ac401b80365672040c1c52c92020404c86cd05e229d20e2d64901321b3432b808104620712178cda1255d0a6e83e88828477179c33841c595b235645674081918e19a4003964901321b340e286db010249544e48177000e020492a964901321b3425441779b923ca2040c007046208ecb248099038a1b6c0a785191182525c36686571e0205dc040423b800e1b6c0e2964901320bc411d829a85e3001c92a9259070508eeb24823a853702643668231118e001c55c8a3311f23d8c575866905e23b5211dc2311dfe026436688c7000e37c4671907d136a116451380fb195d0716b2480990462071411d8007038a592404c82310a220a6a22cca9d20fa2a620e2c4870f861eecb2480990462001c33488c70a22053c70281c5236629044608458838b08c424387bb000e053c3e196490132273c5678aad15222b7482a81c4890f592404c86cd000e21f45e9848728fe12a64609500890f001c5e9887d24ba064c02e88c12366116658f923116390a6e8d98e248477085c56742318cd208ec46380070536214c36d86690462069497c89c90d9a54046e488c11e510e0e3508383159a2b4c5488e4d15910e0e1c191b3152d0e0e36691b319c62c5214dc007257e231c334823125220a6c192c28d00b908c662a8230853719a409980990d9a08720ddcc55257e08c20bbc029004a19da0b8cae71f722cba0a3c05123fe4aca089ca8f1c222aca065ca9d19e22c9a03acb9f0705001e03a803501961b5c003907b1ce6044c08a821d00b9044e065866900ea00d400394990266026438a86570f8e41ec1fd86d7028e50a433888cb119e1ab450a85db0f1a0bec0b8400780ea21bc06580072c92026438a86d717da044a016c7bb24a5001e0658669005a032c32b80350dae233c21b8007159a0fd4b20400781961b5c4ed807510de3efc0034075806a032c33486d702ee00fc0dd813300ea1e2c14d88e924560c9467888c1124d01d633481330132231c948888300ea15f433481330dae23a469b819a864b3544593819b159d0a6e334817702661a540dd80cb0dae017408a87c324a506ee0bb88c70cd206ec1188669026600fc01a80cb118e1b5c4a085ce837700d41fa88b50cd204cc04c8177007e032c36b88c7110601d44a38ec128ed05de01a80cb0cd205dc1fa813301321c540dd8e65148a01d20ddc13307ea231c1188eff192a31cc3e9890309c6018c62c824f0f3a1e7c58183f5210613bc46082c315f61d0c85e869721b243ca0bbc177006a231c0dd8f73120601ac52441bb81961b5c46386690376069453a88c127e906ee33481330132032c0dd829b166105de01a80cb0cd20ffc73281770266026414d8acf1f7e2a6214dc0cb0cd204cc04c87150dae35444744195a47e24a20bbc66901961b5c08c81331a6e49645968f711aa100d60658669005a032c36b88cb0e2a195c35685dd119e0bec357818b006a1e2c0bb80290a0e017c4c685351aa238a4600858882ef032c32b93a8806b00d406586d702ee592404c819501961c5432b84c30dae232c53a88cf0d5a1abc2ee87d903160bec0b88e2313be24943bc89851152340c1b88458832b2b9c7118af080eb1b5c8058d5100e905de01a80cb2c92026436b8a750fb2233c46582fb0cae1c5435686af0bba062c0b88e23162230d414d805c82e32cb44f98d511b51044e3a981eb1add00d60658171032a1f1c43786690266026446381770f16214c77083d30226328438a86570dae232c8aa86ad0d5e0bec2ee818b054200d44ed8acd26e6162201ac715089e125c4e78aad174a162401a892085432b2466c8ae4822705dc4638853019619a409980990e2a1b5c19288c702ee214c770817101960654437811307a619a409980990dae0a8402e8f15186a0de454b836da9ba2aca150c78b0e2a195c36b841f1196455435686af05420bec2ee818b138e2a3c6d48921211e00d62dc80348543195c0a38671184a35842f38b8882ef032c0b881950cd204cc04c88c702ee0a844e68a2285431b5c70e848728e905de0658171054219a409980990cae1de40bb836d1a060174243ce8907bb2304091436d819605c415081951c3a19a409980990e2a1b5c192ca93040f35845724177819605c40ca8669026602644e686d7040e05da150c1950f8e5a9c65086d72a020a6e36b821d918229d20cac6690266026438a88c70dae0694118876525220dc40ca813102324a0c1eb8d3704ce) (ReplayFast.packedGroup 6 0x8145728c0b11ee0a843e18764854302b4564820515ca00f447b819300ba230401e8285115602b4564820515ca23dc60587650b2a2bbc57a8af915e6134c74e831c815b0a14056905b054225543e3898f0ec90a86056905b15e203b401e82850f922bd43bc921f0d02102428f922f15f1081601e8285115602b410287c30f9239945788af515ce141c57c829f91c23a9c5754205898600f414288ab040a3b843dd8af5005a2bbc4258d84840b2abc1c28285007a2bc41028af922562e4c7958af511ea112a142c0ad054222ca102c0f30fa62abc578823301e62bd41a6901d0ef2212c3cb829f190e21e428f80451ce900f67b18ca3115a2b94564803d15ce1f1c8178af515e22e4c57c88bd007a2b9c6519165155e3d8c57288ad0f8e2bd41a688b107a614d201ec28515de3d8c8b2803d15f203cc57a857d1172525c6c2403d99462b248b28aaf1ec62b9445682050f762bd4626803d15e5081605688ad194645942be87d3040a0a14225c115255d0a166518ac91ec600b457240ad889622c42a68af115d2001c57c80f315ea003457789d311da2b94099845b10961de45768e9b0b062b9c32b8947155e0e2c1a690b11a0237d43cb86771902321c35786ad1f6221e440580ad050a181c28696b7218915362258ee10a532b9c22dcae9000e2be40798af5001a2bbc0998e9b089b160c6a8444b95d204cc5768007001a3a6c2098ae515f203cc57a8415155e0d342068ac907a604c44e985830a522b9c0258af1046614d420f854d089611342d4853108b516a6574800715f203cc20a800d081a04cc2c1852915ce012c57885a90efe2abc9568ac88b530f4c2068ac9082a2abc574800715f203cc00684130266160c2948ae700962bc411989d31d362bb432b8af515ca1534225844d0b520e6cafe8d2521fe1e5c3be80cc8b5357f41ba838d1a4a19da2a6cac9155e2ba40038af901e6012c57882332bfa2bd46c3839f06ea08cc32b91f9224a43fc4058d0a8a6b2b945648ae31e2a43d2150c40d159214d457c82a1051a275a150c40d1592104c572802d082614d415093628a6b14d42068ac9082a2abc0798af111723f4457a4535915a2364297d5b50cfd14a6463800d0cd214a40998e9a8a5303cc57a88c7001a354457742a181e62be45769225116622b420688f515de1b1c1504521917e2932283c78b118e21bc3b2417d9e2605f42dc815689eb152c68344efa00a2d0a271c6d30da2212c6ea90b11f1e24745cf893d132e242435a838117be542c2de88c90c0a21ca254c1ff07e6117425584fb11f60bfa24dcaf715522c345a18fff15bd00b6016800c890f1ef42a4864b07c216a4125805088b330c4075868087c34aac84343838b621b2c356434b881e3b5a14ec3ef0c92190c57d89be8463192c8f6821da84e391a0f7c3652acd07a60ff86f71222560c97f867e839707a43a9419582ee231c09e844f000e29a473383d3039606540f7803f04622b2a0f7c007027a113c0e58cd90d822b2c33f80c724ce0e64573904715d5072e14e8a9a832b04f4227828d00ba4e6c4608123119904f60bb8007118e2c6458981ef014a072c1a58947027a065410e434b814a05dc0e5834b15c908761c2800716261f1c0e592a5118e410420b821d0279072e0038b13118e2c641c28e67022a01744608195273629d20cac8c3214502960528177118e04e402e8b111dfe0e0c04c8b19214623040bb8b191566001c58989db163a4664861878110aa2b9413289bb192e233c58a84571d12072c0c88195152d0e0e05281770272275a1a5c177027201744609198814b05dc58c834b014a231c7338007162607bc461813c869705dc46381ef0f92399c5729227152e2c444ed8b190d8e1c547a841ef963e231c0038b1302ee2c6473f8903249e2c4431b9523162a22b43e18139156601741a58ae506e207bc33e86c124bd07be4638e7f000e2c4ca4281ee869722c47ba8be11c3105de1c288c7005a0d2c1c18e7f24ba064c02e88c1067e2c4498e814f1c0a05da19fd25d17f640ba0bbc02d070607041a588c71cfe49740c9805d11822c7458f8ab31802155c2be931d029e1a6c54b80fb008e0e1409f833f02ed0e0e1a5802d070623d436d803d17850e0e47a87e515661b6c6cb8b1a869700b40e08ae506962acc1c186db17622c6a1c1c02d15ca0d2c1b881c1118e39fc0c9805d118607be34788c103dd0d2e0168ae506e207041c288c7004239fc92c80c9173207bc3478fe11186031c89c41ef963a2c7c3fb8bdf223e232a016c02d007b2304192402d94160704016803d01931f0c2cc80c8807b00b492e92590db6113c01e8aa715ea4b145df403d889e00b4140925924ba3a94a6589b72a822efc552402d83821b6c2278749070a064c02e88c30d1e2304a4b803d299627dc56083e1069a00b48b0880d02ee21e492291af0da6126c24c89151242516c4a589510e5218140f790b1152a1ad4965816c807b070436d819300ba0e144608231089e04645538b731c0a00f412ec1df0936132a01ec781158627ec33f9087018e2cc41cc8c011376157401e42318d8233620e0c133046207040038b1304ba0e0c3dd834b10a10e0e0038b1306962f4c5a0434b800e2adc1c2886f189a3974a3e425d800e1f0c12e925d15d109760038385118e125c9138d9c8383001c589844f118e)) (q (ReplayFast.packedGroup 6 0x233428f843704be1b92082c8c10f3a22f40338007156e04cc082855f0986214428b887b800e23d4639817715a1145e003851690a3019c0038c651efa001c59f8dc9168221443e38c9510f921460038b3b0986029c6b08a9a8abf22f40338007167e2c4c1fd82e5a83a4b62082c1330f3a22f44288067000e2cdc59f8ab703ca0b940828ad1137a21eca4d8c4d16810416099879d117a019c34a800706de21441728b37167e2adc0828b4108863bc40d2943e820b04cc0f288bd00ce001c47a8c631ee62c9454d89b50266079403386d30f3a001c55b89e301f604142af8c8f2935157e2af8b9085cb001c59b887b05c921f666c8ad090f723d46318b25167e57ec64c485180ce001c1b7869518ca0b944288cd915a20fd48d194fc90a3001c589907b14e9205e5898b4116762c946f38a9a9013195c38a8d51159e338454c479d917a1e723f2c6c31aa226d4593479d80ce001c734879d0fca2cec0998c6516263df43a981eb17a22a6a3f2cb1311ea38ac3d3c02d15a11e76033800724ba53823c6c00704d11dfe0128027073d1df62ab938b0d2e2d3a3b5c05d16191d962dc85b11d6d026672480988e570d841894729879a3eb44f2471194c648ca381d0f1123902ae05780aa8dc70fcc89b933125d11b2e6888da48d7715c400b46b7810216ea347c377121d199e31a8c6c8c2b091c5de83a912624bc22f6cd110f5d177632593048bb3152c80b87a885fb2d5c2f68b5a81330bf404c45cf85fa413a2e6c87f110223ec4198c6918261bf40fe84fd0ee60ce40eb8625002d16fe47d8ec521b516f61b286e28b5f192c3de88968b53030c1e845a591f6169460986fb0c9220cc3b984eb1139169647d85a50b5231a44478ea08b53192447d927d21b6225497945a591f60874473914b18d1160e2568f1c8a9b0d9420184f88a6b2044531452980e6391c3884521918226f2283c56d0b7d126e1f78afb09ee0d240e3808f0e820f3a225c08d0dea0a7447d8e6b0eda112c26b91d508b730cc827444d874e19fa225c08d06ca13e457d85fd2a910e960ff891126064eb21c8ceff22350c763ca839111990a2e1b295aa850b33941bd83b8840f1f14952420597320adc5388007093507b6003806682c312c427e40e588064b1a05bc06f102d02b60c98aac813319f433f854501ca01ca01ec03d001a2be40568099134e22f47de4099807a2be40798af5001a2bbc45e8204807b02641038a4d117e02dc04c88c70eca23d4631803d1526081c0f681610d822b2c57580ad155e2bc497a90c913a62bb4b7086d10da641848168bd683db02dc04c88c70eca23d46318ae7040e293401e88bf15da07b457596e1051d07b61458aca82c302641038a4d15ca23049c240b78132081c4638765149a02b4557803d15262bbc05b8ae7139a2b9482c92ae816f2bbc04c8207118e1d945268af1015a2abc01e8a9313a615f405b8aeb15960a2c36081ed15c902de02387790ac61c6c05b4099840e02b4557803d15264e6c573831d15d6158c04c8ac902c22bbca9193bb21ee147c67f93b115e5058604c8ac9040e0a149cd8ae7063a2bac57c817704225aca04cc03d015a081c9cd8ae715260c745758563155e011c04c8af50f761b6c5f18aef261e2b9470b81eb0ea6320c68a90f68133081c9cd8ae7063a2bac437907d2a46026457796b1118640e435d8161216d0c7614280ad155e00f418e87bb15ea112c46083a515ca385c72f8f151fb10e96103844b0b320c741d287bb15ea00f49cd8acb0d822b9c203916f00762bbc96a844c88970e9418e87bb15ea212c1428af9015a2abc103939b2826356c9ba916f15c90e961428af9063a1eec57a8207007a02b49cd8acb0d8214644608dc915e50c76103803d015a4e6c56586c115ce22b4459831d082e4aa461488f700ba2bbc57a88c308990c76103803d27360a8483980fb1596473c45983d3080e0c749648186863b00f4056820727364aac6828aee854322cc7668681074a1e9a142c207007a02b40288285053f231c00680f30b490a160798af51096081c01e8ae7050a0a7c56588a3192e2baa14fc8c7001a00f45738207050a2b2c575930f19b90a16463800d15de03cc57a82070d821bc42264207815a2ba40038af901e6081c0d28528840f2ba40038af901e604cc0068e9b15da195c01e8207292e49ac1428ae5134e5742142c0ad155e2ba40038af901e6356c57a420795d2001c6dc420595ca02b4557803d15263c5497640ad815a2bbc0068021118e1d944448a4502ee2b22056c0ad040e081401e8285053e315456482a1032a2be2150cac90d82421c57580f311762bb4b7086c9147d0a7e01e8a93050a1d249878ae503d62b9c14f80f318a62bd214fc28515d62b9c01e8053040e081457c86c70132548c57a87c9053e102c3338520853f2be401e8a9315ca2b242278edb11863c52142c2070d82081401e88e115962be401e8c55032a2b22103c207015b104405688b2840f081c57c8749007a06544b58ac8840f0814470820711765b82103c20511c21d249878207040a238457584111cca540a103c03d152608144708749261e081a102cae902662bb4003800d1d3608145728aef007a5a5c549420595d2001c57c841123921f3457387c915ea1f0c578829f08b502b63e487c30822302c3b2403d807a0a1445580ad1592) (q (ReplayFast.packedGroup 6 0x231c009814720b604ac90b890329fe088c78393351932097a0a3c105007a125c261801315ae4f745299259155904ae26181050026230401e905b0256051c4e1939b2782088c6878a471932052a0f6c8c1292e3d4c36d8967039b3a2409a414b96d6416c552412b81de470201ac49727323a5c453934c802723040828013006a501409588c10026052c0798067038f048c7cd89c482572304009814b01e6019c0038105006a3e6c095803c829722f40098067000e538400988c100ce525c01a8105007a052c9418f9b1b11052e00988c1280e019c7cd89c516d90426740817c806b004c01a88e10212052c46081c1a66607940cec8c100ce048c28e414b802600d408488c111c2019c0918e7326d6067409ac8c303c9042647080670042054c2be851b02ee013201ac0130f1a39a401a800d0382231c568936b29c100d63c680130266079459d803511822d040218b3b026607947448268806b004c46080f30abe019a009c013021200d4734811103d900d600988c1020a04d401a878d00262304082803d167e0dac55b413580262304082814b0079042600988c1020a00f409a8109029700340038e6102572adcafd8d88821304d4095810900262304082814b006b03cc03380352379052e09988bd00ce31940038816826b04240098105026904ae0848013020a04ac09ac111071e019c003819515a104ae77083d30212004c09981e51182041401e8417117a06ec0338c65000e278c59f8ab716762c4c7448f7d0a5a201446788a706f60df422981258eca1ab2025c0f30095042645e806724b2001c0828013241e001c46093d48027042400e854320fe3bb4009905b24b23f743e087bb029604ac45e8124825701c42bc8ba2824b496482d86c11182019c38484d308260732009c10920fe1b042a186811dda04146b888bd00ce230c09291e725623c843a1801325560b54232824f086a36dca4741258212150c77686811ae24e6c15088c3117a41fc00e88c1011e12ec0928699246a07440954125811e0244461939b1dda470445e86811182041409a81c703aa0494095c70920a215e417087a9074e10d2092d2ab258222ac9894109820a04949cd8109071e255472c812b012207540d3c5750d2d0426092939b020a0424766907320ee04aa084c125034e0914a9d82d711864e6c084810524b209f49508093011e10d42ba83110d2e1e943a187bb0295069e0d381251186079445e8067020a4e6c460803d00e642dc2a596c50af21ea433e8ecd018e1e8c11382410d821eec08c81fb06e2232c3fb8bc9158107ee94c8a80839b04141ee8e3e834f049446181e5117a019c082939b021223040368eed20e641dc095925922a203ac77f867f262e1b040d388e502b6104c4bb8435044206743f987a50f7607ec08c419d95022e4409e412582122304082819d01f65674a7381250e961a0433f81cd00da1bcc38081ad0df2079403388e501260b8421a8489097e596c44486e5115a137c45946e5820a230401e87bb0d7a3a2494c837112c20eea0e6c19d29ce5b140398cc3033a539cb6288c30cfe1b04340959d020a073437287bb0f3e1e6c45e80672d721c740bb8d668e3b041403388c1292e00f48c580550d2e155c38e873f0fee3704560473f98022dca38ec8cb00cd1b96459904b082e30a4b5c41cd8cfe1b0446088e10f86222403396b902ee2f4ca3f419d8d321a6c310939b0ae904260ce80c101861d2c084419d833a230c0e694eb03a21a622ffc1e51eba2d2c6d78aa28bfb1d443a98637269517c66a18b4e8bdb23b447c80671d122cea289c513121d172e58986c3163115e62ff85fc8a4317fc2f887f08a3b3a24b3140a5814a2b321eeccd902790416461810484bf2ae459391b9169d0416082826884472d8c5a487812a1d06d603380f3243904160f2810504be0f741fd84ab25b231f4290825b0bda06d477088c10a3a088c2e5857902523b342a5846d086a53ac0cec19d034219fa2bcc03f2dde15e49c645cb87f64b6412d84ab020a01ac2e5803f2dde15e632e952b0d8e53ea28ec3dd07f604142f68ee104be31f496c88c11d4a096c29088c704f2024c04786e500d652b42bc854320fe14742f88eee8dcb079437288e51d991b9607d89b52ddd0f761ee85ed84be0414460851703ca157e0918e888a2f3e6c09189c516c10f7646088c704be041428b924f12064e9c0f2855f0d8e231c4818f7307ba45a45b943dd918e07942af86c712063dcc60085570bda1f441ee869a8bdb300424e873f263a31343be455f96ca2c645b18c4d1579145e12f81050f76177c2af851712ce2d8c3c08aa116562c644f788c7192a399c7028ad7157a113c602825d259642c42f6455f8f764a9228bc7bb25ee079436381050f76177c28b82a1192a41cc1eec0fb07ba2b345568a910e3a2b3a28bc1050f76177c28b83f5240a279483c83ab08ce470228bc1e50d8e38041eeccd901490a6e74488cd15ae113c58c425f8a2205dc12f925d0db60a6c566905515ba2ab4460834d253221d214dc10507ea0a6c9558cad262a03bc85b429b80e2422a12fc1050a2205dc12f88c703ca2b6458d8b9b201e2db414d8abf07ba356a14dcad917364be402681530535097e28888c70f16230409181771f36097c01080bb25210a3e5698ef3051d097e08288c10f16048c53a86c10cfa) (ReplayFast.packedGroup 6 0x340f28ef30e4a06720a4c02d00260174052849102f205240e0814b03da071c01e8c952d624e2c75981e4838f2884009918d00b9070682d86870026017454781c1116632541e9918f00790706b58849c8297416c009805d001a10fc248834d02963254b5881e50e4a197426483e7138e06762718c348297004c02e800d087e457401e402d82f20524016814b03ca5ac40ce8c9503822ae2016c0a500264db40e3802d1559071e009805d001a02940a4828d15a6053c702800d189a04f456d414b8d42004c02e800d014a10fc24881790292416c0e3814b15722d3c77b8a9c838f05e482d801300ba0294248803d1c2e0de40e38ba51585071e0bc801300ba416c70b800d014a10fc0a481c1157204f47418ac08383004c02e803d144a02960e080a503c9070655981790292004c02e96b1033a2c540c98acd20b6325454b90e30079067600994d321b24f1a052c149162205e4009805d0d4241f458a814f014a3c5470b965c814b0034052814b829e00344638013207242dc03895a9029623120bcc00d185e06740bc801300ba0704006419d8292054c0098119033a42149b6417982920f4ca214149801a231c009814902f2071c73f81ed25060f6c1f3803d28ee4d0c07880ed25760c344d7868483db28841f38ac2838f003446381491cfe004c02e81c115862db486492f50ef227ec510843f092205e4684942d24963fbc26588bf05fa17a436081df00ae173c27489690412217c16887af085a15945cf41c1887e12447ec9282833b004c25c805c82f305240afc00d118e05dc9484149801a1d9c0bb833f1c7d04f609e801300ba054c0a78149207242dc03895a9029654e401e907306f2424a0a5d039216e093c2aa83f5192a480c100847f00760b64112876f04ee01520a4c01300ba1494006413d8026017400692bf0db623d40108177025600f445f8f7318e6079454895cf15b24f9455689cf159e2b348648491186a26ec368923909d104ae47a88b100424afc009805d001a0ecc25080350d8254044aa801300ba0de44638c3506da5622082c01300ba0ecc082895502290416079801307662b2c360958900260174250837906da03cc033801303e9013645888ad22ca102c01a87c3206a3b3201ac67f0cfa05245654013820a00f4460801302965b7401a813d11ee004c09588bd00ce00fc0a58105007a01344e68f63156a55cc547404d806a04f447b88c1139a3d8c0268aa527622a62026c105007a099c02683d706e2041c1de413d8256052c08288c102be04f435e415f9182052c0828f00827b22f4033813d028f1b1c09a413d825622f403388c1002600fc0a38a751aa237249278b2e806b052c082804d006a230458e813d00ce03cc0af414b8296019c46088bb03ca00d40098965162a197458e8105007a4dcc026414b8256013401a80131182231c09e8411111239cc7328a3a82570134006817711f239ec46181e500262304082803d02561974b6e412b809a041401e837111824ff40f2800d009a05dc614812b11f2041401e8371070a004c46087bb205e127476388a90e4a4b92095c04d001a16540bb404d82960134006803502562b3446387ad148a39fa0a5c035025604144609199007904ae02688c1020a00f48b78adb2516384c556404d809a041400988c1025639cc0a58adb0f022734667414b81e6019c00988c11dbe34fc5f182271f36048c3e38795276504ae009804d01e6019c01f8007006a041401e8b15159a2c4c095893325722c44ab98a96825700d458c8013162a01340f2812b1ba62c42095c0f300ce001c01a8b13163223043e38e89254a048a026c03500262304082804d163e2c74566931d18aa3b8a026c8bd1182013476f812b049a0702095c067028e101c09588b2828f001c460813310d504ae082801300ce00fc4608f01292e4f04203803d28c201440958ee10246067441d947710e607940158e751e5904ae46094970026041401e87d309a605e424e40bb84420c02026c067000e004c460929115a2493c9f440358f1a22f402680350f165384460803500ce013459f80bb0266336c0108c648177013409981e500261a5446080350ef21e2c082803d1e3642b43928f91000e06d41db868c809b01340798067118200d43c581c6809b00d43c584c300262304a4b812b0176003445e81771106376c02640bb806a1e2c460812b2666051c0f28779117a019c05d84c30535051e01a878b118222f4a03412b918204147808035117a34dc033403584d2041401e814703da00d47e788c102461fcc082803d092e130c0098ad325321b6c56b8a5324b2378c556936f28662e9201ac14703da2304091939b0986041401e814703da2304091905b0026014c4e18e170256525c0a593c1007e00d2095c1051182051c09184c3007a07b482d80531386004c36d81fb1186051c0f688c10246079436d810511821c340098dd31f3e04aa0fdcf07165507b64608123000e041401e80130266278c34a836f13da2b44a7e81330026041483686a2828f041401e8007002623040f6814702662ce44f18b3f166e398446588cd1f223a043f386d308a20df43b24147918204145c88013028e501456c8c552765051e4608b9103da004c0a386db02964fa471888ca8297041401e849700262304522876727ba5a120a3c4c3020a00f44608b9103da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53e0bb88bf11720084009805d00ce053c0cecc65000e58ca0bbc01300ba0084206817700ce001c0ce91a312aa078e0998b1318ca30d20cec0211206328a0bbc013007a067402e8021081a012c0798177023204cc0f286951e86340c2878e1b0d8626d46a6875301f6031c0ed8154833b00842068ca3033a4c320e3c04b03ca1c5401081c70d860da42fe932a838f07045a041c3909a1b1435841c196262c948dc8ab6820b22ec0218105010906ee3f490cb0fcd054e009804b03ca1b1c7f7414b80ce001c010801300ba539415b411b8eae1d4c36193a48097012c0108b1902962af4009805d022a0fd4512803c809700840a9811b1692012c0dd8b648097052c0e0802116322af4009805d069a2d8408d8b490922012c1f38131146a5a742648ad7086e0abc69a8227052e096c5ea857f0742539a0e0c02102362d24009805d16321244025814b157a0f9c4f7878b03822d94804834d1ab621e426484cf22fa48f42f1843f03be20643c0955f04350706010811b1692054c0ddc0f300ce00fc8208fc4823700840a58abd009606ec7708b2b008e2c641f3801300ba06745b2905d15ae0a6464a811a8377004c02e802116321244025814b157a0f9c4f78b6125ea06745b29009069a321c6ad8879099e45f46ba860703be24a20cec02101e6410404e4179947a41e44f241538042228c0258b1902962af41f389ef002601740a98b65069a124480487af0f62356c43c84c9099e099430385e31afe077c5334153804203cc0a59041165602745a4865d0ac6079460090708297008458c82810296054c0bc81891cca2cec003806701e62d94009805d16c227bc09990090ef2079432b88a9171e32041c0826e831300845274179809604c420580130042052c0bc806711c21d120bcc02100260174205818882a7052c010801300ba04443e18067180606220a5c04b02620084009805d029603cc03381791cca054c0298f390313001456b417980422d2400983ff0761054e0108b61029603cc0338007007e004c02e8b19087e2d244f78e651656158c24888cd186a3acc408881314e60634a9a8cdc8297052c1ff802102a6598c4818e7082a7054c0afc8bb03c9054e010814b169241f497c8b2a829700845a4804b0262004cb4e404b8042054c5a4814b1542012c4a38b2b0ac630047c041538096052c0108aa100260174470811102662cec5b081e50ef2195c45483792af6025c01e404b8042054c010815f1542052c0bc804b165604cc0f28abd01e628848d28299194105e6010815f167604cc0f28657002601740a580f314422af4550840d16320d344f78b610ef24f9c248884b28ba4bd404b8b491e8622a443c9163190e26546ea90b12abe0e042f1880b01f62e7c5428a83218a07740e1415f82960084550815f02ef263c304415f8042054e55e814b01e6288458c801300ba417456b414b82960084b658aa08297052c033414f8bbe0084009903d01da4d0c77f82af2576131a0a5c0211542001c59d8b19002601740028ad7081a40f482d88b31dfe2d843e39007144104f604e802107a638141df944281930fd404e801300ba03245618b1f03da288459881eb008e425c21b8d35044e3792064c3f501922c4404e8021027a22cc45887d30f42240a09ecb13026604162d681e481930fd477f8021293a004c0648ab5151e18dc0f587570e1e591c96e40c99dfe0084a4e80ad1532212c8dc40ad80261c6402e409d81e6019c056809d0f76004c02e88b30042032408a40ad800e008400980ad00b902760798067000e0084009805d013a02b65898b3b02663abc61a409d81e60274056801300ba019c010810529521244a92877918122c6469489bb17d5041677f80212d5e004c02e8067020a1f6445f908903ca04a4a088c09143204f4363871517f230d4ac48ab316224bd40a4d23f151904f6009805d0ef227144088a19181207940108abd1632161497a843f00ae1b0436989690cfa247428f88e50f2e180c5038929025705a4216410580260174010851702463e6c4e2940f163502b601080ac81930fd4056c10500790276010802d80262922010c00d000e00b404e80ad15a2003400388c700422914a7040ad82ee003204ec00d000e00b458987a7005a00340038ab700260174589843f0922231c04e81bb01922a6c1f380ad005a00340038ab71626027446381bb01922a6c1f3801300ba124443d95bc8193053c47a8ca2813b00b40068007156e278c589801300ba2cdc04e83db07ce00f454d8f7311ea2d0409981e506de1a540ce409d805a00340038b13156e027401e80c907ea2cdc099872903120792064c00d000e004c02e843f09223dcc47a80ad9fb22d0204ec02d001a001c009960f00b900b6009802d11ea008445883d3013a2e6c206803d1e2a04ac052c01300ba00f41bc8ba51b9a17aca82409d801a05dc009805d159a492c006802d02ee23d46318acf0db6008445883d3115a1fcc09181e3027a085c0f2402d805a0274052800d00260174056828d27ca231c0649544815b00b404e815f014b00344638c55148a054c441409d805a0294522809d001a00b40528a4518aa0794463907d214d02960af802d001a004c02e925d24b200f478a90a917320a345d38a90805b0034009805d014a00b40c9814926da02b46268adb117e273c343801300ba) (ReplayFast.packedGroup 6 0x1dc0258a53128e3a9c567404d80160084009805d022a029402680850f860444913814a814b004c02e804d02660794042803d014a002c85480970096046c38a81191096257410087b111521ebcb7696db27b65b242b08c09179d01360528085012e008403b88e112060132052c00b0042004c02e8115014a025c01087cd1311029604280131e2a0084005805d022a251c0528205029a5822052c0130042002c042805d1e2a42a409981e51eb258c2042c00b0042004c02e808525f20452042c0a5009619a409981e50d8602140058021015a029c40480a5010a02b4005813d012e004c064805c815b0214052804b0cd204cc0f286c3000e019c04b8111015a04647fa870f1aa2197c59640ad814a001c033808502220ffc04b80ac8193288456e95cb01a60dcc1cc40a580ee0ffc042800b012e012c010801300ba06245a08ad11626414c54d83bf0cbe2cf204fccef0375021604b800b004201dc97c808515a6027c56790552135021604b800b0096004c02e8085163e2884ae58c78810b004c02e837300ee4be404b804b004202148b29259120622ec0f28c0d014a374c7ad8b2c814b212c58a8b271c362d2ca2489bb1f6205a40b1810c810b01dc97c808502be004c02e804b0e2a089454c9053162102765cf81c2812f004c07980670016012c03b8bd1010a065479940858042399a03fc013064901de010802d00170084009805d0016103403b80f32346019c03f800703c501de005808500ee263c0a74077801602144a3840d1dc201dc7cd811900960084009805d0266079404e80070cae340c01e8097036a096c5ea80fb2086406a04ec00b081a02144a38ee100ee525c08c8b130086356c55b408580ee525c0058119009601fc09981e5010a1b0c5928ca1038233dc3e18042810b002c65080850fa601fc09981e500ee002c08c813100960084009805d013a2c9459796ed02e2029c065871b2c3603ec3f2409d80fe04cc0f2800b023243ec02540858f86002c08c804b013a18dc03b807f026607940429497020a21ca04ec07f02665bb403b8f9b0016004c02e817702a5021603394071d1101fe0058021207a3bfc0fa807e8017002c04e840b010a029406a80ad8312046a052d36b0139021604e800b00a601dc009805d015a021407987c900ce3ce4091924b04422c52042c077013a02b4005804b292e4c7406481e501aa046c0898b31164e429c04280a4822741f42f840d5813a102c00580530f86481421040c9881622d499940ad8096008406a8f411176019a052cf9b05020e14009805d0e361974345892b0ac6159c4ef8b2f165a3e441bf8381122625643ca9621046d027603b800b015a019c064809d004207b405280132a5e32543dd8dcb27650326056806700ee012c010801300ba240c4588c7307a600f478a8379077205941338e57151d02b6009805d015a00f41bc8e1700ee22ec00580f3292e012c78a8f01077205940e380a504ce2b2c5478ab50d82379a056c04b00ee22ec0f287150226002c0799497033a1e84064968504be19746e99391015a2a62089c07701e6525c45d81c70017002c62a82870016044c079939b0295044e028800b02260a7c13d41138042493c13d400b80ee3e6c025801300ba044c0f2800b0cd2001c361865700ce03cca4b821707ea4be4394931b04123eb485e81d3116612f418a871511520e047288c211aa61ab40b4850d0c163c3210bc0770226079400586571f36004c02e81539a0600f2089c0770042004c02e88bb18aa019c820812307a60fd401e8f1506f20ee4925946280171a84005811302a632543e3819d80ee525c1fa86a11f36008400987b10f5e096c2ab8bd5217a257c0e987430d2e04b40bc415380ee2cfc5898b3d156e054c07994972bd22d02089c00b07ea3992005cc550026017401e837900ee3e6c2be8e17033a2acc4e58abf1582122c089949715861fd41dc826b1bfe198c332800b131a1e4c52a8a60833b004c78a8e170026017469e803c8297019c0a5800716fd046e09981e5009600840ce87150d86172c54d8b4103d6046a0cec04b0266079438a8021033a17f4805419d96824e943a8407780ee04cc45c81538042004c0ce805c80ef085c62a8077273609040a9811381e6004c78a806700ba00f41bc8e1700962e940894241842e00841fa88b92081054e45c88bf02a6019a10bc8b9042d0896425909b1a85085e10b801300ba22c463983d308163c54112965c842f01dc010890303da085c0c4809c842f085c1128b14842f019c010803f120601dc02982171e721f24110822580260174033843f00962fe4111c8bf03c90886029804b152e2c4458d95730ac600f4a8f8256842f01dc45f806700960794009805d004200fc363951d0cba374cb6b8a9920b22c42052c0131e2a385c05241ed80260f4c20583f5013a3c54052414f81da10344598021207a004c2cd9143075a4aec34240778042004c02e807720b604cc45c819c80ef004c02e80210fb2012c0a79099128e079438a8177007a07b4079811903ea080468186630cca195cb7696db13c656b442596351d0226eca868fb114d6002c03b81c284033a7c3618d5103f71de459641f5a2ca102490f41ed881a00845344177a13207944a380210026017404b82a30d2a05dc079819d833a019a0bbc04b0e2a0464a7e89d92b5d)) (q (ReplayFast.packedGroup 6 0x401a800d0e92004c02e8067009a23dcb51404d801a0794363800b00260174026952314c90136009805d000a2b7201ac00d000200d4a17943d0e92004c02e804d11120452026c1e5001a019c363801329b2017201ac00d0e920794000801300ba00d4a158067218e4a2c93a4035802600343a4803d03ca002c2be800100ba3b34565907320ee17ec07d96070a9e222401a8067218e49d201ac01300ba000460583d31b990036055804d001a2cec000801300ba01e401a942f17d250f4b318889255101e6000801300ba50ac4c98f6311ee04543e19662806b004c02e803d094255ec56b800b0afa2a8476683d91b8e41ca006c0350156004c02e8079001900d600088f9001615f4009805d11623d8c4568511006a104476690a90dea40d42a194912a7901360f2800b009a0324147404d815a002c56b8b4916c6158c6d2801300ba2d94079804c815b079400080ad01922b4c77985950e4a14445488d5d00790326009805d000a0032056c01300ba2b5c45c804c8157001c00680670156004cabd81e50cae3eda055c1e50d860004003806711da0034009805d0e2a02ac2cb804a8157400c005404b800e002c6a88eb480170004009805d0016012c592800700ce003445d96ed01562b3c08a8f67264207ea055c0010016012c592800700ce11cc203800d165603cc59888bb03ca3de436196ed109619c4b2586ad0c5e0e2c28485db1f522f7c5dd404b80160004009805d00961f0461480ab034a34fc08a40ab94f2000203cc00515a1012e0058001002601740258e731c3a4afc08a404b8002012c009805d008a50ac4b289a700f20452025c00107f650bc833804580ce001ca70400b8002002c02289cd0096032c055916f134e4d74927966300a202b408690bd186e041412d812928421a5c9c688bf01910436065800126ba01446378afb09b24a542b88617292a1a6c7828f03295d041600089a700ce34dc4f9884b01964a0c85e8c3704b604a4a1086970e1e4e2445f80d583ca42c433380a681931d0c04986170e823c149e940ad8026017401e84a106f200044e680ab134e45bc927935d28ee019c06580ad29ba4a0a056c01300ba00f425083790002273405589a722de493c9ae94770196537456140ab819600044e680ab0002214c94880c90159032e00084111cc90326000801325520172056c00100264a3402e40ab8026017446388e1001a0452025c001139a012c00088531105012e00088b9285e2594898404593be00040228b2b0096387420389a7166222cc03390a71096222455a80972162199c05281e5014f1b1c009805d1f1e25d44908bf9152a1abc211895d173d029600084072cb1025e38787152a9a079203bc71f1759012e009805d159e000402588ed009b0014033404b802601745678045000222c42088138808b0004009804500b9002e000801300ba002c0258b2b008b00348b78044809700044e6804b07f6004c20390a908261044a9e805c8097000477088b1181623e4b31400b8d0e00043a4800b07f6012c4e68e651dc250bc033807703ca025c08c804d2505025e343874900ee079400083fb1dc2004c02e8e6517d204540bc83a1043e34d426c82c080ef00041fd8ee1002601747328be9022a22cc95c800302f23c2c65383a1043e136469a404d80ce212c7448807101e20344f98dd521620132025c00100161d24009805d009622eca158fa717e60794158865d122e2b3a025c0010026017402580771ec623dc0c990a720b62b3a03bc04b0d0e019c000800b07f60ecc3a4801300ba01dc8538afd022a05e445f83a1043e079469a80858d8e35b203bc0670002002c83d8b3100962ad434389df07f61d24009805d1096064c5678f2f1baa42c433390651bc201c42a5804d03ca4b5445f86830b1a2cbc8818f0b2c36096c30a9078809b1c6c009805d0cba1b1c80c404b80ce000400583fb0026017473990a7116a01160028ace80170004009805d001650ac7b1806711ee00140228acf12aa3e5c853404580023d8c47b89932856019c3a480130f9a41249f993ad257210dc5fc81e4801700f4000801300ba002c0288045139a012c45d88b9053e269c60583d30942079401e801300ba0de43a4868722ae454caed8cdf151e110c551404b8002273401e939b00ce004c02e9477020e29446e64045807a002c55a8a99020e0f7c0098dcd00b9002e009805d0e36000473984111cca2a6459889df020e45c40f288bb00ce49ec3468a3904d632f2000c001009a2c540228a97010a00f4083800b159a004c53f805c808b01340008b1500162b3403b801300ba001403389471622008645d907d03c90006026809700022d3c042803d014a0f540058013215234ec02e8dcd01f6029c21c8db3045a08d424583990156031c3bf804b00ee008481f8bbf082a25c477d91ab0646184453781db128e24fc0a88b270a4e01142c740a7814e021401e809700ee01340108b4b16da4dfc7bb8aa3128e2cb4425909a814f021401e80a507aa002c00990a91a76096c000805d0872122c03b804d004240fc60780a68003021401e804b014a0f54009805d0872122c00590a90e3637340008d3b000a10a403382131176079432e8494814f1f0c009805d082a0af41138db2814b0214005804d00ee012c0528ad924b2294a052c08500160134569809715ba) (ReplayFast.packedGroup 6 0x97e1f7951884b300bc185425791e6207a122c7c5187109060388354846f1bfc62e41879052061a112cc69108508860e490d2843f4b343498204842f1afc0f242119fea015413a820582420ff41e64201a92e03540798bb500e907ee06a8113143a02aa006d59d0019000600090a083eb000427741cf8002073a0f6c0011efd078e0009382825f000409741c78002284a0e0c001171506fe0008a10836b000485c41a580024d9a0cec0012c750656000960a83270004a794189800212da0c0c00129e905fe00095e682f30004aa54177800205fa0b8c00104b10596000946481f3000407c4153800253da0a8c0010831053e0009338829b000484f414b80023cfa0a2c0011f1904f6000841a8267000420e411b800223fa08cc0011589044e0008b66822300044ff410d80022c82082c001120903ce0008b7481bb000457b40d580022de2065c00111f903260008900815b00045be40ab80022cca053c00116a102960008b42812f000456f407f80022aa203cc0010fad01d60008b6e80d300043ea4067847e537a019ca5d096200ca02ec8c10ed5012e35686b3037e4842022c65d21021aba021c7cb2b0d00fe0008af72c722c8201ec001088100d66ea916a805b00040a240138c8a168a006c0dd0189002e05c85b90b6201d2003c00113fe2c345ba816b02c61d92001c00111fe007a000c035000200348b7800b0afa000c14080430fa601a40338007007e025c14c8b64800f00d4005857d00060a0402187d3000e0114a4b859910be2184422806900ce003405281e5000245bc01e8b650d8e27ec00984070ca203bc0168631184e1d4c91f81db1252247417480730a9619f43d48521074e0c9c4e083310f9d011601a800b0afa000c14080430fa601a4033800d014a0794000916f007a2d9436389fb0f1600b4023801300ba3a2431590b10c62309c91f804504ca128c42c87b11b5222948734045925a24a454a81910b1100f601a800b0afa000c14080430fa6003401e80a503ca01a4000916f00ce49dc14c403d806a002c2be80030502010c3e98069000200348b7804500ce00b4023803c808b002c01a857d00060a0402187d300d2019c0259523000200348b78687007e158c0224069800e003400088ed00cb11cc026cdcf19a9012e000800d22de00d48048687001600fc84d4045a1360bb445f9496808700040068407116500f65a789e71692212c31b8f990c56419453e402d800200342038043116600d40018a21000200348b7802d1542271c4258067007a025c06a402d80060a0401a8007001a002c2be80011326416c3e9400380020034003916f080e002c2be8003005a31bc4d388b300960114076916d2d8a3bfc15a930306a5011601a800d00022a3c0229476807b00d4003800d25720294a3b402d800600d45108001001a001c8b7800b005a079495c95231541000e0058001001a45bc01e8abd006a2b0c31b89cb009a228c001884b13761ec402188792a1a019c18c8a7c807b01344518035000200348b7800b008a000c02180672cc601940f286650cc61b1c6a88035001a000402281e50d8e002c4dd89fb16da34a4009805d143225d401e891d10c2566448440658002003401a80451d09013601a8001001a45bc203800b0afa000c0218067116601343e98ac3157a02946a886c703c90136000800d080e010c458803522de019c001800b00d2598c74281e50d8e35445b687791152004c949805c809700d400680011572220c022c7c31f29000e000800d080e302c3878035000200348b78407002622cc0018839148a4b7201ac0011c3a0032016d07d0015001e000800d006a27f401a80012856011401a8119005a0034000804300ce001c4f18b3b009601a455b813303ca3df442585ed101a42c4053404b806a328c00640438002269c0064035805a00040068407006a001c03380f311da47c40219321145d010e0168035000e019c45d8043194a2d847b8804a808700340008035000e019c0058473080e433201ac00b005a000400689e316762a6c01a80f311ee34fc71580671d3e2cf455b81331bfa26ec69490c925ea00f6009805d12ea298c91f8a66806b002c2be802d2b5a2d040068001006a019c8f8833d0cd500d6016800b0afa04cc2c0402d801a45bc000402ba2ce239a006c001002601740168e73001a1b6c08a400d805a000447b88ad0002003401681331ce6004c02e802b0dce0452015c00d0266000401688f71ec622ec005857d0cfe19f401591d3117e45046b8402d801a22fc006802d0266002c2be800104220604614402d801a00b445d8067002601741468ad6805b003445d8067001615f4009805d005a0a349f4402d801a04cc005857d000200b40c084d3290a104c766402d801a00043a481330026264c459898907f61462006c0ab001a00b401a803d015600b4568807f00cd00f645c80f31682002ca4b804319ed00d6055802d000200d403380f3264202ac016801328f900d603f8ad0805b00d400681e50016004c02e802d00ce431c5698ef3232100b6009805d005a00f4250803503ca003438a8749001615f400080f3117250ac8ab94970c6e3b1c83e8065169a21cc99087f50bfd00b6000804d001615f400680f3006a22e49f4949703ca004c02e802d26424ecc7cd8f670cba2d3c9778b4c805b00343a4802c809b))) (q (q (ReplayFast.packedGroup 6 0x229c079811128c2025c1b8837506ee037403581e3117a02b44028124807700ec06e8371012e071c051807517fa107608c840b9c2603ca172c8a70ce619c462f88cf0a0a357a071d07d015500ee079840b015a201445381130222038c360803b012e0dcc1ba83770ed6107409a403b81c6102c051807501e61fcc1f78421007618f41a982e506dd108636080ad114e2294a1480a481c7102c05683dd014601d40898421012e038c21b846f260611c421295b9014910962a590171e4d108607980ad100a229c089811106e60dd41bb876b026a1b1c20ec715024b049474980ac81c7102c05683dd014601d407983ef24320ea412380e3083a539c20d8c2b06dd10761f78c7d06dd038e3f98c9d07de044409a876b07020dfc071841b29ce0224394441ba0fe482a071c18501c6064428189088817229c0518075022603cc3f988bd0ed60dcc04b84730296057c20d88e711e20354a4b812f0fc6102a20dc66d049a091c90683ef1b9e442c90594e70e51105e45387150d5d028e3c5819301460a0a1a3ce1301b90c96478834684ab0c941688016814703cc3ff88010f16064c051825508271dec204cbc102bd0ace1f2807e84ab03cc3bd812a83871b64b5f412b914e044c088814b02be1b0c1fa40a38f16064c1f080a5025622f43b5815f029603cc3bd81130fe6000420480a3086e11cc04b8373115220043ff877b0222070c35586a70139070e21787e3059a070a101c8a90cc610ac7ef8428814722f4478878b01e6239c3808e490dfe0d8c1018091011e5af465a8d9512861934a0c87cb0d02046470980dd1eca097c0518254840723c44738e4906c61c0445e876b02be1dec3c582b301263b4c2098417040600ac69783f7012e01a41b99295083322a432e80a6882f4eb47fa8097082b3e4c053441381ba465c70984fd09f204642078202856723c44738e4906c61bfc38088bd02be1dec3c580170566104c053865d007a2bec9b0441386c61a6434b84130232384c06e8ff515f63fb2209c017248e026c46a8d1b0b22221cb7342b386c623c47a3864d00d222747228ca906660acc06644098f16064c1f080a50256057c47887f30812239c72483632a92407c1b644098f16064c1f080a50256057c00088bd0ed6052c47880f3022604443f98437182608dc055841306da023c0ea96bd03ae105490a923b01ba12842068408882b03cc08c80691c26365406e84e50795104eaa486410c4a0d9403484ec82571e2c0c9812b02bd10461fe80aa880f025c06e81cf24c90ff60008dda86a311a4078412b8f16064c052812b050722f43b5412b821a124408980f310021ffc088812b0e2a216c42e87dd0fb60d443648a6314ce05a435a88a7086104ae095878b032623640868491083e044c38a80f310021ffc3fa877b02220a0c3f7809d05960b3436481c3124a10944b98407243e01fc84b81eb07ce3dea141c10d0922044c38a80f310021dec08887e308223f3414186a908620e041bf87648507044c38a810d0922104420f86af07fa22a2095c10d01e61e2c1f0819310021ffc3bd811302221fcc45e814b02be1dac248812b11ce1b047248351013a1f8c2088d030d5e3f3406e816907fa0a0c2148439012e57340788119091a01fa208c8a70d5610c204ec7ef0d5a0b34331809c86a3216c42e87db0d6205a40b18bd68257043445e876b02be052c089843711be101c89b849110021ffc088840d123a0d443ee812b172d0d4640081110ffe1244206892512e61fd43bd84090156487c7e1807f0b56425c0f587ef07ce13341658350881b3f340b19534881320043bd8409114e0e041bf87650fde102e21386b488131ffc400892114c61dec214842b0fc60b2c1668169173e2a5453385230ab21452203c10d0ed6124440087ff0ef6044404b8373080e142c6bb440789220ffe1b984291aee296c1668663173d0ff63b5837f000d0fd61fa85b90d590fee2b38fc687eb22a46a9837f173d0f8607980d50fea01d21eec0f30fee03520eec61d03c906e62478169085a10ac26484cb05d60b34453838103ba06e43b286b487b71e0442b8bf685cf1efc1b0951b11320b9c125872a85cf0ccc17343d787ae311445b43d7890e0f8441886b88097308c5ef837d0eca012a1eac3f706ca491c79184fe877f03741ed8118877b2f7c07943b782422e1c4338ff4876321d42f18878874f015494a8016866b14ac19a8dd6874301547fa42b7862e0ada1c7c01d0061012e453804a83971b740e542b589560ad21c5c6a10e8d0e0e350870886df1a84462436d8d421d0a1b5c6a10e150da635094ea81eb1a8407a43558d4217520f2c6a10ba1060e350818281ef03dc0f243538dde079219fc6f303c905ee0bd81e486631bc40f243278b8a0792192c73d03c90c5639a81e486171ccc0f243018e62079217fc6ed03c90bf637581e485db1ba40f242d98dce0792168c73b03c90b062e481e4856f0bac38b412f917604ba00fd1cf003d0ad61fc82fe85631b3430642af8d8e30d2151c4030895065e47d8196854301bc7c5429f89b22c2a14dc06f1fe10a66ad48652851f23c48ee428d8f7e5802143c6570705033603890ce804b009406640378f7a00da018c3f300610406262810084fb1f2c6c0427b8e2a2852137c8f3250100a60148d24804f009c6904269805232ca132c055286d) (ReplayFast.packedGroup 6 0x150c3d1409d917a057c04e876b0162028c03a803b022603cc3f980c900fe1c5442a8781118e01d40888bdf0cc61994613908701563fac068837d05f60bbc3f786ab085d0346088812f218210b2064c11310aa19fc33e852f243e03ac2a5879f022a01cc14680cd01aa0b1c097409d8ed6028c03a80f30076027403f811306621c5472482e900ea373c36088c7022204542ce80ab1aa23fac613837c813b21543c0811306621c5472482e90e021bfc36088a90cba029c04e80d5051a046470987af2202037204ec1110ff204bc3f1809c8163028c03a80f30226044408680b1015a032403f80010296057c45e876b092203443608dcf1c921bfc380809705d204e421c83ff051a1fe406a40d181a2421c05540d18f0204446e980a7243e025c3d78ceb07b6155c2ae8bcf170e0372067cc97014d032605880ad014601d408987f301b6025c45e8dcf01a21dac0828075019e043424881eb099610f46f680c881b7036c3b580b1071d036e08683e328b2044a064c86f0222032417d837c81a301342ec91368193043403a80cf212d02c608680a300ea19a401d811301e604443f983dd100a200c06488c90d8e1b74490893712ae02c40f581c3012e033c26581791d9e046406880da8387043408981eb07c6132c24880f7826a1daa058c10d0cd203cc03a807f0386025c3c088a9000a1dac058911d073a0e6406e8227029a39b411c820901c203dc11740c9821a028c03a803b019201fc0e18cd9012d070e0868f9702323bf406e814782f20efc5d240c981e60f7408680a300ea19a408981110fe607ac0578385019e032422980db01a204ae64e811881b7378c05540d1900a200c4908937008e036a067c131021a00fc1f38ecf02310326086811303d6132c086811303d61d4c08684910ed6097408940af82ee233a01dc0a301e600ec064807f0256046405780cf028e043408981eb0222070c24884990ed622f406880ad100a2e843a941c3870a19a408683e7022607ac08881c30ed622f406880ad0fee201446784531242017c49b89a301b6011c11441c3822607ac0888ded0385051e064807f0076043409581190146044c08885e9028e1dac24881c387ce07ac6fc92ed21ae132c21e837c828f044c45e81470159033e09581190076043408980c900fe07ac45280f30222025c08a837506ee1dac06881c3019d097638a81348387113c1c740cf87ce2154265825d093237e426881c3019e248448e890f127a24a416785b50fdd070e0a18291073d0346401838e815f00ec09580a5015e025c08a8113021a27e421040af814a229407980af07ba035405687fb0ff20dea057c86f0192029403f803b021a04ac08c83e7022607ac45380a3022202bc26582fb1bda133c1a080d103860df2068c6d717423582057c3850192029401d810d022601fc079811109221dac45e80ad092e124445386d70ce60344057819112460854675412b8076043445380a300ea044c3f9812b07ba1efc17a80a513f21b5c04b824d1c421eaa17ac0a300ea04ac1ee87f3193a028c03a812b07ba1efc01d8281021a032403f80f30fe6025c0bb83e31936092c17a80730a961e8a17ac803100a1fdc089807f03d604440c2892512e60c6a095c0a300ea02b409588bd0ed6071c1b98097052f09346e79513264644da095c0ad02560b9404b412b8192029405180ad00760434089807f03d6229403a80f3049a22f43b581c70922544c21b9137099a175c17a812a824b152433e92e71dda373c2fb80710705032606480a300ea0494052803b021a044c77e809706e61dac09a88bd215e02b211dccdd0155072e27a86e281930494052803b014601d43f980dd038e0dc404b8f9701da22f405683dd1bc603245c0854b09b61e7c127832c824b044c09280ad03961b0c0af41cb8146049405681cb0076043403a80f30476109c17a82f9052e229c338851f0ce6031c3f9923d07a60e2404b92e72c960eb4234824d0062071a14bc48902f23f4c966812107a604641e8825b052d08ee453823a884f02b4452837b917a04ac3b542e586e60a0a092c03b021a028c08980f3100a200c36b8cd902261b5c03a80f3012e049417288cf023210dcb1442e581ba0dec13382e48397072c2138097014600ec07980ad03c6029c453868d117a03ec08980a7088202b40f1810d114a01d43b581c709220fcc37191df08961fec095444b815a043403a811101aa0df460b8fe305ea0bec77f8c9f099911062f185e9207510b63fd87f91239109e1b984218ed60e3e45e80ac86fb017c4d8881a8397078c053803b021a044c0798111100a200c0e58915127227e436b81cb0262025c1c780dd06fa035c6a6438f8dae04961f984268077028c03a803b024a10843b581c7071e02b405281130dae0dcc04b83f929010e3e0e3876b06e6025c1fc80a5022611cc906866d2c52031c123897f071e029c0af86c31a9910862108134884f229c45294290ce6233c1c68096884322f409280a5007604c40798111015a1fdc6b741258076229c0518075022603cc0888421085a109ca30809706e20dd41bb80dd00d6078c45e80ad100a1b1c092442d8842028c03a803b026a109e3b581c706e60fe404b914301da3fa2210c03b08420cc41a981350ed6071c9688373012d1086051807508421dac1b980971b9e0dba210c6c10076)) (q (ReplayFast.packedGroup 6 0x227207ac46d25b2030e2738e6a803311b447d80a70cba1c9400c835d191202ee3de823a8033030404b807f02320f94236864911f602ec3b981db03ee139c2758019025a31f205dc46d095623ec05d84e5194d02ee324889d2a9221b2008c03b00961fcc19281930182025c25588fb00fe03cc00884fd03fa07dc05d8369086a0b5c16d82f8817712ac47d84f907ee0f4c27e81f703fa076c00c80bb27fe192403982d50676096c1e2876311321ef40558781227e1a6405340bb8126346c19983d1086a03d40614019823212ac47d80171da609e43de83d1133602aa008c03b00961fcc1928193018202b425580f302220d941b1835d02560614668801904a20b843d28435112a09e48a583d100aa004200cc12b03fa0d7406084ab0222082454a8323002e05cc21a81af017600641ed87a4864723ec321914b0e1e015431280a70b5e08ea095c0c1012e0d941ae8363095623ec039864902560be421a836903a2570217cc07f01763c9c3d480a50a3e2f62095c25105c21ea421a82790a8216a2060c4ab11f60fbc22e8c2b126213ec27c83ab049e091c0fb835d05c210d409a80f50181012e095804b02690afe2c184fa851b190c18587728343025c47d80dd03da0f643df836500fe3b4c2c1888c809704ac1c7804b073905de4ea807e828f192c6ec40b38ce60292025c3dd02461efc05980a50d9a195c095841f007603cc3f9804b11f60d947548c891b2a11b444982bf03fa57d2025c80501ba044408688cf08a606444a2804a825703cc0a380ad100620140e3876b0166029406e81110942063c09580f302bb071c5ef412b828e02b40c9812b007605dc47d81c70166029406e80f30fe61954053815d05f20a343de85af298e068217cc7f30f461efc1c4428d8602071c3b580dd0bde06843df879f023208bc1e981ed07be0ea403f820ba606192424f41a186021dac25088fb0f4a082c0ff807f051a0bb4644821709d613c4b2881a10756025a146c4a1051a08e6a6e8118841723ecb60807306c657cc44c83391b29057601d80b3014a195405383011146051c05681c70ed603cc088818505fe064453d80f3059a037425080010416085c0ae8430841716ac3f741b987b201fa0d0c76b02ba324a0c7c657204e22a43c487e1173e10c2095c12b012e1dac0a38179800a02b20a3c15f038e02cc114412b838e02cc052812b03263e6c204412b8ed61fcc0bb8147025505de0e380b301e60f7412e80ac828f060408640b382ee02cc1bd82f900761fcc0a381c702f2093c12392ab20fe413a0bccc9d02a211942338f26828f05dc3f982f906f602cc08680dd193a051c08c417781e61fcc01d80dd05f20dec0598179015a043404b8177039e03741b888050f16044424b8e03223a4d3c10584cb174a063c11c895719a105e637b82950cfa443c2a581a9051a0e22059c37b021a0be406e803b0fe60f7405686f702f241fc33e854b016644dc45e921f2072413c3b581c72bb201fc01f8073048e0ea41dd8d1f02a20aac07d80a729b61a64169805481670dec1ee80ad01e603540bc80dd021a06840558111012e073c1b88e0319ea22f40af876b087235dc2148323037202cc16686ca86f70be401d87f306f60f74056841b8dee4c8c86d4407a0fa029a1bdc2f900760dec0378071216d0dee3f982f906f600ec20387a9061a2ac42f0440791f60374203807f074a07bc3d480970232089c7f28bca880f1a040638d57012e0dc41ec87a9044e0e6a1ffc0ad073f070c3b5437b85f200ec0d087f306f60374079839f057e0e221edc8fb06c622549558f2703fa1dda15fc8fb03de1efc1b28c4300a6365419b82be873f152c47d879f073a0d94621828d1b2a0ce4750439d883a03721c4ce1302310dee01d82f90a96258c05693030683025c196c46d063700143b542f9834200ec3f981931f360f8437b8295117a057c0e382f503d2436c3248f91014e3e8c33e901127550bd614a86f711de19fc06382f501da0a86150913685eb10dc20341a180761fcc0d0819307c223bc37b8295117a192c33e867f03521dac2a2816f21b62354148c10d030204620d0c03b07ae0f7481480ac827b3f8c768930881a33b4c7ed400d9702150c5c0921f0bf60e0c93881a1048e0032058c3ab075e093409e40a3970e54a47fa403187e64814018409d8f7e389a01dc03b013a08a409a80a300ea00ec04e80b1014a044c07982f501a20a4217ac11301a20b3a177c43708724fe404b42cf815a1b5c0da4291815a0f7436b81b701f1097606880a4845307d407940b1813a0294079803b01621dac8028134822b3f2405340b181e600ec04e80a501620346802815e81630464000809d014a00ec08980f3015a044436b878717be42c453d409d8076028c03a80f30fe602c404e80ad07ba03443b580011bc608a405587bf1932046408a80a71c26037477e83ef06de3cbc6f0854b06a64b9c341841b210508a60568229023204548488f2f07a608bc1f780dc845f12845d24229836e070e002809681a3027405683dd0162028c01d80f30002034409a40db84ce57b2068c781015a044c088871517be257432e8665014e034408c8d8921620374484806b0322309c03f40d18f0201d408887f3036e1efc04b8ebd0322242410480c917ce1b1c38a8111024e539cace80dd0e9601fc7a880aa8193) (q (ReplayFast.packedGroup 6 0x1a5c5ed90e082c300ec05980a500224aac1b1804b0dee064c37c82d90fe6029c32e8725017605841868bb881eb00ec05980a500224aac37b819307ae02ac16c81d511f61fcc32189430c461a5c20340c18166029401d80110dee064c02586f90dea378404b80ad09560c6a008c0b3014a075401d88fb00961fcc6638011018203d42588afb09ae1384321829527fe064c30f861304a103d601d80c103fa23ec05980a503aa03d4ac1911881eb00ec47d80b3014a07548fb819301ea1a5c3b6907f0c8615d207ac0f5007603040fb81d511f6331c008876b0096067c00b835d09f205e41f78096833f03d401d8193018207dc05980a503aa23ec66380110ed6012c0498179012e0fbc9e8854d24321d0412390bf079d03d601d81d511f61db401d819311f602cc05281d523ee190c0cf907f034d03060ea803b11f61dc2059c1d5007623ec02587f301ea02cc47380ad01821dcc14e8643012e2bec27d83d307f201fc0088a6d0ed5030607a87f3007602cc0ea804b03fe00443b580c1012e0a74a9940c191f6239c0bc40b381ea19a401d88fb00961b0406082fd1c8e1bec37e865706c606b40ff807f03b213e41f7809701a602ca0ecc1ff00fe19a425884dd232a025c906866d04923784abf874126360f320d6c03b0182391c1b182fd0cae012c36080f511f634bc280809707f2338403f416191f622847698769051d03060c980f5007623ec02587f3035a02ac0ec82e1018222846ca876902c103061b283631dfe0c8c88d80c100fd0b863df8eff223601fc17083630646030619d809701820dba19dc8af01590b863df811901563bfc88d807f008e19a447d82e101a60f940bc876b095613f40ed814285c3025c1f783a9048e02fc90c41d981e61e0405381d905c223ec4a1907d06470bb417f807283b323ec32486430ed22bec27e836303b201ca170c845192d076683e82fe835b064c0ea803b0fe61ef447d864b11420d74754855100a22c142d740f583aa00ec47d804b0fe6076407a8a2b032606b432587bd114213ac3ba41ad945602b40d6845f08de0e7a0d6c1ad14561b0403982ed0cae0b8419184ab06dd0c8e77f911b00fe19a4670832285c33fd41fb87bf1d5200640298ecb00e503d617081d903aa00ec47d804b0fe60cec07a8ff507ee0d941adcea900a60d6c6ca433b896213546ca40f585c2012c0ec803b11f61fcc07a88971132190c1ae84e50443277400b40f58fe600ec025866903b20c8c08c84372d7a08841ae833701b203d403f8e770ed508860ec81d5009600ec3f980171faa004411042e185c2076421b866903aa00ec02587f30f7e1ef408c8eff223601fc008876b04422bec73b832391f6025c1f7829d2a5a556c095874084431dac03f8119086e23ec321914b0ee6088427384eb07964ffc7aa861f042e39dc04b847306dd0b860ea803b11f6064c60986490ed90b6e32b815e83b3075401d819f0c860764a9942d7a962187c30041d98fe600ec0cf81d9014e06b400082db05ae28ac0c942db8c8623ec769889706c6188c03982ed0bf61c942cf8d7301550b5e3de8279992e02aa0ecc78101e5067e05381d90caa067a0ecc03b014a0764239930308e211bc0c986f50849076605282790ed600ec04b81d90dee05e20ecc097014a09e43b587f30076012c0ea81d921b605e20ecc1d926d109e60ea803b11f611b422f86f51c2a00420eccafb11f6130c2d28c131f5e21b432485bf0256139c1e4419f814e0754025803b0fe6067c04b8473053a4c0c0c9953311f60bb439280bb1912225c1ae886c833f029c0ea803b033e1dac23681d900fe00443608ce283b3192447d81ff26b61dcc0558ddd05d9067e1c280a7086e012c57d81d5007623ec3f9841f06e609e40c982d700fe07fc1fc963d21660d8c00b8485023a067c0ec42d794122ffc3df811884f323ec60986490df61db20eac03b00961fcc13c81d503250a3e57d84fc83ab23ec0ea805509620d7492382db21b6239c32488a1025601a41e484e723d90756147807f117a1dac0af807511f60b5c57d83d5071604640fb81d518a20f2c04b83d306e608cc1cb8d93086e0a5405242d780fe22f43b588fb0c8655243128365043a0464a2088e7012e10dc119941e851f057c38788fb03fe0fe4719826f2166015400b80a7051e0f2c07d8dd084f300ec02587f304f20b5c061c8fb00aa12c41ae82db21b6239c324812b01860f2216dc75f11be13f201cc8fb0c961ef47f188a10072436a16bc8fb02be029c32e870f017649f416a96bd071509e601d80ad04f21ef4170804b09620d7406c88fb0fe60b5c16d812a85af012c05682790f7a0b84191803b060212c41ae80d900fe556c04b82d70d820cec8ca80a486770c04ab2836e8647000405580f305f31e0406742e1815600ec02a80a705c2005c83e830a85c341f418a427980961fcc01d88fb05aa2bec0568279002e0d7406c88a105b70a743ad82d7812e004418d42d58c86189444b427991f60c5439c96bd014e16bc071425191f6239c056876b04a209e457d42518ed623ec47380ad04a2005c13cc643229637840e1425191f607dc27d83ef038500460088134803323ec2de40118fe60c9402581930076006400841af81c6029a00cc8fb00321efc1b292471b290066236864911f6006407a812b00aa1db2095c35d066e) (ReplayFast.packedGroup 6 0x19a407980d50ff20f84244818915f61dac0869115011e00c46758b8705de096c03f818f02c309341f89452806302ac06a8c010ac2044408c834d00f2053c018807f07ce133c8be81df0435023e005949701e603543fc87fb07c2012c01d874902221fcc2be802d1802096c01b8119029e0d34295887900fe181c31c83e7134245f453140378f8a389c34d8e7d024d00d67fa83d70cfe155483f8697253615d4321876e801703cc0258011006e023c3f9803b017202b401a8805222e02e4056810d076603cc088870f0602000405180a503ea195c36691b31aa61ab4005821527ad028e180873700aa1ce41eb867f0cfa41fc64880a3297e09dc1b78553048e12d201ac0f30fe600ec0258011006e023c05c80ad021a000401a819102c202920c8c76b014e0f5c0734161814e1e0413c80ad006a1dac053864b0f7a30042ab859f0a3e19544dc8134806b029c3c08111192e02ac1eb80a502fe498c1c0837f0069039e05585631d6604d205cc0f30f0223bc47388bd0ed600040af80b901ce029432b8161014e22a41b980971bba4ad4055416191de03cc4738001017205820c7d66f012d05867fa8555265a1dc2073c8ef07ae03d40738ff520fe35e207ac0cf015502e63c080b907ae02ac067873701e902e6477815f117a1dac47380a503ea0dcc04b913708f64ad432480ab1bba33ac053825b0a56444a047c7f30076012c00880370326023c05c809711de239c21b80f300ea20043ff8781021a044445e815f0ed612441b982028173190c04988ef11ce22f489b847912be02e4178836700d2552416b889c8173190c1f883c9017255243b640b98c860aa416a876c811f1fcc01b8193007623bc473804b0022023c00b886d017244dc23c8649113a225c1b382b9055230440e983c881731fcc01d8011032623bc01b88e7011e012c436816101e61e0404b80b9117a03d43b5841502bd0586325889d112e0c243e583668173012c01d8193011e005c3f9803711de03cc4738011021a063c05c8161117a39020b0c309086e11ac039819103aa07c40d4807f054a0a9c8a640b98fe600ec0088193006e23bc473818f0096023c436801701e610dc0868d95113a1924235819103aa01fc15582ad0389023e025803b03261fcc01b88ef11ce0044079808f017205840c781d904ea23bc89b83f10c9239141e441d984ea1fcc47788e7086e043445e81d5812e02943c0876b06e6064403f820502fd064604b876b06e63184052418f91de01d4086811900d20bc423591370ed628d404b4161811e23bc473864b1c8a063c44e833702c1063e477864b1c8a023c473832902c31db40af838b07a21ddc090932c8173012c01d8193006e00443f980b901eb23bc473910f0cfa06a40738c9102de192c2c993b481cf443c0d488ef0d362e1c1508bda817300ec0c9815f014e0e2c32e872501ce08ea01bc03b006e0bf437b80a50cae391c0798781117a1dac05c847901773d9c04b40b98fe600ec02580b9006e03cc05d82fd002204343608e470dee02940b08725014e23bc07a88bd0156195c17488c710de04440bc807505ce0464252807f07ce011c82b837d0bc6179c2c741798156356405241618f020ba4088828301b3195c14383f4817703cc3c0803b006e0bf437b80a51c8e0ba405c86c10e1e1cdc05d80750ffe02be32b811103a900de01d80b9015e0c2c39b8037035d02be01d80f3006e02bc16c9117035d02be01d80f3009602e401b80ab0f0202b440280930222029405786571152377405380d913aa0e8403f40d9842a377c62f40af80221b0406c40378022064c01d80b90c861b0402587f307ae06d409a86c1036a1ef404980c1015e00dc1b3889b0c46169c2cf80510a8e0fcc75640af815e02b207ac09118e204842ee40bf9fea4c1205cc6c10022012c01d87f301721d743ad80bf05b21bdc37a92ab03260d541eb80ab01ea04ce05380f30002326207ac0ad021a03cc02a8357113a000419983370f021ebc66c8557012e3e7434d8bbd024d02fe01d80b90eb61d7438786c10022012c07981110fe602940b0830100aa195c722818f1c8e1bec1748357113a228419983370f020f441e48121017e01d43ff81d4817f1efc3de80f5026602fc0bc418f8fe639140088193015a06d4a95833326bd058601d80b90eb61d743608011021a058417e818e82c303cc3c080a5014e195438781110fe60e2cb5e88971bba02ac3de819300ea1ffc40081d4818301c4036836a817303040b081d90176029c05286c10096004408680f3015a02e406c418f815a30d407b40b98caa04443928c350ed6062466c8097119e10dc2298191128a54ac35786ad0fbe22a405c816d03621c9c00b807f065e0fcca9383aa817702940538011021a00ec079811105fa391c37e88bd05d21dac39284910176025c1b98287031d02ee05280a70caa093c05d8bb883b303040528161014e1954360803b01e604440c980751f360bf43ff88010e4a075645e83f50ed506b604b8f670ed5067e0528f670ce6025c0638179a26e37120b0c0f300021a5c2ab8da281eb2ef45c2813281b304d40da40c1809600ec3f982d90dee1be4955819307ae02cc7fa86970aea32447368681049e35c2059c3d7035d0046025803b03aa02cc05280110dee4aac0c983630182036407a816107ae1be437a8de10d32))))) (q (q (q (ReplayFast.packedGroup 6 0x36843b588cb03ab23040054049815a02ac06a8097006e04240e781ed022618dc024821b000a1dac3ac80d5015618dc36086d703aa029210dc84b01a907564398ea310f2002c03a833d20fe19f433f854b01d60384039846d0479012608980ad1d7a044c05680d5022204c426180490e9a1c84465880d101e369a024c0ad01aa130c79880d50156044c31b811102620a043a8863114c6248436b8da7123225b44c5807b00920d3c6998ebe837323ccab388e706be391a0bdc0f50135022e3b590c7044500de01b807501161fcc6fa408b87a607b408480370116073c1b281a90a3e06740dc88fb03fe56ac0bd8911005e4fb403941b987a6073c0f68109006e022c04b83650352067408980750a3e064c05687f3037203ac3428e89067d06e67618f9b0639064e1b28c6911e2064a0d4c04f0f961c1418782c4821303740dc8096811706a445c8109015603540e781ed006e06a404581130fe6525c67b408b83fe022c0cb41a9806e05c2045c82b011504260f68037039e04240d4819783fe065c41d41098afa035404b8111006e01d43f980dd022605c40ea80f3292e3e6c6c5821b0cae3404a9f82012b360bac084421b8fe6080c0528331042b19f4102c51f1e1d080e088865b0cb213cc6fa87952ba608b4040c081230d075601b81a9917205c20cbc8f302f620fc2fc804a8117391c479804b053617e4039401b809e3a2c08f815b002e006c0d49692806f00dc06e81ed039e0f4c04b83d9011620b441e80ad00fe065c0fc83650fe6452427b408b81ba025c1ec807f006e1fcc0f681cf07a6022c0ea80cb040607cc0fc8017228e0d6405688cd02ca10dc2c184f88407022c0ea80cb015a025c01b87f3039e0f4c00288cd0ed610dc15f41d5811602b406e809707b201fc01b87f303da073c1e981ff03aa005c1ac81f1800a23343b58437095a13da0eac08b015a1fcc8a481cf03da022c05687f307a607c48a380f302ca04d491681d5014907c604580ad0fe605ce06e809707b201fc0e781ff000a232c3b586c102e604d42e9819ba45a02920cbc5830635022e06e809707b201fc01b81ed039e0f4c618883708ee065c0cd88f30dfa559c1ac80170116074c72d864e8337209401b81cf01ba025c1ec807f186207e4a4b847701aa1fcc089819b03bf33dc055419b81ba025c1ec807f06e207b40e783d3009e1f141039693014a005c08f80a70caa0ef20cbc825039e037404b83d900fe30c40fc949708ee03543f983d309ee0cf443a411f823e3a2a0bdc35f0622559a01bc17b0f161fcc06e81ed039e0f4c01b874901aa025c1b883d900fe065c05587c5254a02940ef8825186203cca4b81f90126029c0f186552086066c61180fb02161b548138e9104d23bd2049c04f012615c404185a7067a18a443b41df8fe63464056419782f6035401b87f31b7500de0bd80dd03da073c1e980d5012e044c1ec807f03fe00dc6189147015a03cc38381d5014a065c0ef80730c7e17cc883862683bf024c04887f306be0c4427b88cb09820766366813483ab30c405687f3216e07543cd93a283ab0d7ca0e9556832f48c41854037822605ec01b833d01aa1fcc8b0403781ba025c1ec807f03da073c01b88f3032711dc1a5403787a6073c06e806f012e0f6403f81ff03aa06141b8817b01aa04443f981ed0502130c05681930f8a02ac4258f3110ea21cc319890d04da1edc1e085570ac603ec01b80a68327073c06e809707b201fc0c28111012607b414084c30326029c04180ab1096158c3db8f3110ea21cc136830683271cdc0ff884b2b1a232a0bdc7f301ba07b40e783d306ca1efc416883d103a05ec04b811307b2065c03f417b81e6073c06e8097015a0f6403f81f91d12064c16880010f02232c3f386c1000a16ac10b817b0ed5075624484a109ee11b43b54193814e233421b8393088a42ec3b588cb014a05ec36085d2832342dc0759316831f117c23090b6831323ec609847708c631a4515864927f639148f585be8037474400d40f5910e1f2c1b28948809723cc723877680770b64843403181e63f2c053400b8fe603cc01d804b00160f841ee80d5015a1fec3fc803101ea02920a0c08920722ef416990b681eb40a405588bd0ed6057ca4b80f30dee04443c0867d221e41fc2a590db021a300407a85570aba2e1ca5f801f0412236c5cf9449012e57649fc807881772bec3b5878103123d9c3c78096811f159c484403180160f74056828301e6002c01880a707ba02b43c0865501aa1fec088815f0e4a03645ef8c010d9e0e041bf8567121210b2018c0f3007600c488a95a2806f1cdc34f40318062155c60080f280631fcc025800b07c20f740a0803b006e00c405680f30f02023c0af88bd0cae1dac0c7955b0175063e34b80550d3623cc1e28329031e4b8c27f4189829e5574675408f80160f740a080ad117a04343b58491011d0506018800b0076012c1ee80ad07c203cc3f980ab031204640c8810d02822e1c03f41418096002c06a803101e604440238c010ac2157401689d10281064677f88f3223622f403f876b0232057c32b80790f4a1e8c113819104be2fbc04b41918a3e04a400b818f07de19d40698096831f43bc1e490830652150460984f883132e1c0c4810d07ee491c110418980fe19a4675825b02c2025c14182ef2cdd00c6005804b292e) (ReplayFast.packedGroup 6 0x5cc0a2c0a7031204340cf80ed00fe014c1f381192baa392445e83d3028a0ea445c822700162f120a2c10d0312067c076807f07ce04641e9913708fa06ac0d0808903720f3412d8ceb028906e608c812903720f24993825b002e33ac16180f283730f1ca4184bc834309cc0d091d4835714fc22d8eeb04e606861e682bb03a60cac25e419f87a60eb41d5830d1c9219fa0c4c03f26aa05aa0b9c9b502bd05ae1df810c82d307fc48841639b4a03ca06cc7d9001604443f382890fd102fe06c82c92485025672386f7014a0bf436088ef0f0200e404a864b02c622f417481110ed6071c06c870f0e4a029c2aa80be82c71e0417e86f701872f0405240958f020bf437b80a50cae22a47238835117a02ac3c082fd0dee029472382e90d821f6400581110ed6071c06c83730e1e1c9404b80a708f23fd47168075049e1ea48e783ae80731f640058781007202ac04a86c105fa1bdc37d8e47014a195c7168075117a067c3b5409591de560c061816318d220cc23b81fd05ca025c45e81c7053a0fbc04a4163a8820c9404b83730ed5030e0b1807f11de1e040b488bd105a057c3b590db2882239c3248019012e04641f28f91045e029c06e80c3275505a65ef816905b602920b4c0750fb2002c10a40398fb2002c0b4803918d217340fe82308073095c08c94410072025c6cb807482d3058c12b80510c961f640058e47145608741b18835007201d40b4886d066636c4189416980ea1f640058623040a16820b1c8ef0f02058c60981ef023207fc0b488e70eee223c3218b09068d05a60f480a503fe0bf4137865707f2101406e8d8b012d058e0ff86fb1cd500c63ec800b0dfe05a4089803101aa211c06a811318ba077a018c15f0dfe058c1fc8ed9117a1dac478806f18d2239c239809706e622e40184163917203cc00888bd0ed6044437f88f100de31a4473843702be0374000816282d31bfc47981ff02d904263b580f300161fa416587e7022206ec2db8007087a437c0e040cd82463464089409580e606ac1d5404b85da0c8c9818363104606f4280403785760af43e58052803702540b481e3022607b40e7801b06ca025c01b810907a6012c02787cb01ea020c0bd889b11e218a432380ad000a1dac236875703b65a4a025c0ab019a02540b481e3014e037402580010ac605ac348404b82d2012a066c0cd01ba025c1b888a317be088c0794169839e006c1e981ed02120a2c0ff80cd111a0624056809702d20cb20b5c3b50f7105a647d82ed26d20a342c140cd812a033405688b901e61e0406e809706e21062066c095039e006c43780dd012e042409884c303861dac066816902261b1c05387250cba04448c2827b1d123af46cd8589102240aa0b4c01b021207b40e783d3051610cc44640cd812e03741b88419012b02540f681cf00360d9401b810907a6033445c80ad02d20a2c0b593ff0c920d020b5c88d05160d94432886320ea1ce425789ab0d3a127c9b48ab104fe221415e4169809603320b2c8611c5d012e08988b9015a012c04b40cd812a025c066876b000a006c01b810903da073c056816503fe06e40c4888c82cb006c0e780ad11e21dac0f68365006e04241e981650a0213e40f9811e82cb044c00d81cf015a03cc000801101ba044421b815f02c712843c08715081a39540b481ba823f23c426b93fb0982239c60f8e44819b0e3c00d81cf002203cc04b8037019a01d40e681a1022503363c0831c812b07b40e7801b012e00dc08483d30bca03d404d811311e202b4025801101273a24045c00501ed012e460808a809307cc08f401b809605c404a9497001603cc02580ad01aa04240f68049009e073c1e982450f8a081c0528dc90dae044c0ff849300360594911807308da05ca00dc1ff0126006a04ac04b015a07b40248037012a03343e28c8d014a1b3411140cd809605c204ac04b015a025c6d0805c809722e402580a502c601d404b80f300163e6c04a80d50cae080a025c04b02c601d406a88b901e643ac33e404b82c604240f68049009e073c1e9816b1c920d7c02581cf03da00dc0b58e4902c601d406682270ef2058c03a88b900161e520b5c0a502c601d406e809706e23d640af416383da012404b80dd0f8a4a941b888b9021708a40af4095812e1ff406e404bab2a0252024c04901aa073c02588f3022602ac31b884b0215012e02480ab01ba025c1b88109039e058c21b8c1308ea118c3b5816b03fe28ac02580a502db4d9433e404b81aa02ac025863f02da029c2b18da5028905b60ff92c10602195c45c83bc809707fc025416b8bae03544258111022618dc72a950d00be057a0b1c0d5109602ac0248037021207b40e781b9022618dc085c8731172002a03dcee9014d017e0b4816302d6298c490884f1d02243c3c1855d0f5d012606a884b0436012405680ab01aa025c0b88f31015a025c002876b00be0754439405f815a025c002876b0d8204240e781ff01ba07b41e986290c5a18cc11e805f0d9a029483f876f03aa1c3c08889151296248400281ff06e20a042618875067a24340f8807b094e0c6402a83c1014e03ec32e810b1f224c440b680e10d6a0824289405f8222017c4ce8749015a037404b837103da0a040e784c3118229cc079800b204e312c2dd890d062e1faa11ec45703aa2332110c0d51b9203ca10dc097015a)) (q (ReplayFast.packedGroup 6 0x1c47986f7221e05b40108c85046e155c86d8e5319d9013645c80970216013445c80f30016044c06a82070381013606a80751172525c0798113009a029497780ab0016025c0038163009201fc45e876b06e637fc32d865903722f920bec07501e6002c06a811104023404a9f831705d614c4660890c82c7035403a88b901e601340528f9b0016025c06e83711eb2080c6c5404d8cd201d445c80f30016044c04b80d50222001c0b181c30afa012402684ab09622bec3b5929504aa566c1008d012d2a0b340be41c380ea044c06a8cfb0155058e45c8f9b01e6002c343809701aa03746c581c30afa057c00580f309e604440b186650cc615ac675899104d6242a0e1c11301aa07066a580aa837722f40a741b981a61b648378cc10cf248fc116871f0f22566c0e040e9880a07e4074815a8363482c84141ab866a1d04295404982422e1c0248a5d0d75013600383f71dd647540268eb88343001c11b808c833f0fe476c40bf800e23cc37b90290cfa0a6c2a580be832f001c47984732b9a491c723805528823fec3b6416d8dee001c47981ff032e05b486d41958dee001ca2081678af2023208ac115028b001c2399248822b001c47984730cda0fbc127816703fa14a205bc00708e622a4b2583a90d82089c7c39440804319f405b80210eda1ddc39b81ff192233b206fd10f0dee001ca20866d01de15e4b2940bf9862436a029c0070836014cadd406580ca001a03dce2d0155001e45c807b000e057c05281130e2a000405f82828173358403f40b58226044405381e3022a3d1483080b51e963f1c92187e70ace086435b409581be0eb203dc8b901e601ec04a800b000e02940a288ef117a1dac000815f017e1c3c8fb80ab1c5a01d441680b8817f195c07987810016044405f88a90d9e0dfc1c080d883130ddc01495710f2d043e6eb83f3076d01ee003807b021e043406a81451172062404b810b85060dcc08541898016212c40a8046828b22e400380f3028a09720c2c3011fe9050e32285470285060e08683e3029a01fc108811882c30c0434b4105876204120a1c2c10c01043e45c8007117a043406a80751f361dac08780970802057a087c00700f604347cd8075292e029406a80f3001615f43a483852ba651746868795176a21ccb108605041a256a03dc8b900f504264549571178d04162bb8878818b093403c407b81e601ec45e80c501aa2124003810d0ed6002c6ad811901fa00b46d2825d04b6155c1b98b8702c2025a07ec1c704b901ee06a807b01550316003800b014a06547878074800f22e40038097021a002c07988bd0ed60dcc000878128921f9c45486ab02bd02a61ba868e813315942d9851480a71e6c22c404d80da0262010c5f50531001e45c80c5000e1b0437b83311c9211e40788113021a5a5c03f4007800e305400380c5021a0084026847908f605bc08680c5000e008402680f300a602a403a8469226e0354086910f08fa0e8c22d81a128ba0462054d13708d220dc2a58cb10d0501360268f9b00ea035400580f328ba02a205ec45b00e50136a4b80d500164fe4023cd5b0231008600388ef05420a5441a88331435001e90f8021021a044c03f800708d2011a003c00701aa002c062810d020a525c02680751f36356c054c1191b6a544a023c76b086e425a003c0471af63e6c089810d00fe07ac01088bd02be04343b5849101e6002c08880010cfe173c6be84cb0fce031c10482e9087a16e43b2800702120e0433280fd0179011e089810d00fe07ac0108047086e11a43d9876a808f011c03a80c50156044c086807f03d6008405480c7021e32ec08c410f818e03cc1f8941d23960f32054c00b0d060ebc28f82270f31011e0558113021a01fc0f580c5004222f4767876b0232011c05480c7028502a6248815f1d9e0464416811300fe07ac00580f30222227c3418e070f3e150c84880a9030a00043c084cb04c61f9c1798ceb04c21d92062c8b9018a043c37b800b052601d2087c10f018a01d406e810d092e00843348113292e03540798bb50016574c088815f0b6216dc2dc8f0f2a7e33ec14282b70a65043e087903918d20bd20b9cf91028b22f40e3410f8226043c19887150d82037408681e7092e03147cd800b01e601d40888021028a01fc0f58f19117a236426584cf0c52071c3b5833d113a460421e8845037505161028b80821f044c07980dd021a125c0628f9b00160444010921f00fe07ac45e815f0296071c3b59181099610ec21e81bb172e1c0a062c8b901e6031406a80dd021a008424b810f205202ac0a2807b01ba22f40e391b6828b305403f870f028a3a5c05341459b9e443c02a907f0282096c016410f821a008408988bd020a1dac0268437226e425c27a807e818b03740868021117a071c60b8d3b04ce0462010c189021a067c1e9817301f600849a180f1061a031443883cc818b0084076818901e24d0c1868e4908f644dc1a88131021a067c0b980fb07660e14140823f07d21a0c4bc853f125e02a4062810f0362060c0af4021821a06241e9807f07ce0464aea8021226e01cc07783aa804308dc0868189033e01d40a280210155067e0e5807f07ce0a5c08c4173821a06240b9819f02320f9c03f934301da03c418691371c9215ea0cfc3d3031205ccaea8e49033e03bc11b8072833f17041d5417380ea) (ReplayFast.packedGroup 6 0x1d405f81190f960d9403080dd004601fc07a8065009e221c20780831a62226c382827128964b3c31495bf03b61d62011c0750226034c011809b800e02b408986d7119e115481b80751402026a030c097000e02b403a8113017e0464030827d00fe3efc11180ba817f1de436b90c9046624ec453837506ee40dc01486708177001c06680ac816f23ec0ff90b3074102d61b983710ed601ac06e40af91f612ac754801506ca0fdc664825901fe24d468d405380ea1de4052809700a602ac0ce80af00360e5432a8657014e0c047fa807f07c60434111814a815f001c3bc80ad022202bc32d8659016a2f1c116890f016e08d404d86df124102de3708678816b001c05680af0cb238b4012c813102257ac01240af8ef20422029c0a5012e01d402983d3003602bc6ff86550cae029c180855502c200847fa856f0ae201fc093801707c643bc258810c815f001c1c3837706ea1de405280ad0f2e02bc014881317c902be0039037015901961b2840f0351014e052807500a6019204dc65b005219e2032c007012e02b40328007015a1de45d98097206e04446ff865b0cb22484af5890e80cb204c22a82352249014e00380750ef202b404b88a700a5018600380a70caa1de40568053abd622a48829037031100c60908a5d074100ae32591f70eee494402a402186021a62008c4610215001e0188007002223cc0108065005622e407988bd022a03f2010c007002200c404d802112c602fa01cc1011369008600880310136014c37b802100c100c60088021006222e408c80f30056035401c80df013f120406e40399172057c07988bd014a1dac32b80391f72037201cc011006200ac00388f3004248341f78c3b03fa07fcabf920b2aea2792018c8b9005601d404b80d501e600842218118805722e401c8011917203cc00880dd00420e22008c007005600440af920d07de031c01880a51a8e044a018c00708e623c49d68f2f1f810046015803102be0044053809b1af6038a008c007005622f43b580970042046445c80f30022057c000819f00fe0f943c0809f0cca3d9a04fc78119de1fa416680d88137057c04b88bd0ed60dcc45c822881231e0485887650fcd00c604b80750056001c45c80110042365c08c402b8042001c06a8113006200ac239866d07de22e4a4b800b01e6057c38a8d4b0156026c0d588bd025e1dac164953f10e60cf431a849b01220d2428088d7024a02943618781015d026e089802b117203cc06a800b02be352c0558031000e19b4123920d018e0fbc053865d01363cbc0448de1117a141c05d409b814e19740898d45014900c603a8007005619b411388b900163e6c3ca402b837600860188021023e027c0038031004220b43df91ef11720d94068802b0135027e0038031004220b43df91ef11e20d9476983f715f613e46658c128057001c478819302f5008645c8f9b005602d401080a7014a195404f40b58056029445c8f9b00ea001c1fb8021014e195401888b901e60d9447888551bb602ac3e58c8b182632a428084ab15f622a43b58ed306e631a48af8096805722e47cd88bd0056071c05a402b800e00c445e876b11723e6c1fb80390056025c1b980b48057001c1b288f108e64eb40468833005502d601080a71f22057a018c021014e02d40528655117203cc0188781013d00c600380310f1e025c45c80f3016a1e040af88bd0ed60dcc06140b58062008405388b9040e03cc0558ee901a900c645c80310cd2001c05a83f700ea1de401080a702be197405b88bd0ed63d9c04b84732b9a3cbc83e816f015502de079800b01aa01d408881131d4e33ac1008da51a0213cca9f8213063e0bac2b381568063035442580750ef2008405380a50caa22e400580f3006201d405a8779117a1dac0af8021014e029432a800707ee01d40618373016e025a05ac0750042029c3bc817302bd027e45e803c8063044c4ec80b48043001c01088f106ca027c018882d0f7e22e48f7811f01a205b404d40d1800e23c441680d0823f001c47887bf117220b409f8c42813f001c47884730806153460c88bd22be072463488e70752092472383490082043c08f4031800e00840b188bd11e222e40a2836501e6027c0c9840f006205b46098501195207cc1db811e813f001c010814502c623c445c8001013e0fdc00880751f360d944ca817d005614048b38c69034619fa0bec00708ee237c5ed8df30d05027e03f8097117a1dac1b9801b01ba460404f41639172058c003802111e2064c0a5816d809205ea0b1c16302bd026e00383650f9623c46458c130136365447396bd0672567a0b1c145012e02940898fbf00fd052e7cd8075015602940088cd2828b008445c8038827f001c1b288f10b9a36548f783390c92304c97990da8073001c01c80f281ff07dc25984fe813f006c0af88bd000e044404b801101e63e6c03f809f0ed5008e0698ce10daa1b6433a8bdd046a2a2401180ff027d042e2c184fc804300840a28021021622e4079814b0342070a0a5c8b9000e0084a4b800b0216044c06a82810986029467b80ab008201fc0a5817c8217001c0108473032a492401088b91f36057c05288bd0cae065c01e404d80f60292010c097009a008445c88bd02be03cc3b58373017e07d2010c8b901e601d404b8021014a22f43b5837308250086026949700ea))) (q (q (ReplayFast.packedGroup 6 0xecc04b8111015a130c140803307d6029400c897a80d7003c0498017003600c4035814e809f0bb44138142802f003c04d8017014a02b409a88c107ba48b2021c22307b9005e00b809b0066003c06a8119014e212c04b8111015a04d432e8f311d2623041ee80f317be0ddc0484033814e026c00780d9040e039a00bc00f013600cc08c88c1002e099c0164017801e0354056809301b2026c0c780330086230407980dd0aaa12ac00b8079009e1b046e4404f8956063c007867d028a152c51487a5060a034200bc74b210e2bfc87692ab2b0a005a021c00f0066046404d806b01ba099c460802c8067024c04d841f001e035404b8111015a014c06e8371026a23041ee80f31b921e0442586c10da61b4433f80c7073211540ab891c805f05ec09a402391820f7200ccf3122b640dc53140118566025a007c01100360f4c0498097005e01fc1f283e3023204341b288fb004605c400c87bf06b623ec41e80df03fa2bec00785008047024c0178033014e01d43bc8023015602ec1fe40238046025c008807f07c6043447d83e502320d94053801b002a1f2c057876b06e6010c49a8f9105b1010e00883d311f6006c1b280ff025900be01980a7012e024c008802f029a043408c8043009e02a4052404f81661efc40e80c9013a1e94070824b262d010e04b8011005e053408c8033014e024c00d802300ea010c05583fd006604fa017c033014e00441e9801b0126013c017808b1dfe0284052809701530444056886f000a058c07b40a191f607fc8598169038a056c00b80eb0c8659dc41e82e28117004400d83d30126013c04b80ad0b0e1b04045876b088a028400588d281431ef42c383d703fe01840b6811d018205547f195628117024c02783d7006602d40b9404f812623ec04b80ad0022006c01181270635010e02187cb01421be4027402f91f60d94008801b111a07bc0ff8afb0c8659dc3bb802f27fd00ce008801b0066025c0c1801100360f4c05b809700fe0f9408c80ad0022006c029831a8067044c04b801100360f4c019807f07c6043404580f925b2507405440f9815a1b1c07c403387a63fd45c3862100660db40eb8fd280673fd45c3862104aa00cc0a6821f023100ce090806b00661daa0afc8550f02409c67982cd121d04e62b78ec88023026c04b8011021a2304059c15f0159004604d808b012604e400880a70166038c05ac0a5012e06243de864b11f6025c2c38551016a12bc0e888c101e6002c00096bd0f02225c0178196816b15443de864b014e1974030838b01e6002c310859f0a3e02d20cbc435058e1fa205ac0ad014a1b340fa8677071a234a059c08b0022024c05981388023025c04d808b0022029405a818980fe034c0bdcf1f015902d605a81f50153230407940118272024c045809b02f623ec04b8111015a063c46080f30016000400886c10df24aac0c4883d06c60ba43c088d324861f9c22b82c70b6216e418989210152089c3cf8fe5073500460c7819511f619fc655867d002e160c2a5835d2b4200447258144832b1ce40fb88fb12221dc46628e9482f7064c3de88fb02f606540cf80510bca065c23684e52c55067e0bd83d70f7a192c47d85a7092615c4085801706ba00420cbc8fb0aa207fc4498054832b05ec1eb88fb00320d9400a810b03fa59dc008419383ee23ec32587390ee9062695583630df220f406488a11da61d6c0d3417d8cfa152c83f867f006a1cdc0038c9103ca207443287f125c252fa0bdc64b11f647b43b681fd00aa20f41ae81468087192c021417391f615440ff858706160c541918241002d05c647d87bf06ca03fc030416d91f61ef4325881d00c2051c0fb831506c60c8c3b94061903a01820b1c6cd19c635ba0afc00b1721055e49e80be829736ac1114073867e0d4c039412d9a3604b2027c64b0f96013c02180a11e6e5722093c4ab03fe05a41fc868880a7014c25581270ae627d20a2c91f086904b61b283f715f658f401b83cf09f203fc09692ce827f01d4053808b118219743bc81ac811702b40458096827302ec011809300ea19a404b81110e9202b443480f2825f00140564127a2ea491c8c940a380fa07843888754800f001c05140c1800e030208fc007059d0036003800c8237001c1b74115800e0e0a085c00706d5000e00380028213001c60340fd800e06d207ac0070349037e00395de81b3001c0b840d1800e2102066c0070235032e00380ca815b001c05640c3800e120a049c0070226025c05680bb0016024a05fcceb225e1fa205dc8c10137001c1ff4083902614d2034c813119a0bdc3ca40499d861be40fe846100924a72029d24700a50196034806191f6219444b88990c860092015c02b25561bd4411836300c206f474a886480c3192c71d802a80a7015434b404991f6513402a401183fa0042012c35d002d008e0038171004a001c011801b015a029402981130dae025c03a804901560194030807f00d603e2030c007015a1b5c6c6404980a6008c00d8113014a025c03a8065010601240304083812e01fc7df8223000e02b436b8a7480cb001c056811302222e34053402380460096003810d00a6044c056809713f20292011c00700a6044c0528023015602b436b809700ea38b46ac8659004a026a011c0a500a6008a030c06b02721daa011c0070afa02b408986d7012e) (ReplayFast.packedGroup 6 0x294013810700fd03de056807520be03da083c0ad02221b5c03a877902ca2ecc45480f7247e29ec872892881ef02b408880750a6e286448e400982f6071c06e876b00120464a3880f700fd0026056811102f6071c06e876b0226130c03a82810012029c5e681bf0cc2417c50c8975123a2494484898104d6162c93d8107028900260568111050219a403a87790d0e088c0058009119505ee0568075028e088c0bd80f282af068c03181b081bf023485b406980e2043c0ab406581da1efc06f882f107a03bc0b64049835a010437a81c28057020c53340118092065403288fb0055002646681990f2a01a496f8011122a002410788a8812b025400641cf8562035a002d2e7000904960928004839b355c00241cba7f20012058c0b10009072690f8004801b003400241c5988e00120e1c45b000907062a68004822f045c00241bd853a00120ddc4a9000906e61518004836f3bf400241b5874a00120d6ca77000906ae7cb8004835354e400241a78c7a00120d2cde10009068e90c800483434924002419f8bee00120cbc1b70009064e389800483234f440024187830e0012078c0f10009063e14f800483135094002408da0720012020c08d0009009e0208004802300440134185abae00120c1c011130505ee6e5800482eb55b40024173a97600120b8d569000905b626d800482a305440024169a60600120b3cb810009058e8fa800480c7018c0024161a56e00120add24100090566615800482af48240024155a21a00120a7cf2f000905365fe8004828f0fbc00240ef81de00120a2c01107d9050e1d7800482830eac002413f875a001206bc01101ad04f6232800482771174002410f849e0012076c24d000903a6201800481a30fc40024095800a03b45c081910a96330a033c00503fe061c90280e91352451c99b4055800a09340ff80d1104e1ea42fa85fb0a821dbc04a805505ba019a072c0050f8a0392061c66f000902260878004806f001433785cf207209cc11f816f06c200da00dc0050cde155481c801b0752030c1b0803704e609d4132408181121cb45d4808081131de434585690ace020645487930fce0e041bf808080a7001414e805325561bd423789bf27a6486457d82430cf635a40444053800a23ec8fb8053003a3c5c784930327c6486209cc005074a030431e4131800a0b64029867d0cfe15149f1412d800a4c0cab7956927f60ce4791410b800a059c7544087800a00c402880230326508471e8087018217ec981810b04a605d2043c0050326508401880511c7a23ec8fb8cab00aa2bec87789bf0a72420a00cc005025a0d9447d90390036006401b93fb010e07dc488808c825b00140ff888d051604b40eb84c1260619247b78e6a825f0c0447d82d902c247dc6558c910cf904b6002820b051501ce00280ed075a093c039867e8257001457d8f6504be43bca564129941a00da093cd410009048e002919304bd03ae0029539255619f2048c6d301d5000e002921f0cfe000c33e400f8da61b4448e8091001d0486038816e823b30f40024109800a03b43a5410386f23cf41dd810314ad03e600280ed268603c4186931681ef0014202810881d7112446940e7800a3bf412688152bae000c3d440e1891e48e206fcc9d0009034e40a8004813701e404d40bd800a0fbc79780bd1bc1034600293032491031600281ff080a056205ec54b00e2209c0b78005212203143d4406f800a0a741f781b70f7a02f402880d100de11c460d89bf0a7a2bec2b685a281a300140db80bd00a21ef414e88fb107a37842d781470a8e0d742d187ed0275004e00980c9800a23ec1f7806f03fa0bfc4df828d15f5004e00281b7017a014411187bd053a23ec41e8de1028e16bc176854706ba004c300861b10d902f600283ef0f7a04f205dc00507de3cbc6f080b78a960d4c33e40b5800a00c41f788150aaa014484194210a7a04e434b85a10586171c971876115f65142018c005260e00c41c840618f7a064c0304025800a06dc1f7829d016e018c3948c59210604a408d881d00c221943cf93ff05860092059c005036e0c041f78185053a1ca462c80632106093c191914b1bc23d54193821680db00141f7806d08e2562c9fc92bc815f0ea400240a9800a40e485b80711bc211bc12788fb107a0d8c73683132b2a0f0c0a08d5700aa2ee433d8cab1e462242050c0970235027600281b707de3cbc6f0883d00e2152c97390830236171c16190f315f6556a04dc00507de3cbc9028de121060d4c83f4097a1f20012049c005080a4c2a048c3811211022e2f48da880d71c3ca9940538b9e0012025c005060223ec0ff840500961dc2019c005053a23ec1f780ff0fe6048c432889c805f00142aa942102c1008e47d8005207215540118afb09621cdc655943722321bd412193d28047001414e83ef2072556c4df80710af24464095805480370014124823f255602f200cc00506ca0e94201956f0a9a30b432486f50af211340fb8cab27fe346c01b401786a63172008c3850009003e36886d3123a2e7ca8840058022043404b80ad001e00145c880230ed5004600c807f012e005c0088119003600cc05280d3025e00bc3b5401b802e006400881190126006c029809a8033003c0498017003602b40ff8019029e0ad421b88c107ba233200cc06b001e035409880170036)) (q (ReplayFast.packedGroup 6 0x363b58009003a005408684910022004c053810d001e00240e2811903020034014855510c90056056800f0012005400c80a700163a2408983d701c500760078009000220746f180ab080e000400c810d0012071408c881d108a1dac007800d01be01c40878e6d0052054418187f122460072014c009103a037c0878e6d202a01c46f1800f0aaa05f433d81430606287c3f8801d83ba1a5a006c0ad0226003482c807e8033002440e8de3001e06bc00ac76b001e002404e809301ba006403f400f826a1dac00780150219004e0568111087e1e2c43787d9103a378c0558c97114a30d492590e708560634045400f801e029c00e80a50caa088c079800b0046044c0ae800f014e029432a80090192004c0de81a501560bb40358cdc803b00240cb81190ed602ec06e81c70942099c1dc83d307be01cc03f400f826a007409a800f0012065c08c822301e6002c011811301660d1a011c0ad1a320292007c0090126003c03f40198012065c9db8118801f002405d81350012065c08c80dd07be099c2c5876a801302b40888019001e107c004810d00ea1de446080f3001600046de805712d202fa00dc0ad02221b7c3708a62803304d4007c0ad00320024086801b02321dac008843f001e02948aa8022801f043403f80750fb21dac11180fd022202b41f390c9092210fc3bc86c10da61b4433e89210a3e2fd4070822b09d22a5404c800e8033006c08c80190ed6002403a8291011203e4052810d0ed603f405681110ef22ecc05392f521921b8453180290e5e1cb45334029815a04440538779249630d440988110dc205fc48e8fc707020dfc047401b8012006c00e80ad014a009e08692890ed5006e08880ad00320024086876b00221f6421f80750ef2008c00d80a70cba1c947c8924b186a06fc1bf88130d82034401b800f0ab602aa00dc023001204343b580110032030c03f87d9011a006c01f80270156044403a80dd021a1dac2488779037e26ec33286630205009e08880ad038e0374086876b092210fc0b782e901fa0ee4135895d001d006e068801a8047002400ec10d002a1daa00cc009021a02b43b58113055e00561118011815a002c925400980ea002401380150032046400888c101e600741a3813b028e05640a08a0f18f9007608c81bb068d004603a8009004e005400c81190022029c32e872500820374460840a802304640088023068e03ca00cc13b11f623040b881ef0382002c0fe807f0956160c06e8049014a013400c8619014d006639b80e911f63aa463891f7044a056a00ac027001201d43bc876b0032029432b8015023200ac05387251ae602ac0148033003a00f2019c0a70e4a01d4052865700fe0fec019868b0ad24bd44da90b1020100ce053872500ea0fec3bc885f10c205fc1bf8038803b192c47d8d5501820072014c0ad00ea0294079800b04520e041bf90c91e220244014401d803a38cc432401d828e007441081a6803b23ec0a381ff216604e429082df1382283400e812b027e02bc0c79526805700540048019014a195c01380750ef200f40568075014a195c3668147010e05e200ac111015a002400c80a50cae1b343b5802711f601d407483650056029c3928d73008a02ac01980ff002a21941fd822907020dfc487805b11a6024422389208057029401580458cae06fa015c0ad06ca03a405288fb00ea00cc07f9247074e01ea00cc027001201d43bc8019014e1974392802b007a01060da8051014e051c029823a8057002400c80a70cba009c03a8779037200f200cc027036a01fc3b5802301ba071c2508239004603a400c4027815a002403a81130d8e012c4608009004e02b405286570ed6044c36380750ef2233c4548423082d009e3b5800910de009c08c802b01ba071ca38807f02ce07240b085fb022900ae0568119022600ac03f808501e100ae056811100ea1dac38a86c70ef2010474488cf1026204421b84490322248497a90b10f5e089c54a860f17ea38a40154041822202b43b587150d8e01d442f88610082204c015814917f1010674480ac805702b40888075102620444ba80a30055009e05681110ed601d400481130d8e012c2618281004e03740e381bf094219943318e8920be25d450c8083123a25ec484826b1e7a0f040a2813722fd009e3b5886f004e01042eb8044809702b466d80f2808b02b408881130e2a1b1c03a8779014e197483088a91d62011466e837f0ace24244cf863b2d69009e020882100e203a41b28127248e048c43185c30fe227040944009826a009c052800900ea1de43b5808101ba071c06b811902fe102c250804b01b7537403f40d78102071c01380a500ea1de40bf822300160204013800900ea1de406b819d0f25035e18088fb002a47dc176812c810304443b58027014a002403a8779044603cc005800101ae029c32a808081af01d4052802f2bf202aa013c135001204bc05381b500fe0b6447d802701ba071c111800101ae290c06d80ab0216046206bc0a700ea1c3c8fb8410804f04bc0538075026202ac11183fc801304d40568111022601d43bc876b02f603740e38009014a035c2be80270232099c5c688a91b121ed432c80f710be56c206bc0ad0222029436b80750ef202ac0ce8e2d1376417c6ac95b902ca204c32d844914c6248453389370cf248fc06b40278226) (q (ReplayFast.packedGroup 6 0x2c00280dd0232099c003816b021a212c6df8d3a8027003408e87f3001302b4003810d24960172001c00b015a000400480f3001a004c08c8207015638e408983dd000e232c36080028027002c0798005013d00260028007001e00040568009001a06ac103801301da001c08680cd0006037c36086f50352007c468816d0ed5004e05581131b76002a004c005000e0024007c8c102a500263f9800d01da06ac08e87a9001202b40008111001600342a580ab101a203c00280dd000e000c16c867b016205b421b876b00be3952004c00d0fe603b43d4851f023a02ac0038005035600fc03f8113001602b4003810d03d618dc406880f000a03742c788dd0366360c1a286dd00b1001600080ad001a00141ee8009023245240e54009815a0004005800507ba212c0038d5b0219001646080ad000e043400280a50ed6003c9254005800202b4005884b000e0434004876b11820f7402380ad0016003400280ab00121dac46080f31c72044c068818502ea03bc85b4009815a0034003810d087e12440088009036e01fc00a811901a20554009401580163bdc086401380020344073819302e5002600580ad000e043400880050156044c31b814a800b002c0068007021a212c00280d3008d001600080ad0016002405280050e92212c2be800d000e0f7440780d3023223040568111001604341a6876b01fa10fc24886e10036253c08284c9099a01f429d400f800202b41ee82231182009a004c00b000a212c0068007021a081c08c8d5b000202b42a483dd035202340b74005800a02b40898007014a047c0ea8d18800b002c425800d000e04340698119069a21d4000800b015a042403f81190a92044c08687f307ba00140d4819f00122324516400d80020362003c001015a0364009800701ba00341ee80f30032002c05687811096071c5ef88cb0d4a1f9a006c0010016001c06e8013001a02ac42580d9002a0464133800f24b6029a007c00101b200340558013000e005403c818702323bfc00e80a51182003a00ec0ad0016037c93c8112802b002c056811101ba212c0a680e9012e1dac05286cd0b5a37744678113014e111c740805502ed001e005800d0156212c00a80f305f202b400080d9028e004c00a83dd1d12044c00e811b000e01a406f401d815a05340c280c701423c7c05240158002004c00680d9002a01e400e8001015a0294366865700f2494a00ec147029e062200ac0ad012e072c3a780a48027002c425822301e61e040098119002a362406e4015844600340558133000202b4005811101b2003400980ab044603cc71c811307ba13cc3c0884b0136001c052876b2c3a196c29b8ce722b63e3c453899702be2482009c001001602b4088800d0156088c07983dd09e61e0442580d9029a1dac6a4863306421f9c2dd8e831f1e3e22007c001001602b408880dd04ce0034055884b01b21dac00783d307be01fc03381fb02260d0c36b80771aa1003600080d9002a007406e800d01e60e2400080ad07ba081c0cd400d800202b4005801d01ba0054006884b01b2130c01080a50d9a039408c8023014e1c949168d89119e203c40687850025008e00080ad01b200540068021014a48b40568001001a1a1c06c80e50232005401080a50d9a195c00e857d1182002c0568111101a203c06e826710961dac0e388cf115211243c18a630f6e264465c40218a9203aa00ec0ad0002005400680d9003a0f740cd8147029e04840d2401d800202b40058015001a212c06c84c3017a034c05281190d9a00740538725245a233c407880d2162004a00ec001017a051c0188063016900660a68388802b04d400080ad00160364006803b044603cc3c080a5002a029c32a884b2c3a1daa00bc001008602b200ac03b005e037400a80f3071203b408b80e902b6008200ac0ad0016005401780dd0602212c460804f0ed6071c0b484a10342232c08c86c110e653743148b8300fd005600080ad005e03743f983dd1182013c08e81690232099c00783d307be02bc03f810f02c50036000800b015a044442580d90986044c00687150d8e3a243f987f7101e203408e8119119e42c400980a50212049403f80a70cba1c8c6ea8c49184e1ab484090c48027044432b8d530316060c5cf84231c9d0036089800d0446000405683dd0045003e06e876b038e4f0a006c00d01ba000406c8549040e005c3a58119039a3bb413391470059003600080cb01b201b40d2800d000202b408980a50dae088c110400d800202dc06c400b80020352004c1e30172044a000c0ad001e00040528013001648b2003c13b028e05640dd8156800302b40078009002603cc00580010f023a2408983d70156033c0568009001e004c0058e8902260f5c00a800d00ca025406f8071027a20c4087816d02a207348e78007006900560568009001e004c0058e8902260f5c05481ae80272304006c0ad001e003405286cd01fa02b4006800f001200540538013001608a474481c7022601bc07140138012003c0068015002606ba00ac0ad001e0034052865700120054079800b0f023a2408980250079005600481970232003c006876b002a02b408887d9014a1b343c5886f02261c54744801301ea0bec05584491fd636a200ac02500c203740e38eff04ce128406d80c501f649ea009c0ad014a1b343de91330fd9) (ReplayFast.packedGroup 2 0x8009002a002c08880ad001a1fcc07687a90a3e203440787f7001e02ac00180a5000a0374003810d10963a04931891d1242265c53d8937002e1b344ea81cf0ced003e0078001800202b41ee8003014a001c0868011119607643b5400f80260014003800e802b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h63 h64 h108 h115 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z786,(R Z3934 u60 60),Z786,Z786⟩,Z1411,Z1952⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2889,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z951,Z4006,Z951,Z951⟩,Z1530,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨Z478,(R Z3313 u127 127),Z478,Z478⟩,⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,Z2374⟩,⟨⟨(R Z628 u69 69),Z3586,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u57 Z1235 57),Z1803,(R u57 (R u51 Z2499 51) 57)⟩⟩,⟨⟨⟨Z35,Z2782,Z35,Z35⟩,⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1433,(R u71 Z2002 71)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z979,Z4024,Z979,Z979⟩,(R u63 Z1547 63),Z2276⟩,⟨⟨Z510,Z3375,Z510,Z510⟩,⟨(R u7 Z1124 7),(R Z4099 u60 60),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1695,(R u63 Z2392 63)⟩,⟨⟨(R u70 Z668 70),Z3690,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1306,(R Z1847 u108 108),Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,Z3970,Z875,Z875⟩,Z1486,Z2040⟩,⟨⟨(R u65 Z399 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,(R Z1586 u127 127),Z2329⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3425,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1168,Z4119,Z1168,Z1168⟩,Z1725,(R Z2431 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3900,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1348 u59 59) u155 155),Z1880,Z2687⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 (R u51 Z2824 51) 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u51 Z902 51),Z3988,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1510,(R u57 Z2080 57)⟩,⟨⟨Z451,Z3198,Z451,Z451⟩,⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1621,Z2348⟩,⟨⟨Z586,Z3517,Z586,Z586⟩,⟨Z1202,Z4140,Z1202,Z1202⟩,(R u51 Z1752 51),Z2469⟩,⟨⟨Z746,Z3916,Z746,Z746⟩,Z1386,(R u6 Z1920 6),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2765,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z792,Z3940,Z792,Z792⟩,Z1415,(R u7 Z1967 7)⟩,⟨⟨(R u71 Z308 71),Z2897,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z956,(R Z4010 u60 60),Z956,Z956⟩,Z1534,Z2185⟩,⟨⟨Z487,Z3318,Z487,Z487⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1649 1),Z2379⟩,⟨⟨(R u6 Z638 6),Z3632,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1272,(R (R Z1822 u52 52) u164 164),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2786,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z3956,Z847,Z847⟩,(R (R Z1450 u61 61) u157 157),Z2011⟩,⟨⟨Z368,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z368,Z368⟩,⟨Z984,(R Z4029 u60 60),Z984,Z984⟩,(R u63 Z1553 63),Z2285⟩,⟨⟨Z519,Z3382,Z519,Z519⟩,⟨(R u71 Z1142 71),Z4104,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,(R u63 Z2396 63)⟩,⟨⟨(R u70 Z676 70),Z3746,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1317 u89 89) u122 122),(R Z1851 u108 108),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨Z162,(R u63 Z2808 63),Z162,Z162⟩,⟨Z882,(R Z3974 u60 60),Z882,Z882⟩,Z1491,Z2051⟩,⟨⟨Z424,Z3178,Z424,Z424⟩,⟨Z1013,Z4048,Z1013,Z1013⟩,(R (R Z1609 u64 64) u160 160),Z2333⟩,⟨⟨Z556,Z3445,Z556,Z556⟩,⟨Z1176,Z4124,Z1176,Z1176⟩,Z1733,Z2435⟩,⟨⟨(R u71 Z720 71),Z3904,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1370 u89 89) u123 123),Z1886,Z2691⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z2854 u115 115) u127 127),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u51 Z911 51),Z3992,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1514,Z2117⟩,⟨⟨Z459,Z3301,Z459,Z459⟩,⟨Z1057,Z4066,Z1057,Z1057⟩,Z1626,Z2357⟩,⟨⟨Z596,Z3524,Z596,Z596⟩,⟨Z1212,Z4145,Z1212,Z1212⟩,(R u51 Z1763 51),Z2476⟩,⟨⟨Z755,Z3920,Z755,Z755⟩,(R Z1399 u60 60),(R u6 Z1925 6),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2770,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z802 1),Z3944,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1419,(R Z1979 u167 167)⟩,⟨⟨(R u71 Z312 71),Z2902,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z963,Z4016,Z963,Z963⟩,(R u63 Z1538 63),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z496,Z3323,Z496,Z496⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨(R u6 Z647 6),Z3644,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1280,Z1826,Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2792,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z858,Z3960,Z858,Z858⟩,(R (R Z1454 u61 61) u157 157),Z2022⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z990,Z4034,Z990,Z990⟩,Z1565,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,⟨(R u71 Z1150 71),Z4109,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1710,Z2409⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,(R Z1321 u122 122),Z1860,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z188,(R u63 Z2814 63),Z188,Z188⟩,⟨Z892,Z3980,Z892,Z892⟩,Z1496,Z2061⟩,⟨⟨Z434,(R (R (R Z3182 u61 61) u64 64) u190 190),Z434,Z434⟩,⟨(R Z1027 u5 5),Z4052,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1613 u64 64) u160 160),Z2337⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,⟨Z1186,(R Z4129 u60 60),Z1186,Z1186⟩,Z1743,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1374 u89 89) u123 123),(R Z1900 u69 69),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2875,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z925,Z3996,Z925,Z925⟩,Z1519,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨Z468,Z3305,Z468,Z468⟩,⟨(R u6 Z1069 6),Z4070,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1630,Z2361⟩,⟨⟨Z607,Z3548,Z607,Z607⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1777,(R Z2484 u108 108)⟩,⟨⟨Z769,Z3924,Z769,Z769⟩,Z1403,(R u70 Z1940 70),(R Z2749 u113 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z809 1),Z3948,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1423,(R u71 Z1994 71)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z974 u52 52) u148 148),Z4020,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u63 Z1543 63),(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨Z503,Z3352,Z503,Z503⟩,⟨(R u7 Z1116 7),Z4094,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨(R u6 Z653 6),Z3665,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1292 u58 58) u154 154),Z1837,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2797,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z868,Z3964,Z868,Z868⟩,Z1482,Z2033⟩,⟨⟨(R u1 Z385 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z995,Z4038,Z995,Z995⟩,(R Z1582 u127 127),(R u125 Z2310 125)⟩,⟨⟨Z538,Z3417,Z538,Z538⟩,⟨(R u71 Z1156 71),Z4114,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1720,Z2415⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1344 u59 59) u155 155),Z1869,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u51 Z2819 51),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z897,Z3984,Z897,Z897⟩,Z1502,(R u57 Z2072 57)⟩,⟨⟨Z443,(R u125 Z3187 125),Z443,Z443⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1617,Z2342⟩,⟨⟨(R Z578 u108 108),Z3495,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1194,Z4135,Z1194,Z1194⟩,Z1747,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,Z1378,(R u6 Z1909 6),Z2700⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z947 u115 115),Z4000,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1525,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨Z473,Z3309,Z473,Z473⟩,⟨(R u6 Z1076 6),Z4075,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1635,Z2368⟩,⟨⟨Z613,Z3581,Z613,Z613⟩,⟨(R u57 Z1229 57),(R Z4162 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1797 u115 115),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z777,Z3930,Z777,Z777⟩,Z1407,(R u70 Z1947 70),Z2756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2761,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z787,Z3935,Z787,Z787⟩,Z1412,Z1958⟩,⟨⟨(R u71 Z301 71),Z2890,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z952,Z4007,Z952,Z952⟩,Z1531,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z480,(R Z3314 u127 127),Z480,Z480⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2376⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1237,Z1812,(R u57 (R u51 Z2502 51) 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2783,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z830 65),Z3953,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1434,(R u71 Z2003 71)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z981,Z4025,Z981,Z981⟩,(R u63 Z1549 63),Z2280⟩,⟨⟨Z512,Z3376,Z512,Z512⟩,⟨(R u7 Z1127 7),Z4100,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,Z2393⟩,⟨⟨(R u70 Z670 70),Z3696,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1307,Z1848,(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2804,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z876,Z3971,Z876,Z876⟩,Z1487,Z2045⟩,⟨⟨(R u65 Z405 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1002,Z4044,Z1002,Z1002⟩,Z1587,Z2330⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3427,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1170,(R Z4120 u60 60),Z1170,Z1170⟩,Z1727,(R Z2432 u127 127)⟩,⟨⟨(R Z709 u143 143),Z3901,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1354,Z1881,Z2688⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2835,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z903,Z3989,Z903,Z903⟩,Z1511,(R u57 Z2081 57)⟩,⟨⟨Z453,Z3199,Z453,Z453⟩,⟨(R Z1054 u69 69),Z4063,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1623,Z2351⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,⟨Z1204,Z4142,Z1204,Z1204⟩,(R u51 Z1754 51),Z2470⟩,⟨⟨Z749,Z3917,Z749,Z749⟩,Z1387,(R u6 Z1921 6),Z2710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2766,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z795 1),Z3941,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,(R u7 Z1971 7)⟩,⟨⟨(R u71 Z309 71),Z2898,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z957,Z4011,Z957,Z957⟩,Z1535,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z490,Z3319,Z490,Z490⟩,⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1650 1),Z2380⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1274,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2541⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2788,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z849,Z3957,Z849,Z849⟩,(R (R Z1451 u61 61) u157 157),Z2016⟩,⟨⟨(R u1 Z370 1),Z3096,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z986,Z4030,Z986,Z986⟩,Z1561,Z2294⟩,⟨⟨Z521,Z3384,Z521,Z521⟩,⟨(R u71 Z1144 71),Z4105,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1318 u89 89) u122 122),Z1852,(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z163,(R u63 (R u51 Z2811 51) 63),Z163,Z163⟩,⟨Z884,Z3975,Z884,Z884⟩,Z1492,Z2054⟩,⟨⟨Z425,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z425,Z425⟩,⟨Z1019,Z4049,Z1019,Z1019⟩,(R (R Z1610 u64 64) u160 160),Z2334⟩,⟨⟨Z565,Z3446,Z565,Z565⟩,⟨Z1178,Z4125,Z1178,Z1178⟩,Z1736,Z2437⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1371 u89 89) u123 123),Z1890,Z2692⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z2857 u115 115) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u51 Z913 51),Z3993,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1516,Z2122⟩,⟨⟨Z460,Z3302,Z460,Z460⟩,⟨(R u6 Z1060 6),Z4067,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1627,Z2358⟩,⟨⟨Z599,Z3545,Z599,Z599⟩,⟨Z1213,Z4148,Z1213,Z1213⟩,Z1768,Z2477⟩,⟨⟨Z758,Z3921,Z758,Z758⟩,(R Z1400 u60 60),(R Z1926 u166 166),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1420,(R u71 Z1988 71)⟩,⟨⟨(R u71 Z313 71),Z2903,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z965,Z4017,Z965,Z965⟩,Z1539,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z498,Z3325,Z498,Z498⟩,⟨Z1105,Z4091,Z1105,Z1105⟩,(R u1 Z1659 1),Z2384⟩,⟨⟨(R u6 Z648 6),Z3645,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1281,Z1828,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨Z88,Z2793,Z88,Z88⟩,⟨Z860,Z3961,Z860,Z860⟩,(R u125 Z1458 125),Z2023⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z992,Z4035,Z992,Z992⟩,Z1566,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z528,Z3412,Z528,Z528⟩,⟨(R u71 Z1152 71),(R Z4110 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1715,Z2410⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1322,Z1863,(R (R (R u51 Z2617 51) u52 52) u179 179)⟩⟩,⟨⟨⟨Z189,(R u63 Z2815 63),Z189,Z189⟩,⟨Z894,Z3981,Z894,Z894⟩,Z1497,Z2063⟩,⟨⟨Z437,(R (R (R Z3183 u58 58) u61 61) u190 190),Z437,Z437⟩,⟨Z1031,Z4053,Z1031,Z1031⟩,Z1614,Z2339⟩,⟨⟨(R Z575 u108 108),Z3488,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1187,Z4130,Z1187,Z1187⟩,Z1744,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z729 71),Z3909,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1375,(R Z1901 u69 69),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z926,Z3997,Z926,Z926⟩,Z1520,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨Z469,Z3306,Z469,Z469⟩,⟨(R u6 Z1071 6),Z4072,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1632,Z2362⟩,⟨⟨Z609,Z3550,Z609,Z609⟩,⟨(R u57 Z1223 57),Z4158,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1783,Z2485⟩,⟨⟨Z771,Z3925,Z771,Z771⟩,Z1404,(R u70 Z1941 70),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2779,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z811 1),Z3949,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1426,(R u71 Z1997 71)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4021,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u63 Z1544 63),(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨Z504,Z3353,Z504,Z504⟩,⟨(R u7 Z1118 7),Z4095,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),(R u63 Z2388 63)⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1293 u58 58) u154 154),Z1841,Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z870,Z3965,Z870,Z870⟩,Z1483,Z2034⟩,⟨⟨(R u1 Z386 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z998,Z4039,Z998,Z998⟩,(R Z1583 u127 127),(R u125 Z2316 125)⟩,⟨⟨(R Z548 u140 140),Z3418,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1158,Z4115,Z1158,Z1158⟩,Z1721,Z2419⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1345 u59 59) u155 155),(R Z1874 u5 5),Z2684⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u63 Z2820 63),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z898,Z3985,Z898,Z898⟩,Z1505,(R u57 Z2074 57)⟩,⟨⟨Z446,(R u125 Z3188 125),Z446,Z446⟩,⟨Z1041,Z4058,Z1041,Z1041⟩,Z1618,Z2343⟩,⟨⟨(R Z579 u108 108),Z3496,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1196,Z4136,Z1196,Z1196⟩,Z1748,Z2463⟩,⟨⟨Z739,Z3913,Z739,Z739⟩,Z1380,(R u6 Z1912 6),Z2703⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z948 u115 115),Z4001,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1526,Z2161⟩,⟨⟨Z474,Z3310,Z474,Z474⟩,⟨(R u6 Z1077 6),Z4077,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1636,Z2369⟩,⟨⟨Z616,Z3582,Z616,Z616⟩,⟨(R u57 Z1231 57),Z4163,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1798 u115 115),(R u57 Z2493 57)⟩,⟨⟨Z778,Z3931,Z778,Z778⟩,Z1408,(R u70 Z1949 70),Z2757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z789,Z3936,Z789,Z789⟩,Z1413,(R u7 Z1962 7)⟩,⟨⟨(R u71 Z302 71),Z2891,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z953,Z4008,Z953,Z953⟩,Z1532,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨Z481,(R Z3315 u127 127),Z481,Z481⟩,⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2377⟩,⟨⟨Z633,Z3603,Z633,Z633⟩,Z1269,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 (R u51 Z2503 51) 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2784,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z840 u89 89) u113 113),Z3954,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1436,(R u71 Z2004 71)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z982,Z4027,Z982,Z982⟩,(R u63 Z1550 63),Z2281⟩,⟨⟨Z513,Z3378,Z513,Z513⟩,⟨(R u7 Z1129 7),Z4102,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1698,(R u63 Z2394 63)⟩,⟨⟨(R u70 Z673 70),Z3703,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1309,(R Z1849 u108 108),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨Z141,Z2806,Z141,Z141⟩,⟨Z878,Z3972,Z878,Z878⟩,Z1488,Z2048⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R u125 Z3155 125) u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1003,(R Z4045 u60 60),Z1003,Z1003⟩,Z1601,Z2331⟩,⟨⟨Z554,Z3441,Z554,Z554⟩,⟨Z1172,Z4121,Z1172,Z1172⟩,Z1730,(R Z2433 u127 127)⟩,⟨⟨(R u71 Z714 71),Z3902,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1356,Z1883,Z2689⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2836,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u51 Z905 51),Z3990,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1512,(R u57 Z2083 57)⟩,⟨⟨Z454,Z3200,Z454,Z454⟩,⟨(R Z1055 u69 69),Z4064,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1624,Z2354⟩,⟨⟨Z592,Z3521,Z592,Z592⟩,⟨Z1207,Z4143,Z1207,Z1207⟩,(R u51 Z1758 51),Z2471⟩,⟨⟨Z751,Z3918,Z751,Z751⟩,Z1389,(R u6 Z1923 6),Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z798 1),Z3942,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,(R u7 Z1973 7)⟩,⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z959,Z4012,Z959,Z959⟩,Z1536,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z493,Z3320,Z493,Z493⟩,⟨(R u70 Z1100 70),(R Z4087 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),Z2381⟩,⟨⟨(R u6 Z642 6),Z3641,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1275,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2547⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2790,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z854,Z3958,Z854,Z854⟩,(R (R Z1452 u61 61) u157 157),Z2017⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z987,Z4032,Z987,Z987⟩,Z1562,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z522,Z3385,Z522,Z522⟩,⟨(R u71 Z1146 71),Z4106,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1705,(R u63 Z2399 63)⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1319 u89 89) u122 122),Z1853,(R u51 Z2610 51)⟩⟩,⟨⟨⟨Z164,(R u51 Z2812 51),Z164,Z164⟩,⟨Z886,Z3976,Z886,Z886⟩,Z1493,Z2059⟩,⟨⟨Z431,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z431,Z431⟩,⟨Z1022,Z4050,Z1022,Z1022⟩,(R (R Z1611 u64 64) u160 160),Z2335⟩,⟨⟨Z567,Z3469,Z567,Z567⟩,⟨Z1181,Z4127,Z1181,Z1181⟩,Z1741,Z2439⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1372 u89 89) u123 123),Z1892,Z2693⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2858 u115 115) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u51 Z916 51),Z3994,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1517,Z2124⟩,⟨⟨Z463,Z3303,Z463,Z463⟩,⟨(R u6 Z1063 6),Z4068,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1628,Z2359⟩,⟨⟨(R Z601 u5 5),Z3546,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1214,Z4149,Z1214,Z1214⟩,Z1773,(R Z2482 u108 108)⟩,⟨⟨Z760,Z3922,Z760,Z760⟩,(R Z1401 u60 60),(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z806 1),Z3946,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1421,(R u71 Z1991 71)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z972 u148 148),Z4018,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1540,Z2214⟩,⟨⟨Z500,Z3327,Z500,Z500⟩,⟨Z1110,Z4092,Z1110,Z1110⟩,(R Z1661 u161 161),(R u63 Z2385 63)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1283,Z1829,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2794,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z863,Z3962,Z863,Z863⟩,(R Z1475 u89 89),Z2025⟩,⟨⟨(R u1 Z382 1),(R (R Z3103 u108 108) u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z993,Z4036,Z993,Z993⟩,Z1571,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z532,Z3413,Z532,Z532⟩,⟨(R u71 Z1153 71),Z4111,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1716,Z2412⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1330,Z1864,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z190,(R u63 (R u51 Z2817 51) 63),Z190,Z190⟩,⟨Z895,Z3982,Z895,Z895⟩,Z1499,(R u57 Z2067 57)⟩,⟨⟨Z440,(R (R (R Z3184 u58 58) u64 64) u190 190),Z440,Z440⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,Z1615,Z2340⟩,⟨⟨(R Z576 u108 108),Z3489,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1191,Z4132,Z1191,Z1191⟩,Z1745,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3910,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1376,(R Z1902 u69 69),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z929,Z3998,Z929,Z929⟩,Z1522,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨Z471,Z3307,Z471,Z471⟩,⟨(R u6 Z1073 6),Z4073,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1633,Z2366⟩,⟨⟨Z610,Z3553,Z610,Z610⟩,⟨(R u57 Z1225 57),(R Z4159 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1795 u115 115),(R Z2486 u108 108)⟩,⟨⟨Z772,Z3926,Z772,Z772⟩,Z1405,(R u70 Z1944 70),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z814 u145 145),Z3950,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1427,(R u71 Z1999 71)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4022,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1545,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z506,Z3372,Z506,Z506⟩,⟨(R u7 Z1120 7),Z4097,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1687 u105 105) u113 113),Z2389⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1294 u58 58) u154 154),Z1844,Z2580⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z872,Z3966,Z872,Z872⟩,Z1484,Z2038⟩,⟨⟨(R Z391 u137 137),(R u125 (R u121 Z3138 121) 125),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z999,Z4040,Z999,Z999⟩,(R Z1584 u127 127),(R u125 Z2318 125)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3422,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1163,Z4116,Z1163,Z1163⟩,Z1722,Z2421⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1346 u59 59) u155 155),(R Z1875 u5 5),Z2685⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 Z2821 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z899,Z3986,Z899,Z899⟩,Z1508,(R u57 Z2076 57)⟩,⟨⟨Z448,(R u125 Z3192 125),Z448,Z448⟩,⟨Z1043,Z4059,Z1043,Z1043⟩,Z1619,Z2345⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,⟨Z1198,(R Z4137 u60 60),Z1198,Z1198⟩,(R u51 Z1749 51),Z2464⟩,⟨⟨Z742,Z3914,Z742,Z742⟩,Z1381,(R u6 Z1915 6),Z2704⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2887,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z949 u115 115),Z4002,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1528,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨Z475,(R Z3311 u127 127),Z475,Z475⟩,⟨(R Z1079 u150 150),Z4078,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1637,Z2371⟩,⟨⟨Z625,Z3583,Z625,Z625⟩,⟨(R u57 Z1232 57),(R Z4165 u60 60),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z781,Z3932,Z781,Z781⟩,Z1409,(R u70 Z1950 70),Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,Z3939,Z790,Z790⟩,Z1414,(R u7 Z1965 7)⟩,⟨⟨(R u71 Z303 71),Z2896,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z954,(R Z4009 u60 60),Z954,Z954⟩,Z1533,Z2170⟩,⟨⟨Z484,Z3317,Z484,Z484⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),Z2378⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1271,(R (R Z1821 u44 44) u164 164),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2785,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3955,Z845,Z845⟩,Z1445,Z2005⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z983,Z4028,Z983,Z983⟩,(R u63 Z1552 63),Z2283⟩,⟨⟨Z516,Z3380,Z516,Z516⟩,⟨(R u71 Z1139 71),Z4103,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,Z2395⟩,⟨⟨(R u70 Z674 70),Z3706,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1312,(R Z1850 u108 108),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨Z161,(R u51 Z2807 51),Z161,Z161⟩,⟨Z880,(R Z3973 u60 60),Z880,Z880⟩,Z1490,Z2049⟩,⟨⟨Z421,Z3158,Z421,Z421⟩,⟨Z1004,Z4046,Z1004,Z1004⟩,(R Z1608 u160 160),Z2332⟩,⟨⟨Z555,Z3443,Z555,Z555⟩,⟨Z1174,Z4123,Z1174,Z1174⟩,Z1731,(R Z2434 u127 127)⟩,⟨⟨(R u71 Z717 71),Z3903,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1365,Z1884,Z2690⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z2853 u115 115) u127 127),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u51 Z907 51),Z3991,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1513,Z2086⟩,⟨⟨Z457,(R Z3210 u122 122),Z457,Z457⟩,⟨(R Z1056 u69 69),Z4065,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1625,Z2356⟩,⟨⟨Z593,Z3522,Z593,Z593⟩,⟨Z1210,(R Z4144 u60 60),Z1210,Z1210⟩,(R u51 Z1760 51),Z2475⟩,⟨⟨Z752,Z3919,Z752,Z752⟩,Z1392,(R u6 Z1924 6),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2768,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z800 1),Z3943,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1418,(R u7 Z1976 7)⟩,⟨⟨(R u71 Z311 71),Z2901,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z962,Z4015,Z962,Z962⟩,Z1537,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z495,Z3321,Z495,Z495⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨(R u6 Z644 6),Z3642,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1277,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2548⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2791,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z3959,Z856,Z856⟩,(R (R Z1453 u61 61) u157 157),Z2019⟩,⟨⟨(R u1 Z376 1),(R (R Z3100 u122 122) u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z988,Z4033,Z988,Z988⟩,Z1563,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z526,Z3386,Z526,Z526⟩,⟨(R u71 Z1148 71),Z4108,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1707,(R u63 Z2401 63)⟩,⟨⟨Z682,Z3816,Z682,Z682⟩,(R (R Z1320 u89 89) u122 122),Z1854,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z187,(R u51 Z2813 51),Z187,Z187⟩,⟨Z889,Z3979,Z889,Z889⟩,Z1494,Z2060⟩,⟨⟨Z433,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z433,Z433⟩,⟨(R Z1025 u5 5),Z4051,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1612 u64 64) u160 160),Z2336⟩,⟨⟨Z570,Z3470,Z570,Z570⟩,⟨Z1184,Z4128,Z1184,Z1184⟩,Z1742,Z2450⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1373 u123 123),Z1895,(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2859,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z919,Z3995,Z919,Z919⟩,Z1518,Z2126⟩,⟨⟨Z466,Z3304,Z466,Z466⟩,⟨(R u6 Z1067 6),Z4069,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,Z2360⟩,⟨⟨(R Z602 u5 5),Z3547,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1215,(R Z4150 u60 60),Z1215,Z1215⟩,Z1774,(R Z2483 u108 108)⟩,⟨⟨Z761,Z3923,Z761,Z761⟩,Z1402,(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2777,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1422,(R u71 Z1993 71)⟩,⟨⟨Z315,Z2906,Z315,Z315⟩,⟨(R (R Z973 u52 52) u148 148),Z4019,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u63 Z1541 63),(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨Z501,Z3328,Z501,Z501⟩,⟨(R u7 Z1113 7),Z4093,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1291 u58 58) u154 154),Z1835,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2796,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z3963,Z866,Z866⟩,Z1481,Z2028⟩,⟨⟨(R u1 Z383 1),(R (R Z3104 u108 108) u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z994,Z4037,Z994,Z994⟩,Z1572,(R u125 Z2305 125)⟩,⟨⟨Z533,Z3415,Z533,Z533⟩,⟨(R u71 Z1155 71),Z4113,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1718,Z2413⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1336,Z1866,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u51 Z2818 51),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z896,Z3983,Z896,Z896⟩,Z1500,(R u57 Z2070 57)⟩,⟨⟨Z442,(R u125 Z3186 125),Z442,Z442⟩,⟨Z1035,Z4055,Z1035,Z1035⟩,Z1616,Z2341⟩,⟨⟨(R Z577 u108 108),Z3491,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1193,Z4133,Z1193,Z1193⟩,Z1746,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1377,Z1905,(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2883 u64 64) u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z935,Z3999,Z935,Z935⟩,Z1523,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨Z472,Z3308,Z472,Z472⟩,⟨(R u6 Z1074 6),(R Z4074 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,Z2367⟩,⟨⟨Z612,Z3559,Z612,Z612⟩,⟨(R u57 Z1226 57),Z4160,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1796 u115 115),(R Z2487 u108 108)⟩,⟨⟨Z775,Z3929,Z775,Z775⟩,Z1406,(R u70 Z1946 70),Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2781,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1428,(R u71 Z2000 71)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4023,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1546,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z507,Z3373,Z507,Z507⟩,⟨(R u7 Z1122 7),Z4098,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1693,(R u63 Z2390 63)⟩,⟨⟨(R u70 Z667 70),Z3689,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1295 u58 58) u154 154),(R Z1846 u108 108),Z2583⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2802,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z3969,Z873,Z873⟩,Z1485,Z2039⟩,⟨⟨(R u65 Z396 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1000,Z4041,Z1000,Z1000⟩,(R Z1585 u127 127),(R Z2324 u105 105)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3424,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1164,Z4118,Z1164,Z1164⟩,Z1724,(R Z2429 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1347 u59 59) u155 155),Z1879,Z2686⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 (R u51 Z2823 51) 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z900,Z3987,Z900,Z900⟩,Z1509,(R u57 Z2078 57)⟩,⟨⟨Z450,(R u125 Z3194 125),Z450,Z450⟩,⟨(R Z1051 u69 69),(R Z4060 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1620,Z2346⟩,⟨⟨Z584,Z3501,Z584,Z584⟩,⟨Z1200,Z4138,Z1200,Z1200⟩,Z1751,Z2465⟩,⟨⟨Z745,Z3915,Z745,Z745⟩,Z1383,(R u6 Z1918 6),Z2706⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2888,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z950 u115 115),Z4005,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1529,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨Z477,(R Z3312 u127 127),Z477,Z477⟩,⟨(R u70 Z1086 70),Z4079,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,Z2372⟩,⟨⟨(R Z627 u69 69),Z3585,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1234 57),Z1800,(R u57 Z2497 57)⟩,⟨⟨Z784,(R Z3933 u60 60),Z784,Z784⟩,Z1410,(R u70 Z1951 70),Z2759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
