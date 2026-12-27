import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2464787 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277083) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 13422362641) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833759) (lf 14832804045)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 12214632502) (lf 3288703019) (lf 3288703019)) (lf 1477220814650114056) (lf 1603340847750348836)) (node (node (lf 47830836371475) (lf 3539303) (lf 47830836371475) (lf 47830836371475)) (lf 3691405347) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 118761685827734) (lf 140754602934462))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 16912449553) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 12913148743045081579550)) (node (node (lf 1712273) (lf 3424585) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 8560262138234951729288) (lf 1941707)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447573) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 136903762026697) (lf 3195139))) (node (node (node (lf 79791760605864921497911300) (lf 3260721) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 139652204838996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5436448837) (lf 13429788193594314162220)) (node (node (lf 119309428007063) (lf 3219847) (lf 119309428007063) (lf 119309428007063)) (lf 11437260579116744491030) (lf 46734814781461) (lf 136904768684216)) (node (node (lf 6375858207) (lf 12482723847) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 12765561280206010400794) (lf 3211529))) (node (node (node (lf 1679505) (lf 3473719) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 17248788689)) (node (node (lf 117110136283283) (lf 3211615) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 16643981412) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 50031738740763) (lf 1105925) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 1761367) (lf 139104060407996)) (node (node (lf 2214830105) (lf 16643981319) (lf 2214830105) (lf 2214830105)) (lf 8523341871) (lf 68725718605853) (lf 3195157)))) (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 14362001425) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 16980353181)) (node (node (lf 1433759) (lf 3457347) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 138550679928886) (lf 3288703013) (lf 3288703013)) (lf 128106595147973) (lf 196819494158374)) (node (node (lf 84023517438318590189256710) (lf 3309933) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 92484965266054652776169490) (lf 16040714439) (lf 132507192107241)) (node (node (lf 2214830101) (lf 14228168788) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 119311441764553) (lf 141304359002353))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 92369177608216) (lf 56628003266595) (lf 56628003266595)) (lf 5570617411) (lf 14967070927)) (node (node (lf 3422724115) (lf 3162443) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 13422608456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50033081278531) (lf 1958059)) (node (node (lf 18143619768341) (lf 3473779) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 5839167571) (lf 3080313)) (node (node (lf 14832607389) (lf 17046741118) (lf 14832607389) (lf 14832607389)) (lf 4094074925) (lf 14564270233) (lf 3260675))) (node (node (node (lf 7379454313395251101828) (lf 3227955) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333091880732508196) (lf 102265856147496) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 954875284611965060) (lf 14967087321)) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 16980484301)) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 1531270608053633044) (lf 68726792364093)) (node (node (lf 12819112095) (lf 14227767303) (lf 12819112095) (lf 12819112095)) (lf 1135011022429913260) (lf 121510733373595) (lf 3244301))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 119858847760436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217821735768226848774) (lf 17248690337)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 16643981414) (lf 97318524526761) (lf 97318524526761)) (lf 6376005711) (lf 17114734831)) (node (node (lf 120407194837147) (lf 1187845) (lf 120407194837147) (lf 120407194837147)) (lf 833265998702641304) (lf 52232641372183) (lf 210015244632158)) (node (node (lf 725166411895472272) (lf 17046683655) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705591) (lf 12839492372788973043740) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3457315) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 819217) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228259873) (lf 1826911)) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 117660227125306) (lf 7315234853) (lf 7315234853)) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 100615985504407) (lf 3244399) (lf 100615985504407) (lf 100615985504407)) (lf 29140480991253) (lf 62127843434569) (lf 132507057856721)) (node (node (lf 6241361941) (lf 14630821978) (lf 6241361941) (lf 6241361941)) (lf 103366643761306) (lf 16711885015) (lf 17249067249))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 17114587351)) (node (node (lf 5570224147) (lf 3457357) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 139651399532616) (lf 4228259887) (lf 4228259887)) (lf 13893214411) (lf 68727060930661)) (node (node (lf 10330320810210796666888) (lf 3375481) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499191) (lf 6107619411) (lf 3080313)) (node (node (lf 2214846487) (lf 10200743943) (lf 2214846487) (lf 2214846487)) (lf 8389107741) (lf 1794139) (lf 3350935))) (node (node (node (lf 237573) (lf 3391797) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 954875284611965060) (lf 17248805081)) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 14630551642) (lf 12819226791) (lf 12819226791)) (lf 14832738507) (lf 1135039063399170220)) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 119311307415701) (lf 1711436585126035516)) (node (node (lf 14966579355) (lf 14630469639) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 999920078253801626) (lf 3162383))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 136351522422836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117661570228358) (lf 1153043565163184288)) (node (node (lf 7822230220957885309060) (lf 3457381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 797232803100295312) (lf 138554572243056) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449731147) (lf 140203907735727)) (node (node (lf 102815008776339) (lf 10201636888) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424494424216) (lf 1540278906820018198) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 11274616849) (lf 2886000675) (lf 2886000675)) (lf 69823216672799) (lf 14832853197) (lf 3408153)))) (node (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 98967590576260) (lf 16107044881) (lf 98967590576260) (lf 98967590576260)) (lf 175926021685280) (lf 69825364451407)) (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 131953878499386) (lf 12684992683) (lf 12684992683)) (lf 128107132035209) (lf 131957033337000)) (node (node (lf 118208171532435) (lf 3375473) (lf 118208171532435) (lf 118208171532435)) (lf 1387137825643986964) (lf 14027448521) (lf 9445818464107210014896)) (node (node (lf 10537361557) (lf 1089638) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 136903762043033) (lf 17249018097))) (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 100066833784966) (lf 10201366552) (lf 100066833784966) (lf 100066833784966)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 14227914836) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 68727060930605)) (node (node (lf 1261025489527668744) (lf 3473785) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711974) (lf 6107586579) (lf 136904835801273)) (node (node (lf 4228112411) (lf 12080021511) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 51133398278171) (lf 3514795))) (node (node (node (lf 630829) (lf 3522869) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 47834058006599) (lf 17248805025)) (node (node (lf 99516071190675) (lf 3195229) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 15906513101) (lf 62129856897071)) (node (node (lf 50029859676187) (lf 3473791) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297269) (lf 120960776315028) (lf 139104127525053)) (node (node (lf 8191210140627843104918) (lf 835591) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341883) (lf 51133398294605) (lf 3293455))) (node (node (node (lf 647215) (lf 3375425) (lf 647215) (lf 647215)) (node (lf 12550774955) (lf 109963377180726) (lf 12550774955) (lf 12550774955)) (lf 44535120453641) (lf 195720318328900)) (node (node (lf 30238650343447) (lf 3408231) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (lf 14027448523) (lf 1974385)) (node (node (lf 837756402579759250) (lf 12080685108) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 122609976533143) (lf 141304358756543)) (node (node (lf 1351717) (lf 12214255633) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 139103053766869) (lf 3522841))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 13422960712) (lf 55528894275619) (lf 55528894275619)) (lf 860289795624386718) (lf 16980353237)) (node (node (lf 1302663) (lf 3359043) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 12214648886) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 47832446984211) (lf 3178861) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 1946378261) (lf 13422362629) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 999917878962077846) (lf 1153061708313116862))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 16912621692) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 12913288357382577569822)) (node (node (lf 1204243) (lf 3457353) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769480) (lf 1941675)) (node (node (lf 7896026205551489900678) (lf 3359091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915996881045) (lf 16174948557) (lf 679987)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 119311307448473) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (lf 97926090784102505085681668) (lf 140202699579599)) (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 119861129461846) (lf 11879702699) (lf 11879702699)) (lf 6241787981) (lf 16980517101)) (node (node (lf 88520954912905) (lf 3375485) (lf 88520954912905) (lf 88520954912905)) (lf 105015777091735) (lf 51132995510293) (lf 1153058409375531192)) (node (node (lf 86441664369572614550798358) (lf 12483354682) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 12765570287405265141786) (lf 3227913))) (node (node (node (lf 1286277) (lf 3506487) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 109963242962996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 17248788641)) (node (node (lf 99516339658901) (lf 3277151) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703085) (lf 16912449636) (lf 7583703085) (lf 7583703085)) (lf 1695823) (lf 13503521126143398363182)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 52232641470535) (lf 1153060608667254972)) (node (node (lf 10625473221738958618640) (lf 16644104312) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8523341855) (lf 68725718556749) (lf 3227925)))) (node (node (node (node (lf 548899) (lf 3211553) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 14362484822) (lf 55528894341157) (lf 55528894341157)) (lf 1144019320927797406) (lf 139103053717709)) (node (node (lf 1695903) (lf 3490115) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 139650191573046) (lf 4094042157) (lf 4094042157)) (lf 128107132035271) (lf 1612349146650951718)) (node (node (lf 84023517546408279781031942) (lf 3342701) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 16040845519) (lf 141303419363561)) (node (node (lf 4093911069) (lf 14362001413) (lf 4093911069) (lf 4093911069)) (lf 104466222637226) (lf 136903762043093) (lf 17249067261))) (node (node (node (lf 188423) (lf 3506473) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 11880072519325024026691) (lf 17114587355)) (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 1486230763086635074) (lf 1663147)) (node (node (lf 13745439023113) (lf 3506547) (lf 13745439023113) (lf 13745439023113)) (lf 101167217803412) (lf 6107603027) (lf 3080313)) (node (node (lf 8117414157133615939732) (lf 1187847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074909) (lf 16711884953) (lf 3285391))) (node (node (node (lf 237585) (lf 3277107) (lf 237585) (lf 237585)) (node (lf 1333088032240467976) (lf 109962437656616) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 112163609419908) (lf 17248805085)) (node (node (lf 29139004497941) (lf 3473751) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 7315628109) (lf 16980484269)) (node (node (lf 7969714099905612644488) (lf 3473789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954168998) (lf 12544200348022960848916) (lf 208915598770268)) (node (node (lf 14966595743) (lf 14228185172) (lf 14966595743) (lf 14966595743)) (lf 1135011022429913244) (lf 122610245001371) (lf 3260685))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 12080414772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393167559) (lf 1153043565163249872)) (node (node (lf 6641530511650192507012) (lf 3375461) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 16912449638) (lf 132503030849709) (lf 132503030849709)) (lf 7449747535) (lf 16175194319)) (node (node (lf 102814874558611) (lf 1089553) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 1540282755446358086) (lf 210015244632126)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 12839492372788972978204) (lf 3227927)))) (node (node (node (node (lf 9798992004) (lf 3178789) (lf 9798992004) (lf 9798992004)) (node (lf 99517413531813) (lf 1187940) (lf 99517413531813) (lf 99517413531813)) (lf 4094042145) (lf 52232909938767)) (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 128107668906181) (lf 136904835670185)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 33538661720085) (lf 62127843418185) (lf 141303419314385)) (node (node (lf 6241624093) (lf 819205) (lf 6241624093) (lf 6241624093)) (lf 104466155389082) (lf 14564384921) (lf 141304224751857))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530236715075) (lf 14967038111)) (node (node (lf 3422773267) (lf 3178833) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 14698520779) (lf 62129722662989)) (node (node (lf 1261025489527685140) (lf 3408249) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638307680295) (lf 5839151171) (lf 141303956185305)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 68723570810925) (lf 52233044189267) (lf 3416479))) (node (node (node (lf 368645) (lf 3424565) (lf 368645) (lf 368645)) (node (lf 101716705222823) (lf 11275108392) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 14967054497)) (node (node (lf 83417800140907063963435012) (lf 3391835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 14630568026) (lf 16040452263) (lf 16040452263)) (lf 15906480331) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465886920854) (lf 121510330671253) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 4228341815) (lf 120960977551514) (lf 3211535))) (node (node (node (lf 647185) (lf 3277119) (lf 647185) (lf 647185)) (node (lf 1342104577880981547) (lf 138550545711156) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1646665) (lf 1153043564894748832)) (node (node (lf 1237015) (lf 3506533) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 139654083887216) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6375989319) (lf 17114718415)) (node (node (lf 120407194820755) (lf 11274616837) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 3422871587) (lf 11275477032) (lf 3422871587) (lf 3422871587)) (lf 96114251522628260181950494) (lf 16980353243) (lf 3424537)))) (node (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 1441185969645944864) (lf 69825364451359)) (node (node (lf 1187977) (lf 3342663) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 136351925076026) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769540) (lf 136355079848104)) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 14564368585) (lf 1157564759124410608))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (node (lf 100067236438150) (lf 10201382936) (lf 100067236438150) (lf 100067236438150)) (lf 46734412161093) (lf 140202699612375)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 68726792429645)) (node (node (lf 88520954929301) (lf 3506553) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973036711958) (lf 1744981) (lf 140754200363224)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 52232909905947) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 3359031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 138549740404776) (lf 128105521160357) (lf 128105521160357)) (lf 56630151028807) (lf 14832836817)) (node (node (lf 117108257235091) (lf 3277149) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719401) (lf 139652607492186) (lf 3288719401) (lf 3288719401)) (lf 14832738501) (lf 69826572574799)) (node (node (lf 32437539397651) (lf 3506559) (lf 32437539397651) (lf 32437539397651)) (lf 101717107875993) (lf 118761551593620) (lf 140754468831452)) (node (node (lf 1318945) (lf 1106022) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 68725718605909) (lf 3326223))) (node (node (node (lf 9961593105864873607174) (lf 3408193) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12550791339) (lf 116560447045686) (lf 12550791339) (lf 12550791339)) (lf 44535120437257) (lf 195720318328868)) (node (node (lf 47830836387863) (lf 3424615) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 14027448519) (lf 62129856946257)) (node (node (lf 981871590655615122) (lf 12214255621) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 122060287959238) (lf 140203773386943)) (node (node (lf 29139809902627) (lf 12215001142) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 121510733455517) (lf 3162395))))) (node (node (node (node (node (lf 286727) (lf 3490079) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 14227767313) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196298414) (lf 14832803997)) (node (node (lf 1433735) (lf 3391811) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 131953610063926) (lf 4094009387) (lf 4094009387)) (lf 1477224663142137864) (lf 196819964190790)) (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 16040714443) (lf 1657386792661942320)) (node (node (lf 4093878299) (lf 13422862408) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 122060220711062) (lf 140203706269886))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 17046683665) (lf 56628540153895) (lf 56628540153895)) (lf 5570601027) (lf 12913288357382309134366)) (node (node (lf 1543675923) (lf 3490121) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443753096) (lf 15906463915)) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163456660) (lf 16174948553) (lf 24830951474)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 136903762026649) (lf 3227907))) (node (node (node (lf 6198790635083801870468) (lf 3162419) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 98967321215016) (lf 26940786647049) (lf 26940786647049)) (lf 97926681079912863791333380) (lf 140202699579551)) (node (node (lf 46730922074131) (lf 3359063) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 14362116182) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 16175177933)) (node (node (lf 101715631349909) (lf 3391869) (lf 101715631349909) (lf 101715631349909)) (lf 101717107859607) (lf 1531274456545771588) (lf 1153058409375531192)) (node (node (lf 10805829787) (lf 13422362631) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 122610379350219) (lf 3178765))) (node (node (node (lf 1417349) (lf 3522871) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 116560312827956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98530627489893313900199942) (lf 17248755921)) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703081) (lf 17046683748) (lf 7583703081) (lf 7583703081)) (lf 5436465227) (lf 13503584177088541343790)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 52232641470487) (lf 2089087)) (node (node (lf 10805829785) (lf 16912449543) (lf 10805829785) (lf 10805829785)) (lf 34638576148527) (lf 68725718556701) (lf 3277077)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 14630469649) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228358193) (lf 139103053717661)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 128107668906183) (lf 136905372803273)) (node (node (lf 100615582834835) (lf 3162479) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 8781650092566125297862) (lf 132507192074449)) (node (node (lf 6241394717) (lf 14362386518) (lf 6241394717) (lf 6241394717)) (lf 104466222637210) (lf 119311441764505) (lf 141304358969585))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 14967070879)) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (lf 1486237360290627659) (lf 130857723052202)) (node (node (lf 18143619768329) (lf 3539315) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 5704933443) (lf 3080313)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 8389107765) (lf 136903761928345) (lf 3293443))) (node (node (node (lf 368657) (lf 3309875) (lf 368657) (lf 368657)) (node (lf 1333091880732508168) (lf 116559507521576) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 116561655931012) (lf 14967087265)) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 138552827412566) (lf 12819226795) (lf 12819226795)) (lf 100344827939109294114947140) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 3506557) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168982) (lf 1531274456545656852) (lf 208915598770236)) (node (node (lf 10671579287) (lf 14362001415) (lf 10671579287) (lf 10671579287)) (lf 1135011022429847708) (lf 122060556427466) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3522875) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 12080431156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113263121064070) (lf 999920078052524192)) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 17046683750) (lf 132503030849705) (lf 132503030849705)) (lf 5302214727) (lf 16175194287)) (node (node (lf 120407060603027) (lf 1187973) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424628740248) (lf 12617996332616565440534) (lf 210015244501054)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 12839492372788570325020) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 94569275629700) (lf 835601) (lf 94569275629700) (lf 94569275629700)) (lf 1441185969645944864) (lf 69825364451415)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 12483067962) (lf 11879686315) (lf 11879686315)) (lf 128106595131529) (lf 136355549880520)) (node (node (lf 118209782161559) (lf 3309935) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136125476) (lf 12396576851988690042896) (lf 141303419314353)) (node (node (lf 85837127663781805736280084) (lf 1089636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 136903762043081) (lf 17249050873))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 117657945423896) (lf 100617059377319) (lf 100617059377319)) (lf 46734412128323) (lf 17114587343)) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (lf 14698537163) (lf 62129722662957)) (node (node (lf 1261021641035644936) (lf 3424633) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 30239992635415) (lf 5839151123) (lf 141303956185273)) (node (node (lf 6375612447) (lf 11274616839) (lf 6375612447) (lf 6375612447)) (lf 68723570810909) (lf 52233044189259) (lf 3449251))) (node (node (node (lf 368669) (lf 3473717) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 11275124776) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 17248805073)) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 14027432133) (lf 69826572574823)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 101717107974313) (lf 120960776315076) (lf 141304224653501)) (node (node (lf 14966579351) (lf 819207) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 122060489179290) (lf 3244303))) (node (node (node (lf 385055) (lf 3309887) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 139650057355316) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453701) (lf 1153042465383121056)) (node (node (lf 30238247673875) (lf 3539301) (lf 30238247673875) (lf 30238247673875)) (node (lf 1080961228892078224) (lf 138555109113976) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7449731143) (lf 17114718383)) (node (node (lf 120409073901723) (lf 11275378728) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 12617996332616565440534) (lf 141304358887647)) (node (node (lf 3422904355) (lf 12080021521) (lf 3422904355) (lf 3422904355)) (lf 105015911309487) (lf 14832853149) (lf 3473689)))) (node (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 16643981329) (lf 30239321546787) (lf 30239321546787)) (lf 175926021586976) (lf 69825364418639)) (node (node (lf 1319057) (lf 3375433) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 7969930299079227113608) (lf 1958125)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674136010772) (lf 16174948559) (lf 9445818464107209818288)) (node (node (lf 14832345243) (lf 16107217008) (lf 14832345243) (lf 14832345243)) (lf 8389107771) (lf 16711885013) (lf 3162371))) (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 6241755211) (lf 68726792429613)) (node (node (lf 101715094462613) (lf 3539321) (lf 101715094462613) (lf 101715094462613)) (lf 1396146124410372118) (lf 51132995625029) (lf 140754200363192)) (node (node (lf 4228112407) (lf 12214255623) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 12765570287955625001034) (lf 3383707))) (node (node (node (lf 1286289) (lf 3408183) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 139649252048936) (lf 128104447385737) (lf 128104447385737)) (lf 56630687899719) (lf 17248788697)) (node (node (lf 99516339626131) (lf 3342685) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703087) (lf 835684) (lf 7583703087) (lf 7583703087)) (lf 15906480325) (lf 69826572574767)) (node (node (lf 50031738724379) (lf 3539327) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 120960574849172) (lf 140754468831420)) (node (node (lf 2214846493) (lf 16107044871) (lf 2214846493) (lf 2214846493)) (lf 4228309023) (lf 51133398294557) (lf 3522835))) (node (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (node (lf 102266259734699) (lf 117659958689846) (lf 102266259734699) (lf 102266259734699)) (lf 1477224663142154308) (lf 195719848296484)) (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 14966989007) (lf 62129856946225)) (node (node (lf 981886983952629915) (lf 12214902838) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455803985946) (lf 999917878962077846) (lf 140754603065566)) (node (node (lf 55528088969251) (lf 12482723857) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 139103053766861) (lf 3195163))))) (node (node (node (node (node (lf 286739) (lf 3522847) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 14228267092) (lf 55528357437477) (lf 55528357437477)) (lf 1144019321196298398) (lf 16980353229)) (node (node (lf 1695879) (lf 3424579) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 136351656640566) (lf 7315234859) (lf 7315234859)) (lf 114912455614661) (lf 196819964190758)) (node (node (lf 84022336846697872777953286) (lf 3244397) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840787) (lf 14966972615) (lf 1657386792527724592)) (node (node (lf 6241361947) (lf 14227767301) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 14564384981) (lf 141304359002361))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 17046839422) (lf 30239724199971) (lf 30239724199971)) (lf 5033746499) (lf 14967070935)) (node (node (lf 1812111379) (lf 3539273) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 13422592072) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 1958091)) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 14832345237) (lf 17046683653) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 16711885001) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 3195187) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920688686960707141640) (lf 100066832859176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747322053) (lf 9371950412022486253726)) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 14362132566) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 16175177901)) (node (node (lf 101715631349897) (lf 3416479) (lf 101715631349897) (lf 101715631349897)) (lf 105015642742935) (lf 1531274456545771540) (lf 2072701)) (node (node (lf 10805829783) (lf 13422878792) (lf 10805829783) (lf 10805829783)) (lf 851282596235411612) (lf 122610379350171) (lf 3195149))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 117659824472116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98531217785703672605851654) (lf 17248755873)) (node (node (lf 117110136316053) (lf 3342687) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 16107044966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436465223) (lf 13503584176538181550126)) (node (node (lf 10404368998033204142098) (lf 139269) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 10805813401) (lf 16912539772) (lf 10805813401) (lf 10805813401)) (lf 34638576148511) (lf 12839352759550854397980) (lf 3162391)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228358177) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 128106595147913) (lf 136905372803241)) (node (node (lf 118207768879251) (lf 3211631) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834773) (lf 1712209) (lf 141303419347177)) (node (node (lf 4093878293) (lf 14630469637) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 14564384969) (lf 17249067257))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 42336097181763) (lf 14967038159)) (node (node (lf 3422740499) (lf 3342667) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 138551887888456) (lf 3288719399) (lf 3288719399)) (lf 1486237360290619458) (lf 1941613)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 5704933395) (lf 3080313)) (node (node (lf 2214846491) (lf 1187975) (lf 2214846491) (lf 2214846491)) (lf 8389107757) (lf 9150562459341049888920) (lf 3326211))) (node (node (node (lf 630801) (lf 3375413) (lf 630801) (lf 630801)) (node (lf 1333091880732491784) (lf 117659019165736) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 116561924366468) (lf 14967054545)) (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 139652339056726) (lf 16040452267) (lf 16040452267)) (lf 13758980293) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 3539325) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167352037526) (lf 121510599237781) (lf 208915598639164)) (node (node (lf 12819095707) (lf 14362402902) (lf 12819095707) (lf 12819095707)) (lf 1135011022027194524) (lf 122060556427418) (lf 3326221))) (node (node (node (lf 253969) (lf 3195197) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (lf 117661167575174) (lf 1153043565163249824)) (node (node (lf 7822230220957683957892) (lf 3424613) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 136355548954736) (lf 132503030833321) (lf 132503030833321)) (lf 6375989323) (lf 140203907735759)) (node (node (lf 120409073885339) (lf 10200743941) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628641944) (lf 1540282755446358038) (lf 1720444884026638398)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 69823216672815) (lf 14832853205) (lf 3375385)))) (node (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 98967322140804) (lf 1187942) (lf 98967322140804) (lf 98967322140804)) (lf 175926021685296) (lf 52232909938719)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 12483084346) (lf 11611234469) (lf 11611234469)) (lf 128107668971721) (lf 136355549880488)) (node (node (lf 100615985488019) (lf 3342703) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136125460) (lf 12396716465226540220432) (lf 9445818464107210014928)) (node (node (lf 10805813403) (lf 835589) (lf 10805813403) (lf 10805813403)) (lf 4094124085) (lf 119311441666201) (lf 17249050865))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 95668787273862) (lf 119856968712216) (lf 95668787273862) (lf 95668787273862)) (lf 55530505150531) (lf 17114587295)) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 14227898452) (lf 4228243499) (lf 4228243499)) (lf 119860593524939) (lf 68727060930637)) (node (node (lf 1261025489527685128) (lf 3449251) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638307581975) (lf 6107586627) (lf 141303956054201)) (node (node (lf 2080595991) (lf 11275395112) (lf 2080595991) (lf 2080595991)) (lf 95509714816837451367415836) (lf 52233044189211) (lf 3482023))) (node (node (node (lf 630813) (lf 3506485) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 131952670539816) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 14966988961)) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832771277) (lf 62129856897103)) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 990910679573102740) (lf 141304224522429)) (node (node (lf 14966841503) (lf 1106020) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 1810525) (lf 3260687))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 102266795671606) (lf 11745468587) (lf 11745468587)) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 47830433718291) (lf 3359079) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (lf 7449862223) (lf 1144046262788145326)) (node (node (lf 120409073868947) (lf 12080021509) (lf 120409073868947) (lf 120409073868947)) (lf 94902964506261946789871642) (lf 122610110881943) (lf 141304358887615)) (node (node (lf 10699336765825203077155) (lf 12080783412) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 105015911309471) (lf 121510733455565) (lf 3490073)))) (node (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 16644186232) (lf 56627600613411) (lf 56627600613411)) (lf 175925887369248) (lf 69825364418591)) (node (node (lf 1450129) (lf 3408201) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 8560226109437932765320) (lf 16040960203)) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916265447589) (lf 14027432137) (lf 9445818464106941382832)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 14564368537) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 3244337) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 55531042054213) (lf 140202699612367)) (node (node (lf 84672462880915) (lf 3473749) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 138552693194836) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 13429734148748914294828)) (node (node (lf 101715631349911) (lf 3187075) (lf 101715631349911) (lf 101715631349911)) (lf 1396149973036613654) (lf 51132995624981) (lf 140754200232120)) (node (node (lf 6375596055) (lf 12214919222) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 12765570287955625000986) (lf 3178761))) (node (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 101716705222793) (lf 100067638165556) (lf 101716705222793) (lf 101716705222793)) (lf 56630151012419) (lf 14832836769)) (node (node (lf 117108525670547) (lf 3162463) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703017) (lf 16107044964) (lf 3288703017) (lf 3288703017)) (lf 15906611405) (lf 69826438291535)) (node (node (lf 50029859659795) (lf 57349) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297241) (lf 990910679573102740) (lf 140754468700348)) (node (node (lf 2214846489) (lf 16107233392) (lf 2214846489) (lf 2214846489)) (lf 8523341879) (lf 68725718605901) (lf 3178773))) (node (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (lf 12101424440460528091144) (lf 1603340847750348836)) (node (node (lf 30238650327059) (lf 3506535) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 16040730831) (lf 62129856716849)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 122060287959190) (lf 140754603065534)) (node (node (lf 29140078338083) (lf 12483436602) (lf 29140078338083) (lf 29140078338083)) (lf 140200551833775) (lf 139103053766813) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p2464787 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x44af83e107be25ec085834d18ee1e9a5cacb95179f2fcc4d34b95972a261c62c898318da007400b8bcf11752e5600d8019002e2d9c2c086110e7e30bc3db87f510aa04e45fa89a7172a103c1ef831d193930be39d858108a6007400b8829114612044c18c81185e313c4bd4b9588a6007400b8c591729327664f897a98b31cec3498c81132e25cc4bd822518b1208e4c58591104532661ef834d12f5208e6518c9d037a0f444c580f312ce00044af83df07c225ec0858c19069a1e9e3f5835312ee0d743d3821b12e61f54411807b0f7a2fdc4a88c98993b262c2c88c9d19471e3c4d34c9d931603cc64e898718da22e43de895117ee1db2650c3590e8132764c580f3193a2d9a64fc35912ed3276308801d00361db44a887bd11d61e543cc89a31336264c358867e99370ef43b0482d8f7620b264cc997192f1b7c3b44827926e209a64acbb511d5208e00d8019002e208c4278247081a0c72649cc8d0e9d32465e58b6e991f007400d867c98cb1b346324c8d9606214a645cb031179322636a8684990f11743444c858b3a30ac4c34c838daa1a1a640c01d0036005c39f873b06ba1a344b9899b13260b94127867d18ff319c4124c7d8036006400b8139063a31c43f84c7b85a2023a597cb2f12a131e6229868498ef0d6439f4c7598e221ea639c4eb0ed130be00d80170d2630ba638c94710a131be5ed876898db2e044c78c6b8c4e15fa627c595189d31a644f8c67928e23b2632c6cf00d9318e58c882298c304e449d87f791d21fda5cac76d13062e544ad4bb98e521b545dc4c598e7e1cec3468c591336265c62fc6d50ed53176628872a98b71a3439d4c598036005c4a889570f7a1ed4411885f04960ce44b982f706c625da62bc4470aa9315642d895310f1313e627873a98a71ed449a47fb927e1fea628c935126e21f2627c9970d2608944b94c4d8d262f02625c1d7081531263b684f70ed5311e1ca875e988b01ec0b387d30ffb25043fe4c438036264c620c6b10cf530fe61a884e987b1cb461dcbb70ed930e62b584f50ed130de36d8768986b1ef44a8876c9867091c4b94c31877a0e32617c24b12e530a600d8019075a0c7442788511852214a616c78f134e1a4c4cb898317fa11744ac8b4d0d1130ae00e8019183530a63de87b30f6a254443d89490ed6105c37e874c984f007400c801706b21cfc2ce85a7130e260c294854911761ecc44f848108ba265a612c6351841308e28e871c98431bcc3be4c1f927230765a68686983714a42a44c1986b20d3260bc39d0e9d30563db882898271c9442789531245304631c8c0f896a1752606c6110ed1302e3978c098e9e301e4998c05928e2512601cbb5109d30062c5873e97ff006c00b83590e7e2ff41258b5d12a12e0600e801917012ff63cc876b0daa266a5fdcb19109d2fe63d988f897e716445f94bf78c2215fa5fac58717e718c42bf4bf19722092a5cfcb9f10b52fbe5be831497db1ba43be4beb86ba0d3a1a4c35506912fa62f785ce97cf1f4c370807a90b31eec42c4be58b222de25f1cbdf11752f863de89510ed52f7e3d98bdd92661cb25edcbb70e592f663978933128e214418c4bd786aa0d3a5eac54917a71ee44604bd18f6623b433e4bcf8f66227c2408bcd88a616025e5c549179323c449088be978f23045e2c8e910ad2f0e4a388ba97830d8c3a04bbf8cfa2ef65a3885497771cc45dcc76b176f24c45dac95312a12ece3428bb196e224c25d7c67d16af2d5c3974bad926a24dc48e4bab8c7616123d5c7ab02cd2ea622d8684974f228c4908938974b1e7c41782709747259c001895f00f608cc3ea881f925e207a5d0c37910cf1ef44334b9f8f7a2e76498872e9737006c00c831897232e444144b998e6224cc3d988ed172f007400d867d13252e562408b938f7222925c8c7b7171f24e43974b8d88c615ac27b86849717232449b8956913324bc44c47a380f61e8c3e94b8988ba12025c3c5310c26118c2b547a38f4620c41384b858bae16f25c1c225132d2e06295854896ff16242c04b7d8e5e2d565aa885096ef007400b8b76906b14ac4c347ab90021eac41a827096f70d641a74b798f321cea5bbc48109ce12125bac91310692dce17c83a306292dc64a988f696df10fc33e4b6d8f1e2dae2d5873e96d31adc35c805a96b713445ad4b678b1615fa5b2c2f712a2255c3de87b5109e21e442f8317083204a419d4b638a120b540474b618f1a1df25afc24911ee2d764a9882296b7134c3ad427584ea0e3a5acc6ef0f121df25abc8ed16ab251c4994b53820a040c5854b5186721a1c5a7c861169b248447e4b4b8182151a5a4c1770b9d2d1e3db88f0968b03f419d4b43887e15125a0c22506712cfe0678b3d8ade151c59dcb2f11892ce63d98851062d2cde354877e966b1ba43bf4b338f6622ec2a34b318192151a597c7bd11712c7e006820b163d2cb62fe806c96570f0458a4b298b2e1602593c7d3164b016c3d187c68f3b1e740064b2381a22c860068b1f80b61e7449f87c4963b0ce458dc9311633254c42d4b178fa224fc4594b158d961b240364b13896a18fc2e64b1187d21daa587c6b1161b0eb43a64b0b845608b4584c00d00f61e844a087d2960f1f4c03d4b058e962c0e3da89489603248c4a9893095ff04542c04afd81ce156a57dc021017606640bc807d00d9) (ReplayFast.packedGroup 6 0x1ef446889510b7e1da43b681550da60f441ec89ff071a1d6438e8d499436351e36a8a169a8b2e746a1c7bd12a230ba6a0c7b900c20174313860e9a7f233447488629a7b231c4a38924967714a422e843f0ad62cec2a24d3b8142026c04089af00c225b4238844f093d1ee65038a0b0a5218442eb80a1013619243dc8a1f0e5a24c449987bd0f66231445d856b0a8a114c216849d1406117450b47b98c961ee439f4d2d87a21db259ec3950e9d1ee659e8a0b140e18442eb809d0136192c69689f71a7627bc0a5835f06ce03044fd89f305ee281c5058a1304120c6442b87b91182343a613cc271a1d34ee69689f70a52033c68788b9117e1ef43db88c511e234944fd835d13e634dc2b54d3984120c7269bca1708a6028404d845d14061274509842d1a6b082433e4d2d8a5231dc1b2836313f627bc4f980fd0ade231446587bd0f6e22e447e8d2d14062d0c5094d33844a34c6172824c9a5b028404d8a17044a15143448b3f885a114c24e4b3d81e6281c50585290c222cf46968a1e967b281c2eb86110c962cf44fb80f3141614a46988b3f13dd34c64fb809d013601744b68d31021a0d7c07781529a6303cc5038a0b0a52027404d807d135e27ec09282f70172054c1b389f31a62218c3dc88cd0add34c619e8225142d2cf604e809b00fa26bc59e8d31143e31dc091836502a534c60798a0b1a5f14a4696cc590add34ae501843f14252cf60798a0b018214a459e4d2997fe24c2693c0c1019e0ca44fb4d2581fa15ba62ccc591199345e68b83169a47028404f86e90d861c72690c2e50e05347e369871a9a3b18ac3384d1b8a52151268cc6d30d09345e5ff884e9a2b1b4c3be4d13872a1d82688c3630e79343e29485469a1b2d5c33d4b018e4a2c043974d0b8be61d7a43fc7890eb51eee3dd887e9a1316445054d078b4e280a682c2ff06752c0e58188ee9a070d641934d01813e026c1ae826c99ff1b4c3434cfd887a19e267dc43308aa120267cc5330f3933de07e8cf587a60cea679c7970eb533c629a83070e4933be357876099db08943444ceb8a5a14bc5904ce996360cea673c4410cf13396060832a99c726ac4b48091018a03345904ce18b2a162c501843f140d337e1ef833e99bb15c423b813499b70784065813299b3003440e87a192821e82593cb2700f5335e07e857099ab0a3c144841e99a70bdc19d4cd18a52282a667c0cb062d306e0678c1a999b0e5c20c4ccb935625a40488339067e07bc18180f91611332613386d3198f086c3434cc585f20e5c18a4cc38f8a016a660c6110ce12c165828934997f14a40678546997b10fc33c4cbb85fa1e723cfcbcb0cf11e763cf879c997311742b54cb78e52033c49d8bd30a8d32d61d6874e9967033c18b4cb1887e19e45e48544995f01ec37187d911ca2452656c3d90edd32ae49f88a88797133c22743c98796019c1e44ca98ebe1d743068c648893136c2244ca78b222b12652c5a70b222a8a651c4db089d327e04e80a1141616443394c9d807604e2596c5ff165932662d48672992b084c1954c858c2230ba640c72105921c5a4b0c961002a004a63ecc530e51228e49088a298e71cb46158c6d978624ca62cc72b0f7224ea627c3df0ed530a61b2873e97470d9439e4b83978615325bbc21b069d2dae3a58967976a250a411c5990e81091e4cf8247000225bc5d1897710462daa428c6e916c1208e00d801906be0d9c4bd897305ee0c6442887b3104a006c00b8b82848f267c5d1897701e6208c12387950f321e3c4d1899b134e30a41e88c98848f2e8c4bb800112de006c00c835f06ce25ec4b982f70632213c42887bd0f66248c4a8882510f6091c4d38b77185d091e00d80170f1a266c1728247066e1e1c4b384169047208c4cf4c3392a623aa617c3df0ed930b65c5856a919324dc4644c27967615aa5ffc95311892e8e5d1800112de2f3e1b28b6a974700044b7836517462f3a5c1cb8304952f3e5b689a6974703cc5e7897b18320f445d14bfd96e223aa5e7c3df1747264c4cb8c8f192a2ff2439c7d7122621ca437c94110dd2e66361875a972b1174342400180022e644cf4b778aca1c924b3c3ad1345257e2748c7291bf24fc46f47db91ce1ec603d87b10fb522961d1837a905323dc4a9889c800303cc00080fd12f603ec4af8829003600642ce8987184e25dc61588bf11821edc3dc88f110ae0c741ca83ad1346007400d875d0d5e19fc4c9482992f620a40ed8c7712ee007400d8019002e1cfc640835d130625cc4b3824f104a20ac3d987b910a222ec452831d090a0eb428789a30cea175c301854d130d259e00d801908260c7442a87b7132623c46474829802e006409c87f50f6e228c414897b003a006c39f8c8106ba260c4b98b770902092c12782db08ba2e8a4afc97b0f2a1e643c789a31336269c4af8b9512ee259c2ce8987185622fc3db88f118852e5600d8019002e0eb418e8c2910a20f4420887b3104a0d341a9835d043630ca4b3c78f134e30645bd83590e820f4410d8c2d12e62ffc4cb495f8f2a268c00c801702721fc43f987f50f661ed43db88bb10fa20a44b38977190a257a4b3c3ad18f9257e00d801718322dec1ac83d104361d0420c839504960c9c12889728f4f05dc2ea400193161644000410b8e461522000c98b01e62f3c079898b10462e540de83d112ce)) (q (ReplayFast.packedGroup 6 0x254c45d88fd10b623146878545142e35ec1e887830da636042b483370d1536064d5809112d215c422e8461140616a44f780c516161a1a6bdc9ab012225a46bd8571067e0cec2308303161535ee4d5809112d215a407e89ef0b52280c2188b530d1135de19d8b53067134ae3ea807a96d3283c3e38615144e19742eb860316d2288a693c6e90f052da6050809f1b4636624a8c45d0ae122a64a389451b011f4e5d987288f8f283c298865d135602444b485d71152289c3968933126a24c44a3893712a622ec4a288d312ae23142de85bf0ed21db42b5856f057e13d40de842700f61f4c4a087c71156349c5038603144625443a5874f143606145b44d278a8a12ec25548a9941e14c432e854f0bae1cb44998947117622a43018a071a1e15142168d270b5234aa693c0c1140e24c44a988c50ade15ac2298935126e21f439385610142026c4f785af0252033c24f89f70efa1e041e88419083a0e543ae832d1a4e1c2412d8a1b05ca27ca454ca0f0a6224c44a988c50ad624cc4a388d3128a02444b485d714461d2c3a785bd0b7e12fc0c2829309da109c02d87c5127e22a42554d378f122fb2681c42709552d76369871c966f355419d4b2f973e0cea3dec5d714461e3c3c88d99143d1ed624e8a028d531aa41c547b382ee15b23acc6b10cf115b64d7896d0025153e3258d0313f6153c5ae8a1f0eb2167463b454f9a0627ec6bd8d7700be01744fb83cf0a9e27fc1fc864b166e0e2a2a7cd7714460eb468189fb16ba287c3ac854f14362cbc50586110bae305c17c8943128a25243de87b30f6a231443d885311de16742f7864b0e7e283c1af835d0a620c5c4f789f305ca34dc20f81290ad9368606083169a07192c5ae8a1f0eb2340c6bfc59d0e75340e2eb86110eb22cbc5058d7714462d7450f8d7b0a9e286c4d7896d1a0627dc6bf83951b421ecc476801314260384358832d1b4b07e433d4da196ba287c5978a0b0eb21844463859d0bde30a450789ef1b3b14c46924d7f9b3a27cc1728da1128a1ecc43d891b082e0f443bf86d31afe1c0a6d0cd7f0ea5340e1d682f71b3a27cc6818c9399260c526cec9ab12d202443498a13142e280c358845d0ea6250c3de88c511ee15ac2b986890d0a14cc36b8b529a0708245094b5d97be35dc511854f1436175c6c0454f8c9635dc5118d7b0bae028404f805f00ba36844fd8da5143e2d743478a1313e6153c6ce89490f6a23bc374877f0e3a0fe435783cd186619ec4fb81f91a05153e3ac8d7714460e541d689f706b231dc2a7832896bb028404f8b5c9b4b288c374872f12661ecc4a28d9d073a27fc1fc877e9b43175c5978a0b1af635dc51180a1013e368450f8da38dd21c7439786af160936863748a230142027c38f871d0d1e1a343578a1713e6280c112845d0d12367e47b87bd12861d2a6cec0a1013e366c3a94bdf97be25126cdc6af0dd21c725aec6e90e3d248e392824b16ba248a6bdcb2f0eb2020403e85ef0c8d2cbe3258d7b0c6235dc5118a270eb218442eb8b2f143e25446ccca1b1b2f35d450949518142027c395893112661ef43d98951128a1da43a586d30d5e1c726bac72b0d622c12597c9fb0b161cec597858108a6284c617895112ae1ef43da894311f61d2c3588a1b0d1e27cc6768a16965f162c39d89fb14262cbc6ba8c2913ee30bc1d68d86965f1a3450d8a170d621b543a58b2f16e2250a6cac74f0412364e4a788590629364638089511b1f254c48c4d8d81ce054a6c3c9670e9d35ee6c38d7b1b171cb450f4d879b0e286c3188d771446289c30885d70142027c49889330f7a1ecc4a889450ed21d2c36986af0c961c726c4cb050e55361e3188d771446289c30885d71b0236164a187bd12a2360e6a387689b031d2c6bfc6b1142535f636a8c6e9af71d642c58d7b0c961cfa6bdc631144e35dc51186110bae0d641ae89f713e60eb43a7894312921ef43da895111de1da43698d4714361e64050809f0e3a1abc6198a129af320b41274d778c061d626bac07d135e01844b6811f0172112c2ad4bcd81e62f326b9c2f7062935c61ca86af0eb934662298d189adf03046b14d6b87a235ac3814d6d87a235ae369877e9ad303841964d6786de0caa691c7891a4535961b580e706dd358e216855a9867082433d47b99866216a3acc7b90c621d626b0c6a90725357e2cc8c289abb0e344ff4d5b847e1c0a665c6af0cf12fe62a28b7111712cfe0678318965f1a4c4f987b7844a1a1a3acca270f72281c30885d70c92192c3138a0f0a561d6450f873f0e76285c66589f714261edc4f983670d260d744f78a0313f6033c21f854d165e30ba3dbca1304122cfc50d868d140610fc5b788eb11e21ef43db8923117e1c942a582f7019e27ec1af89ee967f08f450b86f90daa1a6459f89fb05ee0894392868717f2249259fc6d50142026c1af89ef019e1da44a889570f7a1ed445c88fb0a962cfc3424d5987be30bc6abc3391aab255c42fc93710bd332e63b8c2906c627ec4f789f3142608941ef852b1aaa286c3468a03087e00ec2a288b91176254c3d9885b11a223dc41285bd0d0e1a2412584f10dc2115c6654d558daa1dbe3b78d538d0e35464ab8d4f926e23ea6a6c209062a2ef45b747598eb2289a6a5cbe30a8d350649187248eb31ee43138a0f140e14ac3258d410c22175c050809f173a) (ReplayFast.packedGroup 6 0x1ea3d0c7a1001938e613d82d6912324bc4484e3785620abc19c488f9282223a711c1f91c451d0e34985ad0e8538d602181489c671b5455c4945928e25143a64e318b5a1d02717c297071538b636987849c570b2c1c94e2984561a1a713c6930b2a1d0a58bcb1700f5389631d87849c47086c1314e2188a6143c24e4e1f8d621d326c7c6b11c2d23de6c788f69c3b1a4c3a04e1b8a622ad270cc50f0945385e3818e158e9a384e602891a9c2303cc1a84895927e2252707c2ff07d20dea706c5f90ebe382e2e785cd054e066c5ad806c880f216c66b4405880e02242024e0988ba1ca469485729c0f0fc4702c61f0ed936466c88b109c0722a43b54e018d1623ee47d893712ae1daa306c60d0c1601b26ffc6070c1201b26fec4e70ad537ee034806b078d2ec63958bb10d1137e61958327034a03b259ac78d166937de17f8df587a60ce26f9c68f1a212496492872496a308945a84c6998d2120263dc03518f537a63748de89be31bc41fd877e9bdf0bb4378871e9bdb0084012855a98b7165462d4deb88021e026f4c78d1bcf18c43be4de585f20bdc53b4de38b1615626f0c4010c8a1e026edc2091bb630ca6efc1d30b09377663f824a8fa324fc3e84ddb977a0c526ecc68517fa19e269ec7251a7a15aa6ebc021004a1572486c93f1219375610283a905f60c526e9c07b020e1f5c48987ec9ba30be418a4dcf8a8a37365e4867c9b970fe41a94dc99b6615aa6e3c7870ef922ee1ba85f3117523c63c6873a91770dd42f788ba91df0b9438348ed8bae305a3dac0a10136114c22e87b49177288c3548a170a9e028404e85d7140e14a447686730b56169c4f78a0308ba284c050809f087e151445c88bb117e254c4a3892111ee227c4788685090236fc369803b143627cc347871e91db285c050809b0bae19743c78799144e286c6e38a0314261ac4476874b08a6252424e8937085a23bc33c4dc7942e289c50d86a90bae11744768a129b7b1ac421f874b1916151245ec9371179367e49b88ee91fb1a9c2ea47f3926e1fca354c3750be61aa2454c8fd12b11aa645486a91a12287a6a4c3df135d2f1620c8c55067524d635585d49153153c3548a1f126a27ec51180a1013a175c33987990f1e286c51383df1a921dac4548954935f0bdc6e28cb4926b282c3548a1f0a9e16446de48ed8d62367c64448a192921ef649b88a08d53282c3e386a9135e153c32e8dbc8d531ef45138a2311da286c050809f0bae1cb44998935128e24dc4a289570e961d3c35783950e3a1b4c3b583d1182e1aa44ff49af8f7a289c51188ed1436175c4fd89af0e5a028404f8933126a251c49b894512ae1d2c357871d0da6313a4d7c9fb0f7a289c1ef89af01e6153c32e857e935f1ef451188ed1436153c03f807d0bae102c32e857f0af62f7c4fd8dc713fe1d3c65a839513ee2f144d78b9f973e0cfa4d7ca17013e026c4d78081043608944f9836104d61a442364dc7982e0bfc6e2c94910be0cea432c88110c91ef64768a1b1a461ef26e1c79117d91ef64768a1b0dd2153c3de48ed86ea17bc4764dc18d560e4a6dcc3df144d23b61ba85f3140e36e4511858f14061ca4499894711da284c6dfc6b1197936e62a7896d135e36e42bf811b002536f62bf811b0ad936e66dc8a169b7710fc2a64db98f8e153c2bd8db9144e1cac6dd86d30f7b1ef43be4dbb88a62eca47ec92111fa1a126dcc9fb1b571b546d4c729126a24dc4ab8c4e978b01f44d7811f017a0e323e3c5f306eb153c050809d00ba01842eb8a0f0f8e0dd430786730f2e2f146cc87571436289c50f8dab141636a46a38bba86eb180c1ba4db788ba36d62b586851b672d344654d85877a100a3e2cd510ed10dd62a780a10f8e02743398a0f1446284c2eb87c51416361450f872b1aea24cc50d89470f222514513874f072a0dd26c2ca2314261e643c78a1b144e1ac430a8d850e951f162a780a10f8e02743398a231426175c3e28a1f0f321e3c50d8a270af61ac4229874b129224dc47d8c89142d1f162a787c71426288c2eb80a1013a19cc50789ab012225a43958d75126624d450d8947126e1e444a28957144e1d2c3a786bd0d760e541d8805b0f8a24fc6d487d10ed61db427b861b00f61b8450b4db18e5624cc6d7c947128a32d2604c395181136b65ef8c169abb0f441ec8d5c9b571cb41bac6150a6224cc49a8931128e24dc4a988d312ae0dd26d4c3d100fa01741ec89ff071a05ec05e857e86eb35042df876d02aa0f441ba8d5c9b4f114c2b54da392b21c1448fc921123d36663ca8672993f11ec1274bc58f1619ca3e3ca0f0a9e19743e38a0b193e287c2eb8587140e163c501852b1af6284a460c8c1178a0c5a6c0c3d90ed535ee21f8cf197c615123e3c65d141e153c2eb85310f8e287c2ce85a7140e280c509843f0a8a22e44a988f719e2289c30a8b3b142d33c63be86d3172a285a671c6d508ba2da66168768918b03f469283df10b734fc19d47d585f20c5a3e3ca0f0a6219742a785d70f8e18543098617144e2da4503885b13f61df43c083d107f227fc36989ab012225a43968933127224d44a38921126e22ec49288fd10fa343c2a28a17142610fc22084390e4a33c43438a03060a16a400689ef0f4a338c49783990faa105c157807a90b7283c30a8a270c2e184c298872d126624e449889471242))) (q (q (ReplayFast.packedGroup 6 0x213c433837b0b76220a773c61101e62d9a772c5390f493b8e360805b12153b862c5873a9dbf28544ec8b269dbb08246b7cc6718e219f46b783189db7163476cc1150afd3b5e29b88869dab088c10f8b089da70e5c18b4ed194b23b045774ecf822a0d321cfc39f1d9b081418a4ecb849e09340f582329d9314e429b816116113b1e18b83950ec53b165c587689d871eec4ae4ec185ca105a75fc3e906753af64438ebb92aa1da275cc3ed07d62c9a75bcb7d12813ad617f8e949d671694758c35f0e7d3abe079834c9d5b058c5904eab8fc61f22754c4cb19853a9e1e98a8a9d4b0d7c2d6873e941f283c00888b0925f0b944974ea3888a00344494ea1909e250274fc2f9110d3a763968ad69d133a240b24e9b8872119a74cc4f1160d1fae3f58d2a9d2f278c74ac88712a93a4e357875a9d230be4747c72510b22502746c4410a8922b625587a5115930761128c1c9d170f6461f89409d131ff45834e87911212aa742c5310add3a0e3968931176a31524a0c39712813a0617f83389cff09dc3564e7d89fa141c2514e7b87a60e7420b4e7981fa15ca73bc1d102f539d601d824e9ce700dc0198580824707540914d418a0e11c24f3c9e718ab0f643b649eb83a205e24f3cc2f14ed278e1f4876c93bf29745768ced1515276e01180210655275e0ea812093a707540924049813601224e7ca81134a297a4e5ca3701fa29fa4e3c55b034e15524e1c11b069926fe65a874b0d6229aa4ddc3a30d622694646874c936f01a40bc49b3844a159e44386890ace0cf24d6ca2b06be297a4d2c20916e52646540835f14712596070895386560ca41518214928f12cc2e2844b0aa9250617c893f84120c5249bc3d3082d24be17f83d3044a0ce462a8416925b081c33d492b85ee39ca009c99d002524a64c68928924f2624493492592fa2492490c9a51241244e4d08912920b26a448248e9930a23a2472c97911c923664b888d891ab266446a48d3932a234a468c97511a123364c088cc91632644458408f92da023a43bc96b10ed00c600f8030804f258c0134049803e0122022c01f0089011e00f8046807f024c01f403d812600f2020c093008100fe014803e807b00a401e404180520102047c965011d0046008808e8027277c0094929939e004a493c9cb002524964df80129243279c009491393c6004a482c9eb002523a64e3801291cb26ec00948d99366004a46ac9db0025234e4eb801291a326dc00948cd9386004a458c9d3002521de4d68012810b021400940838106004a01bc037002500d601a8012806300c40094027804e004a043c087002500ce019801280b721dc02d400d90ee003203dc8e500f51eb647287ac8f97244c3e547af92261eba3d4c9130f51210648988408fb324bc3ec47a5925e1e9240bc92f102d1fae49787ea8fc724bc3f147c3925e1f0a401c941100522ae4a089049117250446c4889928222aa418c941106120564a088148fc325043f047dd927e1f72417c93f105d206e49f881a8fcf24fc3f34847926e211a408c9371021221e4a389249073251c41c4885928e234a434c94710d1220e4a98d40900b254c402488192a623420e1c881038506564408194816f220405b486d910221b23fcc8810ff1201e47488068f9f23a43e7484d91d22352425c8e91199133649084cc8857248421542c192420b020fbc92103ed1c964968724909324ac3924847924e1c92422c9290e49133645884cc885722242154839910a10aa408c8870855201e445842a900b220c215430990960c22401c84706111f7642283088fb3212418447d7909a0c22160c839058107de40881f68387201c0e147cf900a070a0cac803032902de3ee80b680f71f6403d47cb8fae01ea02dc7cf00b51f263e4805a8f5f1f2c02d400d8f5e00323d6c7ad00191ea63d4800c8f4b1e940064b5380562d4a585c02d16151d0e1b38742821300ac08442e7812e0b9a0f1c09503c5035600c80d481af006406b421180360842106c01b0419083e00d820e820f00ac0834231805a08c2117c02d045d08ce016823288cb00bc2324469805e11a2233c02f08cd111600e84448887007422145158132145201fc017007d00f600b803c8a2f026428b4041802e0102069c01901a511260128448994700946514471806e11c2237c03708dd11b601b846c889b0094226404980620122293c0a10a4d03ae01080ea81db008407640ef804203ba178c09f05e10bd604f82f483d302740f4404580620112023c031008d2d8e01b8b62823f00cc08f412180660482091c03302450496019812481e3008407842f3813e0bca11cc035047108ee01a823a846f00d411b444f804a113a225c0250895114601284508433008c10c42158046085210bc023042d0f2e01283ca9ce70c04106867a9ce301ac1e74e6f896a1732736c71909fe1c82735c4750e0139a625a850c9cb7396c3964e678b1e15ea732c04302a5398e35285d29cc30c54429c93710a5397e2988c2c9cbb185455a4e5b928a24ca72cc1d10719395e2988ab29cab1b14363806c9ca71abc3814e51962a1d72727c279071539360c8874e8fa31f4403d4e4b8c621e02724c3b50e9d391e15f82bd0671391606583b5062d390e0c883168f9b016c47287cc9c83185471fc5310ad538f638c84d90e3d38ee2c8873e9c2b3854380487390e6) (ReplayFast.packedGroup 6 0x3fdc2d5859d0b22169c81c8f05156628d41cb8fa518ea32ca81cc5f30eb61d7c6fd82a7078e066c0d085d10ce213e42934ff79dd21e54308837320663fdc81bcc7110f63e9281ac7950c0640345b39035027619ba81ac7950c0640345b3866f0172067c0754ff79e0a1e5417c8ff50c32186c81a8ff707b20e5c4a08fa3062e32cc4ea8a11158a21f443c80c91472217c5da8f290ed61fac540503585f20e5c18b80c120193c1617c861f0c3a18544e88a0d07b20e5c7d1887d10f621e44298869176a374418b839f06f6405c0fd81831e093ba617c89dd133628641cb8ee90b5616742c88a3d15762b2465986151e653ba61cb83d90f2a184417c837320662b54774894115bd40ce2f9866f0eb61d7c0d082a7078d40c66f1855b0c0240be244844aa05b17bc2ac4f27819e3c9a3edc7db0c413a2e7fc8e8b15bd40ae300844a9fe73fcc52c8a5707b22f6c814c76b0daa2952813c8b30a294096319862f1e11408e06085489ff73fec7d150218a1e19ca80fcb4710894076104824aa037026404b8704a033027405086a90ce1405e1f590158dba1daa809cf2504122842808c19f0ce9402621d847c8a9f153c804500f804200944c486030abd153e04e80a10a9e19d2806c6030ab1402e7418ff915dd402604e80a10ce5401e017802b0ae140162f986270cdd400e28a900180b622da7ffc4410d663bfa7fec7bb1f493fe61ec8fa31d861db27f9c3d91fe61dac4ab895d18a61eec3958ed09fe73fcc1ec86d51ff21cac5744ffb90fa21ec43c885310d22ed41cf8dd11f830dec7e083789ff324f43dd8fa29fef250455b4ff592822b427f9caef072e3c0456f4ed1872e3b427f8c3a51fdf1ae43a64d5b99061ac46ad867a9fdb0acc15e824c9fd7245c3714fe98bae344a7f3c5971db13f961128e809fc7087c3434fe18aaa3f7e267844a9fbb24b45924fdb9f2615727ecc45d08f93f5e0798cf49fab1f0c3e44fd39f6211f27e8c52b0a893f3e0608f689f9b11547dd4fcb814a04227e4c58d0ab13f1e158824c9f8b3e540f14f6f85f2175c2db8de306f603047b74fc390a60c5a7afc7cd106e0e8c17c8f5e9f8331243b581fb03760ae43d14fbf899e174a7decc0510b932366468cb49eef323418b4f5f96e63ddc7af48a98dbe116c4548c969f7714cc2b54fb9980a2fda170c2e10d721c0a7dbc01900360c6a7dac6dd04e220dc50a87cc9f67242435f4fb197fe22727d7c6bd19853eb635e8b249f5703cc7894fa98a5215aa7d3cccf073e2c927d2c3d91f470e5c7604fa19bc63e4c2e74f979f2e17327cfc3e916893e761ca8cee897b16fc25e85c29f3700ec2404f9983a202fa7cbc1d10ba53e563e5880e9f27066405d80ea963708943958b1b1d013e4617c8f909ebf3d7c1bf4c4585f20c5c1bd8379019206ec6224f918742390a7c7c4cb16493e361cb837a9da71cb4067893318e23b4a667c2f90742333a7c5c03d090500160028270850f0e943a6828706f13e261f683eb160d3e1e35e892c9d7f0bfc75f4f8586f20df41838166963b089458e872a9f0710ec2424f8193ee00444724f7f980a305a7bec9670ed93dee55c86d515753de60de81b3026d3dde0dc8f549eeb0adc1384f738ffa059a7b8c2f9074632d43a684cb17423dac0c3819106f63dbe18b8f6d90a621aa7b5c5e70f5e236a7b4cb7d062d2e8617c8ba09d573aac06a4f6783da0a0c1384f658ae615ac05881069ec7029429a856e9ec303046f14f5f83f609c27aec019002e000409a4f059e0a2c1a7adc8570fee04d27acc1fb16413d5e29a80ad0add3d5617c839f062e1ebc0538f539002059a7a8cda10ab13d3e5be839e9e930be41d18f4d1892255c4aa8853180a21a4786839f196a0dec2f18f490ff6330a7a6c2f907461f2c3e888011e9a32d43a685e30bca330c5d0c39f050e2e844274f4d85f225244a1885310ce3d241bd4f4b8b323b627a4c2f91e1a0c5c0648166966314bc5984f47969a211261cc61d18713d1627a856a9e8718746168c969e8309c41bf4f358fa23cd45834f3f88822c9a79eca6f0daa29b259bc0f3166d3cee06681389e7310fc2404f37819a031479accc3086a1e82799c39707b20be4427885718e2219c5da8bd310f60dec1bc876b0eda106420b81bb057213dc0c082df0fa22c1c3d8880919861ff447381e302ce188406785351a1e131c2a44f318a5a14bc3d04bf790ba255419d876d01e62fda797c0d10192330c3e4879d0f86087c01f824a9e5b14a45674f2b910623ac33d4f298b323ac2793c43f0a913c960498097049d3c8e0aa85ce9e430acc15e82489e3f1cb44998bc31a961534775844119853c760aa837a9e3714bc0648d4a886b14b421a85448fd70cec72387eb02113c6606485489e2f10fc3404f1598ea0c5a789c5290add3c4607e8a289e1f14a44234f0d85f20e84785c0d1062d3c2600880349e0f00ec1264f058ffa20c4138837f014e059a781c03b09093c061048b7d1ba13bfe1048680988b0ae46224e0b8ebe382c3ad4efd9de60dea706c5f90ebe1d6c1538dd71c1a3bf40d2806d16b6174c05d89ea9dfb17e42ac855d0b423bee26e844a9df30be45804ef7910e24ca77ac5d91d193bce436895c873f0be41cf4ef1863215062a0867c9ddf1b5458847f591461fd25fdcbfb12813bb65de83189dd714b4297879c9dd3)) (q (ReplayFast.packedGroup 6 0xf0426e806ca0eb05bc2e950738a52033c4608548a0e31494251506f8a4a19d2836c531108d41ae47c868696732ce442e506984122972833c38d05320e4a832c2f720c70eb46ed5061873a24ba5d6c701175a1caa82fc1c50cd941761728704a0b73d6c33c505987be0bdc6e28b0ca0af348482acc6712353f7628a8fdd1169414e1d881e1083d414619d8fc1209f0f743e8504d8e9a1d2c1d883af0986400a825cd9f0cf5251e81685ef1f26173c4a385d29dd3180c3ad875f054e3ba403684d9209319ac33a81cb03d13ba60d081a51dd1411e1fc838aa08b10fc295901fa03e19e2821c2fb108d41061d6831d1f6a2c7e1018b1ea0731584344821b06960d3c20081209cd70ecc35e874c9ab70bec44344758d621b546ad876b08ea1a1447c8d4f180a24743a6840d0e0511d636a8d5b0ed640e41e887690d6200bc23a84f31cd6247448d8d9f1a9e314c602867b0cf2323c641874b0e9a108410d84c703260a3c81e9043112e11942b19040a087131c10d81eb18a60f4444787a1088614bc820c729108e2874199830d13f227d481fc359069540f6017903e9cd71b546ad876909e611d4017876b20720704358901b0e021f444598e6b0cf22d1c4a5874b09861452735c4f3098214526adc6d50d62255c4aa89591b3e353c602891f0cf619e46478c831ab61d2c3a6901b051e07ac26381930f9a2064586820c88eb1b5435884750ed2255c4ac8d9f123e39ac33c447588ba1b5481e86d50d6241043818475191e23ac5a38bb512961dac206874ca08300bc36a86b1123a246c48c8d9f180a2ed433d8679191e1d2c3a6876b051e10f40c99039207f2c947fc503d8d62406c504891d1236367c60286791b7e1d2c2168a050bae40ee2c3855488eb00bc36a86b10e021c0c28984750cf223ac5a38bb512961dac3a5874d20723fe40c9828b164940e636a86b105760ac464188f70e0540de07c8b0aa0530e8c2ed900b862e2f1e5e385469ffb073408f4ff989e63fde0e08b069f830cec15d833c9f6f14cc22a85709f6b030c17e83169f4f0eb44298d9f063a0c5406580c305f619ec33e86bb0d7a10cc5904f718c32325a7b7c021004a157a7afc5810a0e11b27adc42d0aa92efe5df83189eab0264049848514013d3e30a8ac49e9b14ac2df4f49817203aa7a0c7970ebd3a2e30185ef15b11e8e745800514ae0f643d14ba19ece0de23d1d0290746255460287a296d3033c7b44b5596aa0c5a3d1c74d0d62294a217c6db08b22da2002ce8b085e1e8c5d083d900093bf60c38f6a800b3d347a48efd1e9e001443c8fa4800b32d42f28ff10bc61f3441b83a30bb60be44338bb51e820de480b80049dfb3d3c7a68efc9e9f0be481b8b9a9e9b26ec5084efd9dfa3d267fe894e9dfb0e8c65a8f710c2a3d244e48f6f13992e863d183d91432266c4ee8efd07460be47a683a305f232d43a685e30bca2e843e68b2512121afc4d2884f10ce2ed41bc837b0ed631240dd82b9160d3bf650c89dd07460be477e8f4d9292250c4298867176a2dcc1cf8fc09dfb2aec50c899b074632d47b886151ede2b22450c019002e091c5cd8f5b12dd1e8e7fc83a305f2266c50c83d90eda255c4aa8c0510d232d43a6828706f6061c26587cd1212214c4d286be885f3a2c8058f4f0f4610bc45083d9143a27844cf83a305f218547a48acb1292164c2c38853147e32cc55e442f91420f6450e89e1133e0e8c17c8efd1292250c4298867176a3d045b9831706f6405c6248abd03f606ec2178b069dfb22841ec8a1d13c2267c1d182f9196a3dc42f285e31e82213c6598efd147e187c2c98aca9da3187456547a387b23d3c4508a1d13c2267c1d182f91da2186430d8f491292250c4298867176a2dcc1cf8379202e07ec3d14f498c3618641d182f9196a3fc42db85df0bc20dec592886d160e257480b4ed19e9e228450e89e1133e0e8c17c8ad71da225244a188531e820c5c55e80c120593b467a788a1143a27844cf8f711e8221e47684efd87460be47a48f551dfa405a7a0c3a305f2219c5da837b202e31240dd8f4c91430e8c17c872b126624e44988c0518e221a448f8bb5196a1d347f88fb7062a405c7c886b703f622841bc876b0daa3ed2450cf9105f20e8c7db87672036330c7af882f0b6e3d02217cd2b143a27844cf83a30b36167c5568a3f01863e9c3d286b70a2610bc3a688a11e053d3e1d18aef13362864780872d1e9e24cc6028c71196a1d347c884cb1f671f347d94ff3928622042de4f0590da253a745c3731fe63a2c52d8a570f2a3c143088ff70b22169c52786152072294281ac54920672f4c4244ff78c221e5417c83732066294430c861b0c2a293c81a8a4d0a56304c527839707b226d44f882f9062e3c3406780c914523ca45238ff710be1fac19d876b021225743f687bb0f963fee16e84169fef0f6443e89570832405c7e24f0585f20f641cb876d12ae214c78285ab0b3a28a46598a4c9e0b0e5c1ec82f90eda2554434837b12ba1eec4ab885f10a61e5418b84191e0a03040c180a7035e293c8068a4d019e28a40f18f291012291c3f3810906753c161cb83d905f21db44ae87bb12ae214c18b84190182076c7748f0f14993ba63ca86030abe19d433784fd09aa1cec24885269d173fcc17c8e8b1dd227945108af107b20e5c7fd4ee98c220be41b987951dd2) (q (ReplayFast.packedGroup 6 0x339c592516992d6258c0318015001e1e2c3af8d0b0bae05ec1c683fb011e138c79a822b11a9459e4be8063001e0f441ef838d135205ec3c58d0a9cdf1cb449e87bb12622c6442d8971061601940318021003e003c49083cf075a4594737814aa2cb25f42b082f7001e03cc09281cd0676074c1e9838d119939be42d897112fa018c00781db03ca10641e883d307be23344d4838d071605ec31587850f020b3c3318e6f011d458e42d89710b3e37b28b0c6110ef9454e010801f001e053c0a9907d838e049242dc97d10b6003c17b907d1226454c4909151124e457e2eb8dd6a2bb009401085870aad456e21c87a4a2b3189c63585850b1e114c79c8984a2a7003c4be907d1226216c2eb82f722a60e54010875f0ec21e5c3c586af002626a41ef872b126624e4498891f176a2c6487a833b225e03f4494908f131244948abc96b12c645563b68c490fb5454e17b800f16d2375c493485b801e41f4489885b1312033c8a988b10a56352a8a9c00f12fa0bdc83e891310b626248a889210be6033c093872d1a9624cc2948bc31252189c2e78ffd22a623a42c78c6aa2a736ec4ca5151875a2da242dc00f004a008442d88b11cef17bc2ae485b92fa216c1ef89a9001e0f4c46683d120fa244c093830b1cee403c8a6cdb1124139de2d8800f00c618d431b8e77011e351613d839290b725f417b91511a8a26a48a68631131a03f4298885a9a8b003c83e89131a8a25f28a8c00f0c2245344d486151252453e2c38deca29b25f400781270616403c49089af01e603f45fa8928a01f14ec03280630c06403c3c5875f0efa0f1c32987810ce20fec1fe914189fe023a89fce77011e0b3c1c9507d92fa0bdc007913f131a03f48a087952236033c83e8d1711820c5c66e86110bae215c47487f70b4e04cc0ed866ea0fb44fc4c691412236033c4be80fd05ee452483e9106a28325f489f898d01fa0bdc0078921075a45042ce85a71312261466ec0cf0a5241cc18b884f10ae2ffc3fb8cdca283003c49083ad00ca018c18583cf12fa44fc4c680fd05ee00848a085d71182249c81689af07a20f4c1ef88cd13520e343c78e770f01452e34783689183033c4608cbea2830eb44be913f131a03f417b80250042157c4c480cf1a2e0c5c308884f10ae2c643fb833b02660f7c0ed89a90f1e19ba89fc5911bda262489f85d7019e25f417b9149062e45044ca5149801e0e541d689210f2a1d7a8a0c5911bda262489f85d7024e0c2c007885510a62d1c4a49149124245043cc8b0f0025452642a8b47024e1e5439f873b06d21a4c4c2843f1d273a4c33c513f801e44fc49083ad12fa0bdc0679147991a0c5a8a2c9491969450e34691288ea71ac43a95141875a25f417b830b001e1cfc39d836921461a4c00989951b7e261289fc591024e25f417b830b0f2a446c39f873b019e0da43498995130a10fc2a688bf11862d1c42c86791ae20c5a857c00f0d1a42ba835c22520d544f61048b6e9eef3ddc3a6513b840a2c9289cc88d0f7e00fc067844287e30fc419d9137837e1db289ac6bb1dfe44ce263874aa263029c0b24fef87663fba897c3f101f20cea896c43d098611f2895c72d1a5215c2894c025003e14942c784a4a24f009401085f90ab921c63d78870a24b14ac4435123801e249c2cf900ea243249c88fc58b1bd9447600785910b56169c4c688d9130a10fc839511b801e249c2ce900ea233178c3a5511790ca0cf242dc85b1a4940a62959028a22b2c6419e51138b0a16242365111808204d2814c0cf2051443e59e832ca21b0e5472d510b844a442660f872aa1af03cc08a90d6a20f003c2eb85f3116244162958546a2071b6c30e8770a20300ec4c250ff883a062c20b50fd8f161df287dc4c10986346a87cd0f7083206340c48d0ea1ef064c0c78d0e9f3b3e7420b50f585ba391c381442f8c3a10ba879c62b0f0143c61ce874ca1df2c940df8b06a1db082c1d48314a1d70a4459350e987de391c3b550e787be0ce2872c49f11d1438e3968912a1c3082468650df8c6a2d6286ec637011d436e0ed8148978b008400f8153029e076c0798bc4a1b3180c2ae50d79e26263286acc5d0831434e37886ef011d434677588130419433e1128e8110ba21846338c1511462d3433c824d090a1a1c35782d90a1e2d72866c065003e008c134826d058a0bca865c00f0d1e34d446850c991821532863c5d70ebd43162cc90c386ce1cfa860c2e5049142fe1128248a0c71ac483150bd801e1e3c3cc89a9002642ee23a8998a1731b5470b50afa15e004a85bc6710e6619b2851d0a3132942d61728936a16716746f650b19092212c66b50af88ea2352856c6151351345e29480cf1a2e3492855c20905ca412c43e8416a1531bcc04750a78d1203ec76a50a58d62004a851c00f0d1e1a344688d4d13094286598820b0406427e068909d8882426e21c8b20a133220c4a150978a06174a84ac1cf0805424e37a877e8ca707a432981c90f01424635e83af0ea5423e2c38558a11b0d94845c0e7065142261ca832ca10f15c46d9cdb30d11421611280fd08ba00ec66b88cb119e30543fc8865049a04dc208833ea1071a34252508188c2118c584507f87860f14036507d9172230c58c87f90676103c0995079877e0f0483c507b90ca1c9283cc60d00da13743ad50779c1a17e43af875b077e) (ReplayFast.packedGroup 6 0x24a46f689891266003c6359125116142a600789291d9a31ac4584ecd8a56176c2a34bc5822625e44be880d8042003c011832b06c620344684b3787523b324d7c3a9062a25b6144841690b70e541c6428385062c82326c58d0ab507fe279868482270194031830b0c9a0f3c4b689a9001e07fc494863110b625c408989af12fa003c1e883d3119a0e2c85487848227164c010801f03ca044c0a549af92fa0bdc007864d12420eb442d897103fe24a42c98bc512da26a43188b3701e604fc19d89af10ca175c49e866f1cdf1e3c8714b37875a164c010801f001e052c5fa8c6b03b6262445884190bb62cbe6d7887a92db003c3268921075a216c4b881ff1252164c4be82f712d6258c010801f07be25b419d80f30296076c20c887d10f2214c5da83170ed631241f880a50fd525b61d6896b12c6005442e885f180a31c443e8957161a32d418a823108321db43b58c490522132c0c682b3036a2c9a326c85b12e2003c0ff89290b2625f417b8021003e25b44d483df165e18443268659185e2cdc0a5464d92da26a400781ff12522cbc308897d07be216c4b8859305ee008400f8c2f12ae257442f87bb067603cc0a581db0c9a311e6238418965f25f44b689a907be216c4b8800f03fe24a42c982f7165e1e54489872b12622c6419d80f30afd2cbe4be896d13520f7c42d8971001e07fc494859305ee2cbc079833b10c221945a6893d0af6114c46a90e3001e1cfc1b38ced11a12cbe42d8971001e07fc49485930afd274e16a840a92db216c4b8800f03fe24a42c9897d05ee18c43c5877d0f0244fc16a89d312262cbc4b6813f02264504339496d8b2625b4010801f0296160c0f28b62965f25f442d8971001e07fc494859305ee008400f814f01e62cba4e9c00f16da0d9c87588d083ff216c4b8897d05ee003c2b081ff0b56454c1b388d11cde26a43c7913f21d625f417b885b12e207fc00785610b56454c1b38e6f13521e3c39d916313120094010801f13a6052c32686571a82452424e90a30d3144fe4be8063001e0f441e987810efe233431a86370c5644fa89dc27b07f60e4a875c78f0efa1b4c5a88998a18f175c3374f9d875a0f7c17b895712ba214c42f87bb062a0ce47c1c23f04613d662ed86151efa32d2737c97d07be003c42d897103fe15842d5915306ce23448b189890a520bdc46a822520f60ce2406c2251331197e30a8d5884630eb420b41ffa2c626244be885b12e20bdc0078913046216a44c28f8313521cbc4998931127a31c458c87bb1e160dac0ff83db1c6e10740f1880b101a1f0c737436b85ee0f74082833a83ff25f417b91631312003c489885b12e208c42d4872f126631c4785893117fe24e445189850a520c2c4b589630042007c0ff87c1160e11642b5857109d203cc081847d090610ec218803d047a0dac0a486670cbe3d6418a8395075a1d7c4904f5992d6258c00a82051eb107fe4be82f722c62624007891310b625c411885a91f0626a4397893318e23c2c4988bff1272228c4c2852912d6258c00a8e6f0f7e1f0c3e884590ad615c4274810308fa10ec21887c90f420ea40ff83149e170eac7854e6f8e5e24cc5e1896b002a003c7378395075a0ea44908b250f16431a7cac7910ef939be3978933127231c44518317062a03244b58963002a3e543d081fb03fe00f47374f9592d6005421884551a3611f424084c3227600f27c1c85b12e208c42d4898522c6262400789130a5225f417b896b12c60f7c3968933126224f45e18b1917fe1eec19d90f9020a3e0c8b28f9d0832105c0f18e371f293e764be85290e5a24c45ff9165001e24cc6028c71176a2c645e183df127a1eec87c82f7067604147ce892112d6258c00a8395075243ac5838b25218f10ec8638d1aa2cb187422c856aa1d70ea44be872d126624c45da8b1917860f7c49e87bb21f20bdc19d810502060ce449c88a310b625ac4b180151c6e391c113841d0ee2078c2b4880910161e745928995225a10d27c1c00f12fa458c4c489130e5a24cc6028c7112622ed458c8bc307be24f43dd90f905ee0cec0828f9d1f0624827cec97d07be0bdc4b58963002a0eb43b58b0d196a0c546248e470bc643aa7c1c30b12fa0bdc1ef91631312003c489872d12622c6419d80f30042216c4b8801f0462199c0a4836b047a1974082893d0f762ed449c88a3123e24cc5e185a9130a1e5c00991031f060b747ce90f49f0743e44b58963002a2c1c3e887bf101200f40f18419075239be59290fb1f0508c6185885b12e215848a9836b001e08c448946a59a5232e2118c23d22c62624294897d0ac2216c4b882f712d6258c010801f002a003c3968933126224f46338bc318e22ed458c8bff0f7639bc352814b01e604948b28fc1067a15bc2b881ad072a13cc18b83151a5603240f5881f210208c2352c97d001e076c66686a5119933361e98ccc8d4b216c4b881e503b625f4031800f0d4a0e5420c83d107be26a43c5916702f60e4c8b4878321530b3c85451698c6a023c167877ea2cf1e2c2f9862b0eb6173434f87828d4b216c4b881e503b6458c4c4897d05ee018c007916708320cec19c90f9083a0ea408181051c6e45a48b5838d071605ec68585f30cb217343528760a2d726a48b3896b12c6018c00a800f08160b341c8817b1a1617cc3cb876100261abc8818b07132a))))) (q (q (q (ReplayFast.packedGroup 6 0x359c16d898923163aa42d489709d5314a48b4897d12d6258c00a80fd03be349419f857109e608743e88ea91e69463e2c7880ca31b45a44be800f101a0c0c19d80f5020625c42cb8928a317003c8878913101a1cb449e87bb12662f0c8b490f90b1e24a28c4c303230714bc4435181801e15044749169221e244c396893d0f7645f420b82d91266319c8bc899d2302086c8bf88d1047e19ea6b3d10f101a044c4bc80210046168c6b3517f803e008c34882668a83003c88789130e5a24cc633918322fe33f42a0517f801e443c489917d230645a4396893d0f76105c4998c67051219ea2a0d169001e443c489872d127a1eec8be84172306460415784191266319c8bc896b002a15040c68b25107a45fc1738989047e3c5a8c0c97d001e443c489872d12622c648b4811312f23a044668e5b2301460e007910f122645a44be872d127a1eec8be8419082e24c458c8939114624cc633811312d6258c00a828d2306063426587c91986205c8c4833f067206c418183010f4a10cc33e820d048a0b6c242848109ce1f428c4c96b2306132c00a9169001e443c489872d127a1eec8be8417051a10640c68b25116a20f449c88a322f20abc8bf82e71312090c21f9187890a461624084e70a2d460e8b4897d001e443c489872d127a1eec8be8417051a10644988b191272228c08989790042008c8c18541087a131435d84851242090c8b88975065626041b082ff11b204b419d4541801e443c489917d230645a4396893d0f76106420b854122fe249a8c1c97d001e443c489872d12622c644998c0522d2044c4bc8e81119a1d3c8c0d171124145fe4b5801522fe2c9441e80210046044c4bc832b22f2443c40682af05ce08f42cf836ea2ff20340f0859f12e11506007910f122645a44be872d127a1eec8be841912622c644998bc318ce25ac4b18015087e15342a281890e4614bc29685410f920ce40f587a4a2fb044c8bdc979211300840119088a2f32654007910f122645e4490811312f2008401186b1221b4434196517993322034007910f12261cc44998bc312fa044c4bc917113020bfc8b4893116320cec010802306560cb41ca893d0f76105c172897506c2236407e89290b0e262420c8129220e163c4c280f503c20b8c7408869045645e42958bb906f622c44d481550c56173a8bcc00f221e244c4b58963002a352c2a484c722ef10c45905169822625e40108023211245a44ce897d07be26a41e886e922eb1e443bf5169801e443c489897d022625e41e988cd22e224848b48e5aa2e717cc5cc516781fa3c4a887c00f101a443c2c88928a21f003c46a811312f20084011832b06ca23641b188d1101a25f42ce85a713122614854c529210933063088850978b00ec42e886110c62f0c45187f71096346c78181371e26175c28781db19812036007811312f225f440682ff119a45c4490802100460cac1968395178a004c85491690e9942a64be90a913520f7c08989791292253c62987bb0e5a105c4d082e506c625d25e2c11312f20084011832d072a25f485489a907be003c40682ff119a45c44908301060625ac4b18015221e1d3c4a48943129e353c6298bb50f761cb4624876b0eda106420b89a1056618440da81db0f322f14583867311aa1e84292868908ae2612887c11312f20084011832d072a0cac4be90a913520f7c007880d05fe23348b889210bae3dbc4c485db1162443c4d0836306ca1e6446888d911aa08948b386110c4e30bc4c6895701fa217c19f5167801e25f417f88cd00c619bc0f4913f82ea173a887c00f022625e44be880d05fe23348b889210bae3dbc4c485e30bca42a44d483df12d6258c00a872d126624c449e8c05176a1eec3a6876b18921db420c8417056606d41468b26a153003c089897912fa203417f88cd22e22484031910f0bae3dbc4c485db215222c43159175072a45dc489872d127a1eec8b99167133a1e4489f5167901a003c089897912fa0bfc46691711242443c2eb8f6f131242a42ed88b122ea0e54031862b22ee244c396893d0f76459c8b951778f1e30a43c0866f07fa07a28b9c62b22e626528bac11312f20084011832ca2e7003c089897912fa0bfc466917112421d3420c86b103b626743c8866ea2e30084011916f877a0cb2887c00f221e37b4493516d91b245ae07e833ea21f044c4bc8021004642a488750e38c6a023a854c11312f225f4010800f004625244a788bd10be314c3dd872d13421e3c871832d18522f141ca88d9067e106407980fd025242a28b1c4390a8920364be880d07be26a400791630f161e44490801322cf459c8b4c6b11329459e00790e312261cb44998c05022625e40108023065a0e543a65163901a25f41ef913f1351454e2eb866aa1c725f41ef89a90f1e44fa86ec63521b9203608989790042003c011880d10ba218442f886518ce2f0c5a6887d127a1cb44d0832b065a0d8c1b2839511a2236420c841705b60b9416f81df03c226745e2879911aa265434490eb21c6249a875c96b12c60054344868709ea2c1c59284410cfa19e40fe84cb1e621512871c00f11aa447c4c6845d0e761a34474480d801e43ac43e8c5321c625f419c8113101a25e28a0c5db0e9d43ae4be833921d62f144d050eb92fa0cec079811312f2008400f800f00460cb41ca841903b6052c39888d901fa) (ReplayFast.packedGroup 6 0x457449350dd8226022408e8ea8a19b186c3b650cb823a0d4a4bac92712ea23a2856c0fb207303dc8404ded876a032c18e49db8c3a325a4ebc475002525d62c48dec92e314c488d4789976211dc12544f9886619f21a3c963002a0bf417d879c864b00840118325130a275c8cc4325801e40e44898347064a433446887311272247c4988bff215a26243c489a912e226342949139001e004c1728025003e127c250850f0e0e417435786d309f24374332877e89f3044c032808d09fa13e43c286ad07f209f24b8c025003e25c42c784a092e3044c007845308d6437446a834b04362ec23c4c00f2072244c1a383250026433446887311272247c5a68789004a007c24f850f20ba1b544cc478988a632244cc4325864a260400789db11ca0e5c17c90391226265485689890226275c474878923161ca41a6834b126631c44a0831712ea033c11a90cb12e1462e4c0800f13b623941cb83472072244c4ca801f00460f443968f01127a25d43dd826d21cb0b6420b50dda316044a3c4c347001e40e448990ad1312009400f851b093e114c235898d11aa14a43968d2921b90c961a38021001e008c3c4832511ca439449489d7225223a286dc11307ee0fd404749d7868e003c81c8913215a26244ca801f004610fc3988933127a319c3dd89d712ea09a413688d505b232f45b78203041642bc067831312e2436c8cf50e5801e40e448990ad131214a4396893117fe43944c288d508ba4372872d0ad1312003c81c89130e5a24c45ff8529068e439489cc45321ba2662872c025003e149424f50dd822615c45d880f316ed3f664ca850f0a4a261421f8fd88f130e5408990dd21ca26a41fc8789069a1dfc3c081d521a54396007917111ca0d1c81c8913132a42b44c4896b12c6007c00a80230e5a24cc49c893d18ce31c45a687bb0f2e1b0c89c898513ae25d4134826d1332086c16c868721ca1b7c5d8841716de1b8446c845707c6080c6958fb50f4944e6012801f0a4a44a424f87170a1211c288ec4531761446e30a856ea1bb0084011806500c60cac1e750d792be145a1a3c02100460d1c8cc50cb8222023a85ec53f110602a40f787dc868f003c81c89130e6224e44518c15126631c45e18c67132a42b44c48963002a0d1c4ce90a312ea1a444c288d5087e19e45b78291040642bc06480cf01a242f426284cb086a12143ce87bf007942f64b58963002a2c9466187c10f3a00f485dc457090142be6388bc312d6258c00a85490a9a1c8c77584cb1e16330a851c99512d6258c00a800f0412275c46a8c330cfa110421c8e3505fa0bec3ce87a520820c741d483ab0f9141064ca8439088208244b58963002a033c89c8f2f051a093a71ac995041225ac4b1801506322cdc0678f2e93af44f44ca4347a0721be434b86f9001e40e4489873112622ffc49c8b4d215a262408988d50d2a0d1c8ce834b0226003c10d82350d0e320c36989a90f0a18440ea90d7011e190c4eb4347801e1be446a893d0f7624e45a6811300ca008400f802307a2464c131821b068e320c4d483f913020be41cb8b69083225c40ed8e34a073265485689890226003c4ed88e5208224843ca873f0e7a16ac2d3859111b226144c680cf087e14a42a488b9117e2dc45a390cb0026235422e9039191226a2820c00f215a262485189a920821e6485d8012a08342b44c490a313522654007904111d2169c8578744a08342b44c490a31352003c4ed88e5075a26544b58963002a10fc39f911d0b56164439188d9131a033c2a488b9117e230c45e8bff114621644a49165196a2c3c73585e30bca016c82088b708aa145c23e50bba1762652851c00f13b623941d689950f1e42f44c082f9223a1d14851801313762c3c4ba89491b3e36fc8d050bd82260fe43bf834b0f020b4c86e50ada15a46bc007853b132a446c85e8920a35f167439f51a7973224828afc59d229b1e3c39f50ad801e276c4728913215a45742eb8603229942b600790ad1242003c489872d1266301400789db11ca457c65a50e387c62c9a856c00f1226276c4c6872d12622ffc5da91a70226449c458853121c60d3407989d70ade403c85650e3801e449c458811307a246b44d48401201e0ffc87151ad8c2a1db28d5c3f9119946a63c48780a34f167c00789db11ca14ec7b785d70e5a448c4998daf1241469665a8920a3470eb440651a18d2623a28cfc113069a0d2c079811504362634294845d210d46761a68112a1cb24f43dd8939169a044c012801f001e008c136826905b20bb410d868908a6436c1a6811502222634047845d0a3a439286dc1130042007c1e8834721b6106a8cdc5290ae146661958978a32f1bcc31f8784a32b06cc0da876ca3270b1c17951918f0a1c2c3c0518f886215228c6c1150b2631aa8c5c3ff0802023a8c0c1e90ce545fe1688236a2fb105c3a69179980a21ea8b6c73122d324e448f8d20a21f086c1a94f3585fa221a754c23706a5359e089834b06a604541b8497d903a08ba2a0c2bb0a8120360f981eb06291506157841682272654007910f122645e44ce916912fa044c4bc801f00461cb4498893d16321eec8be841705b21504474918f131a2034348917f04da086c1b0916c901b45a4007910f12262034396893d0f7645f420c854111d2463c4c689311632463420b9181051a2ffc4998bc311a2)) (q (ReplayFast.packedGroup 6 0x3b6c0fe867b04960924357812b05b20b948518d0f133a17947ec871d0f2e24827cac6d30dc21b644d4899d0c563e527d6c995001e2344192811300c60d644898729127230542d888d91e6642ec032898d169a1a1c3698e770a5224c45ff8b8d127a1eec49d87f712662f0c6338f130c223eb485681e121d61b8436c89a91f2a267285dc2df040e0922856c065131a265400788d112d6258c00a8133026e033406290a3083a092415f81fd2101428e4ca896b12c6005416f82db048a3cfc33e4fad8c22044c00781df0c3e07044d484190f0a38ac8d54f339cee01944c68529001e23443948939169a24c45ff8b8d127a1eec49d87f7182a24cc5e18c670446087c76d8f131e66077c0e0813704861072799c223043e3b6c294899512d6258c00a8b072102222c0628d0f0a9235040998441048207842f58fad0cf53b6e4b58963002a42b273bc065131a14a44ca800f11a21ca449c8b4d12622ffc5c6893318ce24ec4b58963002a15c45d880fb01ee088c76a8b070872201c4448e398cf2375e25f84ac9a8326542948549087225ac4b18015026a04e407d80f703c23b54125824d040e0b6c8754063801e2364032898d11a20c944ca88e506e2033c844889f0f1223a42d380628f1311741a2c43f1f35018e00788d111ca236406790891236227c192837100ca26344ca834500260b9400f850f0e0a1c1c36986d50d6226a4490862b1b8d007e0318025003e129424e873508e235040459180868b009400f8fd921050d0e2929082811f17bc6eb4065804a00840078065011e39dc493408f932a003c192811300ca3b6c4d48627231a428c1ac89130e5224e445188d911a2023c63591590b1e4402047c995001e0c9408980651db626a4313918d21460d64489872912761fdc4988bb51272228c4998c670f1245c44908475133a2364468896b00c600540798343068a047479981e9011e261421f8b6f007632f47818291026a1aec86b80cd2001023e2c791290a4a15ec339846b0e2a38e404750a3801e236446888e506e2447c2c889890afe15ec06780f308a642243f888f9026a322401d899d228623a2820d0891c6b132421c9041068e38d2844c9950412319c6388c330cfa0c7418c8293075644e2799d0dd0dd61bb40474edb80ca1e24089800f11a20fe431d90dd0f021e1436990d300262654007878f0f16244c49087290d6245a23c4c0650b62044c2b0800f11a20c944c08edb12f20d641ab891311b21ca4498893d176a1eec799878913513cce71583d91b02106437081df22ad1e260078325022623440328edb12f20d64489835711b22654394914f131224e45a688a300c618ec3c4858f130a00ec8ac8343023a1e040bc865d0b9d3b6e4c08995128231c449987311342003c17c8e2b223e26246a688e90b2a0c9442a8b4d0b6225ac4b180150f123ccc4d44789822618ec2bd857f08a60d0c716868480cb01944c087891c570e5c8bd4789801e2344458806513023b6c3578995064a044c844897906b20d5c3c4891311b21ad435e828d05221ca44ce8921126624e449e8bc3182a1eec127914f083e105c4c4812f07b2441c43f89a88f13003c46888b100ca1e244c08edb132a0c94089896b12c6009400f801506b20d5c48988d90e5224cc49c893b127a319c5e188a30f7619f40fe914f131214ac2a48cf1019a03142658b2519861e744ba88e90b1e38ac229849d0942149434b4e2b92d6258c5d88807044608fc2548b0707ae105a4bac03b21751e264c08edb132a0c94089800f0cee42244bc83591c56244c182821f0e5224cc49c8887182a14ac3c48974a1132654007894105f23c044278883134214ac8904e2b9302044c192800f06b20d5c48988d90e5224c449e8e2b229e249a76dc995064a044c007885b12f20d6448987291266319c33d892d0cf207f4844800f064a044c1ac89130e5224f4498835711b200940108e5b124238ac86c89269c5726544b58963002a14ac220843911060c1c3d287c90bba05746b3c1e1019a065242dc39705f2376a032c00f1162265446883250226019442d83d107f2436c1fa89a909c60bc46b388e5041238ac33d90e111e623d45a389a117a621644a5835f223e2c3446c89891242033c18e9107229138ae00788e511a20c9408986af1db60d7c88f88d91312033c71589550ed61b4c36a899d0f32308a715c52b132a08244b5801518ce2f0c63888870cfa151c18e84c9087217741d48e2a9db7003c472811311a20c9448983710e5224cc49c893118ce31c460a8bb50eda184476d90a31311359e1928995022625ac4b18015001e0d648b8891312421ca44998931180a2ed43b6876b0c361b8458387d11ace1af435d8cc3076217843a74d67932a1ca44998c0518ce25ac00a8e5b125a19e43a583b1098e2c9242dc00f064a044c0318021004643740bd8d6710b625e41ac917112264434490485b801e23444ca885b177a30ca6b3c00f00c643740bd88b1064a044c3578d6711ca216c42b8c7117a624cc39889a106be447c46c8989019e14ac76685471242175c88dc7950eb5359e00788b1064a044c1ac9171122624843948933180a446c1c6485b801e2344192899502260c2c1048d6706be447c46c8989019e216c18e5139932a25ac00a84c9087238ae1a38cc29acf359c7158236a2370e543a785d70bb6) (ReplayFast.packedGroup 6 0x1552890c4df035201b2772c5371dc9447e44285bd1e9a1db427881b9014e060c15f87cb1a5620043d28165221b0c144435107a20218246ff8c65077e1d72744c5c30b7a06e40c38e88a2031d7c3ad83c118c943ae58a83c50ebd43766cf867ca1b714942cd866aa1b3161c2bd50d38d7633f285dc9fb00222492859c76b189246541598b06a15f2a746fa8a88a15b007400d8680a147462418087a4a12f425c2e750a193de004446c508985ee0ce283ccfe506720cec11280fd14753f965638fe515212bee10d8a13142e1a4c501873920f222ec399868f00be0184368875f04a2284c3498a030e7201fc3bf8afb0476017c02e83f9078d2bee357807f00fa017c0408061077a0cac0608afb0d42174c2b68a0f01c2281c295907f887e1e7a83cc6af0da61a1c47c8c670cf210fc8af8a06a0ef027c04d82670e72098a820c2e3164d3eee2108fba801f003c83b5039801e41e2812c00f20fd403e00790249ca3003c7284ee9801e3ba2705c00f1c153c260078f08810b003c0424083801e020a019c00f0065021e0078086806b003c01a4037801e00da739c00f1ce51836007860c9bff003c6ff4e55801e39526fcc00f1bf132a60078ca898cb003c6324b2d801e2cb2036c00f00d92c560078b149657003c5954d1d8142027468e438f835206741c74ff7a142343a7ecc6150ed13eb626784b69edf0a5c13e4bef85ee2fba78fc4e91fed36a6007856d0d963c7c6ff8da89e3f003c2b686cb1bfe003c2b68fad162936a678f89130d86004c482872b1e6e003c6d489250d5e1b0c0098035006624e448f8d2117ae23426d4cf1f122624146d4800f0ada2c547b78fad878a3e563c5875e9edf1b0c00989051e6f1b5446a4f3386520cb41b182149e3f003c365856d162a0f143ca8dff0ebd3b6e30f83e30ee139de3c5875a9c57110421c8b1e9a832e3423084ad100d31b64ce8999179631b2646c57109e615ba4ccc67b125a2662636ced5160e09241468b249797088c7908686935303ec2b781b5026526860ed8670826b08fc12286890d0e04e409a82b3036240e24cec207133307f459049958a521524104898908720c6418e82fd21ee19ec3d282930f912636007803500660bdc17c89251b9623324c4c20305f60c624c2c0fd02652606346801492f331b42a4496b819e00924b1c11d069921ce1ae868f0e89195e32b849c868f1a3c5bc4325991a2dca007c00f1331090601d91851e05044e3c5877e811f07340904025887e2f2c89e401f8f2a00562d3873a801f0c944ca8113001e007c11e835d06b60d5448988d911ca1ca4499893b178631c43fb80251312033c032808f0632003c0898325003e0d54472835d12260d6c46c80251312265411e872912662f0c49d87f718e2033c032808f1e164544633896b12c600541018f1f048242bc33c4241932a25ac00a84410f5e236c89285ea811f033c4ca896b002a1c8c2a48441087e10e41a387bf198601040f0813880cb0ea4105831c80c711b42c24025801e044c192801f06ba244c394893117fe24e45a6893318e230141aa88e506b6236411e833112d6258c00a802522ba3dbc4c6859b130a11745d88685057a018c458912712420eb47da880d045e207441087a10a663edc5c68cb9037e01ea031c00f11ca044c198896b12c614c45c38cb90c22185430b89a91a56403c40f8921234608ba012c00f0bae180c8d2402381e60d4a010c87307e5007e192800f00c622c400f89272166244c3948933180a008447283712246167c4908f6f0bae32d2010c00f004a0084011832d0aba0e542eb86030e9e248200fc065131a265400788d1064a044c047801f11e623d45a38bd310b224e439889a106b20d7c47288d90412033c65f831d0bae4522047c3250226003c4128c1512721cc44d0835906be239446c80cf2111007e4ca8065131a14c400788d1064a044c4b58963002a023c46c801f0412081c0fe897906b2244c3948933127224c449d893d178621a45a68bff0fee1eec5c68e3504822ec43438461133a343c76685dd0bb224845928cc322e22c1c3ce8981057e0ae4715830706f126764b58963002a031484082db057e0934097841c848326540fe820712d6258c00a822304822c1c3e88d41019a3cdc2ec8b24803f003c04788d9132a01944c6853111a20c94089896b12c6005433e8b6f087223a44ce89a106b2169c472801f019e143c29290890026231c47c891b05ca2e3471a82490e0a3b5434180f70ae126764ca800f11a219f421c84410cf61abc5b7808f11b201944c6853112d6258c00a8729126624e44988bc3169a2ffc5c68e35133a1a1c85d8e771e42343c58385dd16492676032898d0e5224c45ff8e350a62003c4688939169a2e3448f8933178625ac4b1801504463b543e880c501ee22cc6878ecd12e215c428a85d7124226a4341905d10fe267271ac0fb1c69070e0b083d7038539de066824b049204ac8518e358c2e3c4a047c995001e2344192811306be0d5c48988e50e52438410489330cfa2dbc638904080c7265400788d1064a044c047898900c60d7c1ab891311ca1ca48708209126624e46338c712112305433e8b6f1c69018e032898d0a5226542d8800f11a20c9408988d900c60d644898729126624e44988c67178630544518b4d17fe2e3473b8f330d0e1b4c7d680fb1f2a))) (q (q (ReplayFast.packedGroup 6 0x1a943a3807f00fa017c02e80811a3207e468ec32d072a0f345a49141141d346634e8a1f0e5224e45a6893318ce028404f809b188234345b78a1b0d5e280c348849f1a321c6a683c6a500fe01f404080c1017603842e78a071d9a283a45dcc71180a0ed4726831c8d4b1a7450f86a5144e22ec50986110142027c50b84750e52286c499893118ce30145da87690eda325c3698d071a13194438e4d0787a226ac04889690d5e1a8c3a5874d0cf219ec1ca8193051e131c1c58eb913fd22ee45d869d143e1a945138135141618440408d0712622ed4236856d0b02046c8c94d078d3a362a680cbdb1b0522ee34e8a1f0d4a289c09a8a0b0c22028404d807f00c2285c509856d08ea286c45d844f093a129422985790d2227cc11b872b1762089449889fb176a34b245dc6a5144e1a7450f86110e8e017c02e85590176038439583cf1262357461a46a58e8e22ec6808d0711761d1c6808a170d4a280c34e8a1f0d5e1ca44998c050e9634242cd8a069a03017c03086d08d4b1e44308869d143e01fc03e80810c56406450785310d4a1ca245dc8bb1a02286c68e86110142027c03f807d010218c431587911416283c38e85310da636dc50b4d1d9176280c68e8d09140e166c2aa4d1d9176340450d869d143e1e446cd8d889a031a7450f8d010aaa281c6cb8d0980fe01f404085db0c56283a680c6110d3a287c03f807d01023404501863114161ca44988bff0c56283c2988cb9142d3406509869d143e01fc03e80810d621ca44998c050e9618ac2cd91a3141d338635891b6917710b434e8a1f00c2284c227844b19c2286c45d8691092627cc2ac87291266319c33e82091a0227da683c7910a9d338634e8a1f085a1ac457dcb570cf122ee050809f0e361dd4390469d942647042ce8afb14364704503869d140616543468d3a8d3b2bec50d869d0d1e27cc8e08733087e285c050809f11761c74357867911e62e4c2c885ab14161e244f748bb8d3a47043998a170da622ec050809d0b2219c4505861119a314a46db469d95f6286c050809f19a21a743cc872099a3028404f87990e3d2bee45d806115f627dc670844b19a2281c2ae8d0181c215b2668ccd114461ac450b8475144e338450188bb00fe01f404091bd2372176c68e8a0e99c3169c8e04cd1942e470445d91bf0eb61abc34e8cd1144e371c30891b299a32bec4fb88bb237e1d7c1de89ff0eb61abc6688a0b142e027c04d8d471b02255c4ac8d4f123e32246418d2108ba086c4f98a030d260d8c1354cd18b22470257dd1c11176027c04d805f0616334457d82190b2a162c6708a03140e19e433e8dbf0d5e082451189f30eb61cdc399826c95f7282c50b8cd1238201846838a0308962bec6808a231b7e16745034d01917646f43ad4afb942e11742b6805f061608648e088bb00fe01f404086af0d4219e4619843f13e6281c83b85a50aba086c11d8f9301721a24680835d069a174c5a68afb07a2283c4ac91ad144d341e8e088bb0b4234ec349873313e630cc35786b10eb6288a668d1c11a0e470466885ab13dd334603088bb238233448e28a07087e23cc5e980cf0a9214a468451c58b42112c2ae4cd191e62f4c8e0859d00ba0c2c8e28a030182281c078843f0b3233442a451c58b5a168407851c3a2f210628e0c54f23821e6450d51c19426153c8dfca17237b1e543c78a2308ea289a8ddc1770ba5366e050809f1b3546e621f91b78cf246d65a3894b0e9546ce2ce85a72032281c501852908ba10fc2b586792363319c4635019941618c480c51ab910e21745a251a58a623a548d651a38bb6281a8d0c3ef0dba1dc28cfc301043a439a8cecbb5186d46663d48308a32730bc4fd412582a6054405c8124826b04d450b4d2d9a5a0d4a8c5c0a1013a18443364135942604d42a743758bde0dd23d9c0e70ab104d639480a1013a24c45da87b30cda321409a47b392662f0c2b080a1013602042eb83750bde281c2948545085a10fc5018471093904d64fd8931176a1c9c8c58a2313b61d943cd87b313ee24f43dd893b0fee2ffc49c8b4d1266319c4d580a1013a02444b4866d0c221db41e883e307c21f2c3e887ed026a280c22e8e090d123d9485380f304360d244f941358ac2028404d8081026a1ed623884a2826b15844d580a1013602444b4808100c21a444f98f870f6a11c424e842d0cfa19e422786bb0ab2330c06080e713de04d482947b583fa087c33e8bb1085a1ed28c5c931176a24e45a6893318ce028404e809b0f8e1e5c3368a1b0c221b546418c890ee2114c22e87b507be280c21684a30cfa07ac8c547b392622ed449c8b4d1266319c2b080a1013a026c3d98a230f8e1e5c3368a1b0c221b54644877108a611743da83df140610b4251867d0406462a3d9c30b12622ed44998c050eca028404e807d00be01740408747196a0f3c2eb866d0c22191c3b683d91aba1ecc4ff518b92622ed449c8b4d1356028404e80910f8e1e5c3368a1b0d2e184436a8c83191208f43b88edb08c60f848c2c07b23032084117517b873a29da8b8c68f22d30d7439e515d877a0e2a8acc34f22fe0d328abc32722a30ee41dd806c922f1ec448b514f87f6452637a8784a14f2dc45ff91430ad615cc36f85330a6a429a8a1cb710d0944e61b18365008944a61888886a24f21344ad5125950211d454151238b16) (ReplayFast.packedGroup 6 0xb9420f4061877a33ba02ec05d142d017e21f8bae80bb284c34e8a1f00be281c03f872912622ed44998c6700fa018402e8a230f8e163c5018cbd0d5e1d6c73b879706e901fe03e80610d3a287c02e8a2300fe153c3188797144e340450d409d85fe33d204dc32b017237e2048cb690103033c085407d8c220184509869d143e017c503805d14461f1c0408729126624e449e8c67169a1eec03e8a03197a1abc3b0839508da1614048856d0d0a1a1c22b845b1991024602e8a230f8e1d6c3cb8e771436351c513407f80ba288c3e380a1013a19b203ec06100ba288c3e3858f23150186509869d143e017c50389ab012225a450585290e5224cc49c893118ce2f0c4518b4d17fe2e340308a0316de32f421f845d19720a4468d85490d0a1a242b8912d03220af48774061810211c434e8a1f00be281c505872912622ffc2948061089e017451187c70142026c03f807d093e127404f80f30ade18444d4856d141e02f42e749a980be281c294856f0c22017451187c7014202744b88a270f1619c204fca130d3a287c02f8a0714161ca449e87bb12722d344998bc300ba288c3e3809112d226a404f86af0ec20e544f789f7077a27fc4fd90f9082e0a3466f8d1b175e132c3e4805b102e242c360813505ca1a1c0f5820c99bf027c02e8a230f8e1abc3b083950d3a287c02f8a0714161ca449e87bb077a27fc4fd8417051a24cc5e190f90a52337c183888693f70f441e9835313f5337e02f8a07142610e4220805d14461f1c3578761077a27fc34e8a1f14161ca44998529135602444b487c9221a1e924f7c05d14461f1c3578761072a284c34e8a1f00be281c394893d0f7624cc6388529135602444b489ef175e2fbc18e84410872356c4fd80d101921e941a987c907a227ce146841693df284c34e8a1f00be281c3948933178614a433b8549019e16a44f7409f94261a7450f805f140e282c394893d0f7624cc6388bc318ce26ac048807f00fa25a404086790cf6110421c856d0146341c1a989fb013e3e047fb8e2b05ee150c0c98316813f284c2b680a303f21a7450f805f140e282c394893d0f7624cc5e1805d144626ac0488969013e27cc34b899d1a4636e487c409f8d3a287c02f8a0714161ca449c8b4d0a5224c45ff8b8d1632017451187c70142027c04e809b012225a4131836113de349407e86110ce21e2c513861f1616337a683ca130ada028c0fc805f140e10e42208a0b135602444b483d11a3227dc68389f321f22672683c09f013601fc03e826306aa341c2054d1987a2017c5038a13135602444b490f91c55341e02e8a230f8e01fc03e83551b0a3e524d4ca130d3a287c02f8a070e5224e45a6852912622ffc5c6893d0f7624ec3fb89331786319c02e8a230f8e26ac048807f12d2086c343823704761a44128825514360d3436c83d10ada43e405181350cf626a433c8e2b065627da4d4c0a31426017c50390f90a5226ac04889690182343c2a484c71c5627dc06c832713de0e544d49041082d04d635786fd0ec20e5420b405f8d3a287c509805d14461f1c050809b00fe01f404080611a0e10b42258d190ab203042b680b901c23e04395893318ce31c433c867d0d5e08243b089f3072a0c5c17c82f713fe27ec02f84a316fe282c09a8a2707f234761a982550699017e509808100fe01f402e8a230f8e34642ac8d070ada03847c0869d143e285c216872b1266319c33e820913e6017c10c80610896027c04d845309122ec410d82669a33018468e8d079a3201f403f80811a0e283c34e8a1f00ba288c3e385550aba285c394893117fe24e45a6805f0ada038410c80db13de02e404f809b0b36161c5018a0b08ba14c43448cd7043627ec1338371069d346602e8a230f8e155434e859b0d2a33ce3618cf29a0f017451187c70aba15542b680bb0b9e174c35086510eb50dd61ba8a1a9993028c0488969021e046c4f789fb16160f74354c1df08310dd66c18a2680bb1a7450f805d0d520dd450385d70a52285c509806119e210fc501844f0142026c2b080810e5224cc6028471093a16a44f78cb713ee2f0c2a380c100be1d3c3a583950cee0cb468c821486eb0dd402e46a582ee0e4202ec6a5013a028433686a50d3a287c03f807d00be02045098a170ada1ca4051893317863014638805d1f0208646648d07140e362c69d8a0b1aba27bc0678ecd141e2d244ff82f907460c5a6aec597021e018a69dc69d143e1ca44998c051cd631c45e18d3b019e35726c5c5e30d761d2a6aec69d143e1ca44998bc318e230147358d3b01a214a449c8c15135602444b48d5d087e10e47158d191e5e27ca6aecc67225219f269dc529135602444b489891a1e15242f285e32135341e040807f00fa01747c0805f0432332434e8a1f142e1ca4499893117fe24e45a6856d0d4a157405d80b90b9e283c8898a0b0a62221c17c89ff0a62221c17b89fb1a0e1a242b5821b0c2a0d4c1fc8a269a0f11742cd8a029993284c34e8a1f142e1ca449c8b4d1266319c050809f01360184216844b0cf219f424986af0d62082450d89f319921c6a02ec69d143e1ca44998bc30ada0184683805d1a5b157468ec59b089501762b68a130d3a287c50b872912662f0c6838c050d4a1d1c03f807d00be01740408061140e113c69682151a3934b634e8a1f0e5224cc5e18d07180a)) (q (ReplayFast.packedGroup 6 0x4afe1ae87408d9b32a436692baa57b168434688f0a5771d743ad860b20494ae61c0837d060a0c1c1d383a516414ade56486d5158d4ad63af875b0d9b1b3481252b3873a0f6460b90f10832105c2ef85e113e62c9485952b18bc22c9a957c41705ba0b9437e822f0d0d4ab63018e76a5571e2c92d52a983b61062953c7130cdd4a961c881cf02f54a8e3b092a187820efc036529f87be29f294ec42d0abd35961938d650659441e3cb9106a537117430a8aa4a53318546db529788ba34f2657c76b189232ba4f9c29313e525b6147896ca52b2c543b052938e562edc6c051218dd61bb4008504181b6410202ec05d224144e602e9138a2af01748ab50eb80ba43aa883c05d220d440602e9100801f0174007503980ba40e2812c05d2049403e02e900e9ca301747284ee980ba3ba2705c05d1c15383602e8e0c80230174008460d80ba18326ffc05d1bfd395602e8e54995301746544c6580ba3192596c05d1659011602e8044808f01740234b6380ba2d8a036c05d00d92c5602e8b149657017459552918a522c02947c52d0a5e2c2a946c20b0cf60a4c18a527980ba17ec2fb806ca4d70d5c073927884330a8c10c450997ea18c42c3811b023a1e142bd850923f249ac1678393033605ea945c35b1d9d4a26152832c9bab1e846ea8b24a50f1dfc8f08352a50b137426f855ca5070f7c57941238af2048a940cb7119d9135e337867309ae149a93fc6311c961df416a8403240607242c1848b0ce549f63cc8c5aa4f72f6c8d6515180ba454293cd08b065649de15181a9079949d615382a5065d1f863f0880aa4e71cb41e98ba4a4e301741e083bf070a01b459684b30ba1384e70987008a0b14142ea8bab0b9a49be0ce91fca4db15fc08fc0b9023d49ae1fd838b059e1e1272cc1d71cb137766ee867ca4d30894104867d11d623d458c882d10b20ce4124840d06293f4e7e985709a5b34b42ac526780ba1804302806c8ee30f7c3b8526580ba00446d4526380ba0044466525fa4be1ab2930c3d31aed497e166827ca4bb01742fe85ff204a394292dc05d21d61d6a7ccc1d51f3105a628084b682b70174259806d0bea05a42e740b7964a1e84063815b016d496608d8352a3fb07348fe5257833e07a292ac1d72495494e2ed874aa4a310fc23e524f82de0e42926c46b0af5492e0e785cea4931b648405247875e0b8c20b52458a2610f423e50f599861f243e88817125643d2921c20d0f5a2062920c82f19852e9649e87bb12622c644998869180a0e7417f8c1721e23fc4740837b06f2132c0c38cc30a8207c45d251318b8216f40dd9130a47f18d491ec6ef0ef948ee31786331f0148e608c8082a46f252491ac8bd1a3548ce0e980bea4631abc2878716a45f1ed412fc05d04be0112916c3671cc948ae4438bf69b7b14a46de52298a4e19aa6a1cd430e95489e23a8a6ea44b02cc0b2522388ea29b2910c43f19c1487e6c0896721e148762c8857aa437141c63d521983ea09c290bc61f0eda06f42ba5215a1e2484e4b38c54a42310fc907c45d1bb1483634685a70935482e53082ff14bd482684c874aa40f2a6454a8a491f1629da902ca95041229224e7c9cf148d480e0e98402a40317542e6819d02f147fe54c86b1152947f605e8178a3cb01743c091e50ef947ee5378a651b7e298a8fcc05d002200ca8fbc2091ae547d63de847ca3e714b41018b22a3e308d41a551ef834a0f3a8f6c35d046d424e1ff9092a3d7190c6104b3996722d128f4c05d002224828f3c2c704d547960e98b62a3c71e3c3be5063958a2b248318a4ea3c30b4c78451df823a15fa784c05d1e11001611e80049a2f0bdc68b51dd80ba06640364fdd81323f724cec01b133938ae00d8e2aa10300bc84047a386161e8a76ac02d1da940a617c90289dbf265c76f51db86e6279a78fc0991e3d3fe60178ff8a3b3161c80651d7859609f28eac50108d93ff605e8ffca3a7017400888d4a3a336f453c408f817a023a63dc05d18f5473e1a591cd87a21daa8e5c3e91d0147261d68d72a38f0f7c1129088a38b2f0c68d51c1862a0c7417e80d4a37f030c18c51bd87f20d2a8dbc11506ae0d3a8d9c09b22b1468e1d18f76a3270e7485a518b96ca30ba896c0e722530d841954d93875a364a6a1cd431285445e1d1874ca2271694886c3670e8143be1ef9088a137445c4805077873a43c48bc90b490e321c41db506598f21272820c5a30ab14066073832c9fef319c33d4f8b8d6241927a2c419083e0ac41734f2f85ee0cf273ac1eb0cf5393648b86e699b333641174db98dc21dac15d8686981330243944d9b98ce19e2631c33d18c6092a6cbc2f71689362e6c3876a9b0b11046784d83851a0a4c20f428b85160b9a6b5c6b5198535761ef8d47844a34ee47d86869a470f441a94d19831a1062683c3ad1a030bdc18b4cdf8a62185465c4cc98eda30e60de856e944f0ec4511c5e50e9d287e2f1843b0a89286e7ce8c2e942f0d7c3a04a13901e282e0f1841c940f0b748204a038d720b8c38149ff81a6078c0da8f6293f72f8c68d49f78f7e3e2a4f7c0cf075a0bdc59c809e91cf1ec4473862293570ebc35c8e5a9353033c18e496981f6187c2b747c789ee3d1234ecbff176a30e22b6c6e10ed5153e6458ecc86eb0b9473a410b875e105a050c4e909ee1c0204fc3df168901fe6b5841680fb) (q (ReplayFast.packedGroup 6 0x17329d9c3d915394ec61048a72a75f17e465153ad802205e29d5c62b0f224df433552f5953a2a241e992f48a1b18a428653a987ee0fd44ebd2f123a600444eb47a78f4e021a9d3c68d08954e965728af327471d6457c53a18d22112a9cfcacd14e62a246cb8a409cd318fc3798e68a73b18ec2bd539b871217529b6d36d159d4e6665a8a70a72f32cc52153958bea01b29c9cabf0a522b329c8ca8f15821e8c532538f834e06a4196538d86aa0caa9c5ca9101fa28ba9c4c2d50ef94e1e1ab832a8ef71dec9bec5ef19454dee0e9937a91fb1df416a8403039e23f29bdc1cf26df02fc04152f5953a2a245758af51636296a979cc171529449626d844aa0830b5497a4fbfa3fa1752737cae115ea33845774b7f956e27ec57049b7a2a20cb23bdc9b70ef61d841df83c1070a3efc036477ba24a1dec92a89b71cde41049bc83d116fe234c043890512424df4346801308ea474a5bfd25526f218441e88fdf26de1b4c28592f311d22dfc8e9877312ae353c5ca936525cd44963158e6ea08339bc308877b136e0f4421682d507f60b341fa808526de05dc2598fdf0722124c2489041072a45442ac80df00da0efc824937b0d1a1a4c99493830eda2554602874d270a1ac48928a6b1f3a294a9c2ca8514ae3e745375383a64e2bca9bdc79b0d224ca49bd8af714e2296450d8a86a6f71cac4988bb50eda4cba737c77b24aa26dc2168b491f1e173c2e6808511a6021c13c83851fbe1d8424991e91cde24148e9847500261a3448990db16ae4dea737c9b71692021404392550b9e0e143b091e909263e3c13c85cd085a1a9c3be937b168e24e4737537ba0b619f435881f90e2a004a3bdc9b707a20f2c8dd85cd010a4dbc3bd8611089a021c9bd868d0ded4dbe35683890ba52dfe008937c936f2dfc92a8409136e4954315925f8b9a173c7ef934b174b124c2ac4b7f936e495421682cd058e4dfc7ef84b3010a124c2448491208215649a580e10172037c2e78b7f0c222e9492f8693042e41243ca936ea4bf156407080c107a2497c3b0839526862a6c57b8a7118aa0be49c0cfc312ad4d0e61e8b55953e29d439482f916a9497e92f8404a63f2b8457b8af526862ba292fc0b901c20b1c16682d1069e4dbc12d8370974b038482082c7059a0b541e883ff0ef21d6c38e936f03f2085c3498ba515c229c433e8c67263d2e965d787291326284454a8ae315022e9456f49b787964ce49bf89b70b9a142c227806b24bd26de1e589b70ba54dfe16a8e7f24bd4df64828611187a244a9bdc913187a24129bcc0110a0646ea9bbc5850af616647fe5375952e1b5454c5373953a2be452d800514e53f9653e8fe5149d4dc654d8a7105f20dea9b7c0e101be0f24154806ca6db2a443d18a66a6d72b2499285749ebb026c1a7496f9eba25ba9b4d331152234945174f8d85f23e32769ca7305f23b4a9b3c08d08054d962c58e72a40b481453053638b0e4d6a9b0c5d1269615624d2cae5153e269452e535f8c724d760088e72a6b715fc9acc57b023600da9abc35d0e7d34263278d08a6ab02f409050ab875a42aa9a9c36106514d460088012a69f217c629872b19a62a1a4dbc011136e113a9a6c19b23f94d2e05d9336a69319e480f8b4726624d1e4a590f0a68b2c0c878534388ea2bba9a0c49109aa114299fc06900d60f3299ec3ad14d54cee54d8a8f16d228ba99cc1d7039e174299bc19902f14cd65678aed190e2ac2452c2f9114925e64bc872881df053c0a8819f01dd4cce55d852915914cc65488529151d4cbe53a8af714ba2b94996c209175d4cae1b18326a6532b8c5758a5b151229cc934c2f724d14c9e52e8ae514ea3e2c545532595ce1174555532388ea29aa990c327065a0d84076531f90ba24cc3948a87147e365c565531d878201b298dcb0b0671275e8f489d711a5493e8a8924ea6330b44205531795d6176c56943e788ba14a423e8b9310910f961f283e7160d47ce5b78b310a9a47cc2a246cf87861b3c3ae4fcf9f9e157298acd1b0a8a14ac561531397be2c3a64cc52519314c461838882a61f15ec53e530d8c86191485d458d8b1a1eca985c58d2612039c2ac84db0c1a409443ac213065d0fce43a83f2a613039c3264ead82ba3ab2983c4010c6e1e12782cf0506f54c16060908ea6071624926530190863d124e3c23506a503ae2ad89c701d54bfe32892fea5f30d6c97c52ff8c96155297ec63521f949661ff823524b14bee200811706a54be6200811106a1432e20090caa5ef0eb420c52f5858e1c72979c1d70a160b54978c01112093cee0f08f3aa5df046c2c242a18e3e1c5c15082f0a5db205c3e452eb85ca385a974c1a103d14b9e0088928a5cb305c1bd85d71e450bce1358269053a0bca971c6f30f094b861aa91f09bf337e4076806704292fc601d8bf0a5bf167c9338558a5bb11ac2c152db87f21e120adc62d02b54b6637682ed0e354b5e2948d3ca01343ec80452d58a5244aa969cdf10efe1bbc8fc52d181c60ca2967c5db0b811c5638a870f05514b3610d8225236e2a027c7c5cf0b9a05bc259806c851b0eb443e894912ae08c420c8b0d196a0a34859818d1f1d431e1d6887d1292106465a81db218d4b2e5d18c290b5a1a6263ac41718ea0c52964c35f06ba0112963c58b0af54b161df8e4e9f2b180c7ca52c38f16392a960c6930b42) (ReplayFast.packedGroup 6 0x14a45d785e512f224cc49c89311276081c3e4805b1986221c5a68bff115e42f46a090a2a40f04ec1e58c9b2376481ca2453af82ea18b42e852078c56173209dc13b240e4ebc88d540fa81e04829ead3d50ab1512604280870106275aa23caeb15e2296c54494458daa3572a1cc47515294d06a248af8a40f04ec9a0859d205a4df4903868d2799481e09d93410b3a40b49be9207279b3f7c9ea5207827612449a0859d205a4df4a1c920701be067c33686290c5a5112903d43902761a4ca289453268212442ce902d26fa4f34308944713ce513c4ab885f2896481aa23c59d288e51569f69158a8a72b9454f8af915e626ee52e89bb14e9514609d93410b3a40b4070937d28724ffc9fd9445810a275a9a0d44502761134349868d0926113c03483cb2682328ca1c877b085a514c90594512722508c9b685cd0a521844423895713cd514ea23834d23fa174aa22c13b089a1a4c227806b0796328c99f8215288951465728a9f15f22bcc54586b105fe508c796901ea89f482c54e8aeb15e2296c544907d044a1b546ab8b10a89b29143db8a5ea8971e8c5368a452856297a9b0c527011613f49b05449953e2bb45798a5d20c22a2aa23c73506be4122a22d3d50659481e9038a60864b0824192544395ba29544a08a6ca8832c0c33c543f8d6241daa1eca5320c22a02a1dc35912a550e63bd90f3027550de52689bb14c950d6196832706ca03b2879c78f21e5484e9098c16a8672a6ca18cc1712ce3602a17c46d0b0550b636a8d80a85708946fb54298e9e0e7465a8a60a84f0e741d68a60a46f175c91b8c16a84b2afc4fd8acca847189c2e65421869604f41a9541f87b22a32a0ec59f0f65506e0c6841ea8333c248fc8350974f2e9c7815417a4ae19baa0aca990f4629baa09c0bd00653a9e7538a9ea8230f6454b540f83aa07342e84f2d9e5a2b02a06cd8123ae1daaa05cffd0b0950269318c5525e1501e1aa8326a80b3e447b554038c4e173c9a68582a803122431e85cea7ff18b49fec4890b9d4fee25a86290b994fe61bf83790372059a9fbc04706da098a9facac71a4a28ea9f9ca3d150a4c9466b407d80fa29527bac37f1eea0dea9f8cb9b12ed2ece394845d176537566ea8b06a7df11746764fe5952229f41e98fe4a7cb29e465c8a82a77f033c4bc53a5975e19e435a92eda5da08329c0c3d315094da61e98a7aa68725e40c88cf0a0bf0b9452948c585fe2a1a09dd3a5275e417c9d293af02761dec9f288c50ec21d6c92f83950ca2184481680c127aa12cc812869727da3474905934315362bdc538938123b54d0e9b4934316aa0f649ba536998de2d52462d3e5274a4ebc09d877b089e11341e58069092612542e685d327aa1a5c8fe86110c52189c3ad93bf0cb2052c9b48a9b15ee2b2c55e8a87147e14a417f88c4a6d32e745da8bff26d2476c5678ac11516459c5215369a6d229da9f6c0b900654fae1b78952a74b4df49d2905f8c5a4ed42e784930922417a9d2c13b27ca4df43bd842d27d6184431486270d2a1a5c98f89d7092602149f684470ab24f5406f86a70d5601b417482d7046a4e929f6c611085a0f2c2e993d1274b4e9439453eba6fa173492f83caa7d32a545888a80a7cb4df431593b50b9a173c2498491079619b40e2925ea74b24cc49893e518ce2ed49d293e70daa2a144f18a98a7cf2a5c4f18a82a7cb24cc4988c67176a1da49d253e396ae1d6600891e911a61d6400953e1959a2afc5398c1b14814f7e54e8d8115f14f369e68558a7bb26fc9edccb514dd4f4e5a69346a77f4efc9e8c23506960d4c1ad9354a79f084c19353bb8f3619c40e281e8a7572a0423a8a84827704ec9d78cf2a3af0f7c53b49eb87460dfa38ac581017239ca09dd37d02764e84348806900d6133c22693b50ba64f547cb89eb22421ab413e855905da3422244c17301050f966ae90ba827704ec34d849307ca1c542ac43e587963e5a09dc13b07ca1b4c37691210dd623448e98913221642ea1f2c69b275604ec97a848909261dec1f284470ab2497c9ea8611096a4f6c35593cf27a608e403682eb05ad0f9697a842d089e0f2c03485cd0ba627ac308815523fa028c2c093d107ca482c4f3895712aa211c9dd933082771a6c249877b23ae156438a813aa79335446c047158c5a4f3209dc69b09264eac3bd91d70ab24f54223849124be18449ed83c90d564f2410b806d0e2a19d4824813b028a0d329edc0e1120a23347418912a7b316049ebc11b00654f562e693c30ba5475e22783cb00d201ac2e685d303a227ac8fe91210d5a475c1a953d38022234493189131f02234c1ce8f00a79b173c92f80bb01054eae9e6849309224eaa9e8c44f079601ac99f85d3042a4d2c19653cf80d2113c2ac80e901be482c46a88d1119a244c49283d316394f26034844f0ab2039407480df06e24f229e6c62b27694f2e5668aeb19722aba905cde524154f26019834ca78f0fa453d53c58412291a1f2ca25134e27a45728a9f15ee2bb452e8a8b15820bfc112872f126624e44988c67110e2d3458c867d0a5a277c343833903fa1e8427a83e4a78707449a553c18d360d549c6825106a14efe00880331e120d4a83eca9d07d22a224b2c15312ca41f40a753bd8926124433553bb90d231c44e7839d1c1d4ee62e8866d038a4d829dbc3d915294ed67ef844b09b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30141048a230cfa2c9466187c90872225ca588eeb1e6a1e92a68c939169a24cc6338c8f127a1eec49d87f718a6163ca68868929a7114c2bd54d1851a107452f8243231a04dc51554cf9266319ca578931176a24e45a68db9191e30145e1876703821a1c342802d09e6532aa66d01313e9532ea5a87daa94324c45da8939169a36e44998c67191e3014629847314ca27247278a05226a19f4a5087670519111634d8add14a633cc22254c9965a3e3a679c5f319e511163948931176a111457154c78dc2530e1f0876a888b16c423989931422275455b84450ed61b84624893d0f7624cca61810b16fd531625984e082170b7c08554c38ed61b84624893d0f7624ec3fb8939169a275450886110b622b143ed858f232a52e420e8a81231a15ec51c84530d125306121948696ff30145e18ab713aa28444c994b50bc62dfca5fc4c90e95111649c8b4d12662f0c3b381c11fc61a1c342822309e63fe43ed888f1e62420423088870152343c222897894470ed4511546d8b3651b2665c42d199604eaa5ec2970429438e51390e2a97727cc49654b992622c6449c8b4d044a1a2419f94b788a603cc2c154b58c3e2c1c59294b38bca52caa56c225295952ce87b874ea963002c10f84650d1152be22086bb0cf152b6344833f0ad206fc3ed54ab8be61e5c95a44458bc61112a54c2090e5624cc633867d087243842648939169a30545e5893d0f7624c45da8c7129521b7ca5683e3295552b63e889030d82015494682fd18d952ae4f986c1120624243e887cd232a0eac20c54a984121cac4998c670cfa10e449c8b4d182a2f2c3958939169a3f8c342868712622ed44998c6f0ed613cc0e08ff91daa3cc479a54a7838a52960cb81e8a94717bc86d54a18e5624c45da8939169a31bc342876b1ff210844478442a93f294c3db8a8082872fa4292859b0bde436c953870f038a065c09d81e9093a050c2ab549d8a860c72a4dc0f3026d5266070855ca92f360454754959b022982a49c2ff1f1a33d40db80ad161515f6313858f0af94bae1ce92ea95fb168c57e5491821a00caa47c585091a15faa3cc0e928f152360b685cea9171ec445b9484a90f06fca43548987460be41bc4fc784463f1aa43c1b5026d521624084830982145aa41c1e1164d52062f7941c9cc7398c1c8547f8eda1da4a0786d527814eee2e8879b0cd616a49dd477b8ef62bdaa3ed2790b9d4fbe17b8a6327de2912a3dcaaf08ba2b325b5cb6b0ed551e693c855ca8ef05dc5a49067272951d69ca84978ce2125c33754738022244aa38c52912a14e562f89394a8df47542c24063a3f2018aa36c5ef0aa951ae3d28832a8d30a8c1e7545b957227ec563413b8276136ca2d844ea8cf0eb45384a1b943608daa32c3d91d4d518e3a793e2a86750cc57b5461a2a250d2a2fca4d044a29eaa2ec51d0a19516e2f7813aa8b300dc0198582a8af2d3ca15432594ae2bc456f8a99064a29baa12ca8d14962aa4a158a7894370b2c50d53e3a84a2bd29d3c59d254d4e8655d8ac9150a345c51e532d94a62a9c7818a38a54f4a9c3365207957a14a4565514f89961d3288dc3d31529393e532820914992fbe1d68d4c94370b14154477b87be2a1a3bacc2f15011c2e11a82d68def14a465c44938f1a37c209dc6f702761dec2498b490b9a515c38586a70f091c2e26793a72891124e37b911b0ef6124c37b90f302762cd43bd8dc10275124e3ba86f702761a347ef844d0ba60e1c35686e90e16003c249477582761dec3b087751c9e3e3a3bac77b0dee43cc3ba877b0276286c59ad1bb2891286e2e5838c8eeb1dec37b8761166a124e37b813b0d1a3f7c8dd868f0926021c0428033006a4ed47cb877b06a6286a37bc13b0ef610b48a78bef240e37048dd85d31f2e244c0428087070e1ca435689330dee319c3ba875b0eb1481e5f7877b0276453c2168dc10ec246ec9034bef8276453c308932d17de4e8426791bb0ba6244c1c386ad0da61ba4637890497df4cb43bd813b229e124c1ca8dc12376244c472803500662344469835304122fbc4924dc18b963702996d14f0c2204ec3bd932d2742133c8dd8913006a00cc3958931176a0d4c4928c2f0c562412996c13b09261dec216838d02ee4cb29bcc64102ee44ec9bc514f827610b42e685cf28ae133c25a945927422d24a248175229e4f8c4895459892604ec2168b49265b244c47288d3265a2342a2bc13b1f1e514e1df8760943718449bc8f8125e242ec8f48a1b11a1318e01d80fd18c551465768a5d15622b3c545908514854ec69d88a5aa83331cc4c3540fa5062a129e0c3df150542f69f28a7c892704ec3bd90bd0926136c2a992791c5f454471789b6892742f4249859d205a0384074877b21e6507409d8c9b2782112c26a94490f3241229e0c68d2891124e3bd90bd0276506424985510b0e50747ef91bb281e4f049da8611122623a446c88d5124a24a407e8e08a89710b49035419a17a04ec3bd855901c21ecca258fdf0d364ed47cb94230c2218a448988e9010a236446a89291c1203f449283552831512e2ac80e9088e4544727806ca17b328c09d877b0796113485e868d2376326c8799448a40f244c042808701064f8a85ec44f097204ec64d844d079646ec185842d2846481c34883730b622344489892711aa234c013896110ee248449489fb0e52) (ReplayFast.packedGroup 6 0x51b2408c44510222ba434d8dd529d530460bb947718220e4c31e827b002153ae2228a5915c229c41048af515d21a6ca3394f929de53aca31cabd15ea28744f0899f159614a4a31950112ae325ca7f550190a643748218847063a10e4591c2fd1645375652c8ae1157a29c41048af5143a27844cf946729de53ac565861d0c3e14a46ea94638882178ca578b0328c53756a7c820929fe214c6a790dd108e0c74a66843905fa03446ea54ff92920a34a7ec3e121c553be50e89e1133e2a1c3bd8d731da3214c146481182761a6ca3688109d371b7c2318684902311145708ae90d362af457a8a59143a27844cf85b129f23b4474d8a9b242a315490986bb12ae25542f2885f1a9e016c3e4942b115e2a1ca758acb102212b427686df0d0953ae31394a0902314a44438307060a1e9421c8461102153861fb83f528e53a6e2928e9b22a253bc316862928e609eca754ed1a9c22bd455e861129f228744f0899f29de2a6c1ec839d29e617942f18b2529f6255c4aa885f1a9e50aca668a8729ee528476854fb873a0f643088a1d13c2267c624876b0dc253dc583885d0c3e50ac56594a1150d53e67c38b0329ad53de63388691f0e1f345928837160e06eca7ac37d24320deaa79ca9b073a184450e89e1133e16c43a794311292250c27b86e11b3e217ca57942b150e5284565861f0a522c1c4418889060e0c1425687a1210210e440854efa2a253bca78cb49122553be9ca94ed84f253ae3528912a9c749e47c744458d361114a7186c70e1e1c4472a927929d52e9693c947901d22e92a75c59b0cea067c81654e3a9c61112a74d47900d9539e1ca838aa9cb4544a5854e3827651b434d45218d8a12cc29084470bee1382a4ec30721014cde04a809708393fe62e794990aba122499b41438b3617bc5f490db254e1c3c0cb81c50276050c0f4855701b600da222c69b088a3fe452a8add19e65274a70c5211d3552765758ab90e563a0c4998931152e319c6028c71176a1db41e894b1072a45443a78a6d0412527433e4ff999e63fe2a6fc01111a153762738684a63b52c4962931ca9b740943b04ff9888a1a6c7fc8ab715c6294c37c85251d3627545088e830e5631bc54a8933126224f436f86e1180a31c45da87bb144e1db41e883e3160e1f44455880929620e548a8874d0e9e29ac2f186bf040a360c18e80cf03c53fe62228ff914b629344f889b512e61cac637893312621b7c3708c05176a535c470876ca977325c75c876ca97302ec19654a985861ab27fcc72b127a1eec34d84451ff252a2a58c38d071605bca5854a98e5624c45da8c5512722d34a6694d11266319c64785251d3652a455f8a8f22663e1c64b876d07a20f8c5838b2502fe01b48338177124d52a63958939169a53444998c67191e149474d86f929723e1ca5494baa9731cac2928e9b0df224e45a694cd29a224cc6338c8f12622ed464b876d11c252a6a5c94a914e52386602913321c511166798444911f02bc0994445888a1a6c4478a5515d623843944e9b8d8a04ec81e48e192622ed44998c0518ce2ae44cb8a150c2211cc37c85b1144e535c74d856129424f043b58c4929ba01d431094db11c153764998c670dc6243ca6dd4af16493a6e4998c0529ae2ae4513893d0f7624c45da8939182a2f0c4cb89d9142a2b1c30e861f0a52516c59294b51016225c16d83e1083a1dac0f182bd049a04bc09689791d364b52a2dcab90882178ca2d488f888a223c52d8a4d13e226d44b986f90b6253663958931176a24e45a68db9127a1eec4999133180a289ca6b94cf0f9a2c946248843160e0b9c0da841ca9af1af4a6ac3af0e9952862c7935a9e6b1d2c2eb8f8e911f1ca434d8525088a24cc49c893d18ce2d343dd8ccb1e6a0c2c81e8ff9111e5334a5c94a0a99b088ca60c6e10d0d52e61e893b322a20e2c1c68279042a477419654a192722d34a68893318ce323c49e87bb12761fdc4988bb517861844a5d94c10b1e5284a5c8a88a9832b3430e8abf159a4f8c30f90f9164d52ee49e87bb1266319ca5d53e3957e11049f194ad899619e2a50cc4929a218442d885610b1e46342bd87db1482114c8ca868929821072447d4a1111d3fe604b80951ff21072a50c933226624c45da8939169a36e46338f8729a2323c6028bc30b62533c62494b5299646544998939169a534449e87bb12622c642d894ad294152c613c806ca943319c7c394d1191e30145e18473144e107420c8b2519860e7444b94b11dd6221c3ee80a900121194344823f0cf61d242a3503d8d8a12cc2f884e09ff3025c04a83d107b2107c4fe8395071a05dc43b488f926644cc4988bb512722d346dc8c671f0e323c23985b1111e24c45da8c49140a24e45a694d11ff22acc30f8b07164a346649e87bb126630141d88d190e9d3fe6308858f297229ec9eb8c6a911f281449c8b4d29a21d9c0e086870d0a13cc7fc87db111e1584230903ca267301463386bb226619e281eca051266319c7c38c8f127a1eec602903d08860ec433e9463047e506a79ac939169a53444998c67191e305437c94cd1e6a29cca548abe9e6b24e45a694d11e6a5282a68c02f005a1a2279ac931176a16c44998c671f0e533c62494af12722d346dc8c8f163230145e1861108e6532ca5a9195037e3cd453394ad29a13cd64998c67295e3e1c6478939169a)) (q (ReplayFast.packedGroup 6 0x2e9612c816d1e322e943948931176a50443b64f199d062a525d2cba504b205b40a18691030a4fdc036817f17b622a43b4876d0dc23c6462a8a8e9e3310fc02f8729003624cc49c8c672266228c5a68cbd1eaa534435e8eb91e314fde5ed827f11521da43b686e118aa3c629a7ceb923e717941d3874e9e332a3c4bf89c113fa1ca44708932974b09640b681430acb1a447418a8c84b305b43948931176a1db41e894e5030b1b1409d826082db09643088143030a2e942b28f1924f251f42e684b300da05b44894f198c2209da2b2ca7115ea28744f0899f0c221a44a7186c705de04ec9cd94ed150e0e5415182f70ef60a349a7885310be211c2b2831721122b2c060821b0c9a4fda5d2c1850c22050c3488ba524f217349da84b329d12e960a18611030a09dc22294e2830b096457a8ae115d2050c3488aad157a10fc8f9818514e22e9473586bd28812e964cf89e1143a2a6c17c8ba51292367c45e884721a62dbc297852d04061e943e485e501a236ea5d2ca9b05f20e8c21f874f0bc62e9433e88eb11ea220c42c853f06352e9650e8a23133e330c41787fb05f20e8c21f89e10b62541410188b91dd6211c4358f7503763c640b341858c222e9412c8611030a4ae609d93952919061612c91f315ea09fc1858a9b02861a445568ae1157a10fc5748a1d13c2267c308823d0b6209544a489431b3e22f46a7886721a62dbc0c28545108e179418292ec830b434429681eb03da1a1c3b384f7257206ec0c24255953623b412a8912a3e7096455e8af50c22541ca758a7102861a445568ae1087e28744f0899f04fe53c465a89491b3e22f486991f299d715342a280d119d553c62eb94f0aa0f050c30894eb088b1b1c222548d84c201b4a468912aa0b10fc511820319863bac655888305fa1e7422b880509de12b2a81c3b9279d0e9635e83a50e9953ce5ab94f29ea70aec27981c10fb52e9638787110d8e2e9472a425984b2395436387110e1e3d4aa7dc19929733f7c2ae4f538c222e969ca8671032e173a12ccba504b2184409d8261272a01b4a4688d2974b096409d861123ba2e920c2c7230a5e43440f581ed0d0e1d9c370838106f21f2c0c28f52a3bb49e4a3e85cd096647742ae4ba584b2050c11e813b0c2209849ca806d291a16c437c8ba484b74d0c3e6425984b218440a1825b15c62a54508899304fe1be413b8ab70e5224cc60294b914d632d488b8a230bc63ecaa5cd4b904aa234aa5cc5d725e5096e12c861104b609de03585ef17d24ffc9a58d2c84b7096430881432972096c13f8691047a1be44d189e5155e2afc54e805f0e5224cc4988c6729e609dca318a7309960be410186c111064486775890284ef0954490425ba97209640a194fb05de019c30895030b9e4fec8fe8173275a448413b83c90552094412d82d7069e1012a81c6f90b6208f45d2cba511a953ee30886f90b6253ec12ac21305de173c9fd80bb02e60044890827706564e3412a840505ad53ee11e88d5124e009c43b896129b152e613f825902861a4411e86f90bae52e4a318bdf29f5518e4d189e5155e2afc539843f00be1ca46788203126624e4297852d0f4a3bac5e18d9b1146241c3df854d0d82033ca315501807a1212a7dc5d7285152e65ef94b8a8b3516406c9128a97316c40a1823d0d22096413f830b2972268c4f28a2115d62abc55f8a9d087e017c39489fb19e224cc49c872310d22d3486881eb03da1a1c3b384f70dc20e04a65c1bb0fb552e610982ef04fe18442d88b3d055209dc79a94b90baa12d400881ad299e532c39454cf982e2a5aa65d4cb182e2a3aa65d4fb12722d34a688931176a36e44998c67191e228c5e1874b0d7610fc7aa94cb299e3122a7dcc1715193cd660b88cc84b318440a1869104b21abc36394e30e5224cc6338c051e6a53cc5714f358d5e3cd2a79caaf197a2afa408c1a10ce1096640881430c221ca412c8a6b126630145718cb50bae2d2446942598c220962408c143102214ec30886910b6217bc5a48f8f04fe111446a802712c22394474887712422f7c5868cb50d761cac7b589391a322d343b381c107c21a145ca84f30fb5493e1e88392a46751dc91980109813493c03648118c22050c348881129d62ae457582ef18122d2446a4c0984f2175c60448118c22050c348825929d6184411e86f90b620bbc4088b49174953be369903d84364422408c2790bae40f413f823d134627945108aaf157e29cc02f843f10221ca41018cf1072a24cc49c87231dd631c46cd88a31e162da43df8cc328c700f42628484a07b30246d88a6498133024408c2a90d4a07e402f88e884b304ec12c82618a4640f212cc81104b209848ab444587720bbc2224ba5804e258443b892129b2249a408d4e522a21114036939502de2d241c882cd249600cc01a8bd70815111613c82130551050e40886c3088a2e9454d8af510221abc5708ae90d36395490a817f14b218440a18af5157a2a6c50e899f29f243c4a7989430bc62ed459294fa974b111457a88110d5e2964570869b0d8e39543629463174a29c46eacdd51865518e5748ae114b253bc0b7939529d6189c7318a7104122bd4a7c946728c5398e8a88e62a9df1844a75d3951f1d204667988109bab2c0c58648118d363754408539ba73651dc489539b87ee0fd4a3984b50dd64e6c3564dd58276) (ReplayFast.packedGroup 6 0x1e727fcc75f0e1e1d8213bc0b115f251f44a48277072a4fe49fb83c90e9e1d342eb86af02763fe29fcd48515f20e548eec5d70e9d09dea3e894901622be4a318a9f21e21abc9fb813b04ee47729fbc0b115ca2be4a3e8949153e43c435e86bb073a21ac5768af713d2269c51285b11582289c66187c90ff6205ca46869b156208f421f805f0e5224cc4988bc327f24fdc10653f9800e0c140f693f8a91b32ac56089e9134e16c43488a5d0e5624cc49c8931169a2c645ff942b151652845678f2d25222e341838305095a1e7421c84611071518e058947d1292518ca42cb491209518e57c85d7182e518c54f547d816251e663e8af6a8c74e5413c86a5120920462f991008e231c444088c64977b19f45de8d72a80b0be4441539b90ca0cfa9ccc5f917314d3e6338ccaa60339543768e7e9de3319c6388ef1110d2e0e39780cf170624ca7c4c5230e393d963e095009cc71b0c09d94db24b61c4ca62456584f20e4212dc31112f102c667980b084b30e5c20b425595220be4533416d831a3d120a1c6bd1a1a0a3c3a640b182861a440588aad02da2bd45748ae1143a267c12a853b0b6206147228acb04b22a6c62a895712aa367c4298d4f180a332c8698b950da60e947c48a71280a4e6212cc1430d2202c45568ae904aa3914565845d0bde4fec0c2816d15c222a450e899f0aca096412d89571192353c3448fcd0ae603cc5a98a8729c2347212dca7108ba17bc57a88a9143a278411e86f90ed21db436986e10aaa167c51f94670ef60f8c3e587b100f6236c45b884304b621ec44f88c7290a32e42b9812d02561c8c7a286bd1eed096e57a853b0b62319c60290d3196a2c342f386af02fe4e6c731806c816302c40b681430d221be412a8aa715ba275450889931c8a2b1422e8e090e5203cc4998939126231c44518b4d176a2ffc8a1876d192e32e47e686e107a206f4a4587230a6a1f2c69586890f4a1fb410d8b5303d63d94540812b06a20c641aa8a6a81632f6c058816d0eda096c12a81430d221ca47229411276624e45a688a31266319c0c287690da614ec11e86f90b62323ca68907519963e244999133192e24f43dd8c050ed21db415f948d257331545304f898bde15542ae80e91caa01b47fc8e6385de3422722c5ef28463f7c73140b184b609540b68143030a09645ed86910bde159472280b115d5398e2f7903a816329cc51089e5134617bc37c87690eda325c37085550b0e167c3948acd148224cc49c893108ba38241f18c7111462ffc2b5948b016234ac7e6812b13121e92722c6910bde159429d823d0df216c43b4876d057e15542c3859f0e5224cc49c8931127a301463888a3169a1eec7318a1513b2265c5368ac7147639ac65a8b0d09963dac9808e450e461a72731cc0518ce1da43b682bf030a1be464b9133191e41d47318e6b1f1141d604c8093141211742414f89a9a214ec11e86f90b624c0273cc45d1cf1398ea6883d1047a27d45338a2b08ba38240de807b2916210c09694b129ae0e547a2456582763f7c83a8e5484b3111412c425b82da050c2b2814304aa05b412d869114c62abc554872b126624c46029133176a39ac5318aaf140227144c1853b047a1be42d88c970ed21db43708729127a1eec980425b8d22111493c8259096646ec4744259a4f25394604806d071251e4731813a84ab05b40a186910b6209644cf89e1143a2ba45708aad15ea2af4454825514e2096c46389550eda3e2462a8a9aa24308d47844f8987a22af47c48aac84b710fc6338c0516de52bc7358a230406330c3e48cab1dd612b444382fd0f4a115c41c425595ea2af412d8a9b04aa255462a4255957a2a6c3488aad087e319c60286790d5e31544ab88c90dee2b2c31382552571096e57a8691155a096c46389550eda0f447c4c9130dee3044565425b888a1a4455688a9087e319c6028b6f295e19e4148825b12ae232437b8f891595438e1b08a3e9f13189ca75425b943a27844cf87690eda1b84871425982da050c348823d0df20964a3e825b1f122a9c5718ab7152a29ac1d182f90e522da44988a39176a2ffc4f186f7150246345624f89a8fa3e244d189e5155e2afca798a9d14e6017c14882f90e52080ca3189330996221c89086c09f1352ec454934f139228144c38a8f14ca1ca417c83a3126624c46028c7110d244cc5da8cb5074a1db47c48eb9106206440c3831b04063dd29a7c8a9087e017c394801b126624e44988c671786301489988a3169a2ed465e8f5529a21db435e93f7269e2982a5dc983138a28045468aa114c61ca44998931180a44cc5da83a5144652eaa3eca15132e2aa456e8ab915d629b43948933127224c46338c0511462ed47358a230ed21db415f90d3198624343718ba589ea13ac928425b8d22096c5538ab70e5224c45da8bff0eda0f4437b8ac51822234a12dc691047a1be45d289a313ca28845578abf29e629cc21f805f0416080ca3184cb0d82240c4848eeb04b52e96348823d0df216c43948933127224c449e8c67180a44cc4518b4d176a1eec6dc8c970eda2e9464794d128fa2814532948d9cd64c061d68cb507c63dac03d818d260151f66338c8f087e017c65e8f55052223829fbca230406330c77588831e330c442a44ba59542298c50089c51306301473588e084b305b412c8ba50e5224c45da93b30ed9))) (q (q (ReplayFast.packedGroup 6 0x419636a8ccb20c949d60a8812523f20fd4a58525d8daa19ec4758c6716e2246c3428e210e013d4e3a385b114322774537872b126624c46338bc318e221a45da929502fe1d84357867b0cf2082c7a98a9907b20e5c17c8d8118aa31241bd8c450c2205545f48aba9ea7079c033817f133628642d8816f1f1e06ac31380c101ca2b2455d84411646343a470c5f304ed037692e8ae901622bbc36a82770d2a17cc47080691ea6536c54d86af1b02255c6cf867b03f2037292ec0b10d2a09dc2f988e100d2536c357924981ba46160fc8d0c81bb01a4a6d83c5065a03746d44f538be601a4a6d8067263a30247c782cd0c5218b493248e18be62c5409d88e10ec133562d4836101c6079c73248e18be6496c81287551023147ca6246578ec24d4c0718b148afb497492d427781624c7c39480b10afa2bcc5728af90d6224cc6028f530afa09dc5678af915ca2bb40588af31266319c62081f9199624f43dd893b0fee24c45ff8939169a247c60286b113d2269c512931f0d2a11cc34b823d0f3643c44708a9f15823cb4a578b8d0cae290c51388111e2615ac07d80f719aa280c100924899ab330c59287d1116a1b6428a8bac902311cc2d886110c4609fc66a81db28e9188e6618b2511be1f043118041290d195e1b085a9008620443088f130ad603cc229865702a120462d483611022455a8a1cc050e9a289c44383af0f9207bc40b820c84ef15f4572893315f202c45798c050d6209dc7a9cb0d14e909de05886950c4e15f45728af915e6301435886970f3643c44708277153d2bf698880e715fa49d493c4e23862219f25bfc66d092251b2591c05b132b23742f545cb8ed6221c15d81f3230915f6058879b263e1a542be85cb0c22238459189951afa2b7a4cac9950e5123862cd85ef290240b42aa80e9092241222e5c5ef277a51b22bec0b1263e1a54239857d0c22189c2e58ae715ba2baca2d8e228b97172c56f8ae3158a1b545bf45cb8e261c3c3948933127224c45a68bb529a23a6c6338c8f180a1da43b686d50dc22864578814311c115f6058931f0afa172c591cae715ba2bac9898a6c8b9715f4058879b263e1a5459187130b96450c3944b2395be2b8c53587290daa24cc5bf8c05158a32d42c785d72641172e2be80b10e26172c98f85d7272a09fc7a9870f0a521ca44fd893312720074220843917862d3468794d1180a4cbc4438a2114e60bec5914f53a63e1ca42b085b1126624e44988c05169a2ed4a688f52a777534c6444f53a65e2bc451086d51912320c3b58f530ed14cbe23a93da8afb02c43cd931f0d2a11cc2be8ae715ba2bac55c8d750bae178c9978e238d622ae44cb89d9142a1ca45638933127224c42948bc3180a247c5da869d29ae1d3482687010e0e1b7420694b50ed915f6058879b263e1a54711857d15be2b8c54a86d528622dfc2eb932f1589450e49989391262319c5e18c05169a2ed464794d11a8211d48998db914322a6462a83a51b02305c36f85d7296a4cbc3874d4195e250b454e457d81621c4c711879b263e1a5434b85b10afa1c3c2948729126624e4498914318ce2f0c6028b4d176a1a7464794d12776125c9fc8d4127f21c4c9dd93df27ee01b29fcc19f03420ca29fbc06727fe07a29efc5290b52010c0f381e50cd601b428c827f04260c9c195829f0182098c687854904363c242638c83055608d450c8af1296a279a9ddc5d7272a343c1098ce48afb02c43cd931f0d2a4cbc2be8728a65f163c990c66b1ff3122c2bd457d92722d344998c050b6202c434b931f1c461c4c8a186950bae4e547fc8213024e15f28a1c931176a08f41aa89e722862bc436a93dea28724e45a694d11266319c6478475143253622bec09b064e15f459e845319122bc27fcd3950bae02c434a858f0d2e24cc6028e6304265162731ca2f182e29025bfcab70a521ca449989391262247c5da869d14061da43b583e116fd388e05882770d2d350628f84b3277520462f8851f0cd51c4e55d8475157d1c3e5648475159909de13b85cb9692512213bc5f50be24e548a8821304f21a9499040b18162172c57b82770bf23fe41ca93990e1e1c4c09d881114ea3f3c17c8a9f298a4a82408ce630b9509de0588aed10221a445588af704ee2b043088627159e1cbc69486f6902302c457b85cb14ba2b943978933295629d43cb8c711282204454f45cb8b9602c413b86290c5a4bc4176869115622bb43138acf08ba2bdc57c861115ca4fdc7048729126624c46338bff2286332c65c86d30e463cb46a08a75075a3f3a6a0cacf283a155452180471a1203f43578a8b06aa388a4cac93318ce332ca3645cb8162172c54f8af90d3609dc5728af728fa1cac1ce8949126624e4498893b0e9e1d346338b4d17fe1af4665862728da2b3c54f8aed13d2269c51285b115823cb46a045cb8d3602c413b8ae515ee1cac4998c6719962bdc395893315f251b4314862d25e2189c5678ac1030a26548a885ca932b2b9463394af18e22f0c52e89e9134e289453a932f1b5e150c4ca45cb830a09ec1c88c090b9605bc98053f78c5218b497885c50bea4c049ca53118b461eca93ad2750275388e499893918ce2d3433d8e23266935064438305060e319ca5785e5198632ac9fb8d410f3933ce77593110f3909de67982769cc717cc73153f7887214f44438307060a) (ReplayFast.packedGroup 6 0x11ac2864e6389be1732286c08b096a2c4c2ea85d7272a17d433191fd26960a9c152814b065a398a13ed3f928de12d405886f3011a022c34a86ad1ede09f414c8b130baa019c2eb866123fa4d2c286865d0cc6523c196848f0296398e39489331786301473193dd28eb2afc5668cbf14e551be05885ef16254fde9fb8ae8a8c71174a2dd42b169e33b2a2cc3fd275b51dc0414197838a065c9d6542d838a4d2aa02c19b0799460e54b8a83073a460aa01ca8f28be3a0453d53ff8b9e15740e7934aa7f3238405853f7a8562a1a9efc3ff28e54f6e17f88868acf24c458c8939169a24cc11282ff0acd4cee50a9075a0ea28028a1c4c7051e064c7b5853d22854b4e1fc92d3250d4cbe0829080a6431a2419a8882a63b08ac19c52a395422a8c5318529280949d654b8a91151a4cc465c525f95722acc924cb9515414636045808d0dde100c3c1518385fe0dea832c3ff0efd416e20091e88c7718ec0e981cf0baa523ca374ff9a4be3e3e2e7934b0ab924d60bb89350d493d4e0088f3512413c8e49383fd00213aee00889269b23043c01948e18f221ba4408c62b0ef90abe5a6891f0db21a1c157870284ef1acc661898906323bac33b854881bb032471540b181ba2b940588af713d2289413b869510221abc58a817f11c229d4394893318ce332ca368ac10b960bf48c148e184ee02c434a80dd15ee204458a86af0be6492457248118be604eca3688111582536c53a8d91148623840678b55953e0e5c5aa4d9195e617cc09d881129b629d4394893d0f7624c458c893318e2319ca368ac115ca27a44d38a250e8e16c409388e1153e0be41cb8cc51e1a4a345aa80c90b9638ac3598b2500b6202c46e85eb13f62b3c8c68a8b199a33d44cac1b103c5037606e80b10d2a09dc4ca8ae0965b147c24e49958e5624c45da85f315ba2b7c36a8d81152a23843658c0d1f1d23862f9813b10224a8a2ffcb150bfe2cac3af45cb8cf638ac33c41538236523c2e380be81bb172c57480b115de0374538815304ee1a5c11e869511c22c543658995165a166c81680df12252cb65658b1502fe1abc51f8a1d13c2267c3a385b1157a033c294879f08821b5459688c711f2246c4b48c830e060abc1718cc31d361f42596c0cf178631c465f806516452656538862729922a6c1cb82b491c309dc2f985cb15d202c457780dd0d2e08f434a813b10221d841ca92a10569172e13b8b2d0162172c34a80dd11c22c540bf8a6d0e5624cc633899713b2285435787470b62265455c859b20b5265639589331786319c686867904162652596c0b10d2a09dc06e85cb0d5e2c540bf8d9108e63aec39486d5126624e4633891f169a323c33d867920361c04644820b09822cb275dc7470b6228644cd89dd0e5624cc6338bc3199619ec33c946d04162aec4cac4411c56016c4ca8b309b2329bc79e897713ea11cc6c88a650b3651b424a92749b231ca468689331272319c48f8b4d0cf21c0c3808c8908820a24596c4e7200523863658b2c8b9704ec06e827701621a542e58a6d0e5624cc2f98d91158e2044a368ab90a524a8c74f8a968b9702c434a8697047a09dc06e8153027623846c8881128da1ca44998939126221a448f8b4d176a53443b0839525423aec36a8c83203652546c08a9126624cec76d8e9b05ee172a75dcf2314dd3646058869511c2054c313858f27fe173ca528ff90cd9311613c86a48eab00cca4745fd8bfa4a843ae44299d3e3aea0a9c0dd04ee02c434b8695188a2ba45778a7102a63d4a15ac6d514e227844cf8a9b07b20be46c0895712aa214c6a7884710d2320c644842926e20de405a81f1056a1eb44108837045e3d9c6b941538daa010c2f985a920ca1abc3aa8b151656079c0d28a9b0cea054c287835b1b222a1a832c5f30daa04ec408946d25422af454d82f91b02255c6a78847191214a4229940315953d4e62280b115de2ba436a86950d2e010c13b85f30b523d4c3578b150d964c7454d8d8112ae25646cf8d4f123e419298ec16f1f1e18a43169473234309ec1c84f5384ee17cc3b04f1d85460a7c1314c45a3423c741ca80dd04ee02c434a85b10b523d4c3578b1516564c749908c449ea702c434a85a923423c741ca88e10d2e010c06e82770b6204ec40892a128da311436a932f078e079c0d2815302960d6c079872b12622ed458c8d8114c23d4c53b4c45942a27645368ab928222a5c17c872b1ed224cc49880d118e221a45da8d810eda3124622532f8e521b5414f82a3126624e44988c67123e2d345da8b19191e406c6418c890436114c131940306b636045308a9114ee3a6c23083df16a6334a8d0cf1d11c2037413b80b10d2a29bc39589331262319c4348bb5199616a47918755162a2cac0f38a990cde184462a4f23872a20449508a9907b20be462a837b0c223c8a7a9c3df19a53c7647080dd04ee02c434a86971ea64a540f387610d5e46849908a6d28222a5c1cb82f90e563da449980c110d23c740d5532181621a542d48697008649d693a8728a63b039481652758daa24cc49c8c67123e2d34832c7010a1e41928d0c6af03ce019c0bf80690b52010c0b78f8f0356184431386290c5a0304072875f0caa49d41ad872b126624e44988c67178631c45a68bb5163241945418a6d15724f0456382f723420c6410591031a1e0dac33c84c71dbd)) (q (ReplayFast.packedGroup 6 0x27f45488a49151e4cc44e08a8d14c2481422e843f29f2373c7a190dd0bc653fa631c68f0d1a318c52592a31d42298a631c68f285a0e743cc843f292a14a4a42920b18c6211c1f385ab1292143c8a99428a92b293c53382f91a99521621f839d0f321a3c22e85291e8652aca429495148a0be483954ab8b563ac2a16c987140a27245268a6512820f647685023816a1a34921868f00924f8ca168a77152229245479331151a0894842845d087e421c3448a2f01e623e41b285ab029e2f0c811542d816a1a3c346924327c650b45508aa3284a29e429493db10b950b6a168a4f141227345598a7d087e0bfca2d942b2692115c42e86bb18ce30148c48b6f144e2672a16c79908ba2d4ca168bcf114e291c51494a185fe42c29fcc84b1091229e21f845d07b252843c490cf113e2274453897b18ce2f0c5da8b7117fe1eeca7c90d321f2485c9fc54a1a8b628b2631c68f08ba318c21f85291e86521444194951172306c5224c63949a29eca2f8e4f18c628caa4ac529087e1e2444f889d18ce2f0c74f8b7117fe2e5c86986791a3626e44fa8b95299a32e42f287490ece53daa42ca2b145251ae17c820928c7220c4758b6ea8ab10fc8674c91887e0ca419380c103f23242a16c52916a54ff622e8f4307b20e7447c88ff18ce301442590d3144e380c65c86e129ed4fe6a6894cd27f2117422d8a09164d4f8e1ac93e2a7f35344676868513f21b7c59353e3a8aa50ea9efd45b1515433e01d83e9219d123e5e1848f1a354f1e4a4874ca74f17bc5f4859d274e50b42ac526fa10e086c1a55259a78e2a3a247c48f0a91490e2c88fbf98d615ec8ea81969e0b2a745578a5b28c62a225a9caa114f6518c52640b785fe14a44228725203e2d3422084390d0a1a1c7148463045a2d4c05b8b0697c72f8c6874ed38bf2382a247c19116451236a11848d032f173493785d4816b065c05a427d8dea1bcc9fe9472816b09f42478ae915c24fe434b8a9b15de2bd435890f1073a25244a1948d1b3e219c6208679016a02c437a86f328e610040ad80671f7d037606880dc9cdf21ac1bd448f891e43f4058448f84fa2b849fc8aef15ea1ac454d80b1091e2c4c2e7815512262a1c682c2ff073a43c41e98f0492274c1c9ef8784891f09f457093f915de2bd43588a9b0bae1d2c7378949091e4f8a05ac9e1133e2a1c17f83d306f60de442381ed1ece109405a946a891f0c2c57a8ae115de367c620885f085a2a6c34b823d0d2a27844cf80b10f0a244c1e88ed301464e5455e827f0872123c78783052485123e48980b1091e523c08c925901e6341454353e395ea2b849fc8aef0d62175c3a589491b3e31044a18867085a1a540588a7105f2080ca368abd08723c3c24793e328e60aaca424f0f9e1e2b2aa46c2dd0db2363aa42c9e1133e1e1448983d1014652243d288331ecd51f6573946f950a50ac52b4ce987a633a29b3c08b26cd4ffe1ff8784a7c718ec71253bd833601b29d2cf81198a498a13ec27d032f4fe405886950f1617cc24b90fd0de61bd40cb85d10d3f1a7c73b4755a522249a08cd48f0eaa04648fc47ab83060ab620b8419055a06bc3d54fbf8d4e3efc68e539d898e52b297cc3d321754a3635094daa14b084ca03505b872e29ba7b7c35702413b4e2f793fe96c74e542e7448d8cba31aa0add39502b61732245c46b273909f69fc80b10eca16c434a827d091a2d8c4d189e514422bac55f877d0da6122c3948acd127224c42948b4d17fe2e3434386850de611842868a89045a2d4c78986f523d206b44734b6381624fe434a827d0d2e2d8c37987290916123411e8933180a2f7c2d890a497bf1e0416a84011edd2d8e058827d0ef912362f78be9277a125c0e2848c8917122c3c0450d8f020b5482d4505872e3da2245c2d50c76523c5b1850523f109f6394848b15d62b8c058850d157e2a749fc827d0d2e1a544998939126224f46338bc318e22d3458c8bff0f762f7c56693e30a522e345758a9d144227944d18af1047a16c494686d30eee1a1434384610436498454486f51da647a2930c2ff24c13b4e97c8a4106960d54769528d944227944d1878507a251bc54482ff1aee43e4005843913f64e949468b22a8df4c1c1ff91e897bf24c458c8939169a2bac2c7939d0afe114c07986850da61e141e8863b23d20ffc6828a8889174fe42458ae715ba2a5c3588bdf21e1122e058850d04fa4fe434a869709161ddc39486d3047a16c44998939180a2d34a3790a50dea1b4c343821b1ede347497d8032a8df24e45a6858f18f24e72852d1fd214a24ca8fec99314222b7c54a9273150142966028c67191e4292245c0b10a1a09f49fc8697047a1e1424591fd0e514f760e481d302a147f63c28933180a47f44c98a1115be2a549398a81260e0ffc7b751fd980a319c2d88c8f27ba3dbc1ff90a5a3fa30147338a99161e42929eecc051cce175c92551fd8aae450e35890f0a14b30146338a9913fa47fc620874d228619e27b7d26316fe43c2245d3f90d2a02c42c7863b291e4e748fc848b07fe3dbc2eb872b126630147334f6f8b9e19b48fe81e71ff9399e3a5874f073a47fa5bfc011214a234a2abd33327b62a12286d3f90d2a17bc5f4859b0a1a07145bf450d8bde3fe2247c46b1ccd12362f78be90b364d2c2ab427d81624fe413e946f0d2a1464734848d091e) (q (ReplayFast.packedGroup 6 0x325605a8fbf0e661e0484991eb0802018a4ddca6705f2418a228cabb286e2a3a192c6b121e225244a18d9f1b7e4a8a0a8c451016a26ec34981510649114605a89bb0d2632540a8d43908a20542192c495178a02d42d883250b9e17348ea9376992b02d43498495178a16c464a8325864a095ea3182571e3a2a9c57293d31589095ea318ac915e6266c50c8abb26662b7c5558a6f087e0f6417c8e9f203e095c1f389550d7a13142f2900121ad32562e68b17a3aa286e2c292ef006526ee24a8bc502a7286c9b9946302a626ec5724a1ba82a2bca174c9a314422bc45718aaf159a2694247415388ea1e8c53541518bae12545e280b50b62054c349815124860ba435089a528c63c74a078256934b2bc436a8af891b3518c78e92168d432b7c36a8ae485d305cca31942912862ed49f48d811e3a2bca0b9c9a314422bc45718abf155e123c5664151816a054c34985d7092a2f142d8835d272a490c2fa944902a203c40b984b50b921a9c35580bf022e275c11a82e905ae0f4412b8325934628845788ae3157e2abc57c8acd0daa123a12bd463285225244a18d9f176a0aa417c88472666317c7964173832e17541a6834f02e608d4204415186ba0434a5585ab069e198c12b8150855347ec5354217a8ea29020a9c495178a2c5c05a88d90e721cd45e286990bae1254964835f272a17d41e4832501e2085ca2481532722269425a86a10d5611c4154849d05b2143c9b9946328524db44a4894b0a52211c48f82f90e0a3cf453a49a5842e0f240cb85d502e65294339850f0a32004450d86af192a50a470989490daa214c4d28a74992b2b8c57c93b124b9286e50d937f06a523665e2849511b22c5e9a09415289e11d4a1e48d9978a1a6405a85a70e7e19848ac9449021a065c02284b5093a046c2384495962e125446c80b506c6457a46cc495162e02d434993b5016a0d8c5e28c94892b52d458b80b5178a1a64a6494b1297610b409d8447092a1abc36882a7054a25946b4892911a6234446c88cd124a19e407e82ff044a4454475543da87a2a52a64d4c9162d4fa69f48ae4a9932f1434c94c90276111c36882a7054a35a4a2454c9978a02d434c85a10ab60384a2454b5816a2c5c5e294b527c61a4c9da8b630e66156c07093ed006a2dea5b1c7810efa424c3798b62a97717bc2ce8554a96b0d649f18693276a3256a24949901c2325493c4b17962e02d4a5a8693248552d65e28119296302d4a5886930c773efc39987810efa18ec8f582d500c552c605a8bc50d321654a47857b23ca1cd4a56d3ed12a5521621f8ab085eb02d43498bc528924bbc08d91d508da2dec2ea808b04a24d2c9c641198d3202d42ca857b08d6523c9f18197023208e49f686a70d56101416b82f528d70a7414f832c962f2f1405a85b1162e2a744d18a2115e22b8c55f8acd28d61e3c3be86d3091e2abc34985a714b631dc5449457a8ae1edaa35cae3178a2bc451089a3016a16c457c86d5091e2abc349946a891f14a421f8b95241e23e435a86b3091d51ae5e28af9016a4f8ca23506b8b4e31da58bc0b5178a2c5c56f8ab7152a2b14294906b21e61e3c3be83d10dea1bcc1ce8b6315020bfc4978a530d260d8c5538b6d080f117451c80fd080d41ae5628bc515be02d4572906b0d262a9c9e9c45d1c071b549db8e02a0d72f1456f8a95016a294c1ce892f27c62a0258bc0b5178a41ac3498363162e43cc3c78b6d0efa1b4c37a86f316c6100c0d692170d62492c9aa937b9522484454653558d624d144c189c514022a8c53c80b7073a363e1718d8ea68b1ac49a2524b8d622a3c9e9925ea42f2a645649333264a28f45428cd70aae231a5b1c40123c247e45bd4b17816a41ac3498bc528c63c745648af313ba286455d933315564c945b1843f1e862a142ab82ff118e23e44aa901f07ce2e5490b86bb0a2e1b8458b4f1d8d6211d4560934515612d8e5e280b520d60d8c3498ac915764ccc5559325192251ac5b1801306c6043406c8b7b04a20caa5b1c04716c64dec92580c10bae343c6458e6696c70d8c204823516f63c749aa8b62a8d73064937c0f324dd50e625985f10b9941ae5e280b50d32169ca1c90f30f1e31dc3be86d30dea100c0e484970ce6175c287906b153247fc5248a7711ef348447b87b6a0d741ac3588e139c261d2aa1cc0b5178a50e4a31cc63153d50e69f193a7a68211d49d3506b94ae2a142ab906aa7bf00444695345a68a36fa9d3ca57150a155c42e942aa7374f8c05a515383f23392631d43915312f1605a93a718c62bac05a8851178a02d4576868f1da329b450a89d9132e2a5ca088ed128852f1605a8c6315ba1a345548ab9087e2144576868f14aa2a5c3cc924327c62a0c1f48bcf152e0bfc5638a3b01fa2f1483c4c63816a4e9c05a885118c62b9454f868d15621a3c52e8ac124863cb48a9946b14e9454e567845d14ba4f8c9ef4c63816a4e9c6318abf016a2b8c3468aaf153a1a3c9218acd0a52454c9f18f04a2a729cc9d882f928c5318e05a93a718c5259607383650b4a2592750cd55067d35be6b788f898c702d4346924318c6264c4ea8a11156e2a5456285291d4229ac17c93b72047211c1464ea1956e2b14294868d154e11743478a530f324f8c54083e9044a3a845e78a389d43335c07e939b119d318e05a868d24861a3c8118c6312fe) (ReplayFast.packedGroup 6 0x229c1ac835d06be0d0c54a933114c22924517896b1ad10d0e4d888a725920d7c1ae835923f60e743c48add158e29b452a8a3b0a520be44b59073155210b42d383428f1326c44538359073a0cc48fd878913262754508899114d60be44288ae5276e40023c4c799016a1cec4d888a706b20e741ae91fb0f12525465247899362229c1ae85a706b20e741af91fb0f321c9c05a852910a222844bb89b913ea28ac5318a75148a11741ec8f430f124ff47cb889f113a53342f285e329ee429a453c9b123f6229c54a933114ee32642d5836506ce051c530920b14922fbc5464c9995222a5c05a8a2f193235a654685a7245d326621f845d210a335c52488c706c62f0c60d8a60914f26c48fd88a715062b1c1e982ff0a5241ec5a28a3b06ca0d9c768885115d9229e4d891fb016a229c4c989d514222a041e982ff19320d941b38a6b14a650ac42f828d10a22b9264ccac50a52101c51c80fd168a218c425857108ba48bc55344078b4e16ac2038aa6914f26c48fd925d114e0e7464c836506ce051ca4a8aa2993329f417f83d3073a2734504898b0f3202d451a922f154610fc4288acf2002433c5338363149d229e8fd8799016a14a4453836506ce482c443885d11f2051c6b49424828f1e642928c990cd6051c9be9082914f14a43cc80b511e248bc4539230a45f1e6429286730cd6068c9ca81e9011648bc9acc6c70e4149764d891fb0f3202d42d385ab246249744c58a09139a29f41ce82ff07a62144977935920020d8c533525d8f32169c2d592310a522144453d2ef07b2497490582ff06c629e44538a46a4bb14a4443885d11f22d146b48a78a3f72a3c3cc80b50e762adc2d385910b5647ec1ac835d285a49728fdc5b123f54d86294896aa6b3329453e9455149d48c651682ff24614d2642e886110be221c5a689570a6614d474d86891c0e2c2a977cf2d15622b3c5218a8b25471174a50525d90a22b02918ca31146a3d1e2948f471ad1228617c88a0936302d43cc873c91430e7445089b1019e0c5c42a884f10a62d3444192a31ad23cb450489cd07b20a324d8ca43136227b45188a3507b20a346a78d68a3f7261c5028ab714664da453d8aa115660e7417f8b4510ba319c602886921a6305c77ec2871dfa0dea8f1d099161d445617f907b2855435e1ac8363288d41ae3898ab6a0c70a34819c85f19e940060678fc39f860a327fcc2ff110e217404f4f978a52305ca18921312921b7c370861f117a211c6958545060a0c1c8ad4e638a52384e62a8e9f12a937162e780ed06560ca4a1d8213280935a62948845168e10fc5ca83e70cf21b4c91840ed817606640764cdd8b3244325a5c72316960ca25b1c43f17bd2d4e5478b5315651c464518484892f295c54c8ae715be29bc5fd946e8233348452240b5816a04645b187950be6342c3ad8711054e37ec1e3819b0342174433884b5092e149a64ac3971a992f7e8198544978b10fc6e74b63823202d4269c7950be6342c3ad902509a6398a228c7950af907163ca906a82332f1408c80b50bde1674a5d81c51fbe04ec26e9361277105461728c748233054454b8aeb16c629b41d182f9023202d455c8bc515ba43cc3c7877d17be1a4c5548451087e2b1c379878f0efa0b548e981c909ae16ac8398a3a96c702d408c815115d62a5c5e28ae715ba52c43588bdf06c643cc3c78b6d14760f445638b6315060bfc07e8dc521e12f7e0a88aeb178a2b9c56e86b1023202d454b8a550f1e1df436992ea8233054455c811914da05445768add02a22bac54b8bc515ce02d435891171292367c3d1869305eb32f4554411982a204645418a97178a02d417a869317be490c5634bdf82a22ae456e80b5178a2a5c575811915060bd43498aa9087e2b9c35882ff0a52407a17acaeb15ce2b74358907714a904665e2815115d62bb455c8a9715ce02d456e86b102322b1c294939b0d262aa4a088dbd243e485487885e50bc610bc36e861f129e3b7c3dd924682332f1417a81188a1b14343be43259e8e2e520a8c0b502a20c940e2c5ef28da124485b8be9038a3fe2192c151064a02d258fcb4f1b2d18ee1e99492864b17bca5d8ff91fbe3e5a0a8c0b502a20c94228948f0b2a15ec24ac78f23c9114631d80b4864b12545ef920b02a22f1405a83250d26114454e8ae314b62a24539822517f642ba228c0b50d261144a1e8ade88a302d4349878f0f021df41e886d308a10c960a880b5178a16c419289a314422bc45718abf155e2b343c78d15091d0c965e28bdf092a482c0a880b5064a2adc54a8aa7150229ac56283a321e61e3c9b3877d0dea100c0e484d70b5628e407e8cdc864b2f7c0a880b5092a2f146b486b1064a2a445478a8d087e32549074325864a1ac49058987140a27245328a7b15422c3c68289492692412c8d180a7030610cc21e8b1e9ad3384c64ac6d323c52f7e0a880b5092a2f142d88c9521e61e3c1e8877d02e61a4c5ef850d8de614325efc6d308a22b7c54a8a5314d63e8c43d8c21180a2f7a228c4511ad21ac44dd8a49215629824ddc9bb0a520e7435890f11c2e25246cf8d4f108e310434382f9047e29126b4ca992666295c7488a6e82e71b4c0b9840107fe35a437993de9ad31b4c6b48e130d620c949bd4e1395322b249998aab14de2e5417c8f469ad3492c55d4c95816a3254a47859526b1))))) (q (q (q (ReplayFast.packedGroup 6 0x211c60288690a5e14b429f828706f20c6c3e481ed0f494c6e29482f92636212444188871096250c4aa86f721e25024357936d1902384c9bbcaf30d622b92640c7990d1a1494640536d98aa2ac29b4ccb314710ad617682b49dfb0be4502898715822afc1cb921307b2485462a84cb12aa30144348efca6bf1e34378877e91d300444745355a12642828b4c69322d14d1698088c0a6372b347318af8a6172a8c1cb9494a603175c5cc52ef872e0be4659894114514b2614f871ca56b2cc42e542b58d1e1c6213ec11b15c24ad42f9811b15362b2c55e8ae9016a4b2415a8af704fa433a967c5a903ca19ba15acaef15360e5c185800505694b262f9839705f214a43cb8f4711062ab44278525196619ac2d48a3ea56b046c55e8a9b15ea0be456585291106250c95a8b0f15c14ad608d8a9b072e2af4565852905f2220c4a1874d182e132c513884712ae2ba457792b5072e14a417c888312861d3460b84cb144e213c50e899f1f660a446e852b593c228744cf86bd164a370c57b8d8118aa1b8430f8f43160d10a636a8428a4ff03442a3525d8d6a082c33d42578036095a88fc52b223d40061d690009dd31e5477449b185ee26c2925c63d26bd21fe361887ea4870d8498552338a564b3a367c7970d9e37fc95a523186760414081931aa1eb42b487a425785fe095a13bc6b504ed447e00c911e933342b44cc4fdda15a3f72826c099209948be2c7927ea45b05dc91950b3812e42ca90fc06729d5467630e919c9dd316747744f4388c63d0a495d0ad12553e5e32e8f96a1a3006c868521781124f42002c30b000938be0358e2e8a130fe428451a385f2468a906c2f719e947ee0339300a3074de45a449eb85f227aa8b9c5252419435e1b99464880f189c20350cf8c5643f22a9c5f90aa911262a9844880bb0a9c02e50c7964a330c58382290f39420e04a8097083d08a636c82290d0d35a636c85410d0d174636b8b0689a70b9c20d411b816a046c6b487950be6134c685875b1bf62c540cd81a10e76174433885a7096a149a779c3d91b023bcc7c65063a7ea2a0a819cab3146633dc53d4ed1959e2a7c5218f2d1516380e17f907b19ed37162ca935a9ad3046c67cc79322e52fbe3fd8166967314d467c4a17a7c2131c59149b1819e2ce246ac5ad24591e262d58146892b145438243438b4e31320b9c5ab142d051e1b387448237046c0a38407243a114c2c88aeb153a02d45bc815395f22bc44d293c91911051e08d8abf159a14a45758a9d016a16c40a98af9028e35044aa82e91d3e169c53990d70e81051e5668ae315d61e640a38aaf1e8e0bfc17c8a8911b229ca0a3c7990b4e1d140a3922e82a7046c5758ae3157e28844d180b50b621e3c3be86d30e76169c557848f10a22bc208dc153080e0d0c90e85910afe05cc08d899315ba2b7c5088ab7073a2b9435093b72862487c6c085d70bca178c35c895527f61f34434940116fe173c41b82ab02aa53d2203c5910afe125490e4173952e1254a31411b82a6490c0a985910afe15841a180b50b6205cc57386b121e2250c5da88670f121e3c203811b11a9101e576941115ce28544ec947f2306405c62494ca82e7054c90e85910afe03cc2298343016a101c3c781731da226c423a86b1151643c417f9033129126c6579899b13ba28645429381136228f45f78a6f06ca1d025f7c2ff20c526c650c89dd1336420c5378ebf189a218452b8b4d19d9101e0a98591193105ce3898ac082a70d0c4d8815315ba2b7c562852917de169c553845d080e2a040b9878f1c062b92203ca9505fe446c2034bef8a522b7454a8343016a2fbc3c78ae50d424edc3b589571ad23b445404d6985fe211a5f7ca95073a0d0c56f8add016a1d145f7833111b235a44c88a6b21e60be465983d110a6431a5f7ca95150250f417f911b06ce0d8c51c8a6b168a26ee42f90c682a726c41a180b502a62a5c8ff946315221e3c3be86d324222a342d38a97194a518a0a9c9b1068626ec0a98ae7268a2aa2141d44121e1095e878894310ce0e741e98d0506f2029c141415393760d0c05a815302e61e3c6b482570e8219742d58dc482e70d0c05a88d904ae02d446c85b121e605cc3be48d986b21cf20a9c9bb068602d40a9878f11b24e9c2d5910c82a726ec4d88343016a2fbc2d5815297df485c23a92ef21e61df436982d526aa06b420149bb868602d42d38bef13762b9c50b86b121e2253c3dd85a71506464c8868a5493772fbc2d380b5142e2fbc2d38343016a26ec3c7910d274d3e5e330937d094926ee5f785a713620d0c05a81538e8a0d9c1b2849702a61df436989ba97df169c4d88343016a2fbc4cb89d9142a2b9c5638a3b0d620e743a6894910a6217c67b8a831f2e1e3c5769411210632845365083873a0be48004f978e8a31dc1ae944299ef0bfc67b4bef8b4e0d0c05a8bef19321e3c768c7411ad30d741ac815297df169c1a180b517de1c3c5678ca58f1e1cea5f7c5a713620d0c05a8c990f1e2fbc5e093a6993302d439d4bef8a52482c423894921e21ac45798a3d150a27bc53749b1868602d45478ab9156e2aec38986b115820e743c7877d0e9a1b4c4a4894b2496367c6a7891f0b4e19e43428701085a114c287849a914f25ac54648a1958e29b452a8a3b26c22aa21a1c799016a0d0c3c4c5910e750d0e4d891fb016a) (ReplayFast.packedGroup 6 0x18a4a7893a91b822cd2a78c79526f153b64278d72980751fc4ab8955119230143a68acd157e300c5754e979d2e2b1aa74c2f71965532e51d8a3d08ea28e249ac5fd29d253242d8855705d251240bb947716920f442eb893527a60e54a6580c1017e03cc3a789491b3e217c66982a8a9d317f4a70d44902ee51dc2ea84b5275153668ca8418a9971d3c4a48d9f275e0aa2a64ca8b16a62a0a9d7c2f7228d0ba61748aea9a170fdc9d645fd8f2a17cc68585fd07824a8426c8b5b0ce219ac9d785ab03d1489e5368a7514e6489c53554b5932627545088b26a96300dc0198584a80b04541af94051d9d5296176823504d5528654e8a5b28562a22a4dcb6f15c5048e01b817727a618f40918011017e0c848d051c795d629cc52d91c715110b26390871705920bc28ddd1bb0d5952567d3828ca92736442bf548f957e2b8c557843f265150c62bd857f23aa50c2800c2f7200151f6a3e8a98a8eb2a04a158a52a8df29246ae8a76a8cb0d94411545987be0ceaa27c69319b950f65bd8c7b183138761ae8e1ca24344841a7543b88a64f62a1cd49b0b0947c61fa91f0a86f1d8427092a0a8633ff42ea542d9b0e51faa12c2a7079d50262ca931aa80b31ec1a74035806600d41a74f4b8b323d2c08a863908da16026abcd570ed55006a5e838aa7fb22f465f515b917a211c2a283030602456a9fac78d1be54f9e18187a4a7a705dc49a91bb0ba9309e2948c268aaf155c55c53d1a88e2be28ddc4b322a124168dd8904a79349248cb910d23a5372e78491f91b9642ea48bc9170dc94ee61b4873ca757118434253a787b642029d0c64127370ff43c0539185ee211a9beca7b28be43ba809d01313e1223636a90570d6a1acc1728d9f104e353c33e8bcb19123a6c7f184210886223444987d10f3a016c1f182fd075631d282bd05718654dee17b83df24614de62ff85fca6db0b7438145fd8bfa1d6a9afd10d23d14b5e88693df249302140bb913aa3db0fec1fe93dea21b1904a2c506f8b5a408e349910c9e470fec7914fab88c2110a7bec34d23da0d4a77ec2f707be408a768c0dd06293ad67be8b0c9d2f1c3c5624b53a7562a222abd06b158111462ab8a61023618ac54786290c22114454b8a95153e27f44bf8a9113822a74a318b53151a1bdc59d88c71192178c4548c0512ae535c640d4fd0ed92d4e34687990b4e14943a291390f69155e74b855716a611445754b5395722b7408d862b15da2b1c294862d0c52474c30892150d5e1ac457387990dda0ad49f18eb48aaf3a5c228811b0c5618a431686110aae2b3c5668ac525ce485462a870f0d5e255c3cc885f0dda0ad49f18a4f285629f22abcb530a52046c31586290c5a184464085571dfa3b4278ec7050d66145277ecc5512ae23241ac89d720de0b447d58b7a9da3046c3158af915ca2bcc78e85a7189a4f8a2abc5571da20b14544847515013b4657c8ae515160e7435882ff21321d32640cb53023618ac314862d0c221e64640917127c5320629490d71da214a43b682c512ae42ec54488c9242a1bdc3578c8114f13b463cc8a8b1da20bfc5d188870d1e2174a158a5c96a7114408d862d0c523aec3158ac10c222afc83592150f321bb435782b519024f8c5a94e9794ce046c3158a7507b22994294862d0c523e04536861114d63a5c53985f30f2a1d6c68586af1bf60a9c03681a124921dcc908895712b2298c423891f1dfa482c53791690231492653a8b991e793a5e90a84750d5e29bc95c8c8112ae298c46486f6858b0bfc74b423b84da09a4162823aa0df4b84a56834c9d6b2a5c5418eb527cd418645e85468aaf2bcca3f855712a92d2e51c8f0515012cf65e18c05110e2cf45a547df8fbe034a79fd061149d38c63468e309e0b0bfc9fc8d249cc70ffc9af4e139e0a2b32631c21b207d09f618d827d0c562a6c55e8acb0a5218447098af698071bdc55748d58eda10a65c586f6863709f4315861106362ae45638a971cc62bb20a3c68f028d0c6e13e862b0c5218b4308831b15224cc493182ab153e2a3c18585b1085217cc3ca875b0ebe0a9c1e3817f0342235454686f711962d343618a990daa2e5246ac6af0f2a2a7c4fe897f1382169c77e86751532143c36a8a950e02247448c8d9f1a9e2ed433c925d1d363b6c79f4429855627f44bf89c1153a10a4546845d0dee4b5c7a188c711920bec17e8bc312ae287c3b683e30f622c1c45787a1095a10c441c4429953a318c2d38a9d055627f44bf89c106161e64640868d0d5e1d1458689491286211c5da82fb24160bf43b6835f06ba0f8c5178a492102429a18dc27d0c5618a4308831b0f2a17cc3ad875f054e0e541858dfb078e06840d28cf920de235429386750b5610a417c8acf159228d436a8cb3180632b246ac79520de0be49248f2d0a524ccc36a8cad0f46255c46a8853196628d298dc6930e75492683782f911061c94443884f10ca255498d936d26f252ac86b924928dd4de617c92ef26d14db617c939714ba52aca158a8aa6370be446a9169272e435c9d092498daa1dca837cab315822aec1ec86d50ee6255c4ae885f1a9e1eec7d28a4d249223548b490329dfb169c837431b84fa18ac314862d0c220c6a214c2f90a5234f422e932508522ac218dc2f90b623bf498d8a09159e262c4e68acd24260f641cb85e30bca31544ab895510a6)) (q (ReplayFast.packedGroup 6 0x1d341d6811914dd09865718af114e6415c52d412182b6048413085c70552155c31182b48c9f0bdc74a46238242171c0ad82a90b6211cc2ab94c9047a193c56789a7144a2bcc5728af914ea290c35883ad05ee41cc46094e91a2e11042f2885510ae2d1c48f87f724ba0284311464f82b6171c154826104f60484a7385c99d2e53242ab845129960f7c4d88a6f264629b22e3c26101120234090815b29e2155c23782b5a7a24e0c74b85290b8e184415a45c7a9924f441ef947f270a171c358847507ce0eb453645c7932627545088efd14d511be2d3869300861e241b387b50cd20492228c3df18050b3e5e4867884c353c413089d70c5251dca24412182b60b3c09042a98b4e1e542f9875f07824a8428f904882431144a7882a913ae18a4a3b81211ef911462d38e1d06be08dc1a543e58a3219b2154c62d1a15098631693ac82b71c9c0ad831a830b09bc16b415b8552098437682a90f32056c13082cf058e0b341f2818522a211ba1f2ce3d0e32454460486a500ce0b4a14ac38d071605bc0bb94bd2869056e13082a90dda09840ad82a9220e1e6437c82950c220f941e883f5058e0b34a4788d90eda255c4aa8d9f10be30145cb85c72082342428791570b920aac042873f0d4a0da41ca812708a1172655c937d14c911461f3876d12aa30143a784cb12ba1eec4ab885f1b3e11442268b6f0bca1af499b841708322c94405883d03c60b9c0d8823f067d171e357874d072a11be352808487cf1db44b3874c87cb0984167c27b072605dc042429584c2056c15491070f320a541e883f5059a523c46c82cf0a1e455c287808502ee2d2435285d70cb60e541f28ab914ca26ec9be43e588a21134237843f018202fc079874f1a9225245368a671a9e4fbc1f342cf8b8e410214ac2b504c109ae32d873a84c3056c15491070f320b3c130826b27c60a5438683e5081651dc32785f10bea4544a00946087cb1c349d681c9030a42dc8a88083188a4e5214ac2a902b609ac9f19107059e098414a852307ca102ca7243e5a2a205d489f839104f24e5214ac79905290b4e1529460852b06142e3915129ca1c7420582f1188a020a135c2a9220e056c16782610f3209ac14a870d05a6102c04581c9216e19cc2fa85ab01e248b404142d38552441c0ad82cf052a1e64a558d0b0dd60b4a14ac26b0552441c0ad82cf04c20f9420581750392172485b871f272a0a7c14a83908b93056c1549107059e09841f2948f11b209ac20581d302ea0f44287913f0bae4e54a47827926de0e44060839522ae11bc9d78a6488df1144226843f0e9e4ebc4a4923514cd1136562899313aa28442268a6a88a32a8c4e28a011306298c226c5291df90f963cc94ab1a160b4c28e85c70e3a0bc414f8067052a07a41c890b70b9211bca2e426b8552441c0ad82cf0f3251dc22686d3275a0f94a4788d90dd609aa1f2d4ab07c91136154910702b60b3c226845104ea235246ccac115622b945458a7514ba0eb417b8d4c91ab2354287851d27be4b9c4748ebb23a642ec7c0843f05ee0f9a46ac2cf0e3f1e642e3871c8c9f24d42d5866a8b8f487c72a445182b60aa488382cf27591136a3b87992956342c1f2c1211d510b3e30886290c5a00448f494df27be4b9c4748ebb23a64bc4a7c8961004e21dc59d86f71152178c46388c9180a255c640426185521e6416788d907ca102c2269255010609849ca915118890f961548799059e2e8c46c815b04ea0f949d686eb0b8d0f9671e94e4859f056c1548799059e4ee4154815b059e1e6468582d30a3a1bac15042d3a142537c9ef92e711d23aec9b08f80859f0aa43cc85ab0e7509d61788295053e0e2a135d4df07ca474a0adc2a90f321a3c8b88789008e056c30886290c5a09d417682cf06c61d14135864f05a61c7a167c2a90f3245c4347878902b61844314862d04ea0bb402382cf13a61c7c327873a859f0bb434791070f321cec32782cf0e3d09d697388e91d76474c97890bb07be23520adc2a90f321a3c3c4804722e2056c04482ed04ea0d8c1359319056b51dc04242758552056c17680890f321a3c3c4804722e209d44e99319056a099c15294ea84eb0aa40ad87990d1e1e24023910704ea05bc72a87990dda0ad213ac4510b9e4e5402e827488a30bb43478799056a0b3e044808d059e47841c9838b04ce05bca34415b85521e646f982a90f321a3c3c49171220e056c20584510a3a24d42fa939505de39b414d94250715056e15490a90d8e056a8abca7d151229ec54189f9137a25ec53c8a8114be0a3422e843f23e942a615487990d1e1cec85482ef02b542a60ba87990e42196c2e74c03959a2afc53989b1148124d633894a70b9d171e97388e91d76474c85d90a12152537a228d1e925ce3aec97890bb214227bc7c042a98e4e0aa418dc31b08a10ba654a8a97153e2a6423a8a9c855324d431686290c2216c415485d70b8e17cc9ca89d70aae0ba48d88c03285a0e548d04c03a752419a32cc5ab0cab430c34c873a855324d430894f329e216c42ab82e923620aa474b8529299251fc4ab88c91a4a532c1b285ab0c5a113461486550cb21d04092869904ba4cac8ab8395298a1abc60151b195da2b3c7968ab115e62b9465c91b11b7d0aa6a64855728fe3a5c4ab85291b3e4e4415448a191422b725f5c35d17d631ec1a654f3926a) (ReplayFast.packedGroup 6 0x4cae17f8b00a4470be41cb8376a27f0bfc19d81030f52488c4008167227d4c8e19883f9232e4eb46e552238f92330c3d2922302063f0298cc4012617004401a52e5957646a45ac84011d754b5e0609352a5130d841934c2ba03630ac381870121f6281a93cc2f7252148d61168686a45b10049a84f4b82223d2a8cdc02f0056466c4e652238fa21e740818c8ca43f00bc01592d51399446e88d8a80a3eb07e4060916ea3cf10fc4bc51e1955a10fc57051bb85fe46ea8e3cc0510d246ee1ce92e4a3630bfc9485183a2560cd43445179902a08327b7c34b1ede0d4a8abc6f527fd44fe1cc841705020dda879d337140e2c941cc8416a1c70e645924bd79f022f5ca6f50b78db21a1a854c02b1ba524463d28910a07b4c2c5334ed38a6a1c8c7699230830b0b640c24759955632f456f40638eb2018c31587912945171693c85c523f5099e81e82669ce339c454d5085a71a0112809c35b00865292385d01313e90bb6176870a80c718ac3ac8be90b36018c05d902c9adf1cac4998c670cf24212031c62b1ade018ca25946d0eb142168fe8ae29f1f296c3588a569f1719f45714e458cd229aa0bcc06d210a05e260ec05d251123863428aea8cd32a0488d86688eb323843158e450bde2c4c7c780630eb242a45658d6f15ea2ab45748aef15362b847c586b10da630749a34f8f8bde2c4c031875928e61bd47c5c0630eb217bc589862b1ade244c5438af517d205545778e4515362b843588d049c8b1d6403192490c7e370e88694728eb318ac6e1862b17d212243ac4c87955e321c56648e5951a2e5454847598c5617bc9da8e4516261d64a4094991f1e1ca49248dcb127224c48e988e925ce4284009887712c22d3458c8bff1e451d6631585ef1f1e018c34a8e450c5617bc5898d6f29c6492485b918311ca4b5c6e582791e12474c4748d1725ce2dfc43b8961002626343948f8b1a1a24cc49c893129be07e46338b4d1632099c3ac8b95053e10cc36b838b07a248c27c7d3b51f1d42de31594e3249218fc842935ea153173c23681cd1755426e59c8886a10b17e436594529f9f1c8c1bd4fb784361a227becff122f2491a7a5c35706993c8e22e80fd19ae3edc5ca87230a6a1b5c3448b451da70f745854e71950e4fdc67b90e314b139b62298479287138f61cb8fce9c2b40e43af4e1395c629cc8708a5a9bf32bc46908a5a9b0f33dc5444d6f8f163b4a14bc9b707720a5c1c84c7585f231d2685c33107f249248cb8d0a9a9b0eb49d747a787ba4204843463f8c7e12d43d34d17802200c250bc2f719da08246b748e5a49244344728f8102ee285a685d10d1b9534261e88e2c99334be49314c81a6ce100c63d91e680c71e3c031494581b6156a47ec39d128a2172203c5a11899018e203806311fa24a61ae915e80c743cc92493a1080e304459a83d10c561df4a7186d30de6303c6e591d30022428447480631f0224a46cb8861183b2d345ca48fd8c5623f43c048118d623852203cc8124924de49d08c1d080e1dfc8cb93c90da6372c8f4801129be2dfc47b8012880f20443698406990316743158c98988b3f7c77d86ac983b18ac4284c118b4a430a607c3632a0530264dd87232109300e7098aea97d7510c54b45539df604ea007c00f0aa52cd62d0931a942f18fc60749bb88ba089407e909b19d926c63ca873a926b37e44a948d995323a0454245c98b9229aa46ac85f19a51e266c387688e3f52f41c846d187be2a22324c6490c961cea352ca6b0cd32b145408d971471188e5678a751516365c52145fd95e6348452e45c9956e11349b4446f890e19b2228c0691ce1113653582f715010c6e5608ab114ea2974521896b15c9046e08c862b023643cc3c7877d0da617f418d85a70e761a4c34684078de60ff41fd8dcb27be00448e991e929be004c35888f6863704643158851023218ac08d85fd0f1e1df436990f3080e1bcc1fe83fb11d23c8c9ef801123a647a497380130d624842169c36516d9085e10b82cda3f22faa15ac7990d1e1e2210bc35d23e1046608c8627023617f415a821727a6512215ac6270b2215fc90e879924fa1cfc15a9431027e19cc28e846c856b189c90e927d23aa17543cc85911e9611b4a53851d0ce50a5672a86ac842f0464313811b0bfa16442bf921d0aae489c10b846b01e65384a2493ed299230440bb810f245a0bdc1e891a106760e5442e8c7129d2056c9cb42178232189c08d921d23aa17540bb85fd2891046639381190635056ea658a408233056c2d3811902431a345bc41198232085c14a8120855311d46ae8a56852b53c414a82a922a21b440338c4505a50a56a24817727a618a431689d713a60b348dd91a08243048408c8295077a4544154c5f109662cd210bc12127c60462090c1190686056a08cc15b02420ad410b846f07a253c4a6485570b8e4e0c74b85290552046479e8b0d05ee4262154c44d0d6228644ee899b1dfa29ba10bc2b502420f440ad85b10552085c22885c9267a0eb49118a6e8b8f2bac57c8a89238e296c4d28c1d10c111465608acf151629d452183ad1361085e56689a315f228845448a73148211446cb83ab075221745e18a17042d11be2d3804306ce4f74205808d08dd0ad6090815b07ee0fd42e382a90569171e09083f507ee52ac3ca82b593ae18a4a7041198ed625544ac8c05123e))) (q (q (ReplayFast.packedGroup 6 0x86031811b0c56018c010899f13c22af405b86f3096a18fc867878515362bd43be83d10f22122c5778acb073a125429489491286367c4338ae915c21ac4a468c410cf2211c0f793fb0baa10e4183939502aa1eb413f837d106e486205bc021017a18ac1368acb00c62af43be87810dea1ba4a3983fd0802123454d8a87016e2bd205ec0210f1602f454d8af500c61e4455e862b029a244c8ab88e70da651cc0d68acb15d20e745778a1d133e2b84358948d268e1d345a38b4d129231043428f0f03de52720a6c0210f162bd405e8a9b150e0f4c17f814d1bea460c079885d19e905363c880210f1602f457a862b032e51cc54d8a8705fe0f4c0318abd159609f453880b70f0a460c84a92030392217467b8e71147e173c565878b15ea175c32e8c17029a252406088bd1a1d02de0d6839d15de1b4c5708d8f15d22bbc50e89e1133e2b8435880b6832f00843c580bd15362a1c17f83d315ea018c3c88aef0c56022437a87852306217443d889f2326296405a81971fae37d20cbcae9150e2a6c55e8acb04fa33dc5388a3f1ce2320401c804323c22e2455640bd804249246e140218c5602f461080bd0042065c31590930c821df43749350832f18ac0cb826d00c62fb455d8ac9153246c45424197832e18ac924932317da4432010c0bd004209b63158e4b24e64d7c0e981cf0af900860cb826d0a1a18ac03185b1066e424c32080211d76474c9738e250a5231ca286c62b00c61d942d8850d151242bc6748e4b24e603cc84a857d98d62eac2ea858f23a909b637c81970c564924991910c832f18ac69b93790f0212349a8862b00c617cc2be93790f020f440cb80b5091a498c75d80111f02100c68b898d0e520e5c499893d16d231c43dd9355274a3b0420b81f929be0b641ad826c891b17cc867869f2671065e2ff92710ec502f63c8878b017a18fc0cb8a990cc22bc2245c62b0919065e05e8197091619863948933180a125660b85d71625122e05e863f0c561e440cb80b50e5224cc6338c05091629848ff8b0c8917018c31f8a8f011a022c3159197080612d43c891ff152a19ec6df81f90b9a1754546934b1f2e4e1c84241978c7e12d40cb848b0cba508a0cbc0630f16465c5758729127a1eec4988bff12722d344998bc3159a2afc1e890f90f1627944d18a2100c62afc315863f096a138c0458ae32402173405185d7272a19844fd827f1cd2110421c8453218e4b540df8fa8817b018c3c587910c5602f4685915711ce12545648a9915e22aec50c89dd15ce48b41ce87850da64d443968939126224f45a68bff0f761a1c2a08196892b02f424a88e78c56455c6fa811d26bd125631580bd0f16342c0318021092a239c6f58e250e4631ce1828c7297af47e47848bd698e7487c1ce83310e5224cc49c8931127a30145a68bff0f7643c47f89119144e1ac456290831ad231cc5c687c91986207c3e883d7255d38966f587291266301487886b1158a14a44434deb80c61ca44998c0521e2280e3588ab691cf1cb44998c050d4f43c43588adc892b18ac3c5915715d647a43948939169a4c1c369878b0d0e086c97d8920832f4c1c3698401035a14a43b285b1171a1a1c473821b00463c4a010d15706622a3c4bf89c113fa2a745489331152e498c01081ad260e1ca43698933127224c449e8bc3180a247c5a68bff0f76280c87c9119171a2e545928a07116a1252010c72912622ffc49c8b4d13fa27043b283d10f0a1b4c37a9263035a2e3434382bb004102f63c58791221a02f46f58af0817b1e443c5910d0c56018c2d883371bea065c5448a7717ba301460b85d70b9e02f449241978b62018c31587910f16443419b8df501e633a40cb82ff07a633d48c1885c832f018c3c8878b221a16c431583371bea03cc67491bb12fe27f454b8729126624e4498893d18ce30145a68b190f76065c17b83012232289c353833f248e08949768c4123f91a9e1e8833319fe38920cbc62b032e03cc19d83d10d4e3892674ca9d0e520bfc6744df598d62eac2c7846c866f1d94857833714ee1ca44998c0521e21ac45404337a3760cdc17f897f138227f45488fbf152d0cde396893d0f7624c458c893310d20cdc1ce83d31efa37d467a8d1906f20dec0f880ad05590cde8dd872d12622ffc58c8939169a1d944bf89c113fa2a449988a97171a0cdc19c833b246208b4082846111ce3ea219bca9723761cb449c8b4d26622a444988bff13fa27045c6876507a20f741ed88e71e260cdc89fce2d0d0d42be5448aeb159a2afc51089a313ca2a74294872907a60bfc4998939126224f45e18869123e2d3458c8bff0f7643e4857833b045a08ac082810321023ea447387c701424eac89f84c9099627ea886c063249244348f48ebb23f200448e990bb10ee25840138013006e2eac7df92e6a71b178c5924fbf93563efa7e2c1af03023f129c4c50f11dd471e51794e914c1460e31591c69f7f1cb449c8b4d1266301488c9182891718ac2458fbea2331adc88c5183980a289c29487c92522428c2309182a70b4134477538185ca08847e2841ca6f318ac86782d50f0149ce9c48e4a9bd72f7454c9381180a21a46f551bb930e2814547927314f537ae3158a9923762a12320c6411bd51bc637890649b0f361c5205361909615c29afc01129613b465e18c711da2151291ac6d92469) (ReplayFast.packedGroup 6 0xdc0189339004a42ec008819d26ca4b9c81490a118da537c60491d298db31b4978819d004a42ec00892d312421e4c9cc8a0f0a6218547829248a5a71a3c63692f1033a009485d801110ee258401387990b3a1d141b18f8124d30bdc13e50298f3200440ce85a51ce64b9c8e9845d004a42ec63692f107be304461494df1f0208946768b4f211131b60108a0f23a600440ce936525ce117429880250f1a42ec63688d118224fd48508f811e8f335c17b93f898db474c008819d26ca4b9c22e8021141e14c401290bb006208f46048ced214223e44b28ba3910e26347c0419d804a42ec0088961004e249c469843f17461a3c8e9811b29be283c2958c6d033a176c6588dcf0a8a2d8c35d81ef11720c0c5b8888110a233b4308845b08ae22b42de419d98da00444698ba323a61a3ca6f8927087e009485d89211bd24b9c22e945b119a49a40ce8f8098db00444938ba30236283c29588d323a6009485d868f29be31b449087931e8e175c880911511993d1e295801116c60bfc9244c6da5e214ac21f801110ee258401385db1aba32c42a28b630dbe1aec45c88bf117a0c0c5da8b71168e30544a48c2f19da289c30d845718d92e8e3cc8ba31e8e37cc7c04f478022234c49391d3004a42ec17b8f4717ca4b9a5d1c0111746046c4584ba38022537c5d18921220e233481491a78d9e3e02814c02521760bfc00888d3192a249a5d1c011124e14ac46994df087e176c2a288bf168e2e8c69a8f80974722fc45188b916e2004446994df124e10fc01290bb1746474c85082250d0e3c0c369850f05413a3e17b89ba98b714ac4414025a3f23c245bd8f81002200dc43b803112c2009c99190a1004a4d94973879925ba45c447494df11a6082462d92f11d1e441c1a991e907a25252747d1f91e1210241a94c5b80220084969898d141e23342988e8e804b1e64008892726160d748fc8f0916f63e0499190a1019e40a4973811b18b600444938a0f0a56537c8fc8f0916f63e04474802527bd40a6008892720524c8c85091f91e122dec7c092f10022249c8e9811b141e18548d380cf002200dc0188c2708ba4ce696e88e8a34f046c5078011124e175c2ed91a6a5bb169c96e5029a3f23c245bd8f812646428400880210f1a4b4c4c68a0f119a40a41cb89211bd24d14973532386be4c2a983c79725f7180c5cc4c6b87be0bdc63550aba15647a296ec68d20e14abe07281e7029549ce7ca8603054e39da938c5250939368e30a86d51b461da2924d107119948c60878036a45b44347e88ad8a23f447c3b4521f8e460c5a73ec7b5011639f4901c66b0ce6068c0f45201998641441ed82f706020cfc11092eca06f0bdc58c888319a60ce429c8537206d47de5068021144947be6028bc30a5645043a585450526063c26487af0fca47bc069830f110d47be0548886a3af002405392331e9a471627784aaa37f136c2ac51bba0964f1a855c6b12155438e2ce902c98cb250c5da89e6926b0e6c871471fa38a231a05cc953017224d20cec79322020ef43ae8c65271e067438f4f2d9e5a008470d517ba2f62a227fcc5291ff1435e1c8838b039e274a70dce1b11ce2aca753cea721ae475a8cbce8127160cfa8c1c9cb1585454e7668549221b2abc21f8ae28593148c16450cf87be29fa70dc8e71c3542be86b8e80a12b18cc2c8857ea11b1a3c5e050858c6219aa836cdf508da022c08f4f1585ee3c527ebd06723de0e3270ac6031c293f0e8a884472611235661783df11aa255a7cbc879176a21f442f89e71dce5162734ce69023d39c63ca8e709e2b0e5c78a8ccc9f072a646448a969c4b162c7124f5f8b02043c7394ebba79e01b26fac58b1be939c62c58b350e7e30441b1835d1c4b03ac6fa858b1c4a39a604581d508da4b1a712c11f0ab2182c22540eb8ab603ac05c8df59ebe2d9a4a2c5a51289370e8368ada9ad71d743af86cb0c190206040947886271acc6b540819b8611cc05b8ae51b3e2bcc9d18ac115ca11cc05b8853062602042d587952956430c54591f714b90c4e6298ae515821cc457b8473016e0eb457c811b15b614ac1894deb8ebe1b2c6ff4313872a22f46cf85490a8a0c4c2eb8cef1e2d370e6e18473016e2b045728d9f01020ad489e8a5c8103214c45e8a4301024e5a6e1c3ad072e2be48838a9e9b1f353c464885f1e4534de10486b12095345e4298ac129d2033c545831d1a2e29741048ae49a2f169c70e4d0b88ae116c5844cf588421192144c67b0e0639d4144823f25d933a631792dc99031d743ad83bf1bfd31ce63888871ab60c7417e879d0756330a635c3ad1f85308602e92ba97db42340738757204a111c2af4baba2a615225c4c41708320b6ca414b5f95823cb42a44b2f804202c2589c557263e4b5446049138e522bd2473c52b0a522b0a460ce97159d1a7e17e91be8cc31d6c26c867489ff13fc28586728c8302a40c78b20858f0bc416182c7071518fe1128b5f0f6d18ae2958ada8bff1e543ae875b0afb181c812450d82360d8c53a8ac106ba2a2c1b38a43019e2b6c4d88af9075a176c9d7449597e6479490e448d875a0b94597841689170eb41ef8cb5051a253c429885f0f760c547c190e6866f0eb42ed88c084fb0f7c04f826d90be0a320cbc79721b505360d981b1067502f687f870509ce4e0205bcac1290a2b92031d1e11579)) (q (ReplayFast.packedGroup 6 0x14ac01294730e5a24cc11393db1199089e01294730e5a24f43dd8931163224cc638819d25e20084507852b1a96004446b89210cbe0dcc21a8419082e06240da822712da0b8c6b991a726a1089e0ce92f10042283c2958bc30a8a221432f801110ee2584013827d044e330c3e487fb0fa244c471b8423214509f60ce92f10042283c295801110ee258430984ef25ce44c4400827d0f5e10ec474443586e6004446b8921086a06749788021141e14ac01294731a96063c3968933178615144988b1911ae197c008887712c2009c3d3843b044e23a43098c9984fa4b9a21ac395033a4bc413f878b1bfe1d7a113c52b1786151444284350976170489880a703761ffc3fe87a5160e428c11383388f4f352c0c7872d126621dc4b087a710e1235e0ce92f10042283c295802528e6004443b89610e5a24cc5e18c05110a3b342a28a27182e1d2c3a782930992330c3fd8cab2262108c8e2465f833a4bc40108a0f004a51cc008887712c2009c1e888d723d21cb44998bc3180a221432f89270a56176c8a08a271e6a1d2c2a28395075e372c264838d19860f6c1ee81550fa23d3427792328cbf0674978865f25ce47e45fa48d7833a4bc432f92e707a24b0a32fc19d25e2004432f892111ae233462fc78b01df03bc64048d787a247e4784835325f1197e0ce92f10042283c298823d004a51cc008872d1266197c64c8bd70f4f2634443465f833a4bc41e88dcb07b60f740129473033a4bc4396893117fe24cc4428c050042283c298801110ee258401391d3170e1f4432f8395075e0ec41c68cc302aa177c2e084bf0e95197e008802528e606749788021141e1cb44998c0510ee25843a78e5b0bc2177c66186bd27bd067600891f91e12197c0ce479f91ae132c66185e7052226a231fc5310c2a3a24681856a833b004431f819d1e6e004a0cec011004e258443b819d18a61e7c8f4828d0eca08f43d38bd708151e9e3cf91e90c7e474c370819d12622ed4624876d127a1eec58c893310d23014008887712c2009c3d390bb18be233417f839d25660fc420c837b0fb635b47e24c5f833a314c008887712c2009c3cf91e9051a3e044988bb50eda18442228c5f235a53ac4584d6d97fe2c645a280fd0e460c0c18090810ae1317e0ce8931176a35b2468c01129624b9a3d3c79f23d20674629801110ee258401391f91e120d441aa828d1f011e7e8fc8f0900221e7c4928d2300221e9c009819d12622ed462f91d28f4f06744988bb5002235c446886d30f4d35c61ec924891a3067449e87bb12622ed401287650d86234450791ad1adb1db497389d78c224d7a3cfc19d127a1eec4988b19176a24e45a680250eca004443b8961004e0f7c8e9879f26a21b0c3678f8105ee422466987a70da61b7c34188d1141e40dc8d683f1264214e43f548d18f2e17cc05887630e320e5487247a780223604924479f87be00945dc94728cbf0f441ef8353124918fe0128bbb28e50a161c08e0f050a09c2166c5db181509f6008858f1ce507ee292869109450676012872d28e503be5958dea817b09e46ff4025802202f47c08025124236a42ff40258e8e07ec01289d6817b067497381fb25e2004443b803112c2009c8fc80bd0f2a47a407782cd21760bdc635827d018242841b385ab029d03be0fd92f1017a1e548f48011004a004c8fc8f0929be0b9407783df1f3a3cdc3b540ef924a0d4c79b83d10ed63b0c11840bd833a4b9c0fd92f10022009400991f91e1203bca6f80bd124a4c2c79b835f214218fc8e683528c7f24941af801305ca255c4ae88bd0f760d4c1e88231082e24841ca875f1dd2175c65f8926817b03bca6f8011004a004c172819d25ce07ec9788877004e0f7c17b8f370c7e1e7c50785310c2a46b432f8ce312ae25644ae81051192247c3dd80bd0ad51e7e008802501de537c0fd92f100263cdc31f90a10b560f7c08d800f2156234a077c2cd21760c2c0fd92f100220094009803123f23cdc31f90a106ce30442d580ee8c7f0bdc0fd92f107be0674973801110ee258401380fd1b2e09f4431885f1242212c4ab8971162222c4a7888cc83f70674973801100421e3c50781fb0b3a16ac2d38927214218fc4c683371242004449380cf11d20674973853111a610fc8398d710f3d18fe0fd85a711d216ac85080110b3a249c0ce92e70042283c2988f81033a4b9c8fc943d217603f400880250026474c469845d087e335c7e988c71196319c5a686790df62e520fdc78f002207ec468863f1f020d8c39f463f802200c48fc830b0c7e42841b38c1101dd18fe0ce92e70042283c298873f0e760d7434990bb11d2474c07e845d0ae2232c4678b4d10ca2e546b68cd283f706749738021141e14c400891f91e1207ec4928dcb16f623347c08e9127bd07ee00880250026474c0ce92e705ca008450785310f1e21dc4b082250f4e03f40818105214230a47c08ec521120f441ed877f0f021b4c3088dc9210207ec31f4dc99b921a2a762c22510c23054124820927bd1e9e8e9822500220094009819d25ce0b940108a0f0a621e3c43b89610f4e212c2b8856f0c22185c415886110be247c43e87810efa0f44369841d0e0a076c810482b867a0cfc1818301274d1e9e112882b10c6092419e833f03de0c0c1ed87a699c725c430a8ec498db14c430a8ce2833b16449ae40258022) (q (ReplayFast.packedGroup 6 0xc45dc876d26a20a844eb92e7235a22c4058802708ba0522013c27d004a0044a3992f10e6224c45da8bb90eda0a844eb92e7235a22c40589351006e00c4013814991d210d43aa402784fa4bc401294730292537c3988931176a1dac3708c490022009c43b876d1772275c973861f0f96203c8d688b10fa2184449c88a318a600c44b091f90f52428424f892717d217bca40859f0b9a3e0495784b3051a05e4490449f8e6224f43dd8939114624cc5e190f92012078c66182df08390a86012947304fa4bc43988931176a1db430888d1002221fc493802528e60524a6f827d25e21cc44988bb50ed61e9c34187230ad21b843698bb926a231243b68939114600dc43b803112c2009c8d6861f25aa22c458387cb015e02c444487ed1daa041c3d488e90a4a127c150842d0f2e27ec40291e90bc612b243fc02528e60524a6f827d25e21cc44988bb50ed61e9c3418723002215a449286e10eda18445dc935118922ffc49c88a3006e21dc018802726c64b9c8d6861f0ae222c43e580af01621fb4083843511d21ea601d948a8f4f0094a39827d25e200442b489250e6224c45da876d0c222ee49a88939169a00dc01886890f4e249c9b192e7235a117445888e9016210d23d3c02528e60524a6f827d25e21cc449c8b4d0d1200444988bb50ed61b845dc935118921db449e87bb12662f0c01b88770062258401387a725ce43e48d6845d08c2187c45888e90c822c1c05885251f02127c367842d23d227ec085938c8f4f0094a39827d25e21cc44988bb513ae1db22b4c02528e60524a6f827d25e21cc44988b19176a24e45a68011006e21dc4b0802723f208941ef919f067e439c1818c2f0cbe1dac34486110ad206fc37092e7160e160c3d084570b1e23a232fcc970dbe13cc345464185f60bf43d28ed5298234aa21ac59b20e109f68fc8021141e0094a3980110e5e24cc13e853125ce14ac5fa892684fb0094a398b8f0022234c0108a0f0cbe47a44438c0518ce1d940a494df12c2009c60a8b4d086a19f462086411b9609f449385db1ea5190611287b706060c045e5868909ea108448886e4886b004401288d30042283c32f91e9110e26347c08c670292537c7c38c05178621dc4b0802703f207f4320892704fa0cc417f87b7119a1b4c21a8d65072a0ee48a8874d05e21abc7c48b7e84fb372c13e46418bb63b34a578545087219dc32087508cbf00445d192650acf1e2c73b857d0eb910d613e8dcb066205240128435072a159c1d681f91aca3e022b3c14929be089401294730e5a24e460a824905ca1e449a844358292537c012947304fa372c396893d0f7624c45ff8933180a0084507801110ee258401391f918161d342ef85e117ea1e449738013170e10d435c8ec10db2413c661427d804a51cc396893d0f7624c45ff89330042283c0a494df002221dc4b0802723f23c24466827d124a2fd49738531170e159c2ef85e1073a197c7b783d12632105c20c810b06ae0b6c66190a103be1f4232fc0111745159e008802528e61cb44998c051e6909f600888cd004a51cc396814929be47e42b3827c886b089460f414982924f7a13ecbf525cd067662c8950829306749788021141e47e40088149124e09f48f4802528e61cb44998c05086a2fd4973853112c2396c1d7865f1a3221dc3a585df0f92205c87888cd1b96319c11e84ef9256221a21ac65f004a51cc13e91e90e5a06749788021141e34640088435127a1eec4988b1912722d34499823d10ee258401386bb13e61ac43e48cc3164a20f48e984ef073a1d244668dcb0f4e0c0498e47a7921a205c442820d1dca2ebc44383030f3a108421186890d0a16f411684f70dc913be20b82e70a820acc3434435927a1eec4998c7110ee2584013898d135e36c41d68d190bbe0c543e482031dca221a13ec0110292249c0ce92f11f2a06749788011086a2634012947304fa004c394893d0f7624c45ff893318e20524493865f0042283c43b896123f20e5418b841708320c5406082dd040613bc8508fb50252077c5fa92e70a6215c484091d289df076c0088149124e00c48fc859f029510d621a8f81033a4aac978443580220524301892684fb00440a489270c06067443f92f08293067497880110042283c0a485db12421e2c2eb827d24b63e0213ec02528e609f4396893d0f7624c458c893318e22f0c0ce92f10042283c0a485dd0bb214ac32f823d002221dc4b08027131a422466989af0f92205c21a83190a9207ac1078e2b087e040c64c88e8886b06749788021141e05242ee801112c221dc2ec865f004a51cc13e872d126631c449e87bb131a26bc592880b12622c6466985db12421e2c2eb80cf132a311a13ec19d25e20084507852b004a51cc11e801104f905260ce92f10042283c295802528e608f4008814904fb24945eb898d160105260088149119a0bfc13e4149804a51cc0a4819d25e20084507852b047a00444b0802706e609f44c683030602352c396893312762f0c44287f70a8a16fc2de88d30306108c21f90a30f521e743ff87e50f7e0594069804103be06dc09b427d804a51cc0ce92f10042283c113c52b160105260ce92f10042283c295802528e6197c11e8011006247e411389251b9623345eb898d072e2da46a5872d2142030449e835b0f764aa40a44227802206749788021141e) (ReplayFast.packedGroup 6 0x6a45a08317148906a652f8a81127e291a0ccc7930eb61d740d4873b0c0e01b414f865b0e4100c61de916f072202ec0cc80308347135c03481a324514aa644381f30d11127e24f8a32a007185462a473d89ca400a399c73f0e661cf2952c7951cbd47ae1ca86089cbf17fc72f82a70c1137868f590931bc20042932c591194949262eb85bea4772b0436a86cf1575038e071923aa47f37fc73b523b86ae0ca28fcc63523f1437e37c90df0de2004431b92e4a4030d9496851f98c6e00428f4d3611091474e2ce8b7881af04dc09c80a501ad469e37586ed0021046633e8b47127214ec6e7872f15ee046456d85db04ee2be28bbc0650632262418e82fd07564272639c20918ce31c4619867d00ca0c6426484390e4631ca13bc79529550246396893318e22f0c06786b522ee25e4048872304ed45de06789890cee1a7c18e819321393fce7f9874aa2031b5ca6e87008bfb1be42fe8a5d09d623ba33fc6b112ae25546cf885f119230145a28c8d12d2289c88c94d706020c0c592909d160e480433f4e7f947a2a1456480fd16fd387e3b58d8b12aa176c6028ad50f4f387c568475581161e9a39bc9cb20b229fa0d3c7a1086e2c920bdc2ff20f63a02091c17b011a09ec8d0838b07ea0b547fe8737065a0ca40918215034e162c0358e7f023612da091c08d0b0208540d3812300d612dc73f4737a34209ec1c583f51ffa0fec04480bb033203b40a4862716cd05ee39b8327065252f41c58391039e05ec008473786b24404a5e832d01064fb405d838d0e6e00440eb8755010d1cde0458737081544061c583912022073c7fe80110e6f190c8f587370afd05ee05d819901da05ec2c5863927c649b2327c64f185d42ee6208c7f218126a61d689a8a15f4544190855909b6156a6a2c3f51a89039607281a90ab142ae95087930c16440200fc693003d22b621c8441003a353c2958c830daa322442394d10ed207cc4aa88851e9a16f405984ed115942860f985d90bba0a243e4909d103e19f4976830d21410a2692e86b5051142860f992ed05ee35a411747338e66425692d857d0c1141c6812860724b5413e10d80f316f5380e51881791c062a3265dc52b087e08f437c878f0f2a2be446089a3144227945208aeb0daa41c44ab8d9f1a9e211c33c867d11c207bc35a86b308ae413c2ee831319764bb2827c43f2052413c91350718ed21dac30883df1db22d4a827cd9f117a19f42a581f9018244a281bcaab155e2a9c23a8aa8a053367c45e884716de4086188854aa0230e441c581cf0815402636a8fd89feb319c5e192b49fa70ff41fd80109f33191400849c39386020a7c4c2d507fa3e0637980109edf0bdc44140df81be020a5a4cb4901053d4e99286889e6f1db41e88035806a04341a64f3595da2a2c52e942b153d3c262a792529d8b14ac7668545143e0334062917687d71b841f5876a82d305a43564ec38f2248fa755d43315e93a4e0e3866c9ce703a430285589cbf37fc92d4e378e962be26efd0ad13252d2e2ed8ac2810f075c6ef40858a622d2a041c083010e021400848fd91fa42ba6f5c5db262937962ed8ac084ef064c13b4dcb9582176c56d4dc9a01e16126d4c61515b1366652f8a451ae308945d84d6d960e44cc5924d23898623ba681ca97150633dc51d4c9995ea1e2457b4c4795ce2a148858a56985b2a4417f8a7c984b0d5c76741fb8b52010c0fd4c1fa02241225ebc0e7177f167c8064ba38a5648225bfd1ad171625c25a5c615185a46b2507c203000e262418a818f1d55275e44089428ad34c3432286430ad1263630a8e5e92c300ac0168f2f1379249e3b482bf0ed92496612801092430824301900d0aaa03042168bbe922314ac94c40b181621cfa474ca8b1fb229f2469c9ed13e228743a18a00919b23343ca8609072a03bc6f28cb310ae2f4c4278855168e033c46948d78b2226c2469c53b11ae046c46948d7887e36ec2eb8e9291a7316c55248cd8f2a169c98d812706160da439f48a788020042304c75f0c123942135c30b072e0c5446992ef1c9d03c67fa8a5081631e545cc86c30c0e37fc2f9875d053e0a6446886ed0dd6004445380b104d61b3c4668a750f2a03bc5308b990be629a43018a650d86181c304875d1bfe0a7c14c88d114da1bac37685d726b21ce4346868f14d6298c078903d0c2a2cea078c011247636640f294a7038e03c49b748a78be6180c70d85910c66425413581c71b3102c63ca86c31732181c2f9875d1bfe0a7c14c88d10c061b3c07780b124160be41af835d151e28bc524826b26b21a344538a9481631e543618b990c0e17cc3ae8dff053e0a64468826b26b21ce405848d3a6d22ada058c7950d862e6430385f30eba37fc14f829911a21bac376826b00220e5405880c118260c5a058c0b11f3236640f294a7038e4dba135c7950e1a09aa468c6ad0e3a147425b48cd8f2a22c65cc8dff0d861d7414c85f30dd2437c43fce770d5a181c25b4877958a2d2c54a41798f2a05e23d3c08d08151d562bf859508d9127e21f8a30886b0d6419442a1811a09f625b86ac834f0a9410a4179877a1d7c7288067034e3cca0a4c17b2342102c1c640b1810e0214041802480630ef40184037a7ba102a018d2a522b9009ea5e83268023474c00891f91e1215a44928d2300220094a39827d25e21cc44988bb5006e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14aca16874f0c3625248ad8d2a9f873f0c84548239336277450c8ea514ae04345428af3281e2b7c7d08a6f15ce3574370822510462b2485c8ad52902046a85cd1ad234a255c180830310be353c19f932f0d113e8617b8fa0821b0d7c0868012a16316fc2de818308462c8224bd0b115e6125c1af8b6c892f42c457982d3092d42c67528a99073a049c8588a990f4629bc1b285ad194242e456a8afd95fa046a85ccea515321e8c53790b915920d9430a92130bb62aec86fc0e712a542e67528a990f4629bc1b2839d024e42c408a9158a1632a641ec8a5715ce28644ee8a8528fa0bfc1128d5710ba217c36f86e110d221f41bd8fc508313a9657890ab0f2a1d0c75280ef092d42ae3ca85ad185130d61e88c34821b04348ac503d9ad60efc595860d0eb51b8e03a80770dc53e861048e609ec30bdc104888329d93cae17b82091e5536561d682f71b293c9e1b285990f66198c6c64e61851a0eb47304ee9996a31ac2eb8f609d6b0f7c75a4e8f8bde16743138cdd17823e82712c3df14e9364e6c98b0c9b8f22f42a44d41834a0a8c19183c69a7f0ff40084cf9a0de1962654ca4514ea3cf46ae4c9585ee122a5b0cb0f1a6e25222a7c0cf0a9d275e4eb85be9377290455f89bb155d2cce6a08aea8347068c26bc1c909ad056e0ad8a428fe33cec2ee8b330fe1285e35c83af217126ee5398a5b12d62b8a0d1c4d7034607a2491c46d09f6022c90147938e76452c39f46f38c8648f20ccc6f302f31bd400841199dd202c60bc8793124602c42c88c768163441c3c9817912463ca408c80b103321a3434792b50b1632a40754923a20e4b9c0bc8119016233e40cc868f0f2640f455a8ab9256a2acc86f923b25322b02384c2f910911b3622e8db3197105e605881990d1a1a3c0248179137642ac491896525a226ec0cc868f0d1a01240bc892312ca325430890ab0d9a02c467c879326161c245ca86d31b8e4b9430a8a168e1326ec0cc868f0d1a01240bc892312ca42ac67c88f918e234fc4dd81990d1e1a3402481791246259464a8611215602c43c9861525ca2d8430187090eb526ee366817902320664346868f0f262adc5508a4d14f626ec5598de91abe2b0453292ef26f926ee22e945b220e2a3a366c11903322ae434681790d1e012449189650d9a42c2491d31902f11b3608c8199157205e467c868d0d1e01244b2893f192905e60bc8793124604643668ab882f3248c3c986cd124605e408c80b103321a343478aa1149a29ec5198a8f28be0bfc4dd817b156637a492c4923823202c40cc868d0d1e3a3c71290ab1542293455c8a7b14662994727945f00760bdc4914e25823233e40cc868d1e4e2ae47128c95127e42c699c8aec9e4f482c747811901620664346868f21622a845268a331c9e517c79350b19d1e02c40cc868f2162291c53b8e9114bd42c60cc868d1c4a482c058868f2322292c5278a2908ba42c28c8c1990d1a389490580b1044a46445518a3101fa41ec19e519183321a34712920b232228ac4dd8a66a3233a3c90580b1041246447488a2ea3230894793c03b12453a3e08c81990d1a1a3c5358a53154e2b7455b8a81147238947478ac48de33c9c514411982321bc436793388de304640cc87930de24d148c88b59114d4d1608c87930de247e299cccc119294c8e5ca8ad2a5e30f4c0bd52e783321a34058868f25cd04660cc868f0d1a0464058910725cf1b3c96841198d9e0462450c5d724b5046697893230a7602c467c81990d1a1a3c3c992e7114229d45728a5d063602dc1048118a5cf2b445288a6912d652ac51b48a1a20e066499180b10d1a1a3c3c992d30c2a52ac450853b1972231c63892e714d62a5417c826aa64702c467c81990d1e325450b92f1220e4b9430a92d2942f2b445288a7f15a62b6c53482f7044a4bbc87340b199f2285c3c980b11c354c76569852b15714c6e568852b156d4c36519852b146d285e50b930d0b161e4c0cc868d1d6631dc07590ab195332a46fd844aa61b1e4c366859d0e4633e40cc868f261a14c45688a51124229a2986c723158a293c4908a66942f42ac67c81990d1a1a3c0248793261a169498c930b12ca14c464a8ad114a229a453f8ad30ac6285a98cc5a503321e4c6af873f192a18445b3857b027a15642ad860b205d4c363c981990d1a1a3c8558cf926024c2c3668e24a6172b145518a7d149e2b1c548942b25de1b3453353018e4614c45528a51146e29fc4dd8ad2a5f729f42988a7ea5f32b3c2988adaa4b349645604c95992a4bc63c980b18b2202c2977c861169a305442e8c67044a33b4104901d08ee19f264acc95207b1e4c97d4d3f94d203c45494c95a20e33e470d81990d1a1a3c3c98d3f192a2a3c5488a8d25ce2a5a64ace1b256a4b4470d8d3f192a4b9c81e4c95a416325453652e7a6022cea69fca95158a2a9c56e94751a7e32e264acc9514a94b9653a8ae5153e3a4452e52d3958a2a445338e91149d4b465538a63151a3a4452552b5956e2a3c5268e9114c942ae3c990ab195121de56288770a622b42959cadb15a22a945288a3715262ad453f945515a54abe534852b14c906663618198a5570f6454940bf817e020a8e3ca77238e2a3a914ca8d19622a3a08bca9f05f229d2019c117006518ae3158ac09e9f0d8c194493f958e1854569465b9e9e2b420d4d20b17d6) (ReplayFast.packedGroup 6 0x42ac54e4cd1a8c61a343cc87448c8b191466885a72299334608d8a93151e334454e85db0c8a2a544fe89c10b4e1e3c39d89810d262a648ff8e6725fa292467082e51292253c530844108723b746cf885f0f760b4c1ac83d10cf629dc91790ff20f20c0c4ce4cd1951e046c5498a950a5619143c385a726c21cec3048a770d260e545248f6120e22982322c11b15262a3c54a8a8d0c8a431454e878719a228bc8e385d70eb64d8487588cd14c1471e3c38a8f087e14ac65885450d5e230c3ae8859072a4d842ff91c6a18b2a3c2958a9523fe176c9144cd18c8a1e3c32c4645952a046c5498a8f01622a742ed878d151a10fc2958cb10a8a1abc45c8bff1102214437486110efe16f493a84a726fe19125b6c615167633442ed86d526ba2a723a1c5a50e81149e54b82b51532149c54f86d516da2a7413b8795281a43143a189571a9e23925b6c2b528c5149e1b38b6c89fb149c04584fd282d2d4617b83df16a14bf61858a9715322a74a3183ad161e2d844a48a4910a64bf4349878f0b4e1d143a18b3506ba471a97eca97153a47fc54c8b0f1292367c33c842d28c60c2c4bf89fd151a36fc547878f0b3a457c32c835d145e03ac53b8d8f152137be10193651ab521fe3488dee85331824010923f05324bf443f539ba3b218243ad81a516294e66318857a9b0b4e746c24c4f8daa313a9cac4f705661f42931c513090945ce35a82071e2d403e8db9351046a403a6d3c52b0b7e16f48eb816500ee12aa478ca8f0bb614ac4a488bd11921514216843f151a23c493e91731b4e2a42478c68d24fa169c54888f10c2a2a7a322c6430c8a498a9c7c5e5271b03346a553878e5a24cc60285e3297e27ea9c0ca930c22528a9bcd1331b722c9a702c3e31c094dd636e94c2a6df24943c0536b88021bbc93151ef978647bc766431985fa032418c53658e463bc29b0c78b26bf24948499265a3f21e0219bd265152202c454e833100422a4c47889810b3a16ac5468a8f145e0cdc9fa8a4918122a5a19bca6124160cda9aec0b115314d6633d86790406069a9aac615242513ee29384fb0c5e15ea9a8c5931db14d1e3c3877ea18f534486350b1803242c2144c05905113e5e1988f969da714cc76953458eca50b23f8c0cd0fe13e7e3b2947e9e7f158479f490580422412284c2ff1f3d065e301819681c30084284408381c2020a0b5c16b010505c60b8808281b7036c041417782ee020a05dc0bb0105028e0518082a6732bc452d8375155d4cbe5198a372282290298cc46b0b2e160a985c1db0cd94b9e57c89a50da21daa94cc9a50c6238b291ec52b0bb210ec678523b8c2e041478952019b1e25228dfc76918aa4dd28d1c01314791b463688af8a323389452f50019336277450c8af115e6004c5378a3d150a4a0c8008aba8ad315a49cd8024a2970304079814ea0c732e45524fc38bae157a79fd06327ca15bc65c80fd14612496849840112493cde5648a7d159a2b1c79f8a909e4f1e3c76e83fd07f6249276ec78f0f021dfc37ac6f523f139fe30a929e9c97169c28c84a4983330645794dd395e22be45668aeb15b231b45574d55a62e2ae2674caeb294235545994c199cfe2b525f9caf9134a2eea57eca9f1582290c53a80cf2345208e294869c8f3f178c1d6893d0f7624cc6388c5329fe1f446c188090f3e078a32ac58f19d114f62e184bd0955043e3a5853d0cf104369408930802716ac0098795021a1952009c82302362b5455d8af10bb614ac0868aab15ce049c50c89dd1336004c5648afd021e117429588c711f21bdc5c38571172a1a2430b80af066a0af46e94afd90462aec0868aab02362b5457885db0a562d8c56f401380261e3c318857b23ca2fca087cbc323de151a009caf31046046c56a8abb15e2176c7258a6f06ca2bf4009942d072a0ca406cc0d90105004e0868aab10462aec08d8ad518322b9c5798ea5159218442bf810f00252bf6573810d1556208c55d811b15aa2bcc60c8ea51592392c5378af115fa2b9c0868aab10462aec08d8ad515e63a945648c250bb6484c54c83f7280a18bc76c4ea58c2a10a48d64c199c9629bc1b28af310462aec08d8ad50a5604345558ae707a2503c60c80f3022a2b2422e86150aea2e2c79b4e4b95e6208c08d8ad515762bc42ed852b021a28644ee899b196a25244648efd150a0d7c72583d1069a3b3c0798ac90c2a4daa725c99b14322bc44ee8af310462aec08d8ad50a56176c65a8efd150a250c5da8f590eda2b2457ec6111db1259633786750c6a149a48bc04912ca3c9c6af4823922e208a4a2c0e7270d245e08685a50026112c06d91be90472514009471385ee3b7224bc225203905262958aba821b41bc7528a57021a2a140a4802115aa208c1e88adf092e175c2ed8abb0f1e4c447258a6f15920eb42988f60892f295c5738adf1d4a0434542882307b60f741e8814900422b5424b82251b2a29bc1b287131576245c8a0839528020c9a48bc765143227744a48d4f0d0e1a2427a891690473a9452b8ae7021a2a14112882314de0eb4844885d18e235cc1048ade90470b4c0a4471386ca437a136c26d21110526086940f1d4a1d1c5798a5715ce2a141128497143227744cd8adf1aba1b7c3708fa114de0d944118afd15aa42e474b8fc30e26452c1ca8329064e480406c94bd02920224808514b8bb6)) (q (ReplayFast.packedGroup 6 0x1e3c2c8859d0b56169c3b28f2d238e481409582ff1e7e184476e83d110ba227c47c933b171a12044c18aa1154a28c430b80fd1b2e21248f4834114c62f4c2308e03161603148a944819a2a2e52095ca7b14f228b421f845d0ae2228444f88f908fa12045ca812b0df641fa450c43f18ce2f0c4438dbf262a482c4508a88a40b16742d388c71196319c4518b4d23be29ec53c91ef887e11745ca847d0df619e28efc8c71e4e0bac3b285910b3a3cb49ed51c7950a471c17f93f8a38f4fcc5644ec58bb63b128e1ca37019e2ad2249c78f0926499283bca6f07fe41dc52f515f8b4e1a4c6524e7d872a404269fcd3f0f0126b63cc859d0e891c86093836706ca291c6ea89ac84bf1a3429285a70e421d1412f8e7ca29b14c430b80fb0add448e2ed91ee9b2b46546ca50eb808616a406c9491029d43163179302a15718cc8ef509f8e921512845c689057a1a12838c3e329b1415e1ab908a9f3b470c3a7478d933a092a2b4c78d09261bcc2b44bdf97be15141808303117e1e7445189749f3301a429184db20913d962c5835f06b203aa7adc13b29753b9e3218f989d63499c86d4e498bc23922731c5311601304e17b8c1329d1390e3c88df123f21df26cac2e708392ede3968bb71fb135e63008de29993187c66441ff992e1b7c0ff4cd180b2132c26193591dfe3d9261bc43f175e32f4104820b04063bac3df8cc3099613142a68485019e00f2603c729180e288a610c59315fd2f1e17b83f096db1b7c5d44b5185ee0ed47218c0a96630f7c1464b218c360f8c3b649c198ce30144438c41061a1d32139c3ad228107de13981f69253343c2a28b31213d24962d589b091ef499c2af48f580d2135482448f1872a106a472cd7911e9233e30e8c368a9f1e644c04527924a3b7219bc6d516a10bae2a782eb11e224a447882eb14ee149c3c6868f066d149e175878f11e2153c54a85271ce2162c97e873f06c62982293c54f05d623c459a8a8d14ee149c5178a9700422a4c548938b0a6211742b888cb119e2d3443288e50da61dfc1e88b4522be0d8c90548f191e228bc175878f1492153c54b8921152223dc95e89c1151a47e460487810efa4dac53b48f78a9e0bac47881190f1e167454a92fd11ee31dc53049c1a57a398c5468c0914ed24863c7863117ea479496348f7952e292453b82250a9e0bac4788119153a1674652878f12fe2a6434c91ff08e648bc47b8edd0dae0f448cb885d10c2301448f938491e3153c175878f0b3a2a5452482d31d662984905920514ee23c44908a9c91e3509c6ca8bbd0bae3d6a322cd6b1842496a290cc6721a613e429045ad88ba14c444f88c70ae22e1c07d948a8a43319c6388f871bda3ed4590448787a23b72175c48714ee0bac54885ad01622a7454f854f12fe27f44e0859d0f32148434782b50e8a28bc1b1926914c114862d687990a9e16742438a7705d602c454e8a97153e292411286450d1a14843a28ea712ae3e7442f8a6106ca465a322ca970a9e16742438a7705d62a4454f8a8d08ba33b447f884b19be2a4c2e2d02d297617bc9e645218b5a1e642a7848705d62a4454f8ea713ce46b49c044878a9e16741758a91153e16b454b854f0f3202c454e8a9512fe27f44e08c771d6645c439d8a61240a28bc524868d1baa53e454686bb1f4e25244ab828d196a276c70283e1160e2c942f0894715250bae2d680b1153a2a5c54f854f152a25fc4fe89c10b160bac54984870f3249f463b8eb322e22a345309205145e29247d38dd529f225244ab828d0d7632d47b883e307c24ac2243c5ad0a42121c52445218d1e2f92243ca770a9e2a5c11284870c224b1c5b3845301e61a2448088651d4e0cfa243ca9714ee08942a7858b153e121c079858108a61a245a6895913cd121e54b8a77044a2a7c75385c485d7153c2d68a9f152e0bac53b8487149208942c58ea70a421a2422992c70b02184407985c59d42279a290c901169a21944ac833f1dce279a243c68f1d1d0bae2a7858b0b5a0bac34792be85d7153c9f18a61152a29242c585ad01622a749ec93d716ce18e431e924b08da469c6ea85210d5e171434691231bc6121c06f871b05d601b22d6ca9f152e518c54e8a9715321b542a78119152e09dc293946e8a9f23c453b85ad0236191454f8a9715262a3c54a854f151a2db45488591178e518c54e879513622f9e39f835d0d312f1e21f852b01621e6454e8c770bb650a453090291291153e517852b0b4e2f1c0588799153a31dc2ed94290a9e29825e3c5a7153e28bc54a8a9928c61b5454e8e1d0f2a0714524920514c2415c30480cf0d5e0e543ad831d0bae2f1a478ca9702362a4c3228a9f0b5a2a5454783310a5625fc4fe89c119a202c454e85db11e21d2c51394d70d761f24592915b12ae3dc44f3940d0c362f9a668c331145e2a7c547852b152a25fc4fe89c115321b54a06944512ae25544ac895d1b3e22f46a788472312247c3dd8c831c5242842a38545019a0a2484e45ad8236191454f8a8f152614ac2d6859919a22a5c4bf89fd1382149c5249445153202c43cc8a9d18523bf45304cd18b5a16643228a9714ee09dc54e94630f323ac22d6c645153e2a5c08d8a8f15262a545488b6d151a16b453b835f1c62518c13b8a9c8b5b2a5c54a8a8f02362a4c3228a9f16da2a342d686150a56193c530836519a2) (ReplayFast.packedGroup 6 0x29b40bc81a385ee068a0d4cae5132229ac571844d03470f7c7dc8b0c82f3489ca6485c70d624e0c529833715b904ae5368ca914bd032e36c85d080bb017437a80cb00ba04ac3c7878105aa21447c0808b09ad032e02e86f5019504fe53f85db14f5032e02e8edd05aa0f4409f81a302561e3c3b28ca50e7e457c0658b451e4e149c304840306d20e540e492cf0ce6180c24c8f2d0296030490588871106217442781a881973c9c3c7812b22be260402e8edd05aa068c36982db05d6149c20181c90ce6143c0bc80cb179e004ca13881082f32a24575945714b504fe02e817900ba04ac3c7808b0a3213fc901813f0e7d05e60bc81d31db9068e3c78631092901763c78de705b6095c3c7812b00ba31dc14c8a89004229f41698a2d034629e439f8363148e00ec97d89bd12f632942e482eb0d322a0c3be86f908ba184469e856b1b6a0c1c18288c71196319c45190d319f6120c3d084eb064b22d428b42998f1e397c02e4257834601743c7812b0e7e0d8c6528c7705a6172416d802104ae0bac010869915a62b1c51d853119823c1212bc2eb05fe1a6405883d31806095c1ce83d305fe089483c911510ba21849808c6710d230545618aa31412273451a90d306f614dc29c803b02ba1e320d1cedd0f1e1724095805d18ee329439f836313020b4c0d182db01960a6472f8a888533017416d878f0b920bac17f812b18ee329439f836313020b4c0d180cb0efa0f443088021053241e4431884b1cbe2b345208d9d15b10a663c7812b0e7e0d8c169802104af29445148a4f0a6246aa0d1c78f0b9248ba065c02105d6121c3a38f370196450c56a8a8514ae340c57340cb873a25244a7885f0f7651f420b82e5148e1204514405d8f1e032c02e8de7158d0176065805d06822a0c0108ad3025632943c785c905d614c412b868f19f2068c51d86111e09095e01080cb15a614c41a08a830f1e17241758a6d072e0b6c7b08a54819701743c7812b194a0d042e482eb0196297c53182570d1e2914a2d845308ba4e64533425780ba0d0452f802114d21e3c2e482eb0256196451581a30c2218c453385311e09032e16d805d0f1e04ac65283410cc21724175802105321a3c67c81a30c2218c41928e1b02324bec2488ac3159228d45518a09139a2b3429b83970d622c3c4a48f771b26367c065820321a6095a248c53115b228344c78ad5154a28dc9008b0e864b0bac8e3832514f24a5c53e432587a60c9455191ab14610c96192845b08ba115c504898b108e221c978886b10ba18ea192c3d3072e34f451a8a091316221c6098bd510ba40cc08c8acc83471e0c9b381a285330b6c02e878f025632941a086610b92008434c83251bd20a62192c0210f1e17241758491025614c419286310af646342364491954a29fc52892ef28550c965518fe514fa4bbc52742998d3202c460182eb25a6211c422888711064b444358b47182a2d3442e884f08ba0c945cb90d30e1653440788b73139e422c101820b07a60dac7c6815d1d5a2c942198e99085501763c7812b0e7e457c1a0885b268e0da43be863107a2329433085c905d60b6c3b2860905320e543578b1500ba05fc0f381a50cea124424c855f02963cb495a80f301461ee44908a6d1e562a0a490cddb222a297a3dcca45148e27c44da833b0f72172a42dd15f02563294346878f0e7e0d0433085c905d60b6c0108edd0efa18c48fc8369002624bc42d8a51149e3e3c298892090b71e3c2e482eb10b61e3c3be86310b920bac01086b115b22bac5668a891a0714c488a492f94e6291435890769243220c47589430cf62c3c9d8477f9d22295a330c78f0b920d0490545c98efe1df41fd91f889271df483291f885b71e3c29385c905b6124c72186ef23d90b6e88d82eb125e17240588ae3267a29ac540844d00422b444c989d502561e3c65287930d1e049c56e8a5328ea217442f8c7110d23b5c43e91c9166e52247c681ed02ba05840b187a10f4a202c41981e304e20b6c20a4145828a19822e4cf2705d62a0456e892f14d60e5c6818ae3124211343c78883222a213c5298cf9125e04642e44d03925e4cf4793911b15be3c9c175892f14d62a04226899314222b744908bd59efa05ec4438847110608b4115887b10d625244278ccd06f22c3418b818904e21adc920492180422b4498d853112422b12497cf27168a2b8c0958bd515be1e3c39f836314a631dc54082eb073a24bc56e4bd58f1e04ac39f836314a631dc54082d31472260456e8aa7181237a45624b458f1e397a240c2ff168904ae79382eb0eca16442ce8f2d0b4e16ac0958aa3156628d42408a67019e329c2ffc43f17aa1c22240c59102563c9c1a08c2d0b3a2acc0108ac30b4e2a8c3b28f2d09022b342ff8ca70d5e4112240cc2d0bb62d8c65343418f1e149a095c78f0a4e164479382eb0eca167479685a70b5604ac5538add15024a8c51c412b8b223c9c17587650b3a3cb42d385ab004204ac0588481178622841a08a7b14fe2a2421f8dea868316442ce85ab0b4e04ac3b28f2d23be0d02450d3db14f112063b28f2d118e0d0642886111e7d04ae2c88f270b3a169c2d5878f004204ac5548ab9147610fc1a0885d1a050d0655c8bc3262a306c2eb8d5524b629b2095c0210b2216ac2d3859d0eca3cb479382eb238e1e3c902812b05fe221c79382eb0042))) (q (q (ReplayFast.packedGroup 6 0x2042c8800f05d61d1c37c8afd02ae068a0eec59d002a0bac00786f90e8e11240d18a7502af1a646504015802a1d1c00786f90d32055ca5d825725f2121c2ce800f1942245ca284015801e1d1c00a81579582046c16940158df21ac43a3859d002a09e493385590106121a00ac00f04ae2b3c2168ab1188a1b4c9078aec801f003c3cc8af315ca1e5457c86b114ba11cc4d38015168e319c4a5891b0bfa4e1200acaed001e1e643ca844914ea27a44d38a2514ba11cc5728af915e6005435885a718823e1c33c81f9085a055c3a68395064e1cd41b291391c961284091847082af297457982e515f21ac45768a25134e27a44a5894f123e1eec5a287070bfa1b642608515116622d43e88b2503ba0ec420f401585ca1ac4175839d21e24baca4689491296250c36b8d9f123e219c6208f870cf21c1c0fe84c10a2a22cc45a882f0fa22c9413883d702ae0df2007c0150d1a003c53a90950b4e1dfa601c60120911dfe57c8a5d15da31dc545822515ca2bcc85d81f926824b2c39f8a430cbe046c56082e515f21ac451289e915b618ac2ed8e3719c248244a4894f088210e41818d9f0f76414c4cc465fa15e0d06041832c801f005434685a706161124007815305d61dfc32f83408eff0054346844902a6169c007830b04ee0464601465f8a9e017453a805d15ca297422487950c0640f49cd82eb25f23a420a4c54f05d601740a483410b4e31d432f414995aa2b7c53781490efd31d636a91eb07b236043d1895d148a1eec76043418682300e31592e48f13176c30a878897cf054c5f3400f801e046a5f3c34105d52f561c583f717570fd400843418f460d025a4c08d0112191a5a2cd2115e52cce07d80f716111c7e38f8fa8939f036405f499186be1d0a497c08306512486892855a91eb033c83f485b980a4502428ce05171625a2415c12925ed20461f181df25ed05162ce87950e7e180c70a8d6b0232157c0a292a08f73319c5e18bab0cf9070e07d81c28f1f062476f478d8b3a3d6c3a0477d934a2baa390c9d9142a265c54193c11f4119865a481771a8a174c84b801124aa370232fcae71c3a29541728795038a29b456e82090c1203bc1ca82eb282231d221ac0c1072a10d2326c4390cf918ee7c98fd68ba3184c30b8d2a8a4f40246a88c828a331b6c30c8c6e89ff2df418e44d78d6a19ea248c72d150d04ae52f8a45025629c453684d714e613fc53a919109223cf458e9107241513fe26b8a73148a04ac5388a5f14da1cbc4988b192856317c53044d7948a04ac5388a6d14be089451589f512ee26e43958933127224c449e8b4d176a2c643dd84d714d2008453a91910cbe531c68c810b067e03e46b68a6a89af24c45ff8b1914e208944fa897709ae299c07e85312256453441544d792622ed426b86110c6230bc53a44d792722d344988b1909ae03cc112868908a6161226bc225067e0f4471286311c5a1eda24cd1f91a7d04ae5228a5f14da0da4515812b14c630245338591093104ae536836914be29140958a670b2a13fa095ca6d148a135c08d92af14be08940228a2b01fa421c22992dd00ba04aa26bca4514be29b41b484d70b4213fe3a0868d14de511402e8a7489af297c522836914da28ac5318c0914ce162c24cc7410e7e12563cc869889231d948c88bba86831d9409542d5844a533485c42578102164412b83410922192c300860516ce3d2416a4491a11e4fb46fa4487889229d2240c47516c22952224caf915ca2bcc5b08a5c868302042c88341243a1604319844905b6047c6bc44498b222f9c77043419dc20d04201c59120610d062c88ee101020d0422488f5205d0d062c88257010203aa12bc59104ae3b8439f83630d310b6e2c8921d0b0218cc08f82d58896156a12bc5910102095c90e85810c66192c84793d7023d095e3ca85910102017412b8ca117820b542eb860105b60cde8a8812285b753241758ea7268233a417f8f7f17ed0b56836908e8347068c57942578b22020412b92ff0ab64d8c2c8926d011611b212bd02f0c02085e041908e810316440408c2928ca085c3d993090c96180481792c6842f046c04094650b2230a43ca8013024e017434c8557201e5324169903707be095c10b8add0d42387c1ca80d926a5085e08d801308ea085a169caf915ca02dc56d82998bb6338212bc7950b2215845718cbb15b1085e6aa922083472be45728a8b287e2972040c08102f31e5432c41538f2a03ba040c01300ba05e49138153042e532417b81a315f22b9455883ad0d62020458641a380ba05e49138153042e532417b859107be2fdc0bc805d02a6085c913859129260174a648c7105ee2e6c60283df00261644308947f12ae25746ac81a30f7600b499b8256842f164485593510c5e085a12bccb51dfa3ba4635853f0aad068e6a7885f15d632242298581184203cca6486d119a5054e02e922700260bac0d18af9134628845578aeb1666054c4ab895508a6116c22b885f1a9e21a46108c830c7653220d1c05d244e1644a1381a3299230849a881a98c5e11b20d1c2eb05f2004c1988ea70352068c5fb86b1180a28444ea899315ba3ba4350811b1c3e2ada0d4c2f915ca2ac48a186b1010325247bb8d9f0102030433c842d0c9905e634c805d11ae33740b993d100ba164409388d70e8205cc0098cdd02f206a4993872108ea) (ReplayFast.packedGroup 6 0x2b3c97c8ba714ea31d44a481811b3e290c62080e703f244a263acbbd15e61ac4007874d072a020c7a74181977a095c5678ab1120a2bcc634879515f22b9435892f915da2e9c53a89a7144a25244a18d8f03022a2a634c905177a1674558800f0e7e0d8c53a825715da2b3c97c845d17352ef62ce8347001d2e9e22e800f047a269c4f4879515f2270458683ad11f22524a4686891b3e370c821867905ee0bf42198cd89737003c1b3835d14863d1c5454905a97617bc2ce8fdf120a4f525b9d03d1c1927ae5d3872e8837167c2c992068747504c2c242b7883621a46388c0507460be488b874f09962e6c5b983171f220a443d787cd100220dc15b80a713d631d40b349eb80ea0f5c7b39488856f0e8c17c837b13d60adc7b34a0394062aea584cab70bb62b42078c9e1133e2c22002c05d01e200146028ae5001e445c358887915e503c60788005180a0e8c02e8adb22822b02286c68f0a1a1d12452c5030d5903c65de8c7107460be4634811a800b21a460282f907b232d4452800501e232a408d8c75156932a660282f9196a175c63883a318d316747a848798d1e474a078cc71180a0e8c17c853b1966450408d8c71180a0e8c3a380f1056a4cba002cc05196a21a41ec88a5030e2c34265948905f20a1c20d8c7107460c5c00c80a70f9a330c40c88370ff6001460c8b0f1ba207b443c820e98332aec65991a290f332d40c383d906160dcc11e94151f463d9c43c80750dba2ed40b385b7195900166028b0d196a132c43483d9114a061c17c828708360e8c6389489062e00643e68819198603042eb8de316e607b4002820f0d62277484d8ac8883731c460283a305f2025404b8c19140a31a450e841b194b0174512441b87b232d420d85d710f22ed46d08de3141246b48718a0c98d331c41d182f91b4231a263ac5b9110d31a660c8a05180a0e8c3a785d70ab21574216872d1272228c2cd8f5498cb24e44518f549833301465a8c7107460be418b8c038a7e221a5fccfc319691096212888697bf1784605460f80d6019c3074bbd8bde046a5a2c21301060caa57ec46509da13cc2de49df860a220a4b3c72305f642742a248fb8d6243823bfc7af0f9220043d284232261062e0c5818f02711cf606d855a8e1f0a8c0d2806c8b5b319473344358ed210d43b544978cb628e45409167158906e6239800f0236155c2d6870f03721da44ab895512b2353c6028885123e125c4d189e51442296c5718ad915d623841728d210e6a1c1435986b509ce145445988b50fa22c942ee81591e99125e5139119092e28445688add1326417c98d85db142e1c1439e85bc8373155c3be86d5263a4c5c5698a1513b22b7435881b9092d1c3e2ab800f0236004c56a8af10bb6484c175870f02460e549f193448e1f046c00993e306e916b62ab800f023618442d689dd1336286452b8adf23462b545788ae729f2185430d86190bb61c3c38987350fa2330c2fe8dc5281d1cd6a6686e107c223ea389c6bb236a52ba2fec1e107623e722d6c6110aae003c08d84730a4216b42fe931714aa2b4c50a89d915ba186c30c86b1092e252c48f8d2111de1b743e888b30a2a110467045fd801e1b5423a8dc529920f7c3b589571a9e527a2d6c00f1b8a511a290c8c10cb624fc30a84a188ea2b6224bc4750d624c5c3a541b99fe6250c44085bf0d621d2c4a18bb50ed21db449386db03722c1c4448ce1097610e4255448792ce494a23bc5db26a9112651e8a8519ee2b2221ace7f219d0dd6a078c1883bb397455941a3a15e048a0c0cab1159e2bb422e8b7117fe4cd482785708297378c09ec13d1be900568a084351d99003e52e800f15620054579879903461674576818118ee2a2c48b8a4302963b8439f8e7303ba0b6c229840328b60c8409182ea83bb148c6014181801e2ac452e801515e6068c57680b115f21e6453a8ae504120774567845d0302290ca558a8b13be23e463891c883032bcc5768acf08ba2b9410480b115f228944d389e900760eb418d842d29762b6c1ba831505f6148447c818086eb117442a8c71169a060218dcc690cf9077653a801515e6068c2ce8799001e0774075c0eb04433e6422541dd834600545798aed15ca2974104800f156216740588af90f3252ac54583ad0e262ef441288f9092e11dc4ef41a3834629d408d862b002a2bcc3cc800f14ba2b9405b831b041219f447594ab1ede2a2a0d1cac1002a2bcc0588af902362b6c2ed862b15da068c3cc800f1562297451289a713d231dc54581dd1abe290c57280b7007632c43f88bdf0d763eba0eec01515e61e640d18c77158202c457c811b15b6176c315800f15622bb4567845d016e2fe44ef41a39582005457980b115f2003c5588a5d0b2216ac5678f2d14862bb408d814b15b6176c0d18a7506b246cc57280b703f2373a0d1caf301622be42ed845d007628944f48cbf11722f0c5b88181a11616b200ac01515c9055e06d855882972a2c6048ace802b1be40078ab114ba01244d389e9002a2be43ca81530c124254175839514ea0b94104894110aa213c6388b47182a2c64433887b09f20dd41248a4304ee16ac0408a8b1d4e2b3c906821d04421054079810303b6052c3ce87ad034a202441b83c7132a09fc0c08271244500560078ab10d6200540ee8ac102ae2b3c6de85db02362b6a0abc6f9001e)) (q (ReplayFast.packedGroup 6 0x234e6af8359180246ca3f9c62f26a11966017802d0cb22ec44f0465993aa01744f4879913ba11d43ca89e48b9319644e88531005a00ac01785c913c21fcc6d985748b93172432cc6590fdf2784016802f1761196601089e90cb21fbc4ee87f513ca11d44ea47f591a6046a3f7d1d302351966016802f0cb227844ea868911f223fc633884b0fde27243fa89d1199652ea3fac65913c200bc016868911fe212c01585310aea1fce30a805d001d1fbe2b0919a8ddf40744da46598e4e2cbc2e4c9d10a621cbc694900688ff0c049f3443588463a1a098cac51472335c540409995aa02c456b40979b522b32039c073151102564df8b0f1611024e08d843480e7474454040718bc63a32037c00f244e101c81b404f8096005c7ea8040809b012c00b8029164d012e026804b009e01bc0388073026227c42e48a1d1dbe1fbc5108097141a47dc08d859d0126280434987f511e9024e04b8a0d0b92287408d94bb085a438c06087f30cb228240378071009a01cc025804f1dbe024c04a809908ba1bbc23f40978fde28840378071009a01cc025804f1dbe196450485c9143a01745128615012e16742d38a051402176c59d8a108feb17245bc8a1c812f172450e805d144a1fd42e48a1d026227c434780968feb172450e805d144a1fbc510806f00e20134039804b009e3b7c09889f113ea27e41ae8745296a1e643fa49f58fe6196450485c9143a017451289ed81fa0f7c5bf47f38fde28840378071009a01cc025804f1dbe172450e813113e227b43f98a25056a286423a8a108fe7172402e8a1c8fdf172450e87f3141a1fbc469c79516e51fce2e48a1d194a172450e80b1012f286432c8a0900de01c402680730096013c76f80970132368a3f7c5c9143a1fbc95289f48fdf28143f780cf0fe51fbe2e48a1d016228643f787f393da172450e811b141a281432c8a0900de01c402680730096013c76f813100ba1e5413b8a2511a627e41ef8ea48fdf172450e811b141a1964504806f00e20134039804b009e3b7c049809502721fbc02e8bb52012289232cc5c9143a04c44f8809517220d8c1b3835d13ea27b44fc87f3144239c450280cf1e2a19623f9c13113e2172450e8b9106c627d41ae89f905ee0d9c4f683ad0fe621f443d8853180a0c5c65980c1140a47746f14b919722172450e806f00e20134039804b009e3b7c02e87950f32289447a8a209723172471d8a1c91eb52d43fac47514311bbe3fa81388b9323d44fc85c9144a0f7c5c845c98b921bbc51089fd8f2e22c2377cc5d13f912663c88e431be21bbc24c49fd91ea27e404b8095083a39ec1e883df13fa28943c88df124c9172604b80991432172451087291272247c38386b11421172647a89f9012e02645c8872907a60f7c49c89fd144a247c3c587050da617225c8c72b18a24cda48cd2a11f2923d647a8919143123d647a89f50e5a24f43dd9083072e27f43f991071441246647a89f50e5a24f43dd87f3144224e448c8b90920b175c84748f5826227c41aa890511e92d76106867c91eb27b409889f106aa024c04a872912761fdc09c80c111ea0ca248cc91f1232406a50ac5d709be2d746c549198daa2852482c13113e21ef448c890514212e469b08a24923304c487589f0920b28145008729087e31923dec0e7225a084c96f470ba8260d4a098c131143a2e440988a1d0e1627d43de88f598ba23d23dec06f00e20134039804b009e3b7c04b809302622874126822513f23c940fc8095064e0cb41ab80c113da3184398470b847a0c2c38581310e562872385c939182a1c2a098cca500de01c402680730096013c76f8131144202c450c86d5203624645da891d1a9e209c11e8c830f6e086c4fc870b239a40fa098c7bd13ea04c450c806f00e20134039804b009e3b7c04b8093120a209c02e8a250daa406c48c8bb50ed60f441ef89f918c60932482c131143201bc038804d00e6012c0278edf012e026448e87050daa32923dec13114321ef450847f3875a420a3dec097013208243588c4120aa1c1a098c90513ea08f40989083266e0e541ce83d113fa1ef44fc83df19491ef681f8237011a0b2c5ea4131920a21f43de88270fe627d40378071009a01cc025804f1dbe025c04980951e4a09340fc821b044a27e41ac8b7b065603cc060813113da38c48db9074920b08f418583ad210621f4413870a91eb0e54841465982a627f2315c7950c11143656c8e4115990b4e15b8bdc84d33f8c10f868909ea11920c0c1810bc2177c3e641818e9e1d2c1d886bb0f99007e036926718ad003e0c085a705a6003c00f8af904d20eb4560811b15b645044a48d172046290a169c269001e060400f8af9177a2bcc57286b1161a25246cf92c115160bdc1d68f770182169c6b1867884d3003c0c085a7189a29d20c0cae50302046c3158269159e16442868af305a61cfc0c08ac11562003c1b1836706ba29d452188f5119a1ac457c450d801e1e6428642698302046c3158adb15ca2bb455880b71582003c22e865901621e6415a868f1be62be4521804714ea176c5cd8c1b1b9e22e40fc8b711f6e09a232ccab103022b0408d862b15b62b9457982d3120a2be40a990950cb22a7c53a8a430bff033c2ff49058bb636f2169c18102362b043ca82d2830331a43ca8af9120a2ef45798ab1001e2b9412b8aed0d62) (q (ReplayFast.packedGroup 6 0x1e12160d25b0afa39420fac1f303ea0b0273fc9bd103e08ba6dac72316e22ffc6da4e719a1626d2734c85f0a1137d67348df49cc34ce45204e5f8b3a1e6463b4e379c6e12aa5f6c4070b4202c45f692ca9cbb039c306875710e939363c586449c97190c981487586c221d2721c0830ab138ee63089c49c6f22244e24e3193e634aa715c07b10860b9a453c3ff114d20a65578acd28f62e544148f9a98d331a420c4e27a57229d2712c5a30abd387e1aa82369c1b29a48ae8a929c0745448d04e01832627326f5caf722122bb23b7c34f069a086c3b74de98db24db26edd0fd1f124b0a6e7c6591105370ea6b8a27136937064988bff12722d346dad3210ae136ce3d289bc9b53418c5694da394ce14c4534476f87a21dba6d0cdbd15b9364e3ce89b49b1f10fc5b78679052231924f7c3df01fa27bc5bf8a689b17332c641448f931e123c5684d799a5225526bbc8f9169a30144ac8a27164235b26b8c5e31adb1f444da47c587be1b543e28d47149d1f166b686d5044a380494d87c49adb29445258ea51499323e6478a6714d23a945324b099612122a647c2f71c36220c4758c8f165d1c863908adc9ac7299c5348cdf14c526b63478363135923fe112930108ba33b447c88ff18ce212c6478cd7146e0f7c39a8cdc9abf02c46b18d5f012e18544c78c6b14d1358e4c58acd18d6299a6afc3df1abe1db446a895714d229b446485310aea11742a78a629abf03f4393824707be02c43b689571a9e357c6358a6914da28ac8d282b50a9e4fba6afcad914e614c49c84d59949e294452a8a5718da292a6a9ca5508ea294a3e2c2251aa61da223fc8c10c2a148456a418195d6025c3be947b0f8a2382014c02908fd012e025818081e3012c0784d2b80963eca4b3c04b0052259a3bfc02900961dfa61bc029009630da598c02900962cc22e8c02900961742668c02900963342694c04b22452cce014804b1665345e014804b22a90b5602582d49253012c0148928819700a402580ca8f3f012c014879e9a2b012c01493589a17012c01493949a07012c014937899e700a402590b099d7012c0148fa084db00a4025826c99d3012c0148e6099bb012c85c4cd98052012c774428980960a2233fc04b005219fa49ac04b1269332e014804b21410246014804b01210c4e0258312998700a40258ff4834f012c01481a6941f012c5074c738052012c6394cc18052012c6854cbb809600a48bb4caf8052012c6b64cad8052012c7624641809600a43204ca9809600a4726463f809600a431f4ca58052012c84e4c6b8052012c6354b898052012c5c447a98052012c3d44c95809600a49344c758096363a634c02900963f12632c04b25d9318e0258ed298c300a48794c5d809600a47684c2b805230aa62bc04b00523efa628c04b1e45309e0259348977b012c8544b3980522ce25d3c04b218d2e6e0148ea29727012c7714b9180964dea446c04b005222325b9c02922b52cbe014804b1df9281e014804b140d123e025848e964f00a467940dd809600a406e4b2380962c8a2e5c04b0052172a592c04b00524982588c029009635da585c029009653fa583c02921a11f6e02580290fb52896014804b29f92886025802919d528760258029195d2866014804b1d590a36025802905192846025802921e92836025928e90e3012c4384a098052012c7444a0580523b92500c029214527e60258029214d27d601490b2933b00a4025899c93e300a40258e2a93d300a478f4999809600a44cc49e58052012c7d349e1809600a482849dd809642024ecc0291e6127560148eea93a3012c0148eb8939b012c7b547eb8052012c3f547ad80521eb2006c02900191e8601487a0939300a40258ec88f4b00a43d2479d80521e724e2c02900962c1a4dec029009634aa3e8c04b00521f423d8c02900961ec23e5c02900961f2a03dc029009601ea3d7c04b0f5d1f3602587cc80b7012c02d47c980961f224dcc04b164926d60258cc292c3012c76a494d80962c2a323c04b00523d0c30a85db0eda249c59087b1115e191c6138fa90e3e231c21c911e8c8f012c01486150bb6118438984ab1fe616f435e884d129a53f2285c50b0c8d240602580291316299c5278acd192a29f247ac04b0052298c55789831496325453c448b809600a45358a81089a264c529848b15c51c865368a550e422baa469c0292331231638e904105e11bbe3778ae8844308842aa44938dd2124a432c45d1ae120b6933908e8fdf046ca4094bb0b3a0882377ca9b14b244545434659918a2a6a2e4caf715360b145434569976a2c644f38f34850b012c014886905fe2c444f183e91d7e43a41f884f70fd601ec056883705090f1e5668be3157d039635784a70d5900be3178633002100b61de8f948057167c3c592730c063e545eb855501ca40e41e3402993b200b401494d1120220b44ea802b0dde00aca6889d51202219447f8b930fde19642e489cd0ad2389c01789c48ad30d744b0402f8b9227343f78659005200bc2b4402ba9a2275447f8b930b9227343f78659005200bc4dc802b28120d8c4e2856998023ce44e4402b8fde26e4a6889d511f2319c48086590b9227344da802b137a0d6463b88d3180216540fc89c916de2712015c5c9139a1fbc432882d005a00a40158331067a0cfc17f82eb1a620f7c4ee856913d1) (ReplayFast.packedGroup 6 0x24ec3fb8939081e29fc33f872313aa4d4451b9487048a090c0fb467f931e1ebc3f289b9112e1f340e68ad70e5a24e45a689331a9618ae44381cd15ae02a43eb80d3001607cc0f78bf108ca1a24569440f8e5a24f43dd841d12761fdc4988b19233e0cfc19d89d504860c0c6a5813701a50f260e68ad70e5a24cc60285e30e961aec5684343839a2b5c3968adb12622ed419187db298e2b4a191c1cd15ae1cb44998c05144e2b6c4988bb5131e249c3e8832300b232bc5684323839a2b5c3968933180a263c6e18ad0858f342c20e42378e5a24c45da8e051266301451385290d3a314c6d8828d161a0f843cf407f839a3a72013cad514a2073456b82e50e5624e449e891f0f7608dc0138adb0c120e541e1923f0d5e01fa013ca5105ca009c8f58416846f29440e68ad715aa1cac49c891f126630146338ad1156a263c56c86b11a4223bc2758cbd2099009e18583d1219e4aac1ec8e0d06ae0ef401341cd80ba02660e682eb001e027c5288ad10e4e263c163809915b24aac11b8a6904120be46744237813e0b1c56a854f0f3207341758a51179e2b4c11b8ab51cbe29fc39b945b0faa114c30082da846f0b1c56a8799179e027c2a78aa5046e0734568853b256631dc1ac85911c363242163c237039a0bac007809f14a22b44955862b15b209d61ce8744846f0e540e682eb013e29445688727046e29fc13a8099216a21f442992a5128229a213ac09f14a208dc53f81cd05d60bfc00792ab072a2b4456c83c90e8a2b543cc8bcf15a61cdc5a0945b10be114c4ab8c85243908de1ca81cd013e08dc0e6800f25560bac04f8a5115a21c9c04c879505ca105c43e885312824254534423787920d6411b8d4112a508de0078ad9039a4aac04f8a5115a208dc3a28ad4846f0d643cc8e5f179e46ca0e6c00f013e2944568815315b20c8c53481cd06862d8456a87991baa1abc11b83f707ea469c008851d2592231211bc15315b22b44007832314d2027c5288b6115aa37543578799068607342288275046e01b413c906711a2504c3768ea8846f054c56c800f013e2944568832314d22d8456a8dd5039a0d0c56987350d761af42a78aa50412263c0bf819b1372351411b834b06be28dc01d89e510fa25244088cb5138a273422d843f063509d614f8275079e066c6a241cd864629a40a98ad9001e0d0c2078799013e2944568832314d208240a98ad9131e153c1d68aa51baa1abc0e683d107ee0fd48d380110a3a1c7416c841710fa52ac4f28a36839b1e641c5838d04f209ec163823706a607348d38c230021103e1918a6902a62b6404f8a5115a22d8456a432395a2054c56c800f013e29444c7832306ca0d6451b8a7f219e103c55a88ff02462b0c70d91830e6e2b540dc88510e8a19fc55283af076231249ba8d711b7923fe007832306b229fc04f90cf06ca054c56c8ad114a20e541dc83bb22a21d1456a87990e6e39542918ad30b2241246ae8a1509a21b4c178827b0d591d1635882e522f9103e191835906ca027c2ce81a3081e1cde561800f14fe027c5288ad10a9e2b4c47f8aa4881f0c8c04f8359001e351c56a432395a2054c56c800f0646167439f8799081e2b52191c09f12a6027c399839502a62b640078a5115a203041918737146e2b4c8d9847514fe2b543cc854f0e7e2a942c88c0915851cde55a8ad115b2027c5e7879915aa06e404086b1154a386c3a6843f1b8e2522399c329064e52f41c880d901d90d0e568809f14a2263c53f90cf19d5097e36d89c4813f1c9c12f80990e8e027c55a8ad30e6601744d885a70b22003c1a18aa48e672b4c399825f0162027c55a8ad10f2a33e439f8a3706ba0d8c4668a688e671a4c552872704be02643a3809f156a01742c8800f06872b0c36a848e84bf2b4c04f805d001e2b6455a8ad1131e11d456a868f0f320ad46888a3714d2033c12f8ac30b221d141ae873284bf01740078ad915a211d456a87990d1e344453482b50ac20d0c55285a704be1d14357835d0e6d0d0e04f8ab50a520d0c02e800f15b22b4423a8ad5056a28dc3cc868f1a2229a406785e3131e10fc83f8c1b1e861af4250c8bd1615027e568809f146e30448898ad30d1e2b5402e87950942003a3eacdf51bc51cce6358a7e813f2b4402e800f013e1e643ca873315a9027e02e800f0b3a263c59a873f0e762a941ae83630d1e29fc534825715a60bdc561809f08ba309a1a1c343156a1f545348985166a30445528a37135a2b54569805d0b3a095c007873f15861b541ae8b9514fe433c58f49ad86862ad44c2868f1afd26163cc89848fab0d0c55a89ad0faa26165688ad500ba1e54399800e8ff30ec44dc47d586862ad41b191ae86870d0c51b85ab0faa1e5486147d5868628dc15a8ad500ba003c568873395b2103e23a8ad28687103c534836306862b643ca87328687103c53487d506862a923eac40f14d21f5456a87991be51f563ea8ad10b2236f456147d5881e29a4568908d24422b52207c0cf15a2103c5528dbb118621647438ad902a618ac17583950fa9103e7448ad91d1a22e44618b190ff2216474c8ac3081e29fc3ca9168881f033c4c28d97081e53a274cc69311ad3a367448ad90d2632fc46b8ac29d13033c74385470e460eb48a34e87917a4512728c9b913d1351e56986d514a229fc8678d4699b33ee466c457d8c62))))) (q (q (q (ReplayFast.packedGroup 6 0x60435a82db08ce10e433c42db95e22be44d189a50512149a162c4410bb2346a0fac955110a255c45e85dd0a8e060c2df4181959a017404c8af912ae23244b880f312ba1eec4ac809700de4e4c5788abf15c6268c0fa8a4103022a243688105140e0b143278871082d07d645e885101ee281c4e286dd07c2211c0fa8ca50a9204a420e418180ba0d7c5758af9134a1dba090c05d00de2afc5718af913462abc88681810662075c04c852b0242049c1af831b061a296c024849515e216ac0408acd012e10bc16d917309a617642ee89b90b321ee44aa45999642249c4e244d38a56346c45c8bb517fe2204590892712e216fc0568bbc892b0c6c09083258f322f3a18dc18102420d7c571830d00924ec418d8599022a3b3c57f8ed9069e4f7490d431b959a2abc0378abf030204841af805d03ae02648868af90b56526c16dc52b11d60b6c479430d824201740eb8099155e01bc55f8af915d60c343be891101022b32186c2b5024301bc55f805d03ae02642958181221a2abc5718af913462904023831b14e626ec4b580cf0a9222e445f88c316e22d1c3dd8aeb0242526c17d82fd03f2082c18683250436320c344868708ae1b843d08cc1107a077c1f184d2864b0d741a5826307a2439218dc18106b22abc0378abf00ba075c04c852b221a2b8c57c8aeb0f72231c47c8cdf159a0c6c1928f5d0136086c11a868908a63722192c31b00ba075c04c8af9155e01bc55f8aeb03022b8c1ac910d0a561ee44638cdf159a25542c88ca1211a09443be91ce863701740eb809915f22abc0378abf15d606045718359221a14ac3dc88c719be2b3441291b303f2164463b87991cc10b6e5ff8bd312e2452c2a441d780de046a0c0c2db03ae2a24037811b0b22060456642db8b56075a09dc13b03c5075e16d8a890636296c19281d714e50c960378abf00ba046c04c852b15c62bac57c910d155e268c17b8121110e2d8c44188f90bb223ac15a949b15e2082c1018c8908ae285218dc06f157e0b6c886823d26520d9461484950e810b6e544806f157e44345578ae300ba29043688aeb02360264295831b06060b6c01d82251bba0c943f8899d0bb2151465888bf098a1c42192c97508ae4a0444e42db80de2afc8868a8914820b6c5398a5b03af42340eb431b80de2afc8868aaf05b6017408d80990a562b8c5758af9134604844438b631106033442e85d911d6439c5a0822b1b1d0b6e0378abf019e0bdc09041d780de2afc02e811b013214ac5718aeb15f22a244d18af10efa4b9c4ab895512b225746cf88bd1a9e211c8c4891f0f76362c916418180ba026452089ed15f1048602e806f157e046c04c852b206901be0c0806f0b4204820c0c06f155e0c6c2c58b790d1e2abc18d81810b16075c03787990e7e2de45448a5b05b6171c17f81a315390b6e0eb8a8915d608940c08aaf06361f5402e8af921ce180443082db169a114c676431b83ae2a24575818114822b3418d8c0914b50c6e43c806e83af2b8c575805d00de1be40c08a4115f2268c3cc8e5f130245c453993b1155e296c01d81d7159a51ec18d842d086610f4a5d8099012e14c44fc8d3d1b6e227417d82fd0dbe120c3d0832483af01bc3cc89811cbe16740c080ea82771f2c407406f82760174037847303ad01be0378a5b00ba2b8c57c8aeb02761cd404c877d030229044d187710d0a3f8c3a18acd1d364eac5998ce28ee32be4575873515e20b943be8b4d1a9e256448e8f711642348438287d10d66409a3a1c05d15f240dc2d0806f2876511a2a9d0ff04c3145402d88b680df017409d809915d61df457c826108e61684960806f15121b4497382f7234a255c566885f1a9e334c5e6868484c304ec02e81d784ae374a09dc05d0efa2be409d903703ae52ec21685ef21c6020c9b986612651075e871818100ba2be420392c10d263e4c3688a891d1e2fa49cf861110be255c3b8413b95c62bac02e877d030229042398257297651ec216882914b63764a5d859d0d5e04ec5e0894683032b8c0eb8aeb00ba444c347877d20de2abc57c8081159a06045ca94bb269e23e20ebc05d0e860d7c58f81d70aa61df413086af0f19154e3a181d71322141e2d2868d0aa61cf20ebcae3163e4ec453987431d660d7c4c885a50a76223476c8aff022a3b3c283834f03ae31ea446c05d01322bac52d8acd092a2b8c02e8af9134611cc3468af1201222344ab4b1f8e860d7c86f47438e86017457c85c7122e1a34a2345c794b62a24575822500ba2be45718a730b8e43bc34692ef155d1d0e3a183650b4a1cec58f879915e12c7e02e86f90b8d285606480d11b2526b68788d05129216ec4234985a4a21bec65e48ff9e7a3f62462c35b29220d3a3cfc7cd10851cde1048bd88c570eb418e80c10cfa10b45fc440f86b639921a1c6d50f6d07de1a18adb039a2b5c396893116322ed41f1876d037e07dc19f822515a507de0e68ad70e5a24f43dd8adb07c6042c4c78933180a289c4988bb51c0a01dc0fb85e30f5e1f944dc8897232a10641ce87cd0eda06fc3088c53051a29a4561893b0fee24e45a6823d14fe103c33f8a370c5604ca33fcc2522fe46da207c53f26a204cc51b41f7839a2b5c396893d0f760f8c085898f126630145138ac318a60a344988bb50eda06fc8ca8419073a0f243d787e5136a20bc308841d00ea) (ReplayFast.packedGroup 6 0x2f3c6f981b9001e02540a381d712ae249c04986e1127d10be039805d0f3231dc39d853b023607345e78df30372003c369870d038e024c04a814712ad071e217808b0c6619cc0e3942e885f00443179202855706e40398799179e14ec08d805d16920aac04481cd1be6003c04a81d704ee143c90141d780ba01cc0dc87990a76046c0e685db179e003c0a3894912ae4504049829306d21aec0eb843f262a22fc451847d090a289c59084f5009909de02e807303721e6429d811b039a2f3c0078739028e25244ab9141072a09dc1b4c65b0ee909de2958c9103af14ac4c18aa90c8e2a8a0a3c1cd0bb614ac0dc853b00ba003c6cf88bd11922e5c2a38545092e127c21f86bd018a03344238a790602329204ac5db0a5614ec9298f091292367c45e88c90a8a125c24f8439088210fc06280cd1332292a039c1b90e8e02541b481cd0a56176c2178073028e28e2039c42f06d20734295827700e61e648b880950372119c4a48d9f117a214c0eb8209227a26a4518446784e60732217c369039a176c295827700e61e648b886f9012a06e44bb8a6b14c628ac522843f0076151445f88bd1146252478192532282131435e91870ff222d21b4c53b023509de0dc809500ba003c29d874702360734a6592270a56176c0a3c0cf1d0e454a04ac07303721d1c29d805d001e52ac3cc80130102046c0e690371d2e176c6368da080e714ec02e800f00e61e6421780730f320da40dc87470a76017400785ab028e046c58481cd0a56176c1d6874f11ea252421f902880e70da40dc87470a760174007900100e6020408d809512862ed423f947e80e71d1c02e853b2002046c0dc87470a76017400781cd012a14ac2ed8277180a1644186807286d31d1c02e922700ba003c52f91910372298c53589770a761e641b484670b56051c08d8a6d148a0734a7c87350dbe323c2ed87131aee33b42298f5e88cf1e6429d805d085e003a1b4c79900ba003c8c8853b0ed6255c6a78369085f1e4c2c88277023607321b4c7990b56051ca268a6c86371e643c942db8c2a2ed4440869d0b3216fc3fe816484ef16c413b8a67145627bc52f427784ee28d451683df1eb109de2ed80cf04e635344a493fd14f909ae17587a3001d06e63a3853b00ba169c13b854f0372046c0e685db04d60b6c4df8949117a0da4811831b03990da602e8747244d0c6e02e87471182176c02e800f197e532a16dcac914de004c51e8e87197d09ae02e800f0e8e14ec13b854f0b4e06e408d81cd0bb611cc913826b00260b6c53741b9989a06e216dccb5129222f442982db197e26a45628209149d0b6e8d18a291a6e28e213bd27d0e8e14ec0bc811b039a176c2d3805d04ee489c65a83ad1292214c16d430d85ee0f7c5fb42db9c3a513ca6494e902b509de3a3853b02f2046c0e685db08e601740079227196a2524429826b002628f456f8a57041226a2135ccb512862ed44a5891f1aa60b94240848d15ba1a841f183e11a423dc43e887050d6e409a0bcc5a700ba313493e81b88293007400c854a824337c43798ee71a7d0466053818302c9027e0b387fd1389026680b8d16812f01bc04b812102f2027c0a481190131071660f84d509f902663ca8099212a298a04cc05d001e0bac1ec81210f2a4a944bb8a2b14ca29ac0e28a670a52214421787f5013218548d681f512ae257445e87bb0c120b141ca8a07082d07163ca805d038a02642f986271c1507163ca85910e7e017400782eb07b214ac0e2835d241648ac52f41c591ae02c434c4149813e01bc3ca80b1212a29ba04fc17900de025c09081c50232017400782eb072e0be41ec81210f2a09ac51c8aa7156e4da4067884f18e22ed4433887b1f1a3e9452981490fea027a0a4c52b0292402c2db877484d70bac135827705f2017400783d902421fd404c88e7234a2a8c2ff8a3484ef09ac5508ab300ba003c3fa8ab918da0262135c05d001e0e5c17c830b07b204843ca85910e7e09ac13b835d1c9e0544526427794660e5c1ec8a7b16ca38cc6c0426b8f2a164439f812100ba003c1cb82f907b209dc1358cb306ba28b43fa8bf7261a3a7a13bc7950b221cfc090805d001e0e5c17c83d910ae31c45e9887b17ee3e9420c81db200a026429581d706ba233451641d78de2292a0e2c17905d60e5c17c806f012e04843ca80b115be468c55581191576306421f88cd10aa41cc5a38ac9227a16449ab8a5682f3054c037414986ba1cfc56e8c6d194d04860588178812f01bc3ca85a713621a4c04b8bcf04ee02c402e8be7001d025e03785a7012e07144d886930f2a1fd402e800f02a604640a440978f2a169c39f89b10d2642541b4406f8242153c09080970b2a075c70e8121012e16540eb8c4d14e601bc55f805d023602642958a8905ee2bac74a92e683af01bc090805d037229cc57193b115e2296c55f811b013214ac2398af913462bac3be818118ce356c7c5925d1ffe10e450a8c72830323e448d895503fe53343b4861b0fa2348417288b31e39025e0eb8acd012e017404c8af90efa3f6204bcacd00ba2be44ab88c90a1a025c2318aea812f2b8c0378abf159a017404c8957117a0b149c98af9012e07d44ac891f1b3e268c0c089b905b62baa0c0cae300de2afc566805d0132255c45e82c527262be404b81f5119214344ac891f1b3e2bc40908473112e)) (q (ReplayFast.packedGroup 6 0x2c3c2908e971292250c1f385311192410c5da888107a20f843b4834d01461b6c0798a090b3215d421387a0811301cc0098add00ba003c185848103ba2b9a009c07300ba003c185801302a2153c0448247029605cc17581dd848e1e64a55859d0442180430292670896395413c855b1f260e4c1c883f7053e469c4684173839a0f6400282f912aa31548d6865b149e262c1048ce8829705443cc8073011252ac2ce854f061603aa044c01302a2153c039859d0f321cfc02e800f06160c6c0b981cd03ba02242eb814a81130eb41858747196a23d42458949180a367c1868b97148e082404441dd80e60544185859d063605cc0e680130a9e0174007874703d20bdc1ef81dd0bae469448041e9875a2a04523897b14f229f497d94f91baa1cd4104861511521aec0448cb50bc226d43e8809307c6255c6748d9f20860bf427c879c83bb0174007859d0616075c00c8d5e82e716743cc85070e750546009805d001e01cc2ce874704a205cca6481510bde07720b9c07300ba003c00987a305d61d1c1288e970b3a0c2c12e81730c2209d41369037048e156422e81cd1fae0f444c6876c82e70174039859d001e004c3d182eb04a209743a38e9703d22fa481b8699039a11fc22e817304da532c6ac8555085a39047d88f9a84bb003c3a38e9702ee11fc12e41e986161d1c5f48d4508fe09b42ac80db01be3f5c1fb801103d20f9213ac05d001e0eb42ce830b0e8e184412e8d4504da15642aa866101be3f5c22383d107ee01b41f380110a1609e435788a484db175c9338cb520ce30d44a1425d82aa05dc05d81cd0ab214c42eb89d71969094602e800f0f460bac2ce830b04ae431412890ab1b8a0044a0293d91a8a3e4c84784030c9109463a394c905ee0f7c0a88bf70bae36ba009c05d001e0eb4039859d0e8e0d1c0098e1d20de5324a6582f707be2d943b586d51336325466c88c0802701cc2ce834700ba003c3a3903704ae3a5c22e801329920d743a08247039a14c412891ad07a249bc68e4251839a255c4648cde848f17bca5d90e30cc24f32009c25700ba003c2ce830b03ba17bc4a381d7002611d44c941dd801e1d1c74b8727039a11fc29888d5048e2cba0a8c3ad05ee0f7c0eb801b133605444b941d798d606e6060855883530f7c136407380e6017400780151572046c55a83ad130e1d1c2ab81a9056a28cc0dc8a7b165e0f7c2d9918a83730ad4519823d0f320174007833110e6169c2c88aa11566386c0ee88511e8611743668db71a7a0af40f98e7e835300543a3805d0aae2adc08d8ab500e6177c2f0800f15720eb44c3830b149a393c2a7873529f22a843d789b50fca024c4ab885313ca4702049cb211ee21f42044c9491286367c4298d4f176a13e418a81ff16421902039c05d001e005455c811b156a0eb44c3830b0e8e32d44a489431b3e23246a78bb516423dc404485570f32153c5508073012621cc5268e4f192613e4320409380ba003c65a894f0f76252442f8015130e29ec9be8b2f1a9235341ef82b510564c32044c015156d01ce02e800f0b22337c55940378c2a2dc45ff888113f2533474d89690b7a118471b4015837214ec0398089002a16ac1b2801301021d0406c811b0d320cac01b82511189005602e800f011206e43a39037299614ec08d81cd012600544aa88f90bb614ac0eb8949117a05248a981a9143e151406680c515be2b7421882391ee22c845d341d78a76046c0e6801511f201cc1ac852b00ba003c04481b90e8e40dc8a08395065232449f68add16f61a8466340938a76046c0e685db011201cc0dc805d001e09748a081d7072a0d8c73381230125097602e80890e8e532429d811b039a176c295800f037240dca658949128622f442388810292454c0d48a1f0a8a0bfc1818301019a2b7c56e877f04730b8c50b41d780ba003c04481b90e8e14ec08d81cd0a5601cc2ed8b3d12aa53248a083950652030407693ed22a622e444182ff05d60e341e891ad1182164405c41a98e8e2d0c81b4147958a09d45274037837207342ed8037158a4884551411f814a0cea01bc1cd0bb616ac03983650e82017404481b9001e18542d6803712aa0da48d68dbd07be29e201bc5db0a76301444291411e9a0e540aa8733064e46841c6825d006d00560398bc3180a0052049c52b0a760dd40498ac70f8a29f2049c6151e7e2e2ca3f40898372024c2c88089017316040d4857e811301cc02e87990126164463b853b023607345e78df303721d1c0078ffd028e02e4046808908da047c2bd832d0c220e548a08943176a15a43b6827b249d02e62c88799038e147405c41478f32164463b8bcf1ffa37cc11c873f17ca046c02e831f297a08541c88067053a183c20290490e1a147416b80b9a4720042049c0730f322f3c6f9853b012602561ac80b922b1024e0dc80730f322f3c29d811b039a37cc02e800f0e8e025435780930e76051c155850f085e1c7417880670c1e4122049c05d001e06e403987991be62f3c29d811b039a0254357809304ee023437681d70e3212dca54409380ba01cc2c8853b023607342ed8799179e37cc0dc800f0e8e0254357827703ae024c1758c172426252430a885f1fc9075e03582c8812714ac6f9853b001e454480894bd04f226dc17880c10e32454c36988b9176a024a0a3c07300ba14ec08d81cd0f32) (ReplayFast.packedGroup 6 0x2a1c395893318ce30cc7268a5e8347068c54280b1150e008453f897b15121ac43948933127224c44518bff0b3e166c2c38a2d14f229f497d803b19f62a0c5a6845d170e254415792a91665068e2c3859b0346167c51641a394f229f437c80b1150e008453f872f127224c44518b4d17fe45340d186131506117484587a88347008497d90bc816302c402e8a8a8163025c1648a8301621d1c5a9859d0f32260418d87ef15061d1c5a98799130202c451682c90346175c3ea8a7d05ae291c540873529f225ec53f92fb0bbe17847a188511ad9068e541874716a602c4164859d06361e644c087ef14fe068c308861512464c3a0d1c2d7148e2a0c54087350e8e2d4c05882c90b3a0c6c3cc898114f21cfc23a8a2d12f622a490982eb034629f497d845d10a227e444e87a885af0b2404b805d0b3a0d1c3a394c881630b5c05882c905c2245c3468bed00ba5322170c2c91502039c17080b10b4a1a3c54287b30ab6175c72e842d19c22a22058c2c90b4a02c43a042f18daa255c4ac8d9f104e353c48f867d049e3224382842d00723882170c2c90b4a30a416bc15114bd0b2653d8015012d09be220843918ce31cc92e8a14816324945448367148e0d9452f80b1150a2d8454040b181622a2400a8a7b0b4a2de2072c7251092211c436884d12920de42de875104de039215acbfb27ed0aae528802114b90a7e2648d2a853b20d45024277845a0f6c19c427584ea177c2ed8987137109d64c78ab50bc626e2136c25104bb073472d8ad6829b24f43dd893116320f740a6841884a31ac4568421f8dfa032c0d9c4170366107a0eecab518e226a40e68ad7156a033c5e185470bca263c2f18c051fde1f2440b854903ba002c21c8017041d07760678bc30a8e17942f18c0518e23fbc4da83ad062e3ed40f7879c82e724f43dd8931176a24cc6028a25136a26e43b58d0b1016282a09fcb4b156502261128b9e802f1cac1728939126224f448f8c15176a1eec00b82330442087c20b9247083a07741ca8749075a0e744dc813f1a4223bc40588b50da613ac28a8173232a077c0d881b51b9602241288a65151e0d5c96d904707f20d2c16591f884a3176c6978a93158618c496d421f85ca1cac49e87bb044224e448f8233182a005c4988bff0bae087c170905d1a4226d44dc850f0e92202c45a841f03b606cc0f1826d18de09446e585db04ba139c2888fa9154a2b0c318858f0cd9097612e87d084db22d44f484e904bb0aec783851484a30b94395893d0f7624e448f8221043e34843a4841f036608cc60a801705c226e440581e303b626d482e893117fe1d1c6378dcb04a2386c559856b0ade139c09687d1057634c2128c50f0bae18c4336858f1aaa2a84288803b1f8e1f42110c3b12835087e15f83d10e5624e448f823305ca305400b893d0f7624c45ff8933180a088403b81bd03660f8c0e083dd083e372c09f8749075e0eb44779385136a1f2440d8817043e00ec23c80890ae609442ed8a69184a2b0a128ca65184a2aca10fc6d30e5624e460a893318ce0b94698824f1d96087c70482111b7e15f455942338d6e348a00bc0170036093a110c2bf0e5624cc60281e90fa226d435c94d483d31d1c36b8d5483bb1cac49e87bb12622c645da8939123e24cc60282e5082e491c87f841d0e92348447784c309d607744c39385136a26e4486880b02e601d48ca81b1067e089437341dd8e5624e448f893d0f760b9420b87491a4223bc27584c3075a107487f924712622c644998c051786176c4c7938513721f2440587e302e6077c0a6872306062804069918e82e71cac49c8c151266301417281e302e60af478341738df613ac3a687d1075e26d2044ca330bb628da03ec1dd16fa08f40b9807d15ba0c2c5f58089220e2baa044c4cb0e5624cc6388c670412265c1d686bd062a0c7417d82fd0cfa064465287c915721e942198089155105ce03e8add21c2375457480b115d501f656e8ae702e601f40a88ae921c208f410484c30e5624cc638893d0f76319c92e8939182a430411988fb0d5e3fa4575407d95ce0b9456e823d0412175c0f4822110aa31c448f8c1512661c14477872b1e421abc35884cb0d6a2ba4575875b0ec204d43c3839515da01f436d83e3031a3b7a110c1e902e62b9c1728add04120884383904b12390886104823d0bae1abc35884cb0d6a2bac110891d104e43043b0839504671504119422185ca082411e85d70e0a23bc35784cb0d6a0884574872b127230548608f211a2608ce4cb807d063a20340c48233103e1f22110c6af0eb61d8409a8787072a0afc576807d063a1b6c1f1878e83d321f4629872b03bb0544574417382a20bdc2eb8ae7132e2ba439589331272319c638891f166e2b7410488fb0e6e35cc575839502e633bc47741738322130c02d88dd0bda150c33e4151800a025a0a5c2f71f8102262cd8add04121cac4998c67180a31c4315401393e625b4686400580e6167402e800f06161d1c0098add132e00143908a83068e31ac57380c10d6240b482c8eb501e618445b3893e800b004c56e80730b3a017400780051c3a12042a78ae6800b004c4cb805d001e01cc1858247039a02241759411000a25548d68ac704ae1e648b88beb10a60a32044c073048e0734009899715ba0eb402e800f0b3a1d1c1b98089068e0d7457382570d62))) (q (q (ReplayFast.packedGroup 6 0x124a089c113030a2b6c8fc8ad502ce122c328864b0f162b641b48a931a8a2b4403880bb0ab22ad2245d09315b5044e56a8a7f02260c8e56c8321802e2b42089c18515b6009c23c8112830b073456b872d15aa18444988bb50ed21b54569416985fe0e746fb8e7b06f2086c0c241678c622b6c01780270c2212449558321091618c456d8167039a2b5c56c872b126630145348b0d0d5e009c01786110922433c955862f08f2271c1a9834d06e20b2c2c98bd50b0211440b44321804e00bc3188adb039a2b5c0b38ad90c2231bc24890cf25560f8c317848d06a60d341658ad317aa1b7c1dc8321105a0c8c55a448d8c622b6c3088491219e15e42bb93d8843b1b3c534416782ce087453480a70583441c549421d8d9e059e0e68ad70c622b6c308849715aa18c456d802f004e087453f82c102cd122e13d81ae8583073456b821b15a61b54884421d8c622b6c1ef86110921009e30881cd15ae0f4424581cd15ae087456a848d07a218444c786310ef20ffc1fd8ac314fe2a4c0138a5115a21cac1608931154a2ffc7e6849515a500ae0158e1a892b1cac4988b1912722d345ca86d716490b060e68ad71526029c5348ac3002e1cac56c8931163233dc51b8cd50581009e0e68ad715aa029c534823d04662b643958931127a2c643dd8cf71d8228dc1ca8f95004d087624683d1039a2b5c24a877907fe0fec53f8a9305fe0874552852510fe294458e8ad2843b073456b848d092a18c45618ad107f62a4c1ff8a7f05fe0f44308898f08e61cbc49c893111462d3458c8bff1bee33dc7e6821d15a636a45ca845d162208ac59c84eb13ed08760e68ad7152624c458c809d0206041467b8df7126631c44c7821d12821e7453488090d9e2b641ce8d1903c6435224bce83152512560e68ad715b618441e88c3c891b0f4430891f90919124661d807e891b073456b848b987a2b6a23cc4790dea2b6a240ca69014e2a4a23cc6d30c2210143b4446d8a6a221a227cebf225e03d44a644379b821cba217c03b08ba1ea43708fc70ed5103e35d89b8880b255c629807e84db1ebc407420183fe340a090cadb0f22048200bc1cd15ae263c358840515a6005c3958b47123e2d341158301126219e433d8e291632080419c83dd019609b41d8840d137213043834405839a2e3c56b440387ba271200bc1cd15ae1cac4998c671aea4e744c781cd15ae1cac4998c050d622c34534874d075e0e546ba819318ce0cc400b867a87cb39d41808338802f31940fc823d1aca005a1bbd39d1c010dae9d586870d0a07ac4ee87a106d625f2061c33114a2470c9458ac315a61b543438e9b018506bea09839282cf1c2c6a240c383d639fa053c373014e4aac56d83d314fe01fc49982b726c22b62053c07f126631c466282f9072e0c5c49e87bb12622c644348c6707ca26bc20c84171f46294416e8ad103b606241cb82f9131e080c0618f6706ee06bc05381670ffe20043fd87a50f5e0c4c21b8678818703044c78837106620bc3e683130cf2110421b843d156a1e9455280a50186027451b8a7f0b46103a1f2c39706e6073456b8ad507ca2b6c9558bdb1b023154624809f0832105c8ca82b30f96238c03f84050c41027e1cb82f910fa21ec4298869062e0de47c682b90376029c0c1809e87cb2b541b981cd15ae0f94318842f15850f9656a839705f20dcc22783e514fe0f4c03f8933126224f4202814d18e22c643dd8cc5062e37dc04e89af082e150411f80a50252100a1f2c1cd15ae0f941698ad8889f073456b872d126624f415b87bb15b233341f28a7e885f1cb4202c405085e113a233c83b05cd113e54982f9072e24cc6388317127a1eec4988bb510d22b6c955861f082e10647c6818913ea029c7b9442f952624cc15b89fd15b110165498933056e2b644988bb518aa27f456d440382120b9c42087ec87cb46a45ac88a686eb263c14887af0fca26e445a89b51956073456b86770a762b543968939114624cc5e18c6513aa08f42a283750a92221c2eb80a907ca0cac3ce8ac3024e09040228aa50b1e1494569840308a6117c938844f00d241243c881f6880724e45a68931100a1a1427884ac87cb073456b8e5b0522263c4da8cab0e5a24cc5e1852907ca152458081ef01521e74569893117fe24e45a68b8d08c212b440243e5839a2b5c4c78e5b052219dc69543758cee427a12ec4390052220a038c1cd15ae14ec03880171ae901c60e68ad70d622b0c3948933180a43c45498bc307ca239c038898f14a2100c4da825d075a29a40e68ad70e5224c45da8939169a0dd456d93751c0a208c3e84403839a2b5c3948933180a535a1f9c7cd14222064495835c87cb179487b8752814324c45ff8939123e1f1c0508dfd17590dd63b283f906aa47c41a591f9043644fc1b343698042073456b8bdd0eca30148a1836284670e740e68ad7131e0b94605872b002e24cc49c893d0a76301448f87bb1fe208cc11089cc86cf2bb40108ad286c72b440108ae486bb041419d81c11a5d0cae2a4934301a50c7e39689310d3a4e1c6b641d583aa3a4a186c5550ab2111c06f806c85c301ec1f941a38b3e068a16bc0b10921068e541858714fa166c53c845d145a02c454381a300424bec53f872b033a24cc49c893101f62d345ff92a9170e0b26344908b1cfd068e54081a305921abc95642c98162) (ReplayFast.packedGroup 6 0x24cc60294d712622ed449c8b4d18e204a4549898f15a644cc5b68db908ea02341ca874f02ce27341f18191138a1f44445883b058234e453483b9156a073456b821d15a611d40898aa50e5624e45a68931176a36e45b6898f011a0e544998c050e9e059c1f187d11076271444582c129ae44cc4e6817f0bae228c60a8747079e390ca0e8587146e10bc561408d843a2b4c23a8ad5039a2b5c0898aa50e5624e45a68931176a36e45b6893322663014a6b893d0f7604a4549808d14fe263c150874f0e9a059c4e686af07a20f8c0bf8221071a0e2c4e287d105b209e4445883b00da0b04291823d0d361c6c0b891a6854311d40e68ad70e5624e45a68931176a36e45b6893322663014a6b893d0f7624ec3fb8ab5131e0ec41d68d030f921f3453483e3232a1f8c4219057083a28dc173803b01ad08765698ad902522a4c0e68ad702262a943958939169a2ad48838ad51d161b546448b9508a62b0c2c38715211d07261728eff0412327c477412982262a940e68ad7011a29fc55a898f014e29a43958933126224ec49e8c67176a1fdc3dd8c55025207241ca839d0732415c56c8e8b146e0a8410e89b5087a4c1c56a82b1862619e2150ce05232a06fc5619305026508761ec8c490fa2405c9838ad483930f643958931176a312462a8d81127a1eec4998c670832105c0da89f505661f4468b88891116202441d81e3039208744da896d13e619ea10ec2b30e5624e44518933180a016421e82e722861bfc37e92450bd2133422a84ae83931cac4988bb5189224e44518c1505ca10bc50e4129811a29fc0538a69156a0f64089839b0832076c0f08a370b3e0d5c3de80491b1902360e68ad7011a1cac4988bb5189e2b4a052c9311632334c17b893d0f7624cc6388c6708320c5c0a68129014a078c68a880a811b2b540468ad9032f441c54980a70439023655a8113154a2b54046926700fe24cc60283df1a32319c4988b19176a263c629828d14d21dac0cb81c90e960ebc1ca8c4915a21aec4da87c90106423c1968ac303f2381c27c87d10052391a0e4c3af072a2ad44c787491c0212e4263806d01d20cb40fc868115a1065e1ef898f032e059e499893d039230143dd89f30e9902360b3808d04fe073456b83df131e1cb40e4c9331a3230148a789cc82cf023413f81cd15ae044c552898f1c022b44395893318ce434a046c1cd15ae0cc43b28167032e0e54046827921ad065e0e68c0b15ad059e0e68ad71b5a2a4a046c6c700d609e435684b7011a39f46054113956a009c4c78ad30226059c56a819715b2072456d90cf00fe24cc4988c53180a2ed4146876b14d21b4c14d85d70c02499c3a78c170d8e0e5454982790542404214dc59b1c850726013819715b214942cd879121b63ac437480270f2219cc0ed85d70f060f440e48f9d24060eb453480e728d6307438e416794fe059c56d829b0da6009c87e83228537073456b872912722d34714893b0fee24c45ff8b191266166c2398027131e1f4c3db868708a62944116829b2756118c631888705ee0c0c53489dd0f421ef43e08a370082521c692429b8af62b0a0b3c1cd15ae433c5dc4113956a044c2cd8ad315aa2b440b3829b24ce0c3214dc06b00ce0a6c56c8e8b252a536c1df84808537073456b802708ea2b6c1b48a9325b60fe413c86d3035e08de887910882cf2b4456a81690d960a9c14d8ad908ea059a0b4d2670b360c320b3cadb06d2411c549411395a2009c55a819715b2073456b86f906622b4c2cd8473131e1cac4998939126224f46028b4d176a1eec089874d18161af435d85d7139a436c68c818d04421e441588adb03fe0f8c1ec89bd00f622444218f4502ce08247218a6882cf31c46028c670c5619f4221800900161f5c2124113839a009c55a819715b22b5c395893318ce0cc4239898f072a0e741d883af075a2a4c53483771b121aec4da805b1126044c33e84430012002c3ee84248227166c0fc865f064d009e0138ad28057073456b8ac3131e239c513831e804f2b44308816900562b6c0b3807f12622ed464b8ac31c0a08dc49381130fa224cc6388c0518ce009c4c7913329ae370c6578ab50762166c3a785d71c8629a4202c2090c5508de53f8405185d044e3d888dd00f6210c11b8a69004e044c5288169039a2b5c0158adb0df2263c1aa90eb146e1cb44998939126224f46028b4d176a1eec56894d705ce414c6814237822605a40e68ad700562b6c37c81671586263c1d6823715a20b063958c0b126624f460291330f76535c2f382e70441009e0b481cd15ae00ac56d8167158618444c78aa50e5a24cc49c893118e22d345da8bff185e38144938fcd004e29a41d68ad31b52117464b85350d1225844068e7e804f00ac56d8611039a2b5c0b38ac30e5a24c45da8c2f14fe38145ff8939169a009c16043518f623faa160caa5039a2b5c7e6898f15a636a4704845d192e14d40798689043625841a8835514a105a656c802b15b6044c308807f12622ed462a82c08057073456b872d12622ffc015816915b100ae0b38ac308f22a942458a7f0c222b4c6d48e79005628da23cc48b14fe044c3c891f90a4a21fc5288ad3044a01fc4988b191bee12320b4c1cd02262b5c2458a7f23f2009c23c872d02d2123624c8a9282d324f43dd8931163224cc43483d302d1122e08981858f22)) (q (ReplayFast.packedGroup 6 0x2b5c016802b0d66110457d407182261abc0e68ad7005a2b0c394893d0f7624cc5e18c6715a201c40868a6900ea263c87c81f714a2065c33d81f912da2c8c6728d0e83ef073456b802d158600ac39488e702261abc050893d0f7601d44998bc321f224e448f8c6715a2263c47781e98cf632f44b68260832f073456b802d158600ac39488e702261abc050893d0f7601d44998bc321f224c458c8939123e319c568810d14d2263c11e835514fe0fcc4b684d682e726f4094c3070f49044e0e68ad7005a2b0c0158729127a1eec4988bff127230544998bc315a204340388ad900ea263c87c81290bae37fc4fd8d0f04fe10e44dc87c910161f8c0898a5105ca10744ff80c5025e2674127411392662f0c0168ac30bae343c060807115b204345348dff0786181c4988b190226084ca0389b714fe272c04e8a928253073456b802d158600ac394893d0f7601d44998bc321f224c45da807115b20434534898f1cee326c56d8a932206405c7028e3a8227175c6ff8d0f0786030443a410d95a204340e68ad7005a01d40158ac30e5a24cc5e1893d0f7643e4633807111ce263c92e8b231ab624a2086c1cd15ae00b4015872d1266319c56886b319cd030e136899480e300b4038802a80eb00ac016807515b201c65688071002e29fa056c1bd03823c4a03ac07507a21e2c56d92ab015a4b146ff40ad815a29a403a878b15b64aac3a3802d039a2b5c0158ac30e5a24cc6388bc318ce239c4c7810d072a4a8425c8ad1018649740b38b2302e504363b086af018702b453480750f162b6c1f183e1219e0f440618ad0815b01d43c58adb25560f8c1f0802d039a2b5c561872d12662f0c1e883bd015a1d8456986af0e8e00b40e68ad700562b0c39689331786239c36a80a1175a1f4487d88b3091e1452056c5d71bfe343c0608e2e80eb0f4401380750f022b6a03ac129022601d456c802d039a2b5c0158ac30e5a24cc6388bc318ce0f44473898f219e0f841f192ab077a4a845688a69097249740618167015a04340b9cd0f1e36259c62e4167a686034433b8cba8187073456b802d00562b0c396893318e224e45a68bc311ce14ec4c780a11fee1f444de82030412030c046412980ea182456c411380ea2b640e68ad700561cb449c891f07a2009c1ca840d022637fc09487830eba1b4c729412987a22b6c96292aa82270e5403a875f15b101d601681cd15ae00ac3968933180a0f4429d8027131e01d41d7840d022609442f181290da607a43c18a2515b504a649c891f0e0600aa089c1cd15ae1cb44998c050e9609440154075839a2b5c3968933180a1e9c015cad100ea073456b802d131e1cb44998939126230145a68bb5144e044c0158adb29ae208c0948ad280572b540158a7f004e1e449b741299c0a340a089cad31586059c03a802d079200ac53f81cd15ae1cb44998c05144e319c0948a690a76009c0b9845302262a9402f8cbd03f20dd40fe8a510b0a0d5404d4113839a2b5c5618167146e01d401683c915aa1cb44998c05144e24ec3fb8931176a24e45a6898f08e6044c3b294d71b8607fca63819682e7073456b8ac302ce28dc03a802d07922b543968933180a289c49d87f712622ed449c8b4d0252263c5d8908b02e62a94089876529ae370c0ff8197944a1f440fb876d009e521a0b9c1cd15ae1cb44998c6700be32f40f5837482cf00ac53f802726a104a603a83ad039a2b5c016898f0e5a36c472d89330bca178c35e8c67136a37bc4ea8b0105fa3294090ce2312f101d603a8ad8821b150c0328b22815b33c433e820b1645023668780650a92131c21c89b50f4a0bf47854075832e2b52015cad5011a29a401586cf15b100ae56a808d14d202b41ef81cd15ae00b4396893d0f7624c458c8bb51266301429d898f144e1dac6178c49021a0ebc03a85611c0e4e1c0158173057a45aa03ac1cd15ae00b429d8ad5011a29a43968933180a24c45da893d0f7602b41ef8a27021a0ebc6248c2f0eca263c0fb83c9136a26e446f883d0c4201d46ca410d88321d3420b874f13e609d44fa40ad839a2b5c016872d12622c644998869180a263c3678ad9144e059c55281290a1e0434561812107922a4c1ce83d305fe0274143837b029a26d40568bee821b073456b802d0e5a263c569852912622ffc49c8b4d114624cc22e9471021a4aa466b847d0906040c218803d0f421f02094cadb0d9e2b643c881cd15ae1cb449e87bb12663014013812882cf2b6c3678ad90f22073456b872d127a1eec4998c05004e1494094c48d073a305c1e984190bae2682089c52515b61e442c78121210a23b4549408d95aa029c549808d220e2b62046c2f7039a2b5c016872d1b6224cc6388c031a0d00b60468adb005a29a40538a930226126456a411382ce2b64089832114fd044e0168a69156a073456b8113154a1cac49c8b4d014e2a4c0468adb004e04a20b3c02d14d22ad40468adb004e180c9568f950f16029c54989190782136433586710b3e194a016cab5011a2b6c0b38ad5005a2a4c1b48e4d15b100b65688ab502ce2b5403f8933180a319c0e68ad7011a2b6c4c7802d15b21ac46ba874d075e0dda0b3c1cd15ae1cb40468adb091a24cc602808d15b61b3c56c8791004e263c1ce8c1702ce0f44693412981c24b6c56186d326450236568821d039a2b5c0898aa50e56) (q (ReplayFast.packedGroup 6 0x48c1ac8ea701620d941758097001e051409e8146828b0094175812306b202c417f809700ba003c7cb91931aa504f609e8a2914a614247de9142827b1d148c98a391cd221f2091c09700ba003c01282eb284e50541358a4514d60f643a240eb812e1d1c02e8005244d025612b802505d6025c02e800f0b222f9493e879910f2001460080730162091c7b28f2918ee005c7cc902f145629b45359427148a25dc531857b29f20f64308876d242622a44ae85df0f761aa45c440738f32300493e802505d6025c02e800f0b220cc417f83e917ee01cc60285d7004a305c17540738b16156409e87d480df017404b82a9001d009604b801502a60174012806f0aae01cc3cc8df314c901be04b8015004a2ae404b8015004a29344c3809501620174007811b02a6005ca2f906b0f3201cc2a78a6507be357439a8bcf19ba1b4c55981230b220cdc1dd86c50a46412438e81c7058605aa012c0eb004a02540e980bb02e206640d7814524ce38bc03741af835e074e07580251ac103ae01280eb04f2074c1c6827d0b3a390c2aa830d08960514228427d81d609e493341d381d609e493381af817616742ac40eb804a03ac05d839281d706bc075816b89be134435640eb804a06bc1c7802500da38bc04a92c500ba01ba012c09501d60e240e78177017605ac1af81af004a0b0458a860b0eaa09f2012c095004a01743aa41af8ab215742d08c44804b0254075838902ee02ec0b581cf06be0e1401281af0d5a4a1403682a5065a01ba0d7c4b71f5a13442ae402587fa0fec01240eb828a017404a80eb00df01bc2ce8005244e0c6c2a781af20561cf2075c095010602fc0e980eb06be0da413c83831e650da61c886ad250a45421afc19913a503ae355839122a21344267855c812b025407585ef0cc10b063c3903c81d7017407541af8b4a055a075c0eb012d05461c280be81d71d1c07581af0582003c00b815106be489c5368a451b46299c3cc854f0e6a1854a558a631456358c22e88a91196214445187a886bf1d1c9f182c1812a16741a382c0835f02542ce87470df206bc160c151244e303c15ed2671c8506be37c8747057903ae04a8747035e167472f87990a9e52ac07541af812a16748558257218a00941fa8151244e40fca1e82cb035d0af60a893e3244d0256160806f002a02541b48a64812b0d7c15e809486d30014037435f86be0af4a48915886870544532432b802a1e6463b800514c90c8e5958b150d4605ac1c842bd857a0b063a38096857b0b0415e43219ee21662160c79922e10af6037801500ba155a150c2f902c2211c737428585d62a6a13ac00f15ed09b6306830c84a308248708737062a063c18942339e4232a210ec9dd05fa11b2107c4c91725041e0678106823f02a408f41f78fce1f447e582bd067d077681280e31d7507361ec89f508261ff44dc82811f09065e62482ff050a001c3f54113984a229c08a8643263104363e48ca50fc60caa07fc0f3013902f60739352814f0bf43d240718f96238a018c3ef0ad900b635585030a020e8c1c8402ba08e4b6c13d8ee6804f24c458c8939169a089467684570f3a0c0c07f833c802f00ac00b8a69014e2a4c0188071004e00b453f8ddb064500b601881cd15ae00ac016801714d21cac4998c7100e214ec013936115b20eb49a88a372386487c0ee403195a601c4018858f15b6073456b802b0e5624e45a68027277500c605e801714d200ac01681cd15ae263c552809b006102f60e68ad70056005c534872b126630141288b0c81371cac49e87bb126631c402a83ab1e16034427f872305f60bf44bc8d4b087e10c40c6879d083e204c172820e806300b40e68ad7154a00ac00b8a69131e00c456840998daa0bec17e937519821a12018c72b1272228c4998bc318ce4974018407f96da1f6a018c43f186e4efc4bc8cf1019233445914017839a2b5c015801714a21cac49c8b4d00fe29fc569803106862b6a018c03100fe00ac53f809b064500c603f8a7f039a2b5c00b8a5100561cac49e87bb152600c411990b515b20e5404c409b877a02663c5860880ff005c03f8ad9039a2b5c016802b14a21cac1198a9312722d340388027131e2b4c04c8adb25b61b4c0cc8cc7219502663958931176a24e448f8933180a08e436a9119144e1dac3b493751ca2417203fcad3002e29449b0803115b6073456b802b0e5624e45a6891f00e21b546448d2108a61abc64d8c810cba4f62018ca93039a2b5c015872b127a1eec4988bb505ca01c42b08adb255602648ca841c802f005c56981cd15ae00ac5688031152601fc357809b14fe1cac4988bb51dde159c56d409b8056073456b936115b64aac5dc407f95a62b4403881cd15ae00b429d802700fe29fc9a8918506aa3d7404d821b046a44746e4407f95a200c4549823d0616073456b802d07a61cac17f8d0d126624c449e8c6716321eec1f2896d160e221a018cad3002e08f418581cd15ae00ac016853b077a01fc4998939126224ec49e8c67123e2d3458c87f70f7601848b78031280e0c9c0608a7f06c248d451b80ed00ea30c41e88013017a19ec88083e522f2271205ec6af017a326a030c1f9042619ec6ff8060802f2b4c0e68ad70056009c56c872b126630145688017228611d453f8a9315b60d5496d94ef237901d60ef80f9026501c65688071039a) (ReplayFast.packedGroup 6 0x1452c42c3800a267a160c00506d90aa60028a86854b00145774287800a2bd2140c005155909f60028aca84d700142d74257800a2af2123c00514e108de0028a3e83cf001457441d3800a1a520e5c00515c1071e0028696838b2ec454b41af803a261c4fd898a833f16f42e081bb2449061e230818593ba25341ed833e82f742445818f8682d73a1429880af1eae212442685be8187118406193aa827f020c4908e428247001457a8a9d15c63adc52d4103800a1bba042c0850b1903969958a888187422c37240218dd227f48ba84990dd21e448b081030dd21e440c28a83152e2bac1ce8021002e379c563853105fe265c1e888870e4a220c072806f235621ec43689430bc2177c0614103800a0f4437487911bce061401080171d863f4c45881030a4a048c543865915962a6c29888870dde217467b8147147d048e37481850f220f447618fd31162040c2928de70042005c09f897f153a2a4453b8a950a621cac68c8933127224c46028887169a0c0418181230e96424435786bb136a1c5c3ce869108c22924990808882470f447618fd3027e1ba43c88de7152222c454e81850206008400b85d70bb6061c547859b024504fe37481850f220f447618fd31162040c2928de7004205ec5668a7d185a05ac58e85d7027e293c86d887f23f105ee37481850f220f447618fd31162040c6f38021002e14c40bd85d7030e048c2cd872f12622c6481985db1b0d048e0028021002e14c429287910cea19ac82481cb25d218448fc819f10fe41041b786af10ee1cac499812318ce369419741878a4a1e442d486750cd6079c8fc8e55208105ee0c382ff0a4a36b488a91ab14b629040a3c691008616a43da41039bce008400b81030bae051c0bd8187951236b453b417b830e05ec548418782d605ee298818682d736b45664147800a267c32c8acb155a2a6c57a8ae10a6211741ce88871106211c07288f911d6250c43586130c2e422c869875106f61f4435e815d1369040e0028021002e05ac0938765028e06bc4cf865915962ab454d8af515c214c41ce817b00de221c4418847045a08ac082810310f623ac43590d306f20dec0ae81c5101226d40f1828108290716417879d1ece13e2061c39d08320a1c06141af828e05ac0c385311e5a2b34548941d05a6368a0c3c18702f22a344508bdc830f30b4580417988ba10da0a3c00502d6049c543917b25f629dc53c8a7d0e5e435422e8e63127a051c0ce8bb1036a0c1c3dd86130a822ef20b5c00502d605e40a98a81150e25ec8bd8a77145a29e416b90d508ba24e449881471cc606740da812d1762228c5a689df0c260c1c1648cfb12c105e60a98a7c82d70014391853115962b34548872f073a24cc60588690b720dea0a9c00502a624c43948659159646ac51f415396322ffc4419197185a0bfc19a89511519051e4998931110e22845ff8cb918590516499813d85ee221a091c9332416221a08dd4210c7502d605a8aea81d710b46cd40bd800a244a05ac0050da608dc57a40b1a3f21e1204bc27b07ea0bb204ac5450a8e03346524085a612136c05e912d2486454493b4081817e05c400883f5069a0d4c4e382cb17aa00142c390af06e101ce002879b038901be17f907b013901760108016804b1aec35e895712aa27344648869030e3f3c65c401590fa255c87f841d18922c8409d400fa132450a002c05d001e0094175800507b201bc04b801500ba003c08d8ab9002e01cc2c885a7156602145504073812e00543a3805d068e155a037c097002a00141a18005012e0054526802505d60e7402e800f07b201cc0028097002a2934037874702f202045198591004a0bac1ce805d001e0f644c3832b02362ae455b80b1002e500c6ae822529f2217c36f88fd10fa255c35d8b2117110206192808080df001404b8015149a01bc05883591566017401282eb001e0f6408d9159002e03cc5bf406f800a025c00a805d004a0bac1ce800f07b201bc5e7879900e72aec3a28ab680df0bfc1988ab3073a0f644c390331466217442f8c0510d221f44ab90f1182e0a1c6248e05028d001601282eb012e0174007859d00de1e6443c873b0e7e26040028e5f06ca02c47538073012a217442f8c67180a21f44ab91db1892184405a80170cb6185430d83a5149e262c5518a3521a60e745c44095804a0bac05882ff20f23afc7888fe4800b1674037879913021cec04b800500ba003c01282eb284e29b41ec80eb21e20f9c4a486111192025405a8d6281d70094175805d001e025c037800507b229b43cc898114c6167439d86af1eb6025400b8a67010b1174042406f80de048c07580970e8e017420382571181048e037859d004a03ac20385c5004a0bac04b805d001e01bc0758407002e0f648d68955180a255c4648747206e021466f86a7264901be091859d004a0bac04b874700ba003c037874107b204f43b68611016a11fca568b66827b025c012859d024625546028e670217175c721406f804a0bac04b806f073a04f2037c02505d6048c1ac80b105fe017475383650b3a025c00791a31336295c56f839d028a3e5c5fb8ae70832042c602806f03be43c473386df028f132c5c44145804a0bac04b839d1336017400780b11d4e2b24224885d10be3014434887d12ae43c47338937083238148d684cb031a073209ec05d004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a603482170252409430583c50f16159c26e84d92092194c33886350c6e0ff49f6855c82fb0acc3ed412980d20f141e1801f260e085c1988069204a12e41de8395042a0c2c0be85c90b5e1cc449d87f712de24c45da85cd04e21cc449e87bb12722d3448f8933110a21a4633893108b204a2138ca35145e400c521412997fe173c5728a9f15622b3c1eb83d50a621f4403d89bd13be204c41b8411083e0b8c1728a07041a09c40ae84f902520dfa208c7d1082207844da83130e0632a422e892d0591173e1f183e107b22714548888912e203dc31f45cd95e60f6454c45af8b5e01a22e4c069204a12e41ca82150e6224c449d893d176a1fdc3dd896f0b5e17142e384590b2b105c2ca84188b8f28d48d68a428b2b077c2ca44598e6224c45ff851915622b3c22c86131c7d171657991ad1591085e72680690b5e4c1c812860b077a085410b8ea70e6224c45da8b190b1216c42d9d1ad17722b1a2d8ca430b622a2a2d7d0250c160ef422a84f10b5d16c654f8cf7159d16be305855d0b22137495d40698c0601a22d6cb570d0103a639185c080d34a5407480691a5913ee26a84fa8b13112454c446b95f62b9210ac5ad0c8a08541de90250eae11ac1e283c3003d111e073844688d74d843228275260e05f413e82a50502079c636845509e216420bec08323b102062c4808327b24f5c2358081017e05f42bf42158b5a180c3b092950d9603a4196832906aa08522d6cbd70c060a6c11b86450f160cd413a8603055216ac0749295077a409410b827d01fa2dfc22a84f08b571e2c13a860323b209f407e8b7f201a15743288fdf095d169e2bf91e50af5111e2238e248ae718742b945a58dae2ea22d0c1c1187116761ca92a1082e106425c859583c2281a267c5911f26005c24f84cf25fd16462ac855d0ca2133c257440387b6100a24ac49529f64a52153c75b0ebe0a9c257849f16b64ef2132c26304ca1a44023458b8bb62e8a1f7c3ef0dc208b469d458182ee0e4212fc6dd04bd13fe27f8e0e8ae711642b9457d8daa3af22bcd149002115de036816f093d15be245856d88f2123c257456b88aa12ba2b4c79d0625153e0b780168a8731bc143452788c21e72291c483095d14862eb9105090514760bb849e8a234d4485592e90cdd14360c88b228a17185437b450993be2c9a245c481091601b2283c4831935140e45e81890a951406308849e89ff055424f44fd85461c3c47b449382ee005a076c3bd22ba30c40768329065a0d54a5e446d819e3c2c59f8989136a19dc4ea854883a3124c236801082fb07440be44f1895e4f0c00b44e9848e340415444df940a1f2208ec46108721c7a05ac11d01690b360628296823b18c48ab40b58042009c9b080b51dce017408e92db23fe0e4c26f86b1054a0b3455d44df83962adc166c39d059904766f081990eee432c08e8e1f069902d6773802115c62bc457580b507262afc14393d70e52161432a89331272114c5578c6711462d344c28684816b3b9c45380110f0a047405a44d78fa20c4a232c465112e226c3d082290f61009e123872b12622c64499802726c2297c26f8a6124160274079888709ae017226fcc5f004f29ac0108a6f14e61ac41238a6d12ee01743958d751a1a24cc49c85db0bbe17846338c05123e2d341578a650cf21d348809427075e26e44da87c9138a137c21984e9140a006c3ce8b01004e02bc52f819d01c2299a274c24714da29ac0108a6f14e61ac4686805d1aea176c395893318ce299473a81ef1762398c2298a670c62436226fc7c911224e14221800b0035136e39485db1609135e295853114ca2fd453344d38a5642648a044d18e06131438244cd8b1e00bc926801085a346dc1688c24800f1a248458e7f000e2ef2263c02f26a1130e6448d51201109be00e826e80a7015402944b786aa2d12001c2fb0005067e391819e896b14ac8a941c383be070a259c5b1096d05f62d8817c802f174c00b44af8b9a005a24fc5cf002d1226244801682ef05dc00b44998bee005a24bc5fb002d05be0b7801682eb05d400b44958bf2005a249c63d002d12463168016891f18a400b448d8c4e005a245c5f5002d120e2f98016890317c400b447f8bde005a23cc4b5002d11b631c801688ab12cc00b401980321dfa144c5db1b4d014e029828884d3002c134443797e60a1a001c003141d10d65b8932081cb0394143442f988e0a92212d0ad1a2907d62ed91d6838b0714142409b8a5607d2028c0510135070e30b81c2878f0f1c143441b9b32091a20ac72904ad104e7098286880f47f40e543fd914e4a1a0d7c1af0585007e2cd801e87f7006450a43f3899210d2000c00116650f3e36a8bb287930d5c87541a7803a069a14bc01d1949006e00d8c6480d701ac14b43a3803a2e6a1c9c02f26c507761ab81dc871f1a448094389a8320b0a1c2c7ad23010d6e2ea8016869f1a4491342ada6a200bc11a811506b60d3a0f8c1f105590ad66c88b28800b001415a4383800a37aa1bbc0051b9d0dd600293ea86e3001432c40f1800a03c21b7c00508350db600285c886d300147554365800a32621acc0051625018e0028062868f00148f04343800a4fda19bc0051e1d0cd6002877a865f0014a33432b800a4c7a192c00526e10c6e00292f485db00146b242eb800a0dba16bc00506e10b4e002879a8597) (ReplayFast.packedGroup 6 0xeac18942178d6633f20d2c453059106866ad821c82a700242138a08826b05bc1c6412985760e0a06fc2031409029622a849280cf02949b0930700cd01a653386151c4d019e06f91d901b6037c8ec80a50b0e42ac92b80690c0615540608067025206943088153018206849eb8134834b11bc2bd4135826a15fa094c069014a037c8ec85872156495c03386030aaa030427d866d0c2204a40a9c275048e0a1417c839707b230fc18b412980d204a40d04067a3b23e4c30185870aaa019c27d866d1a8a00ba06fc60301be166c034900d00ce054c1428275048e09f417c839707b2036c12380c11f260c5c4278bb5235a14043b6415380d2037c033859b201a03040d080db02a506865aa8a7482a74034060806902a6085c30a812882a740340348f930c06127c09ac61102532f6c8df40678c06166c03340df80d204d413a80df050a0f64034824705f209f430181290b3e2efc2aa8fdf234a13c2094c069050a0f6412382f904fa469409440df84fa0a9413a82810c06072c0a9859f0aaa10b470a81e70daa483c22e86af09861d8406f92a082a709f415282750502068463681e6826b04d40348153043237ec22581a48433180c3b08efb0349085e12a8a670a0a2a420d2c1530c0601a40d28a75022e38f454f41a580d2180c0a981a502521ca44988bff176a46b4720941f08ba50420d2c25514ce38f454841298c0601a410b81a51bf62c543ad844b0aba4bfc09441a5834a066c2ae8fdf002d085e3018d6b042e3f7c24a83c2842f13c425786510ab1054e03481a106e61ca44988bff176a24e45a68933110a31c463380a50662180c5cb821706461d841ca92a10972054c11d821901823e4c6a280a304a6155426a826724ae004433684e30c22249c5908599062e222431f826c84cf2ed40d683170e46099c136caa315920264563426797fe2ed472086151fb21a74992892704be222431f4253a07a180c33386650ca209b210cc069014a0cc41b981a10c060c8c3b08395254212e40a982190ab9054e394893318ce2e5c49e87bb12622ffc5da8939169a2bcc5678a4315da11648a68d6905c2054a10cc0a30e5224c45da82171266319c5cb81d312761fdc5ff8939169a08ec1e882191a8a02fc079803312e200445518ac9158a28d456384e31642497466d80991dae2e9a10cc219008e023c1c38c450da60d347ec835305ae2b1c129826684db1d841e092a11f2615447a48d45286e12c400881d987ee076211dc5b30b89085e53a88ff14cd068681e860304e20f1494a41538b8a16542e340a5814a1e2c0d0930702a506862c386310b4d054e052927302a6166c1364153814a1e2c3018e771f2a017410b82a904fa14c458a8b2b0d92079c0d0828512ca0f4c2cf8152842f180c0528e770d5e1e2c03480271f2a2c5459586c9034a068439589651262167c58c866915f610b42ae41c981b63f220d5c48d0355029609a80a483573f8425741358c0603d62cf815681bf036c2c840a58c06037c2cd80a50f2e1494824867503423d02052c0df0b3601a430180a505520cd413a8237054a091c0338285072e2d9477781e6814b037c2cd80690c0602948ec80c100ce482c63e895701ea29d42828a9e81eb482ca068f3d1ed20e5c53b8a97189e2a62052c0df0b36180c39689311632029403385b0814b01a4396893101ea24f43dd8b19176a24cc6388c6701be166c301806724163a9c2c48e45281a4fc42e391ad14ce29f4548925d026a0e5c66780a480cf019c1df826c80cf4a54033826c81eb2c645da80df0b36180c034900d1f26005c24f84790c22124400880f513ce16c207ac2712341037e983860300d2037c19a827501ea47642c382170aaa03040348247054a08dc15482c31df61d841ca8b6509d22c846248c71089621ec2ce8dfa81eb01a412382a9046e0a0413e8d9701fa2174430886310be2dfc63888a3109621f42b98069048e0aa417b82a505020b0c0e580f5072a106418b8595025e10f493140f580d2091c1548603252a35ac1e285ab050a03041cb84e881bf180c06f91d90b0e0304023806905821cac4998c7101ea0e5410c81d3047604ac7b4831d05ee4f1422640f58aaa3bec3b040df80d21cb449d87f712de24c45ff8b191266319c1fe80df01ea29d45728a4315e62a2c56785b10c4649748a6845901fa0f6c95087d119b612e44da40f5872a1cb449d87f712de24f43dd893116322ed40d58ea71c8a16248d680f514ce29f402c80570d6602920d5c395254212e407a929f0c2a3e7a07ac5c70b8a31242ca40df80d21cb44988bff16322ed4499888518ce0ff43018747252a35ac3b0817f0d5e037c396893b0fee25bc4988bff163224e45a68c15123e24cc6338a7515ca290c5588af315162b3c31181c924ba31448a6845907b6284465485131759037e0bf853b01be03d4a0785590cce06ac0aa929f0a623f6430a8cc90b7e097c25e888b0bd903d635285c7235a171461e876b14ce29f430d825f24ba334c07a842487fb01a410b872d12622c645da860307fa09c42d889e70c22127c2578f9329710ff603482170e5a24c458c8bb50c061d7c94a83c50b62279c308849f092a12ba1e2c54f02de3f7c1e1d2ff093d09c630192a1099e2d6c81c8fdb002d085e30191d9091a04a67c9849e80d301a4812860b283a04a210ac1ef0035)) (q (ReplayFast.packedGroup 6 0x211c1b88307236e1e9411b87c90736165209ac3bd01de04d464d8dff0cba09e41c89413017104d636a86af0cf22f844754051809a072c0338257068e0a9413a828104fa14a402883d1066a0f6414292c51bfe141412381e70daa2e5447c80b798ce2f0c443807f9e322dba028c067009a095c140827d0a52072c1a382a504ea0b0c3a381e70daa3a945ca921111f21ad43598bc31a3614342a4404d80ce01fc5608af315621cac49c8b4d114624cc63389a715ca02dc0268a9f026a0f5c1ea8aed08d616948f786af0fa22b3c1898051268629d429580ec826b01fc0268a9f00ce02dc5728ac115e62ac43958939169a228c4998c671262269c576846b00be47bc56782f50d0a1a1c22b81eb026a1abc3958931134e03b45938a7500a20c4a17ac72b1266319c49c88a3169a47bc56786af127a1eec49889a70dfa261412c845714ea03b409ac52b2686142418940ed89060c8c22a94da809b019c03f80b715822bcc0268ae515e62ac43958939169a269c576846b0d0a1a1c35786b50d66017c22b8135136a07e40f589d523ce03041fd916f14e9013603380b715ca2b04558872b12622ffc49c88a31266319c4d38ba5009a0f4404c846b0d5e1ad4359898508a604d44dc8403151630849628a4301da13e453a852b277d04d6028934314ea14ac2834099857e2b044d38f2d159e4d0c05687d105610136558806715822b94395893911462e9405b893d0f7624cc633813501322bb423586d90d6a1acc37e86fb130a12142298c21148643fc20e81df0099026603380b715ca2b0404c8ab0826b019c5608ae50e5624e44518373127a1eec4988b191266319c4d3874715162bb423580130d661bf44c2841721fe1a0c844887081331cac49c88a3159e2bb4235845d0df6494203fc2f507c20f641f1813500ce0f3c2b083c500fe2a3c54a8a8d0e5224cc49c89311786247c5a68bb509d22a5a03fc3d107c60f841ef83cf09ba019c3948933127224c45e18c71123e2d345da807f258a37fc28284f90ed202645c08619154e298c4de87b10fa213ec25c88b70872130c0538f0a89f337fc2468323093e11540b7806c89d310fc2d284fb0fb61da204cc067258a37fc282872912622ed449c8b4d123e24cc6388bc3089614045c0923d15ba29ac3b485190132014430894b526a20ea49b4407f8ac20f7c1f083e3150229e421f84fb0ed201fc9e044dd80ce29ec3948933127224c49628c6718e22d345da8dff0a0a299455b925d1542261c55c8b6d0d0e026410b89c50fa209444dc8e7f075620321e2c13505ea0f6436a8a9700ce04d417a83cf0daa1b6c55c8add15521cac4998bc318ce0f841f187d1087e112c2958b8107890f3e1ef83e107b20f8c1e880670e5224cc49c89311786247c5a684dd09d20f3c54a8a9112fe13e45464505877a03b40719294879f24c44998c67178624e448f83ce89f310fc29484f8879f2ed41e78aa314f23f6496284110ade05dc24884d99a8a00421e7cbb50a022b148ce87d1079e1362280c43f09f6303420844fb8a562e0425c8769268618643e88a0706261c0a27cd19d26861f44278c313185513a6033925e89bb1ca44998c670daa1b6c3e88ab909b32e5c56e8ac7155210fc65e852926860c4a1e2d34307890bd617a8bba89ab30ac50386b508df098438242f5826a019c36a8e3305ea2b7436a872912622ed42379195155224f43dd893318ce107437e8cbc899f14ac395893d0f7624cc5e184b9126a318420c85dd0312352a261c313092912e62958ef4892b1454503870688df1b6c36e87d104be158436a8aa90e5624f43dd89331786319c21f8d170a562e0491e934313720c4c4b68f1685eb04d436a8add026a019c71986d505ea1ca44988bb508dd0bd636e86db0daa0bd222ccce718c10bd603387d10e5224f43dd8931176a24cc5e18c6705ea116455142f5871243e418982f488df381456341058c3e04146974459887e1f444c58d170a5610f69a182b08823120c28e41358e8e019c09a8a990b9a2aac55d872912622ed4624893d0f7630f456f84110ac2116421e8b21036a120c191841908aa4a3482d445987d62b9a208caab15761ca449e87bb12662f0c6338410826b019c22c83d107c6503c1f092c50e5a24cc49c893118ce228c5da8bff08de2aac55d8adf087e04d424a8c6f12be13cc92844958ac21ec445b84950fb631ba24acabb15be10fc295923d0a2e49442298c2109272aec51e80ed277e29ba09acabb0e8e2b24999916513f63f649a187cb11b617ac25c92a1026a01b2237c3d1258a37fc55d87470ece2aac56f843f174a01ec1a889090cf21bdc02f829115921b0491e845f891a147222cc06715761ca44988bb50ed62aac56f893911462e9449e87bb12622ed44998bc318ce1d1c22c8561089a10f43708ae688b32aac208cadf087e1d1c208444d9642112e24684830646127c22a816f25424a5221ec43f0e5a24f43dd8931176a24cc633807b121219e400986c1247a345a208cac921f227ec56f8aab1336017c3ac939d12da2e4a1fec2f706024e746c743c5862632f21e1c4830ec10f0630b83bf836234ba1c3c5dd27190c8e24685228583145482e42bb984a03b213bc969046d09c601489bc814f0bec053426d88be12a4403426787aa3fea12ad235169e09da038c0710c49094e1018bae8433) (ReplayFast.packedGroup 6 0x269c23987c701c62a2c57686d9058229d40b782510972297417280ad0fa20b8487c805085831b6413a8acf0e5224c45ff8f2d0f8e24cc633925d026b09d45678ac10e5224f43dd893117fe24cc5e18c671e5a269c9488d5b026a388c5af4251877a0184a0340ad815a0f0420e40e395da1b6403fcbff04ea269c948927923120c046da8a7513ba48ec0b7407981c60a9403f828504a236044ae87bb12b2247c13e806704ae14a40e582c3009a11cc160834705e201e42424347854a0a146c0895d0f76256448f8955110a0f640e582c305960b946908705082e43fc35786b5072a11ac1e187610c3a13945c242f186620a946c089571a9e255413e82570a520b0c11e81e719064eac1c2888685830a146c0895706e2211a128c0e304a109de87c831308b1038e03f804d01c609dc9db8bba84ef0d1c13b9293152109de239806717b60e24a4b8d811c0a1dac9ba88cf0a521ca454b83df00f61f444998939104222cc633891f169a1a1c077c8870136097402b82c081c7038c3508adc81c701fc02692b70e5224c45da80671ef61ca44998931071211cc70291bf0c2a1874071861d0dba1d9c394893d0f7624e448f89331786319c87c809a81c714a454c8ae713be1b844e2888711120c1c4ee87a1087220e46eb8afa81371f44459831319ce125203fc04d08e6019c03f82c3054a095c0e5827d0a520f14071824708da255c4aa895912ba217c6a7891f0f76079c64193ab1d362e4424280ef1ab60cdc04d82fd0b521e8440e822f05ca082417840ef848e0a94033825708e603ba10cc25704fa14a413b40ef8586353c13e81e71d3612149d5885f1722320c6cf925d0a52356c077833707c60bf43d0881d045e0b9410c409b84fa18544ab88c910a622f412b823712e2026c0678c1b01ee019414b448587c20b7487f870308df1ad4235446d848e019c12b81cb054a0b0c0b381e688d7134423742d5938a1f444dc831319cd059e76d8fd90a524dd446787d1137a03bc47c891b2756029c44188b9109e3c2c27840ef938a22244de852918ce356c443821d014e10e471c883881c70f14033807f04ae072c1528373009a0ef40b7816701de255c4aa895912ba367c4648d4f110a247c3dd81e71906014c641827d0c2a14a42be81f31d364eac342830b05861d1c2358425035a0f8c71a823705aa0aa446980e30166492494a42d58b5209f4161833105aa0b2c32b83610086198c092446b87c20b746b490ff09a221c2212c9dd138a02cc444853c878b01fc128c2a5020f1b540f3408d8dba1b6c12f87d10ffa014422085d9097a04642a5407f811a01fc0838251078a264c5628a6b084a2b7222dc4c90996346a212c72d12722d349d58931176a3b6c294882326ea26f4208c0a716010f16128810700fe02343958933127224c448f8b4d176a0f145338c670ed64dd46f783e307be2b1c88481ff1cfe0824137867c879f14ac5e18c67110e029c21c88390cfa16d481043c5809a11cc0338389176a3b6c2948bc310461dac9ba83df00f61f444de8821116613c402b93430a2a10e482e888704ba029c6418a6c84bb07cc117425180fe019c5ed816782de1dac1e883df258a23a46ff8504820f01fc0468067130e2acc0838a650e5624cc49c8931169a2ed476d8ab902ce1a1210cc70509a2154a0d0c72b126631c463387d104a239fc73a82191019059e3b493750ac60682083c0671566097403fc08d0daa0f140838add0e5624c45da86dd0db61b5456389971e7a14a43948e0500fe24cc3e8831318e2059a1e2c08d0daa2b7404686d5020e05bc0268473078a326c6ff92c5158e0f4493d43c58d5e2c545ed817f0dba1b6c59087d102d714ac39589331272319c5e1891f1bbe014422085d90b5a47d42a5410780ce2ae2046c06713362aec564933302d629bc396893312622ed40468edb15ce1f4ca6381a0811b2b7c564872d12622ffc3e38bb5126631c45e1899b1ab6381457386e1043a1f443e589bd24f2221c96a87ed011a0bf4083416b959205ac12ecbb702dd05ae033933315be05ac55d416f877a120c94a816f0822468472c848f002105ae564872912622ffc3e38bb5126622145e18c67077a266c7028ae70dc227144de888902d61abc58a867904ba05fc2208a57125a26e20b5cac906e6326c28385d70c2a1714162816b0c7d09764cd8d0d0cf207e412e940715090e16182830707090d1e9498a9885eb10e46d940918d661ad4048846d0e4632da10bc2fb1cfd07ae21c80a6826b10e417e80a7052e26f4076c0ad21f101fe394893318ce31c492e8931176a2f0c29486dd0db637bc702825f137a1f4404680d101921092028c8b309850136033804d04ae0a9413a828105860d1c0e5805101da0f4419a83e307b20f8414292c51bfe13e4282824703ce1b5409a86d50a5601fc2be8b630c32177426b407f85f60bf4660868511f2319c5e1807e826b3764822845b08ae0bec17e80f081db014402681cb00ce095c1a382a504ea0a0416181e70daa03b412381350906123424f81551de6112c14241358daa14ac3b5895712b225746cf88bd1a9e211c48f87bb16de1a1c17e83110412332c2a540ed809a072c0f382a504ea1b54028806704ae0d1c14082c3026a0a143b5895712ba367c6a787bb0cf22dbc10b86871912169435786b503d6086c22b80ed0a56))) (q (q (ReplayFast.packedGroup 6 0x2a5c046c931176a3154308935a80eb1cac4988bb51d4e50345dc8add17721cac4988bb518924dd458c893318ce158454b8b971ef62a0c17f83f11a2e133c12f4061809a01e4033872b127a1eec49c8b4d123e24cc6388bc318ce01fc225808d134e2b04572852b15da0184077868508a606d453a8c211486024465b80750972440438087030bba3ed420681e881df2bb45728ac1089611cc0da8a7501db1b6429589a70e5624f43dd89330ac2221c6f782fd018e01d452182ad14ba0b94639830f036501d62958c711786319c0488cb70bba172a030c08d15ca2bb403c844b00ce2b043958939169a01fc545807507061edc7148a5d1272247c4998c6700a614ac4d3893d0f762d345e1888723120bdc665809514ea290c1de8061251101d60468ae5009a01e4033807f15da2a2c560844b0ac211cc3958939169a48d429589a7127a1eec499888723120bdc1808a75018e0f7403a8a5d05ca02240d8841c80eb0ef449d87f71266319c030916f064e03041b080751485031e36b852b1272247c49988851786319c065807101361e842ee84390b7e060c2a5408d80f2112c02680670e5624ec3fb8931176a24e45a6807f08e614645909375137a1f0c063808d156e2b743508bb90d0e0f4410d82bb06960d4c53580f3022a28e416b80cf047a4442046c3310e5624cc6338b9712622ed49ba851916421f4445989bd103e24e45a6891f0ac211cc04687690ed60f4415d80ed0a5605ac0778c8282d7226439589330ac211a40b540ed8e5624cc6338b97137a226440f8939169a2ae45328687191203b40d0408d8e5624cc6338b970a3224c45da9375164226f444c89c511120dcc49c891f110a2f0c2b084730daa3dec234852b03ba023402b85dd0b7e16f40c184ab03d710e42a541dd8e5624cc6338b9702d606d615d83f707ea1332063c72b12622ed42b080c71502313c56e40c780ce1cac4988bb51f3e24cc6338b9726ea146459087d1116626f440f8939169a247c063876b07be4f0453d8c830a5603ba063c72b1266319c5cb851912622ed49ba8b21137a226436a8f7b08d2031c0b5c3cf14d9031e3b386d50e5624cc6338b9712622ed49ba851916421f4449e87bb077a031c52a82e521fe0c4c0b540c78daa14643958931176a4dd459089bd0f8608f4020852b0e5624ec3fb8939123e24cc633809b0bba3cec6a592d7147501fe579804d00f21cac06389310b9a2ed46248a9900ce2aec2c7872b126624c45da8b1918aa1844573935b00fd05be25c86c080ff2a644cd8a8511b20bfc1f8807e818f01e4225872b018e24c430c8bb5192e2b9a063c0c700ce2aec03c844b0a562b7c2b0804d08e61cac6378933127224c430d8c67169a2ed43b583d12506503c1f082bb137a29bc40f889915ce1a14343888701db33d469a825c818f019c03c804d08e61cac0768931176a113457386e1138a26f43e8880911321cac4988bb5089a24e45a6893317862aec225852b15be266c2b084b9036a295c134816f2686177421c8d4b018e1e920b7c72b127a1eec4998c6715be266c0b789b9024e24b40f18d82836b1f0c395893b0fee2aec225852b047a0ab40208a3d1e7605be56f872b127a1eec4998c671576266c6c289b900260f4415d8493160207ac53740ed950a503c56f80671576013403c858f0e8e1cac49c8931169a2ed42268ae702de03b452b4189883a0a2c20c416f8112089407986891f3e114c308858281db1cac49e87bb12622c644998a85281e0dcc4cd823d15ce1b8400989c500f621bc42182e7082e43fc1db908905ee01fe506888680f301e413a8067159e1ca44988bff12722d34796807f171a2bb204cca9f04ea46c4545407f80f22b9403f8099153e09d40338af3159e2b04394893d0f7624ec3fb8931163224e45a6891f126631c45e18f2d134e01342398189036a0f5c87c81dd14ba2bb49d5801302de0d5407687b883bb45b4172846e836b09d44d3847301c63c349a190f9026a29d421683d505ca26f452e87c300822bb479d86851486114c2d481dd00862cb20c4ca9f04ea269c7538a8b21f20bfc1ae80e389aa1acc6154099953e09d40338af3159e2b04394893d0f7624c45ff8b191272247c4998bc318ce3cb44d3804d08e61f1c0718aed0db2026452e82e5026a026c1eb841d036a0efa09ac39b083e06240c68be281332a7c13a8acf15821ca449e87bb12662f0c4988f2d134e02641eb90f9002604d40b7c117252104d61aa87b9087203b622085091369026611e8aed0db209d45678ac10e5224c45ff8f2d0f8e24f43dd893b0fee24e448f893318e22f0c63389a708e6032c4de87d10f8609dc0208099085a1104028817f1e1a3cec58a8a75148616a40ee80430c0e147c270849d096211c2071ca9f04ea269c7538a8b21f20bfc1ae8e4700260b5203fc37300f209d40338ae515e62b3c5608729127a1eec4988bff12722d3448f89331786319c79689a7009a11cc071807f15da0e0c5c68053026a2974172822308d603b40b7413584ea2b3c3948939123e24cc633805312622ffc5a68f2d171a2a2c49e87bb134e11cc1288a75026a0b0616e8541075611aa0b7c2e121f20b5203fc06700f22bcc13a8acf15821ca44988939169a24cc576923500fd038e1b98275159e2b04394893d0f7624c45ff8939123e24cc5e18c671e5a) (ReplayFast.packedGroup 6 0x34a449941b5937a28143ed413d950a04f453741b3945629141a28a6282eb29942948a66829714ac72b41218fd22714084814a810f114c15a406f8d66110416784b880cf49743968933178601bc6338d5b16020bf414b8120800b00149b0800500ba019c04382570a56072c1618175004e0aa417b802118be0a940f3828504aa220c42383d3072e23ac427886b062e37441bc8f0b01923d9c2e5882f0625021e002936102ea00143c5805d0eca019c397893312722d3462f920b03664b0c6f3835f0da6221c295808718f22ae20d9c72f1e5a3bda0d8c63523f2229c970418191ca19ea03aca4d22da2aea028c30700a1018602886790cfa1ad4030801b00ea4172028c439052e1e741718399036601420bac0050f1642520b0c7ed0211056600d8b931a1904664ea8b07120634345d784410d81045e13481fd00bd03be3919163005103b61f88d1680d314ac5e18068813314bc2968939169a24cc63389b5133a22544ea8b6f04d101a6442854702323d32026c3e307c20b52002c067009a1e5c002806904ea095c36186cf0396091c076828505f20e5c04c80ef0a563a4439282cb10b20ab4659823681df120c0ac8323091a1d8c2c791d5093e4d342c240998d9e091c14282f907b2079c361879704fa0cdc29489571d3e3a4446382cb013203ba034c069009a2b943678a7500ce2b044d386c3000a1e5c37c87470e5e24cc5e18c7101da2a7c08b83971e1a25049cb90ed14ba0ab4567816108b62e4a0b0cc7118ce19ec33c85cb1986037417e85d71d8d04a62d082e1057e04a20acc483091a14443b141358c9a1902034c04d220e04d436786f90e5a24cc498893d178631c44348bb50f7603bc5908159298e3dc404989c5106201a41ec816102c70be41cb8ba1198905864188b810a5629ac25c8013160224d490c89b502ba0df2034c52b17861b3c3cb8a9514c22e646ad84b900d10566a088a9714da28743b582b304b10516057863e826b1b3c0338a65156e1cac4998931127a31c44348bb50f76441c54783d905f20e5c6628e9f18aa3e344b68379062e080c05585bb0f5504b621c82970f4a28642ee85d11e99041e5638a3b071e131a037c52b0bba49fa034c5d71bfe14842a2827f08720fea002c04d00d209d419a82a90d9e091c17b86c300ce095c3cb81cb03ce441c1428397000a0b2c077852b0e12211c39292f100de304c150884b10d6255c42c822d064a0de404c8dd102c604247b38b750fd9026630a850b0ee60a0436985250d221c5a034c04d00ce01a43678099020e2b045458a750a560bdc5804107809a01a404c86cf0df2019c8838ea724162e740838c5b14f5041e5da8b19020e50346248b21298e516419c89bd04561a0c14e8434820f2ed458c8b2121d2287204cc79709061234153406980ce1cb40768069158202645674069809a1b3c0338ea712622ed40778069235a2acc53e852b028903be3cb8483173103b6883804c818f529c24f40ad82ea124424f4079a5160fd426340758db21cb44988bff170e24f43dd8939182a247c4998bc305ca04d405687d1101222cc03a80590732125420f829103c6093c860812d0d064b5203ac9b500c2116c4774061a1f60982026c0610396019c12b82a504ea0b0c02680790b1e158423980c70662079c36a80ed050a36044ab895512b2367c6a7891f1912320c229821b00a6060c2958e9f108e091c8db8075047a0b940e380451c321c1203ac3070a561b546c089571a9e320c644895d0f76256448f8955110a367c665807481db072c0f38257054a0b0c239844b0a5606d412380ed108e15f4441891d12ae186430d88eb109e4dd4785809a81db1b5417d80ed030209bc1048bd081db0bf417d852b06620b0c16582ad046e033c0768c8311f22d346a78c671786256448e8b211ee24dd404d80f10bba07aa076c2fd05f614ac36a80e912ae25544ac895d1b3e22f46a78885123e1eec92e8c89199601fc2a582c11cfe186c45640e996423dc49ba8e7e818f01840338257054a09d402680790b1e0aa4063828506e2079c777895710be353c423809d191214ac0798453091a160a063c06105520cd40e5806704ae0a9413a82c3009a01e42b08473089614ac063876b12ae25544ac895d1b3e353c442891f0f76079ca2283ef1912320c71488472312332c02982f700fe03a430d85bd1e9a22b421381590ad219e2074c7d108ca204c21c8b5c818f041c13a407580fe01d430d81611e9901fe30c84ed0b7901d618383051cfe119416e842708d605740744061809a01e4033872b12722d3403f858f08e6018403a8ac115ca03bc57680c707061a1422980ed030712342bd40ed843624e448f893318ce014c5a68685153e269c49e87bb178624c429589df110e045c18391b7148602542ee8ccb05ca4174273846a818f01d4026807901de2bb40308ae500ce2b0403f858f08e605ac29586d9153e269c39589311266158407689df110e29d418380c7035a060c5218c2505a210220c1c3d70e5624f43dd89331786319c0ef84b90026107420c86fd05ca0e6c00d867a82d712349ad40ef809a01e4033872b12622c640308075153e2a2c04e8ac10b1e03cc54f82ff1266221c2958091891a15fa03ac061009a01e4033807f00ea1cac4988bb512722d342c780911b021da430894d31f050246395858f0daa)) (q (ReplayFast.packedGroup 6 0x52bc4da40418a520b0c17b82fb05fa27740788571059210e45de82091b9a306a001cc67178630146f788871cd6288c17e82971c461522000c001156e010408380050df2261c5328abf15722a8402f8ab30e5224cc15b8a8f12722d344988bb503fe3014735893d0f76228c8998c71018e340c05181431022000a0bac7291272228c4998b011ab60bf40a140c79c920ed424680c71815050e02d89b5116e1e7428b843308ae11f202fc72912722d344988bb503fe24cc6028e6b007a1c8c0a1805f1a05050e30f8c3d037a3822020c001156e2ae45328041020f00845604041800a2afc23989870e5224cc49c8931180a44cc5a68bb5163239ac0ff81070e46017c6818bc714f60484559858f01464f5c02085370121048629985350081041e0028abf130e2c0401e82f7156629ec2c7816b000a2afc3948939169a24c45da8db9130e24cc6028e6b2266392412a405f876a302c0c88f688083016c4da88930f3a110c129403d8e5224e45a68931176a36e40ff8933180a39ac5ff8c711602356c66482f705fa2774681857105922ef41048dec8003008400040398bb606bc0ee4001800a00e401e899315c62b94020872918a6000402f8a3903ba164c2468ed9020d017e0028ae3154e1ca449982b7152a31c45e18c070df2033c25a848d00be04840638cb6824300140678ae31326487c1d98d2b1b12031e2eb851c80bf178c21d8b8280032a9c394893117fe2ed449c8b4d12662b744c98ac50a5211747a18cc925520004845805e80031ca4294893117fe51c422e8939169a4efc218908b0001010601c803d15ca0104562800515c6264c3948c53018e049c0ee848d1fce041e5988a80818f0014571872912662f0c60389930df228e40678ecd00f2175c2458d890a9a09fc14f4079891a163c29280c70cd9010623985290e5224c45ff8bb519922b747a189930082531c02fc52916020bf417d92790e5224cc10e8bbd25a90106002852915c62c0417e82fb0e5224c45ff8933056e2a545e180cf196e4efc9c38ecd0bae0e8c7dd86110a3900f601c80410366001437c89a3155e4434394805f126624e410482030416319c5e180b711461c8c61b89d500ae1efc4598a21230e064c5b4803c808300e402081430242041c4d3872b1266319c60282b71bde52bc7358a23153e26d44ea888705ee0bf4545829700f241a433e41078e5624cc49c893118a6319c6028b4d176a2e5c73581eb020e04d689981ff1615041e2b0812714aa041c5988a828243001457c8aeb000a268c2b081270e5624cc49c893118ce37bc5a68bb5163207fc09a88870a5614bc4ec848d1fce2a245e38120826b00140ff85a905ee04d45448115164202420a1c039036600145758acd27262be402080390e5224cc49c893118ce37bc4438b4d176a2ffc74d8cc9026b0bdc027823d034a07ea027c0051346296c9d88134808300e4027814308e606cc00289a314822a24067872905ee24cc49d8b011de2319c5e18c711bde46243fb852d243e2754104820b0f4a1efc020818b0f9227c49ce854c828700140a181b3000a1be4520800515d61ca44988bb512722d34198858f0ac211cc0ff8175000a1ca449c8b4d126637bc6388bc318ce033c4d18b011b0a152417e8439014e1e84483881d112e33d4344908b04ba438469c82930d81013e002804f02872be44d38142809f013c0d9c7291266319c5cb81438e5224cc6f78729126630147358c67180e52bc4da89d516020bf414b825b175d013e00289a314824e4c5758acd0e522c04499893912622f0c5a68bb517fe4f8474d89690872029ca6389bc80730014539897714d629d453681430ac200e4531843f0e522bec499893912621aec6338c05169a2ed458c8db9009e049c2c98d29091a4d4452f81b3047a46445138d17042a0fc20d9c41b08a636442c1404f94da298c3948939169a2db4535805f000a29cc531872912622ed449c8b4d1b7224f43dd8933180a10fc57d86bb052225dc37c804f047a289451389b91a0620f48ca8188809f00145158a7314c61ca449d87f712622ed449c88a312662f0c21f8977148a06cc0fe89eb048232b4459848d0fa246547364039800a29ac53a8a6d028629cc4bb803914be1cac1f78933126230148998bb5009e09448a092530526289c12ac093136909462c7848d2925013e0028a730e5624e45a68a6d12622ed40ff893b0fee29ac4999133180a297c2398977145604ac11e8c2f29ae289c02794871a0500e6002858f14da29d4535897714e600e408a80910bb61cac6c48933127224c435e8c05169a2ed40ff8b21144e340a0eec1dd0e5100e62c7803902eb14ac0b54039800a29d451583310b1e14945368a6b14e605d411e834f16021ca449c8b4d12622ed40ff8db912761fdc499913318ce4e3c10a842d094a126c01c84530d124aa473f94871ef230f210acbaf0cf20a4410a4175800a28ac5398b010e5224e45a68a6d12622ed40ff893b0fee29ac499913318ce163c2b08977148a4e3c7c389b51a0622548ca811702ea0b34447829682eb33c42ed816a82870014539897714ce05d43948f43126624e44988bc3180a2d345da8bff296633240a18d02845b00141548275050e0b0c19a8cea83d70824395893318ce30146388def1cd6288c18c82970cf907a6396893117fe2ed4664831e83bb) (q (ReplayFast.packedGroup 6 0x13c5768bdd14da265c000853b180a0adc7358b0d196a2a5c35d85d7016e27340568177014a05fc0c8849f00da31ac247906717562a0a05bca6d0df200040688ac70b0e30147358997161a1aec72487af1002012c48a87c9137231c41d682b7110a319c395862b126224f46298203176a1eec1468a0520e20f844438edf05fa029c30c80b681a31cb40338930816f1cac63789310dc62ed40b285990952170a03ec6bd0e9a0a3c33d40598e5624c45da8939169a24cc02c83a717bd016660283a503fe44cc68189d12199013e0028aeb15f229cc4d1803d047a0004395893912622d345da8db903fe013c578877d1772320c63781c107be085c0d0404f800a1cac4988bb512722d344998c7118ce29cc4d186f9009e01f456680b708fe123428e8058816f00140ff8db910d231c453989a3164226f403d8a05106e221c06882f705fa2a241648cc101222aba03ec72b12622ed449c8b4d03fe36e47028040809f00144d182fb0406262487683150cf619f40c7820e80831cac4988b1912722d34499821d17620b2417b8c63110d00f6083804f000214ec39589331262319c6028c7117fe2e5c735803d15da2974104913518820eb465a862b062a01042c3859b0e4627345678ab1170e05d201ec04f020e1cac4998c051cd6319c5cb8931176a24e45a68c71000214ec01e805f08ea36e48998a57041232d409580b680bf4c4c573403d8e5624cc6028e6b18ce2e5c49e87bb12622ed449c8b4d056e000403e803d00be292406383ad20e2080202fc587021100f689981ff1b721be46028e6b0a76048c10481090b3e22ec100803d102228d201ec05f024200f2091cc051cd6293c7028cb51a061f442338220821331c46028c67080901f652a807d1969041e002804f0002489c4bb8a7514da29143958933127224c46339133169a2ed47c38db9020e29840848a670b0e048c095847f035504ae3958931176a024c4da83b117bd048e53a872b12722d344988bb503fe36e4522893318ce3e1c4bb809114be46440958c2f1a32094430d8cae812300142c390ab218a469c0088d4507ea09ec1c593d708a2066c04884b3052904265308a750e5624e45a68931176a07fc522893318ce3e1c4bb8e051a0605fc1d88d1918160f442eb85e102ee0294833806c820f013c53a8a6d0e5624e45a68931176a07fc6dc8a451266319c7c3893d0f7625dc1b9942707b241c468c8cae81bb1c8c1838cc913ba1ec44e28e41115e1e84256842a809f00145758af92762296c53989a300021cac2098933127224c449e8c6718e230545a68bb50f7619f46dc81ff009e2bc43be86851772320c8858c6f0842070432081a0809f00145758a5b276219f426481ff1b7229cc29d86f901ba2a740278e0516422b34032c47f08bd013e3d8890b0d820ea416f8d8300ca013c097824e81bb00144d180dd073e2e4a074c531158903761d08f0081a3001454e93b302c5033e35b85df1b11027e30a8d9c80b300144d18a9d27660be41cb8bdb1b023154624809f04b241c420c82b31a1620ec173805500b226bc7b681cc8193001409140b780822732033cbff176a14c430a8fd90d3a33244938350809f015410282df166e0c7420f82fd03c61f8406a40418322064c18e400388f63f72000c0050002000c0e5832b054a0014143825700ba176c358824719c21d2c4a48d9f117a310406e8005050e0174766825680070014000800314ca2adc55f93131575000e00280010006264c5718a6b15be4cf456e8c0b0e56178c2ed8933127224c46298363180a2d345da828d047207fc51240038002000c02e80270e5624cc6028273000a1cac4998c6700ba14ac0338af080070014913872b126624e44988c5318ce2d345da8b9700064c4c6028e6b15e604d45734003800a489c395893318ce2e5c4988bb512722d346f7877d15e22be4575854322121daca6381ff07be0f8c0b387db034203a411e804e800300040e581e704ae091c001828100c60104010800503ce0a1c16186f904ea02dc297852d0192033c10187a501a2082c0c585e30f9103461da85e52191033e7768b6e8193001437c82c3050e09d405b852b0a5209f4246852d0a5e033c29f823706de3b6415491b9019e034435e86bb13720fec3f48def045621747978339037a042205bc0b716c6041c441901f206a227c47c85e311d61af40648b6d16de080c0a140418082008413a4041800a095c39180b711f22db444f828705861be4020907f0a921af435d84a08083001417e82fb0e46095c14382c301a20c445e290dd0bc62524735814280070084000825704ea079c0e580030081062e29789d5052e26d42a68bc9295d01060028247050e010400282870366091c0c582c3065e0694297852d0f921e946f7820311f2255418a81ff10a62c2a0d9c5e30e2506964438883108e23e44aa88eb12860a340ff94af1449062e1da85e501a2451a001c005048e072c143800300831af41d9820b2375000e00281cb03ce0a1c12387230006255413a88f903fe0bf417d80410586062c21c8441052e0fec58585e520c1062e00281cb048e0bdc15482fb050e0b0c0c58713196a322c510418b8bae176c2468fe700f1041e1da85e501a2402a020c00504fa14a413a81e7050e0b0c7a18003118e23e44aa8cc91b721f440208337110625244758e6b1446) (ReplayFast.packedGroup 6 0x9f42988285004e0be400781ca852b177c2f089b514320a52150c001053a024214fd15707250a763189362852b20bc7ba429184fa453411b428fa342091a146c48d091615ac2bb428b87da4332143d1c5051109de246935084a709e42454247815a15b40084231845638a419e80f9019508b6084825924f5085e0bf91ad0211082e1fb89628413121c3b441d783ae048a0f2c12b138a132425f87fd2262152a0ecc7a90076088c7f6868a83af04bc084812103ab316466f41a9980a1eec71890f082e3184498541119a8a004424881e5022207620a3c525028d055e2eb80d4829b0f64498814d176a0fac68b40d5891a2c5c25740bf8042024601e81a1007a09d412381430586079c048827d017e0aa419a82f7165e0a34299885f1a9e3a6c58840bf807a09d416181430396091c19786f9050e024413e81e7050a000429d81a90c2a14c40ab80bf059608246ea873529f21aec10b85e1012e1f2419087e312ae25744298d4f108e1eec69c8e9b05fa035440889c4817f00f413e80010586050c0e58247065e1be41438285035214c430a833103ce08f410580be82af0a1413a81430bae499c3a782530d8e09e44a489430da61b7c37086ad108e2ed444084a705fa28243b640bf847a00f413e80010586050c0e58247065e1be41438285035214c430a833103ce055c11b8171017e0a0422e88a91b6e34f4366885103ad05c658683e712920f446cf8277253a19e205fc525045a0fdc0ea827702e202fa116c6910a4a1abc8d3871b05de0c320abc1570001085e3a78c931292250c17d82fd10a643744408cf30639082e2cf859b1e8608dc140885108ba36dc3668d3d03af1b8410b41a988fe02ae05681770ada1362048c03d03ce0b0c0a181cb048e09d419786f9050e0a140008587015602449eb80b8815709d40a182c305520cd411682f707de06a46358b2f19d208ac055820b03ae14dc502879d107e0b9c118887b180a1d3472486bb1369075e2c3847f03ad0a1e17c82b707b221ec4aa876d04621dac67490711a160acc104820b08cd09ee0dd85bc800b001417440e5800a0392039c00500e509de002863a84e70014a3d426f800a0f1a130c0050ef9056e002815a84bf001494c425b800a10da12cc0050da10956002836884a700141b24251800a12d2120c005221908e60029392845f00141ac421f800a230210ec0051add083e0028f8a840b001464341eb800a23820e8c0051f1d0736002949a838300146fc41bd800a53220dcc0050aad0696002926a817b001405e41a1800a0caa0cdc0052795062e002831a8313001483e417f800a4eca0bac005267d05b600289a282cf00141694163800a2a220a1c005050d05060028a40827b001455f4135800a2bc2097c00515d5048e0028af8824300145574109800a2b3206fc005079903260028ae2818f001452d40b7800a2a7204bc6bd081d00f6002803d13262b8c5358add012e2b7c3948933127224f46028b4d0f763fbc05b805d019e39243e489b9267a2c3410f80c7158a14c49d58410818f001401e8add15c6025c56f8729127a1eec5358933180a3fbc4c980b700ba033c72489b9161a4cf410f80010b0e18c42bd84530fa502de002803d15c629ac56e809715be1ca449982b7152a30147f78931176a264c57286a10ed218444df9375161a175c35b812b0a39025e010809717b9029e23f84ae812f001401e8097158a2b8c57286f915ba29ac4c980010a761cb46028cb5161a132c15b888518e224c449e8c53176a2ffc3dd828d13b63814a6389c50fa2222444588ab10121afc02a8d830522179c0f1869f0c7d025e5ee8005007a2b8c53582b7152a301465a8b0d0996175c63880010b0e4cf437c8993018e34ac14881b90639017e24c80a4809f0744020c47906b500f6000853b007a0174013804f00be1cac4998c67180a31c45cb80411c9202dc0848e6b00962c3441086bb0f92029c0908ac90b0e038431580df012d029e1d682090cfa18ac18a859b014e10cc5554041800a000401e8027009e017c395893318ce24c458c8939169a305406480410c62161c5fa857b01e6114c342929907a2334c9ad8a888083001411e872b1266319c578925d172e24f43dd8939169a247c02e8acd0a623be44438d5b153a0bdc54483f9023647e40588e2d03322e5434388e1035a118c160804082370fe490b913a8193001457880270002296c9d880c921823e2c10d8225085a2a249af83f9237a046c1a982d7028204442af81990c961e12084cc67056e2e5c05b8a98812f04f435889c080bf008401e404f800a2bac010805e807b0014000853b007a08f40278097244e1cac4998c67172e017c05b810715e502de3958933180a39ac63386b11aea2704620874d273a080c0c984df1c01025e027803d000214ec05b872b1266319c6028c71172e01f40848a75056e2c3465a8a9f0d76175c0918177139a02b424f8b51234e123c54580970021048e3958933180a2c3435d82b7153e319c03e8c71047a392402587c91042048456785870c56080c502888705ee2a2c8558393234e025a090c72b12722d3449985311ab6221c17b80a708c22ec4845822e82131be411e81078e5624c45da8939169a36e4499913318ce301403e893d0f7603448ca83e31a321e7c0c440d183fe36e4100807b0762210c0b68c0a816f))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c5738a9900fa43c402589b50f9202d448a8a051592220c5c3830701861e7209cc99b03ba2aea09bc0210009044e089800082330bfc740833b01f22532087c45d170e45340ec410b83ba28ca076ca7715222a342988178814f195463d409987ae1aa2046c0d9029d0016046800502da04bc05b8123019204243958933127224c46338bb517fe315410b861100b204f411c809925210166000847f014e11540418d2c800b02340028aed134e2b3c54f8ae50e5636b449989391262319c6028b4d17fe4e748a190f100fa01647968ac113be17945c68097136a243c0618b2680b300145728aed0e5624cc6338c0500fa2a7c8a18dad273a24c45ff8939169a023456789a700b2012c2988b870bc2245444389df018626d406ec3070f390166000853b126630146338aed00fa4e7449d87f712622c6449c8b4d0bae2b3c4d389cd283a34640c8818d0b62290c1e88139026603cc0488ab108ba00ec3448a5d04360d22002c00515ba4edc5dc872d276e264c54a8933127a03b460287bb25e643c44f984cb1a5500160028997152e50441ce872d21aa396c498893d01da025c5da87bb13ea105a002c08d0e5624cc49c8931127a319c6028b4d176a1eec5cb807d1b72001402c8a9126622a3c5138e05063d00163958931176a24e45a68db91266319c602807d172e24f43dd800500b3016406e8e05040203b61ec8d1881bb0e741ec90711a2d0016000853b0e5624c45da8939169a07fc6dc893318ce301403e8b97127a1eec49d87f72266023454880051c0a26f410088910762302c2eb819104420634a0e8a2f0272327412282430cfa3eac0e2409993be2d3474d8307199236141f582f501b9024614d8000811b02440468561013203b456e8ae5152a2a0455b839d05fe1cb4499885b029903b604880991d4e02340768ac1153e2a2c1ce82ff09a61cac4998931127a34646338c0510d2462458c87bb00fa0de41bd81f11d0103b604880991d4e023408c80ed132e043a076c09101320464753808d0ac21cac49989391262319c5a68bb516322e5c6dc817d021603b208ccea7152e25fc53b80050e5653e40448933127224c468c8b4d176a44dc1004099812202342b080b7024604f40b182ff0e5624cc49888870a560fa417f8bb51632278c8748c49013103b653d925905fe03b204cc3f10fb5024604880c9025e023409e8123016e05b43958933127224c46338b4d176a0fac0ff817f013219e421c8241017e14ac14589df02e6221a04cc0c9025e1cac4988bb51772315449c8b4d03fe0fac49e87bb12662f0c09e89f30132024c481816e8133009c064872b127a1eec4f9893b0fee24cc4348c67027a05b42b082770fb602fc06a814103be06ec0df81210bae04dc0e68d7b00761c8c08c81ed07010246046809115ba2b9454a8993276e2adc5dc872b1b5a24cc49e8d190bc606a2048c08d01322b044d38a9f012236b435885d70bb62bcc13b807901a902660468099132e2a5ca08810f9572042e1ce872b1b5a24cc498893d1a32178c6028bb50f760e9462a8d8120e239c420b40998e5624cc6338b970132016405f80d50bae36b205fc58f02d50266013872b12722d344988bb503fe36e44998c67180a01f45cb893b0fee44cc198808d0ac22a3c002812b144a289c13b876d1a2e1f243e68099145e077c0df8899110e04cc08b80a90fad0246395893318ce52bc6c485db0e5624cc6338c0500fa24c46c4874d0cf20e9c7008439136a043c284408d817e024409780b70246031c046816303122c6a046c0b70b0e048c046872a812302fc39589311632024479a8091017e1cac4998c67172e24c458c8bb510d230142b089e7021606d40be8a83299e0e742db8e0e821700042c3847f1c850246000858701222a7c0858dac8123024405f872b1266319c5cb893d0f7624c45da8c05036a0e741018dac836b24cc6338b9712622ed449c8b4d152e292454a91331b723e1c09540918b0e11fc0488558817f02fc0978123016e05b42b0872b126624e44988b4d176a2c641f581ff0542058c17f89e323960fc4443822b03690a86000872b12722d344988bb503fe02dc1f5893d0f76161c7398197047a501c1ca817f01be41c45dc841704fe38aa0cbc00104260af20bec28b00b23dc454093e905fe0fa48e581971dae113a05fc58702fa02fc013823d0e5624cc4988c67180a21a45cb82a115ca01f41ce8c170bae17842ef8555085a19f400d830513be07b42dc837e854324f43dd8931176a24cc602839d182e080e87883d9082e10642f085df13e626e44fa417d847a001205fc23d000a00042c3847f0aaa10b4a0e848d0e5624cc498893d18ce2ed43dd80bf06c619e435880a715e601e47ef40bf8ac20e7462a90711b020f6420b84f702f9024624690ab2696127a01ec67f000100160028a9712fe2a7c54a86f9020d009e18580018002024401382a1007a0aa417b80bf054a050c02e820304fa14c48f181ca8407024401382a1007a0aa417b81e7017e0a940a182c300ba072c5fa86b1161e03cc4a4894b10be353c8258847123e334c10185390a6e44043d084028543024402e803d054209f429881e7017e0a940a1832f0586009c15383f903961ac45b08b0f291a2704165894910ba23e408d8847209602c417e86d306d50a9e01e8143017e0a94150809100ba) (ReplayFast.packedGroup 6 0x10e44b087d903de092a036c00100620234395893117fe2ed409180e700da01242cf817901fe09648d681090ab240ac98440ff80020d5c0a780f3022a25c4084406d80621cac4988bb5024600142d1806d00a209648d6876d0212039630894928063023401880e50e5624cc6338c05031a03fc5728a5d15622b045458a2721a6053457640ff831a0394395893d0f7624c45da8939169a24cc602817f0322302c6c48293024e03fc6338b97033503fe07f8ab68337049c07f817d95722c840be4191824e176c2f085df130e2adc53d94d716421ebc4da83df185e203c3b581e3058d05fe002811102fe302a0c6c0310b3e04fe09f800082f3000423f941c81cb00c4046804101a203945728ab1158214ac2ed8d7a81cb0004068867f01c900c60468127031206340c8817908e61be400081270e56062c0728933127224c46c4856118ce30545a68bb516322e5c0cd8a5315ba2a049668b2100623dc41ef90e7067e1f2c18181608337302c149812716420ec404b82010f824f0452a8a1d007e3fb43b54191831a062400080050122499c30083b904f20e2c8088755096647ea0c6c189011a049c0028051014e05e4072c127031606bc0ee87291816039455b8ab9126624e449883af07c60ec45a68bb50401029e0008357236e3b3c08a820b014d062e2ed85df130e293455b8ab929f21cd409540518002251482b82a3077601420c4c001000a05dc00b8481091645442b2417f872a05dc0bf8016822306240024017802e0002020c00502ee04442478040831300042eb801782ee005a0bfc253072102ae00285d7015505f61d8820081a300041ab90de80db00040739311092e1264036817700d502360008127047a05d4068816d0192048c3de813d0a56023409082411af64d0c4bc8729126624c46338bb516322ffc590817d04b2058c93d876b1892047c1fe87ea82fb00043de813d0a56403c08486150335023600080d1024605d41b08043079216a40fd822d24620232068c0010f7a05d409380d102f3269c0ee8ac081a300043de823d0df2049c3948933127224c449e8c67180a2d345da87bb172e34a455b8ab91642535c06840ff8a5603fa0bac005000211140bb848b002f005c12384551c0505ce24684ae814b00140bb80a5072246841c68c4b0d560d6a052c001000a0e548a88c0b0bae02920b5cac1156e041c55c415d9886266a0a6c43f18ce089433e8bb12312115c4ce41378712077207fccf1003a077207dd0df000103b600082d1098d001e5a6800681bf00043de85871ce6065c19380df05de099411a8392810b021400040e5987a00e430a8ab281bb146c375871a80b3184402c40bd980a47ca05bc52903d101ce00085870b1a423c039855480c317842ef89b501ba0a52028c00124ce111c036400580a203b4097806104e6048405e81410212001402e8531026e04d4398819d126624e449880f701f603f45a68bff170e4aa40b1812f01ca0b22030c0ed017a0144084800500ba04dc09a812f016e05b42398731126624e4498893d18ce2f0c442891f0f7603fc030813c81ff05043988931163233dc02e893d0386017409781350e6224c45ff8b870a6200042cd8163025e1cc449e87bb12722d34498816d13be2c0418380e5018e0b244ee8e73003e099c1ca90a481cb04bc0648731127a1eec4988bff12722d344998c6702da0b9404e857103d61a2484580f30196086c3e8835307a2004c87f81a70561027623089dd12c242da037c0010b3612dc739801e80a303b405b800500a21cc44988b1902e618c45fa80f3013a0a7c0b1405181da02f40a08137026a02dc097800500ba11cc07f813d0e5224cc49c8931127a247c5a687bb029a009c633805d0a5604bc0b680c901ca01bc4ef80b5110e19e48808050829b05742ee839b1acd03fe318858f17ea392c2bd80f308a61ca449c8931169a2c64342809d1c5a229c0b140bd81da04bc05b800500ba05340848531017a04840ce873101e624e45a6800100ba0424298812f01ca08141ab8b76817b03b40a68109026e001409780b7026a05b402e847301fe04f405e8933127224c449e8c671786221448f87bb00c303240138bff170e14c416289df25220c1c030805507364d0c133812c81ff00042d480ed01fe1cac4a29057126607e40ba8c67041e10b427e414d800a03b405b814d02d605ce09e87291266319c013805d0a56032412080e5016a19e20b5cd9117e9053600280ed016e0174089816305fe03fc113813c81ff00043de818a81db03b409b800500ba1cac4998c051cce176c5478ab722862aea076c137000a1cac4998931180a2c6473385d702e6053420380f501fe1ac48a18005026e017454b821d01da10b481d414d82e6001402e81370e5624cc6028e670bc2177c2eb8c67172e24ec3fb8939169a247c07a814d02f23fc44da86a7126630140b5893d0f7624c45ff805d02fa05fc562839d01322e1c13387d082ff24cc602914282fb009c05a90f082f300045cb8a97152a28bc54691ff220231046f4874d00fa07e41ca89b5280e0cb43e88a490182077c64e414d804e04dc3958939169a24cc6028c671262001402e8a99029a43c41828e63016a2b220b9c1370e5624cc6028e6702df175c04840ff9532112454280ff17e905ae8a18a38829b009c02e8e670bc2177c5cb8bff0eca)) (q (ReplayFast.packedGroup 6 0x24e45a689330192058c09a816d0d661ad403a83d107b60f740978225010a1edc34481090dae118413889b2810b097c3db4075800200c409a82e502da00141b98ec121fe0632020c00101a201d4020823d0062000401f872b127a1eec49c8b4d123e24c449980c902c604d40b68085027a14ac0978c67220219ec33c8883231210e418087ad0f422064201896d022901d6000807501a304bc0208001021214c4018803f0e5624c45ff8939169a058c09a816d246a220c1808303040604f491d80a193ba36d203ac031007e00043958041010a04f4295813501921ad43598933110a2f0c498816302da049c8c48883060204342ee93430a8e0904679859701c901060188001007e04d402e812304b201d201fc08d000200140208035024606440848615007e04f461e83d11d5e34ba03acbb9025d00fe04680db0406048201cc72b126630143a683af18ce24ac580402d958a18543ba40018142000401c802d00620014068803f020a00d46c4872d03b2177c2f085db126624e4172807515662ae455b8a7b18ce247c38386d710ca3f72082c0d1014204e2068c0a1000200e4016803100ba087c0dc83890e5224cc49c8c67180a247c4518b4d020a04dc1b18367055647bc0ac40a18b3e036c0008039006203446c485d70e56157c4998939085a301460a874d072a085c0fc85ad15be2b7482f8a81217e294a000c039047a080c00081f5040600b4018805d0142041410f81b9071204dc62b8366800300b40028331014200041018139807200c426d81b8814301740828203047a00b4018821f03720e24018805d005a087c3948933180a446401c8e5b178643dc49e87bb12622ffc6338529000a0dcc050813706c604a46208013252207bc00d41378072396c3948933178643dc4988bff176a14a46649375075e0c7a082c039005a00c4579899b15ce2b243948e5b126624e449883af07622d345da8e0504022b7a01fc031024e04e201cc005026e00e401ac08d07f200d201cc1370eca041401c802d0062049c3958933127224c449e8c15169a2c643dd815d0d621ae482f8ac515022b74529853110ca34cc1128ef7007e092418087c1102a047a0aecc6702ba301456f8a5715ce2a14564842f0d7a1aec02589b3044a245434484f508c21b9401482b3057e43fc3e44137820a00e4018802d043e4ddc09b86150e56036c4988bb51f3e02340904105805a00c402e8179043e06e49bb83890e5214a44998939126230145a68bb51046289c70280d30d724dd418f40d395be2b9c35e8d02807300c41018a0301a6017401681270071034e06980310406280c0168127043e06f49bb83890e520f7c498893d1a3230f45da87bb270e04143b589f3136a1ebc6858a1281a700c40028203140600b4069813700030fe408d800125c6063c00841378062280c0168127026e087a069c06d005a00c4002805d043e1ca44998bc301a6175c240848b1a1e05fc060821081a747c4123402d8322073c016803101a608546c4872b0bb607644998939130e2aec55b8ab905ca319c602891f182a2d34477867928be4404126847b209908560698191039e00b411e81f59b12076601885db0bbe17844c38abb14f62adc20a8ab9126624e44988d0d18ce301448f8b4d163201f488089b90036100c1f240d3805a073c0188a030bb614ac09381390d621adc35c89930e56302c499888501a50646002808d03223b3c10587f318f5073e002828d04f203fc2c0402d800a036c10181791f9220b430080ff039a069c0f494bd00d606bc0e7835f0d5a00b4259418f87ee0762069c1271a96063c02d87c9115e1f8c0fa80d282b344049c24031804200c2013c02702b106c60138214800306c4000408181020002110c341000108764978000816b009c05a4217a0320002086c0270219084e7218000842321d4000420d86ea0002102c0271b1d080e3de800083ef009c46941f18cbe00020f4d057000107961e480008107020c00041e3928a000206cc0d900010776739800081af009c06b401b804e006a0eccf4b0001073660e800080d701ac00041c599aa00020d2c1a5000106fea568000836b111400041af9c5e00020d4d3530001069e4db8000833b0bb4000419ba5c200020c8d1b700010636013887082ff45440004161804e200a0a6c0270fb1052601383088243254c000411f804e084208ac02704190446194800081a7009c06940ff87720002073c3bb000102ae1098000814f0d54000408d86ae0002036c361000101263958933180a289c4988bb51642494c8a082930a56176c5e18149110a00141b983e127823dc40f24031804e049c046803102461cac499893117862ed458c806d027a029c024824101ce09640b18c490ed602ac590852b04a249ec9a1811f03ee1f7a073c13d02422ffc5da80c9024e0cc40738b2104a2030407f85930212208c8d6861512e20f847b18bbc81cf04f413b8239022235ea053c03100da04f4064808d018e1cac4988bb51266048c09380a704b2058c624876d01ce2c8430a812f298e02243e5918902c1039e06380a7015700040b180c7000a04bc044817701e6273a053c4730e5624c45ff8bb5127230544998bc3024e00141b98331014e04bc11c8109298e1a7466487d1137a221c3df803f01ce02ac4b880af1779039e0138109027a05b41378d1b0152) (ReplayFast.packedGroup 6 0x302c3578293072a0ec401c859b0122499c13c8bd5072208740f886eb02aa02ec0fc86ad0ab6129c21685c10cfa03a201ccc05000201240278039099213149964065800a00c400180330df21cac49880671266319c5cb8bff176a24e45a688a3182a301402fc5d70bbe0244027c049298e04aca6b8ac519be2a9a024c00114ba290c567810f156100e659082008067017c0bb817f072252f41104031800a01942c381dd005a00642eb8212805b0004015c081027d0066001800105d60344605400380320174001801d8a56176c00283730e52302c678893307620ebc00e8bc3180a2214766874b0992016c3d788af100244c421182868007000c00c802100ba08f40008005130e28cc55d8a03156e2ae439480cf1aea34344998939126217846338c05123e2d341578b190e9a01f48808395136a26e400d87d103de06b444182310332052c0158a7a8033000c11e8001005a1ca44998939126224f46338bc3180a2d345da8b1917fe1eec5cb801902b6087c0dc8529296600cc2ed85e3006206f407e822f191a00e472d83af0f9226d440b89e1005224ac2308adc807300040ad93770e9238141ef859501a500ce0dc8729126630145e194b30a52319c5cb8931176a24e45a6874b18164ddc22d82931c0a1a7451280b7202a034a018c005014e175c28e8611048e34bc1fa82351c210066001802d0e5224cc6338b97047a1be40b5817500021ca44998c67172e24e45a68885180a2f0c498800506e6052c2ed8ecd2282019c0858a27075e15143a580c50992006402d87af00164aa444388af10020a242798032805b000c000800506e600e40ad81b90e5624cc4988c67178630144428bb5172e00b401885db0a563b348a0874b1fa24e3c06283af26ee132402d87af0092006445788011892002c2559130805b000401c872b1266319c5cb8931176a24e45a68c051786056c00181b9000a029c10591f10022138c01685db0a5645043a58fd1271e0a4c9bb84c9164226d406993750fa100b60bb802c80731584001823d0df200c401c872b126624e46338bc3180a22145a68b9702d6176c29591410e960a4c6948ecd1fa2289c06284c91a5602543e48d7b110e10e40f9889906022bf43448a82807300c437c8003047a029c394893318ce2f0c6028b9702d63b348a080c1072a0442019c4ab033d00c60028177014a00b6053820b1a8a013c0084003805a01740428003047a0004002802100661cb449c89311b12247c5ff85df0bc200c451c8adf15ba2b148a689ab1bd22e1ca5a40318e5a24cc6338b97126224e45a68c0500ba36242f085df1632000433d807d003626e40f78883006214c40d18a35159208c45634033814e0fe408d834d016200cc0cc402d810a000c11e8001005a056c10f8d890e56396c2eb8193126624c41ca8c6717fe2e5c07285310bbe0ebc3e4881701d606f404f803915c903ae053821c81cb00140bb828e805b0214001823d0df205d4072872b1b1224cc49885df0bc2319c6028bb500ce2e5c3a6802d075e2b945678a8b0f9214c440b84ee81cb000c0538e5b01a30e5410e40858006020c4828d888063362439585d7126603ac2aa40038002000c35b86b90d6228e44c98add00622b143948939126224f45a68bb517fe1eec042805d0a6245345c3809d150204c42308b0106020c0c5d389dd05ba414a04ec005014e46f41fc811b043633fc05840858d622b7437c800526ee40246be861108fe1472018c0030d622b7437c8005006202140de8dab26ed000e00080030eca01740108a3d13362b9c56f86bd010a2b243948531126624e44988887180a2d3458c8bff170e453402589150186027454280fd06020c0c0c28db4813b00845648ae7000a029c8de806f04363d4a042c005000202d4035c083105a2fd400acffd00d5000e11e8003002a08f4000872b126624c46338bb516322ffc5cb807500ce02140168a8b159e290c6ce80fd0a62184c30b8b0122560c041818186805b041c0164067958e019c5764085802a1cac49c8b4d12622ffc03a83311266319c5cb8c05000a06d429d823d00020dcc0428acf15ca290c29886bd0d76012c5c3914d1106245409480c31a32025c3e481b1138a2244221845d2115021611e8107158a07540b48aa680eb0014020c1b50b0e499c109403f8b0e084a018c0a727ae08741a6808302a1005611e817500072b9c56f93771336041a000c001007e058c0188135024e03243958933127224c449e8c5318ce2f0c48f8c15176a2ffc3dd8041018e0b9404281c111de1b4c2758015021203443b2805d013a0394001813d058a48ec03a82070465000e0188001026a0104063803f0e5624f43dd8163019224c44998939123e02140e088ef09d6049c5da82e518a6319c36980150212034404e80e51d820e5487f8c15042e07e42d6824f0982000a072c76507b60f74654409d800200fc018872b18a624cc6338931176a24f43dd8041018e021409a8939123e23bc0e086d309d600540848b19169a03240b1816d044a19ec07289b30d1207f41ee830301390346091825926ea381487f813b083900560008031026a0b9406481270ac2034400a86310f0a0f44072c92d0cf2130403a4015824609649ba801481a3058c02e812304b24dd4617841d232a1f6a042c0010082031c018803f0e5624f43dd89311632))) (q (q (ReplayFast.packedGroup 6 0x25542eb886909fd00962928691008612941e58ca3095d008e002800300020a1413a83d9073a072c011802504fa18548d291ad242a484c182895712aa1af42eb88c910d202440308fcd0501009600080050006008c1428203046e09d41ec839d03ce072c2c381dd1caa0094154837100520a041f7802d135a186c30c89c5012e17840f08f9c805b000400281e7055209d414283d913ce0db445489570a7214dc42f811880530004002800306e20aa413a828507b20e742928691003e09fc177871b0da60954a068d5712aa08ac4348ed700c1009605380de80470004142820304ea079c00ec47f0122000400c827d0a76072c1408059000600141ec839d18aa48540129212803311fc2c380308013000400482568027000412b8b63050100266588280800b000416140038286000600180190012008c09a8001028204f43948933025e017429580c91602007449e87bb12622ffc49c8b4d1146247c5e18c6702da00140098109170e47bc07186d9013500762958386800b000c0648019027a002401181350e5224cc4988bff127a1eec097805d0a562c040098939169a247c4428c6702da001488086d7016a07ac884816309e613b41129189199616f2002c0030012008c09a8019027a1ca449c802d0ac224cc48f8c6700ba1d94064816d000a0dcc3e88029003a0154239809a805b2d341579235016a058a014cc670f9601c416a88010bba01a2009c05d000205045e184b90a5600140b68373035a01dc71a8199021218c43c292db07a2058c009859523120c040c681930129008e0108009800600040a080c9003204f4396893318ce24e448f8b4d12622ed449d87f70012008a013c1e121ee107a011c135024605b40978261190607fc12d821b00a60f4412c804d03c2033401181328013000c0978003003204f400081410e5a24cc5e180c9000a005c25c852b024624c45da8b210df224f43dd893b0fee2ffc49c8b4d110a319c0b683731b7207fc049807b0f6226f44e28b011206208444d88af005a042401380c7022e00240b087a507be10e400986c10cf100262958009015202bc05984ab0a8e094409985c30bae163c2928170804f001400b86f9047a00a4013402d800a0dcc93d814512e1009e3968933178612e449e87bb02da058c12c830101de004c2ee8026805308f40028331014e47c412e802f1762114c50d401d8006006409e852b0e5224cc63380c902da090421e40198006006400e805d025e04d400081410e5624c45ff816d000a00b40848531229a2e1c58080330db200dc4de8163005211846da4033803200cc0e38001008a000c063812f026a1cac49c8b4d123e07ac82e845304e6143c2cd84a2806f4d7c1fc8e2d0c96194410940338006006400e805d025e04d400081410e5624c45ff8939169a05b40168109013a14c48a68163160248d41808303014100b6002800101c201aa00ec12f026a1cac4988bb512722d34091826102ce2ee46448c830ed20f4412c821b0c22007408482730b361854000800508fe02b4a0b8558803b4f5c1a940198032000c0108123019200040a0800506e604bc3958933127224c46338885169a2ed45ff8db903fe2c844e287cb11120074063802d021214c430a927b013e25c458080af029218fc50481fd0976083a016c1230b0e0774016816304b230bc11280890c2252dc5d8401d8042006400281b524ce01d404881d6803300140ba8032800700dc00c805d0006000401c872b126624e449d8c67180a247c5a687f7172e00746c4874d0bbe17842ed8abb14662adc55c8a4d075e440433c88ef055e26e43e4938508f627143f181df01ad007600e8a028073001400c800300021ca4499893118ce301458c80391b121d342eb8395007e08840fc94bd208e0e2c33d8a8107a228e45298add158a08948b5403980060004394893318ce2e5c49e87bb12622ffc49c8b4d182a00dc00c805d0072012451c8a5315ba2b7c562905f1356033c8a68b8720a652d43e482290446205c08f90c08093000c00c80390e5224cc6338b97127a1eec4988bff163224e45a68c15180a00dc002805d0eca0dcc35881d10d7a2b9c025891502ba2b241988531170e2c040618049014607da024cfe303fa3c843724039800202d45fa82eb037d00de0108018806301e40d540198062062400c801d037100660c480010062056c001872b126624e4498893d18ce221448f8bff0f762e5c00c821f229a00dc52e8ae515da4ddc57982e51f0e348406780cb20a626e201bcbff229a14c45da800506e608ec4b886151c821a741f080f70b32054c50488890956015c2ef82da803300c40c4858703ba00b400c85d7012201ca018c003000200c40278189029600e4394801d126624c44c38a33156e2ae45268ab32266012401b40398002000c5608a5d15ca269c5768a43159e176c4fd8be30e56110421c80cd018a24cc49c8931133a319c60a8b4d17fe19ec5e58e35170e025c4e2401782ee005c01c848a809f00c4001872b126624e44988c67169a2ed45cb81cf009236246058293003a2b040be8ab68093062c6f2403981fe1592018c6f9000a000c3958933127224c46338c05182a228c5a68bb517fe2e5c018803300ce00e402f801880730014018800300661be4395893100ce24cc6338b9717fe2ed449c8b4d1146305444280651b12) (ReplayFast.packedGroup 6 0xa040fb842500a2057c08083e3046e077c3e740118002072c13e82750c2a14c436980190022175c93380ff04f20e441c5815507a216fc89391ac8033036c07a92670c0203fc0e68279035e07a400c4013800209f413a81b50406499c0088fd912ae353c5ca8091050100460008003003a535c13e85310dbe1b84008874b0e9e0ec40094011800600142f085df1372004200ec00104fa2524464809119be0a02008c001046e09f42988010802700040018005046e09f404b801190a22712004c00100060014003837303ce072c13a8561002208dc00b8009059653e439a801304ae14ac2ed81b3004600a41ef8225003a26e44da89c5012603e47504029800a000c29585db004606cc39a94f9005200744dc89b50f9227143fd8cab0126186c4ab8955108e22147a6819f001702cc0a6800b095500a6002800329f20f8c51289c5137a25244a789b9113222f46a788470762078406681951b7602cc134814c80473dc436f895712aa353c442807f0d09006e002800307c6176c2958a25138a25244a18097117a2204066854b07e616f2009c009002e00442c381dd0056020c10640098002005c008800703ce01040008003000a08f411b81cb04ea095c29585db0012004c15483350036186c30c801d00461b845b5876b0d7a1aec4ab8b730f91008e00180050bb6007429589bd138a025c0149252803b17f4001401b8006176c2958c2f1a86255c4aa86bd117a211c60291890602289c14b8fd08027163c05390ab23e21332004c0010006095c2ed852b03960a04031800900263f445e286bd0d7622f40f78949144e006a008c001000a000c00381e7039609d42c98011059653e439a801d04ae06cc00b852b0bb600f41548335044a357436f802300c600b430d89c51372289c1d889490a063e72016c00104ea30bc4ab885f067e03cc05c4023800600142ed852b0366008c30d89bd138a26e4513802996e62522011cc2f12ae353c0438688802f005c003401d80020b2c13a81e702f2036c0e4803d25be180415480ff039a069c6ae94bd0da60e2c00cc6ad0eaa12ca008c001000e079c13a823d04060ab415480170022186c30c80190002000c12b81cb0502018c1f789bd138a205c00e944124a5007600280030d7a025c51383b11292134c6cf8301022a2dba00cc06d0b2607ec021923101b2053a008c0050006000412b82ad0552049c6bc8c2e800f0004001800503ce072c13a828507b2001c16594f90e6a004411b801904fa007430a91ad242a484c4ab895d0d7617846a781c313723a6c4e2401d80020064003801105960a140e5827503ce008c00e82568033000400180070596004411b827503ce1cd414283d9073a158400c82a90686040c42e885f180a21a443e8957182e383c04c85b91a2d00660008003000a004411b81cb04ea079c00382cb29f20a141ec839d0032095c0d980290bb6450412a9213129e1b7c30d87bb171100a6000800303ce0a1400382cb0022158411b82750e6a0f641ce80bf01aa175c12a8033242500961418002803300040018005046e072c13a8735050a0f641ce85870032009412a9213182e3e7436f86110c3625244a781e10af627146cf8d4f0f76025c22984170cf608fc3444025800a000c39a94f907b20e742eb85e10bbe15544da87c9085a024c4ab895512b625746cf88690f7619f404c81fd17122814136806080230004001800705960a140e58275024e004404680ed04fa03ec12b84770047000c002800104fa14a40f3827503661cd4142802304aa484c60b86df0c3e25244a589430f620cdc4ef88af060e277407884ad087210aa011c001000600140f38275036609f439a94f90bca26e4017861f0c3a2712008c0030002079c165873507b20e7415483431aba217442f86df10d221f46348e0e800f000414282750046095c003823700220aa40128ff904f900960008003000e0044154828503ce072c0118237004a09d41ec839d0ac21234014802d07de00c42eb825500673e7436f81df0fb500c62468173093e4754a05402d8002149403c869100650046000800303ce072c0118007004a095c142802d04fa00bc308803100c6011c1359237014e15b424f94a7254e1224a528010806300042928691006200ce2eb848b04aa1b1c1778d1e8063029c2b6849f011e1224890402f80060004002827d03ce09d462a92152426255c35e86bb0bca232419b89b51f520c1c1828526805b000405380070046079c0e5802504ea158405f8047005a00bc2eb848b04aa02ac17786df0dc2098c3ed8235138606b4204402f817e0352016c0010006079c0e58023004a0a1405f827502ae484a012c0030002095c13a8285073a134c2ed852b22820c1c18282552426252436f86e10c3622f48b180f0800f000400180050046095c13a828507b20e740f381cb004a09f4294800706e20ddc1b683371286187c30e886b12ae43c45138379281a025c15c89c4800f00040018529024e08f40e5833103ca0a0422e81b31e8600b430f8007060a0b2401780bd11f1001e422800723d100be0008005039608145fe82c8805b10a462a40258002000c0118257050a0e740f382750ac20ab42c982a906e2134c246802507de00a401685d704aa305c36f89430fb6219c0dd8e0e805b164c0b991d5030500a6000800305520a141ce89e72426)) (q (ReplayFast.packedGroup 5 0x6411b803b030207e400d8221072a52343a68e170e8a252436b82e111920a4200dc003001200040f382e50d6200ec0c081fd0a62450c1ce802525d6003c4a7948d08661b5c18381c301e1006601a81a501e9005e0038003001200040e581a100ba0044009800b05961ac431880e1050a0e749758d090e89004e00080030012072c12b80630531002e0038003001200040d0800b014e00440e9828100ba079c0e586b10406011c179821b053a09f4298845d210e1a2407988f9069a30141fc90f10509004600380010006001400481a100ba079c0e586b100220b2c172801304fa14c400b82370032095c2ed874b02f625244a5894f1b3e22f44648d4f055e1eec0138e35171a0b5200cc0010012000c00882cb002e08dc172847303ce072c35880191292252c4a78d9f1a9e247c3dd8679220223bc82984c11fb9006600080090006072c358816f0e95005e00380030012001400081a100ba004c13e853100220b2c0f381cb0d6200d41429143073a009400789491296250ca468307060a367c48f88810cf63e1c47781f90982078c09682568027001c00080030012004416581c7034201740e586b10226163c022801304ae176c3a58ce1129610b448f93890949004e0038001034218c42c790c52156229c2bc4011800e000c0048001034201740f381cb0d62004413e853103ca08dc03782570bb6162c3a58ce11292252c21c8d9f117a23246a782af0cf6343c71a8b8d03de031407840118016029c266840112c5002e1ff819a8013001c00082a4800f00840008003000a09d40f381cb000e0dcc004827d002e14c430a801104ae176c00982cb29f21cd40d980230016255c4aa88c9180a22149298a271e9a16f404b805b138a22bc0db84ab08c215d2005c003000a00042ed827d0c2a14c40f38c2f1c0a46b419089bd144a22244a48943066e22047a6800b0b79004e0018005000200440e5800904fa09d400b861504ae176c0f38b3b0502149400383730d22004c3c48fd904120e541d783b112ae255435786bb0f5e232419b888525b220047a6815501660e340b281ad0432079420540138002000c0e5800904fa09d400b86150022095c2ed8531000e0dcc0f386df0dc2004c11b8851023a1f2c3d88801115e01a40d98955095646b47f986bd0035004e0018001001209f413a80170c2a079c0e5801104ae176c59d82810d2201b40f28147008607142d482a9066a022c72a8c2f024a037406c895d03b60b640d487bb11e100460008009002e001c0f38005000209f413a86150a620dcc0e5801305961cd40088fd91aba255c4aa895b0552353c4238885172a3f8c9d586851d36) (q (ReplayFast.packedGroup 3 0x89400a81f9033a05fc07f80e70c02007c07a8281181208da00ac00300121ac433d8c7f0491004e00380010012000c00281a100ba004413e853103ce072c358800b055208f4101823701fa004c140845d18ea47a4843887d129236d41999247009623ac40c892a8027003c2cd81dd003e065c07f82208023000400381a1001e002c01f8bf524ce020c6c88014801f001c0008003001200140d0805d03961ac400582a903ce0a141b89143073a0f4c682800f1292252c4a1948d1b3e353c48f88670cf644041bc81ed1391002e00380030012000419881e703960684358847500ba0044140801300160b2c172801704fa) (ReplayFast.packedGroup 2 0x1c00280010006002400582a903ce072c0d086b100ba003c12b85db0b1633843a58303060210e422089491296250c0068d4f123e0abc44088af220203c425580030bb614ac13d9232801f0024000800f03ce072c00582a9002209f400982cb05ca))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464787 : (runProg 6 (evenMask 217) (s2464787,get4 s2464787 0) p2464787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h112 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have good : Claims4 f s2464787 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z852,Z3991,Z852,Z852⟩,Z1579,(R u112 Z2366 112)⟩,⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),(R Z4070 u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z487,Z3792,Z487,Z487⟩,(R u57 Z1231 57),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),(R (R Z2220 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z4011,Z903,Z903⟩,(R u1 Z1644 1),(R Z2404 u48 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3654,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1849,(R u117 (R u113 Z2732 113) 117)⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,Z1307,Z2049,Z2911⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2263,Z3319⟩⟩,⟨⟨⟨Z164,Z3548,Z164,Z164⟩,⟨Z954,Z4030,Z954,Z954⟩,Z1710,Z2424⟩,⟨⟨Z421,Z3713,Z421,Z421⟩,⟨Z1132,Z4122,Z1132,Z1132⟩,(R u6 Z1918 6),(R Z2777 u53 53)⟩,⟨⟨Z563,Z3868,Z563,Z563⟩,(R Z1348 u59 59),Z2126,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3951,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R Z2301 u61 61),Z3352⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3577,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4049,Z995,Z995⟩,Z1760,(R u112 Z2475 112)⟩,⟨⟨Z457,Z3752,Z457,Z457⟩,⟨Z1176,(R Z4150 u114 114),Z1176,Z1176⟩,Z1952,Z2824⟩,⟨⟨Z596,Z3896,Z596,Z596⟩,Z1415,Z2170,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u32 Z751 32),Z3973,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1543 32),Z2339,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3995,Z860,Z860⟩,(R Z1584 u96 96),(R u112 Z2371 112)⟩,⟨⟨(R u71 Z311 71),Z3627,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4075,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1828,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z496,Z3816,Z496,Z496⟩,Z1237,(R u71 Z2003 71),Z2886⟩,⟨⟨(R u6 Z644 6),Z3918,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2251,Z3292⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z4015,Z911,Z911⟩,(R u1 Z1655 1),(R u112 Z2410 112)⟩,⟨⟨(R u1 Z376 1),Z3661,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,(R Z4107 u115 115),Z1105,Z1105⟩,Z1863,(R u117 (R u113 Z2739 113) 117)⟩,⟨⟨Z528,Z3839,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2067 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3938,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1492 32),(R u112 Z2267 112),Z3323⟩⟩,⟨⟨⟨Z190,Z3557,Z190,Z190⟩,⟨(R (R Z973 u28 28) u52 52),Z4034,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R Z1741 u97 97),(R u112 Z2462 112)⟩,⟨⟨Z431,Z3719,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),(R u117 Z2787 117)⟩,⟨⟨Z574,Z3876,Z574,Z574⟩,(R Z1369 u89 89),(R (R Z2141 u44 44) u58 58),Z3178⟩,⟨⟨(R u71 Z720 71),Z3957,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1529 u96 96),Z2311,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4054,Z1001,Z1001⟩,Z1771,(R u112 Z2481 112)⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,⟨Z1190,(R Z4155 u115 115),Z1190,Z1190⟩,(R u7 Z1967 7),(R u117 Z2834 117)⟩,⟨⟨Z610,Z3900,Z610,Z610⟩,(R Z1422 u96 96),Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z786 u96 96),Z3977,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1547,(R Z2352 u48 48),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3483,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,(R Z4001 u114 114),Z870,Z870⟩,(R u32 Z1595 32),Z2382⟩,⟨⟨Z315,Z3635,Z315,Z315⟩,⟨(R u6 Z1076 6),Z4080,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1837,Z2692⟩,⟨⟨Z506,Z3821,Z506,Z506⟩,Z1277,Z2017,Z2897⟩,⟨⟨(R u6 Z651 6),Z3922,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2255 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4020,Z921,Z921⟩,Z1695,(R u112 Z2414 112)⟩,⟨⟨(R u1 Z383 1),Z3675,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z4112,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u117 Z1881 117),Z2764⟩,⟨⟨(R Z548 u28 28),Z3858,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1322,(R u57 Z2076 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3943,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1497 32),Z2276,Z3328⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3564,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R Z1745 u114 114),(R u112 Z2467 112)⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,⟨(R u71 Z1153 71),(R Z4133 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1940 70),(R Z2805 u114 114)⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,(R Z1373 u123 123),Z2158,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3961,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R Z2326 u125 125),Z3382⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4060,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1798 u97 97) u115 115),(R u112 Z2485 112)⟩,⟨⟨Z473,Z3780,Z473,Z473⟩,⟨(R Z1210 u96 96),Z4163,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1974 7),Z2841⟩,⟨⟨Z618,Z3904,Z618,Z618⟩,(R Z1427 u96 96),(R (R Z2194 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3981,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1553,(R u112 Z2357 112),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3495,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z896 u81 81) u114 114),Z4007,(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2396⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4086,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1844,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨Z513,Z3826,Z513,Z513⟩,(R (R Z1293 u28 28) u58 58),(R u112 Z2042 112),Z2907⟩,⟨⟨(R u70 Z664 70),(R Z3928 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),Z2259,(R u112 Z3307 112)⟩⟩,⟨⟨⟨Z141,Z3540,Z141,Z141⟩,⟨(R (R Z948 u81 81) u115 115),(R Z4025 u114 114),(R (R Z948 u81 81) u115 115),(R (R Z948 u81 81) u115 115)⟩,Z1701,Z2419⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),(R Z4117 u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2768⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3862,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2083 57),Z3098⟩,⟨⟨(R u7 Z700 7),Z3947,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,Z2283,Z3337⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3570,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z4045,Z990,Z990⟩,Z1751,(R u112 Z2471 112)⟩,⟨⟨Z450,Z3743,Z450,Z450⟩,⟨Z1163,Z4138,Z1163,Z1163⟩,(R u70 Z1947 70),Z2813⟩,⟨⟨Z584,Z3884,Z584,Z584⟩,Z1405,(R (R Z2166 u105 105) u122 122),Z3204⟩,⟨⟨Z735,(R Z3967 u115 115),Z735,Z735⟩,(R u32 Z1538 32),Z2334,Z3388⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3614,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u117 Z1039 117),Z4065,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1806,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z480,Z3786,Z480,Z480⟩,⟨(R u57 Z1223 57),Z4167,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1988 71),Z2859⟩,⟨⟨(R Z627 u69 69),Z3908,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),Z2214,Z3247⟩,⟨⟨Z845,Z3985,Z845,Z845⟩,Z1573,Z2361,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3992,Z854,Z854⟩,(R Z1581 u96 96),(R u112 Z2367 112)⟩,⟨⟨(R u71 Z308 71),Z3621,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),(R Z4071 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨Z490,Z3810,Z490,Z490⟩,(R u57 Z1232 57),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3915,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R Z2221 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z4012,Z905,Z905⟩,(R u1 Z1647 1),(R Z2406 u48 48)⟩,⟨⟨Z368,Z3656,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1850,(R u117 (R u113 Z2733 113) 117)⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,Z1312,(R u112 Z2051 112),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2264,Z3320⟩⟩,⟨⟨⟨Z187,Z3550,Z187,Z187⟩,⟨Z957,Z4031,Z957,Z957⟩,Z1715,Z2425⟩,⟨⟨Z424,Z3715,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4123,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1920 6),(R u117 Z2781 117)⟩,⟨⟨Z564,Z3873,Z564,Z564⟩,Z1354,Z2135,(R Z3103 u123 123)⟩,⟨⟨Z709,Z3952,Z709,Z709⟩,Z1525,(R Z2302 u61 61),Z3353⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3578,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4051,Z998,Z998⟩,Z1763,(R u112 Z2477 112)⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨(R u32 Z1178 32),(R Z4151 u114 114),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1958,(R Z2829 u53 53)⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,Z1416,Z2181,(R Z3210 u122 122)⟩,⟨⟨(R Z761 u48 48),Z3974,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1544 32),Z2346,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3996,Z863,Z863⟩,(R Z1585 u96 96),Z2372⟩,⟨⟨(R u71 Z312 71),Z3629,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4076,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1831,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z500,Z3817,Z500,Z500⟩,Z1269,(R u71 Z2004 71),Z2890⟩,⟨⟨(R u6 Z647 6),Z3919,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1476 u89 89) u125 125),Z2252,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z4016,Z913,Z913⟩,(R Z1661 u49 49),(R u112 Z2411 112)⟩,⟨⟨(R u1 Z377 1),Z3663,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1110,Z4109,Z1110,Z1110⟩,(R (R Z1875 u5 5) u53 53),(R u117 (R u113 Z2745 113) 117)⟩,⟨⟨Z529,Z3840,Z529,Z529⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2070 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z682,Z3940,Z682,Z682⟩,(R u32 Z1493 32),(R u112 Z2268 112),Z3324⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3559,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4036,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R (R Z1742 u97 97) u114 114),(R u112 Z2464 112)⟩,⟨⟨Z433,Z3721,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1925 6),(R u117 Z2788 117)⟩,⟨⟨Z575,Z3877,Z575,Z575⟩,(R (R Z1370 u89 89) u123 123),(R Z2142 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3958,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1530 u96 96),Z2317,Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z4056 u114 114),Z1002,Z1002⟩,Z1777,(R u112 Z2482 112)⟩,⟨⟨Z468,Z3775,Z468,Z468⟩,⟨Z1193,(R Z4156 u115 115),Z1193,Z1193⟩,(R u7 Z1968 7),(R u117 Z2835 117)⟩,⟨⟨Z612,Z3901,Z612,Z612⟩,(R Z1423 u96 96),(R (R Z2191 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,(R Z2353 u48 48),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3488,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z882,(R Z4002 u114 114),Z882,Z882⟩,(R u32 Z1601 32),Z2393⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1839,Z2693⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,Z1286,Z2023,Z2902⟩,⟨⟨(R u6 Z653 6),(R Z3925 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2256 112),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z4021,Z924,Z924⟩,Z1696,(R u112 Z2415 112)⟩,⟨⟨(R u1 Z385 1),Z3689,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u117 Z1886 117),Z2765⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3859,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1333,(R u57 Z2078 57),Z3095⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1499,Z2277,Z3331⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3566,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z982,(R Z4041 u114 114),Z982,Z982⟩,Z1746,(R u112 Z2468 112)⟩,⟨⟨Z442,Z3735,Z442,Z442⟩,⟨(R u71 Z1155 71),(R Z4134 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1941 70),Z2806⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,(R (R Z1374 u89 89) u123 123),Z2161,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1535 32),(R (R Z2327 u105 105) u125 125),Z3384⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3610,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4061,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1799,(R u112 Z2486 112)⟩,⟨⟨Z474,Z3782,Z474,Z474⟩,⟨(R Z1213 u96 96),Z4164,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1976 7),(R u117 Z2846 117)⟩,⟨⟨Z619,Z3905,Z619,Z619⟩,Z1428,(R (R Z2195 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z806 1),Z3982,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1560,(R u112 Z2358 112),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4008,Z898,Z898⟩,(R (R u32 Z1611 32) u64 64),Z2398⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3651,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4087,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1846,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨Z516,Z3827,Z516,Z516⟩,(R Z1294 u58 58),Z2043,Z2908⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),(R u112 Z2260 112),(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z161,Z3545,Z161,Z161⟩,⟨(R (R Z950 u81 81) u115 115),(R Z4026 u115 115),(R (R Z950 u81 81) u115 115),(R (R Z950 u81 81) u115 115)⟩,Z1704,Z2420⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4119,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2770⟩,⟨⟨Z554,Z3863,Z554,Z554⟩,(R (R Z1345 u28 28) u59 59),Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,Z2289,Z3339⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3572,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z4046,Z992,Z992⟩,Z1752,(R u112 Z2472 112)⟩,⟨⟨Z451,Z3746,Z451,Z451⟩,⟨(R u32 Z1168 32),Z4139,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1949 70),Z2814⟩,⟨⟨Z586,Z3885,Z586,Z586⟩,Z1409,(R (R Z2167 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z739,(R Z3968 u115 115),Z739,Z739⟩,(R u32 Z1539 32),Z2335,Z3390⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3615,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1045 117),Z4066,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1812,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z481,Z3787,Z481,Z481⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2862⟩,⟨⟨(R Z628 u69 69),Z3909,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),(R (R Z2217 u105 105) u123 123),Z3257⟩,⟨⟨Z847,Z3986,Z847,Z847⟩,Z1575,Z2362,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3993,Z856,Z856⟩,(R Z1582 u96 96),(R u112 Z2368 112)⟩,⟨⟨(R u71 Z309 71),Z3623,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z4073,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z493,Z3811,Z493,Z493⟩,(R u57 Z1234 57),(R u71 Z2000 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3916,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z4013,Z907,Z907⟩,(R u1 Z1649 1),(R Z2407 u48 48)⟩,⟨⟨(R u1 Z370 1),Z3658,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1851,(R u117 Z2736 117)⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,(R Z1316 u89 89),(R u112 Z2054 112),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,Z2265,Z3321⟩⟩,⟨⟨⟨Z188,Z3553,Z188,Z188⟩,⟨Z963,Z4032,Z963,Z963⟩,Z1716,Z2427⟩,⟨⟨Z425,Z3716,Z425,Z425⟩,⟨(R u71 Z1142 71),(R Z4125 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),(R u117 Z2782 117)⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,Z1356,(R (R Z2138 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3955,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,Z2304,Z3372⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3579,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z4052,Z999,Z999⟩,Z1768,(R u112 Z2478 112)⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,⟨(R u32 Z1181 32),(R Z4152 u114 114),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1962 7),(R Z2830 u53 53)⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2183,Z3211⟩,⟨⟨(R u112 Z772 112),Z3975,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1545,Z2348,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3471,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3997,Z866,Z866⟩,(R u32 Z1589 32),Z2374⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1833,Z2690⟩,⟨⟨Z503,Z3818,Z503,Z503⟩,Z1274,Z2005,Z2891⟩,⟨⟨(R u6 Z648 6),Z3920,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1477 u89 89) u125 125),Z2253,Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z4017,Z916,Z916⟩,Z1693,(R u112 Z2412 112)⟩,⟨⟨(R u1 Z379 1),Z3665,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),Z4110,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1876 u5 5) u53 53),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z532,Z3841,Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2072 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,(R u32 Z1494 32),Z2269,Z3325⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3560,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4037,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R (R Z1743 u97 97) u114 114),(R u112 Z2465 112)⟩,⟨⟨Z434,Z3722,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4130,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1926,Z2793⟩,⟨⟨Z576,Z3878,Z576,Z576⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2143 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3959,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1531 u96 96),(R (R Z2323 u105 105) u125 125),Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3596,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,(R Z4057 u115 115),Z1003,Z1003⟩,(R (R Z1795 u97 97) u115 115),(R u112 Z2483 112)⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,⟨Z1196,(R Z4157 u115 115),Z1196,Z1196⟩,(R u7 Z1971 7),(R u117 Z2836 117)⟩,⟨⟨Z613,Z3902,Z613,Z613⟩,(R Z1424 u96 96),(R Z2192 u44 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,(R Z2355 u48 48),Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨(R (R Z894 u81 81) u114 114),(R Z4003 u115 115),(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,(R u32 (R Z1608 u28 28) 32),Z2394⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),(R Z4083 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1841,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,(R (R Z1291 u28 28) u58 58),(R Z2033 u48 48),Z2903⟩,⟨⟨Z656,(R Z3926 u114 114),Z656,Z656⟩,Z1481,Z2257,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z4022,Z929,Z929⟩,Z1698,(R u112 Z2416 112)⟩,⟨⟨(R u1 Z386 1),Z3690,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z4114,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u117 Z1892 117),Z2766⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3860,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1336,(R u57 Z2080 57),Z3096⟩,⟨⟨(R u7 Z695 7),Z3945,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1500,Z2278,Z3333⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3568,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,(R Z4042 u115 115),Z986,Z986⟩,Z1748,(R u112 Z2469 112)⟩,⟨⟨Z443,Z3739,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1944 70),Z2811⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,Z1403,(R (R Z2164 u105 105) u122 122),Z3199⟩,⟨⟨(R u71 Z730 71),(R Z3965 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1536 32),(R (R Z2328 u105 105) u125 125),Z3385⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3611,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4062,Z1032,Z1032⟩,Z1800,(R u112 Z2487 112)⟩,⟨⟨Z477,Z3783,Z477,Z477⟩,⟨(R Z1215 u96 96),Z4165,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1977 7),(R u117 Z2847 117)⟩,⟨⟨Z622,Z3906,Z622,Z622⟩,Z1440,(R Z2196 u59 59),Z3245⟩,⟨⟨(R u1 Z809 1),Z3983,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1571,(R u112 Z2359 112),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z4009,Z900,Z900⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2399⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3652,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1847,(R u117 (R u113 Z2727 113) 117)⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,(R (R Z1295 u28 28) u58 58),(R u112 Z2045 112),Z2909⟩,⟨⟨(R u70 Z668 70),Z3932,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1485 32),(R u112 Z2261 112),Z3317⟩⟩,⟨⟨⟨Z162,Z3546,Z162,Z162⟩,⟨Z951,Z4028,Z951,Z951⟩,Z1705,Z2421⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1914 6),Z2771⟩,⟨⟨Z556,Z3864,Z556,Z556⟩,(R (R Z1346 u28 28) u59 59),Z2122,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3949,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,(R Z2297 u61 61),Z3341⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3574,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z4047,Z993,Z993⟩,Z1754,(R u112 Z2473 112)⟩,⟨⟨Z453,Z3749,Z453,Z453⟩,⟨(R u32 Z1172 32),(R (R Z4147 u114 114) u115 115),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1950 70),Z2815⟩,⟨⟨Z590,Z3886,Z590,Z590⟩,Z1410,(R (R Z2168 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u32 Z742 32),Z3971,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1540 32),Z2336,Z3410⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3616,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4067,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R (R Z1820 u44 44) u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z484,Z3789,Z484,Z484⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2863⟩,⟨⟨(R Z630 u69 69),Z3910,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1452 u61 61),(R Z2218 u105 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z849,Z3987,Z849,Z849⟩,Z1576,Z2363,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3994,Z858,Z858⟩,(R Z1583 u96 96),(R u112 Z2369 112)⟩,⟨⟨(R u71 Z310 71),Z3625,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z4074,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1826,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z495,Z3813,Z495,Z495⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z642 6),Z3917,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,(R u112 Z2250 112),Z3291⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z909,Z4014,Z909,Z909⟩,(R u1 Z1653 1),(R u112 Z2409 112)⟩,⟨⟨(R u1 Z373 1),Z3660,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),(R Z4106 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R u117 (R u113 Z2738 113) 117)⟩,⟨⟨Z527,Z3837,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z2060,Z3052⟩,⟨⟨(R u70 Z677 70),Z3937,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R u112 Z2266 112),Z3322⟩⟩,⟨⟨⟨Z189,Z3555,Z189,Z189⟩,⟨(R Z972 u28 28),Z4033,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1730,Z2434⟩,⟨⟨Z428,Z3718,Z428,Z428⟩,⟨(R u71 Z1144 71),(R Z4126 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),(R u117 Z2783 117)⟩,⟨⟨Z570,Z3875,Z570,Z570⟩,Z1365,(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨⟨(R u71 Z717 71),Z3956,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1528 u96 96),Z2306,Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4053,Z1000,Z1000⟩,Z1769,(R u112 Z2480 112)⟩,⟨⟨Z463,Z3757,Z463,Z463⟩,⟨Z1186,(R Z4154 u115 115),Z1186,Z1186⟩,(R u7 Z1965 7),(R Z2832 u53 53)⟩,⟨⟨(R Z602 u5 5),Z3899,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,Z2185,Z3231⟩,⟨⟨(R u112 Z778 112),Z3976,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1546,(R Z2351 u48 48),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3998,Z868,Z868⟩,(R u32 Z1590 32),Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1835,Z2691⟩,⟨⟨Z504,Z3820,Z504,Z504⟩,Z1275,Z2011,Z2896⟩,⟨⟨(R u6 Z650 6),Z3921,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R u112 Z2254 112),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z4018,Z919,Z919⟩,Z1694,(R u112 Z2413 112)⟩,⟨⟨(R u1 Z382 1),Z3670,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1116 7),Z4111,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1878 u5 5) u53 53),Z2753⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,(R Z1321 u122 122),(R u57 Z2074 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3942,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1496 32),Z2273,Z3327⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3563,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4038,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R (R Z1744 u97 97) u114 114),(R u112 Z2466 112)⟩,⟨⟨Z437,Z3724,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4131,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1938 70),Z2794⟩,⟨⟨Z577,Z3879,Z577,Z577⟩,(R (R Z1372 u89 89) u123 123),Z2156,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3960,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1533 u96 96),(R (R Z2325 u105 105) u125 125),Z3380⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3599,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4059,Z1004,Z1004⟩,(R (R Z1796 u97 97) u115 115),(R u112 Z2484 112)⟩,⟨⟨Z472,Z3778,Z472,Z472⟩,⟨Z1202,Z4162,Z1202,Z1202⟩,(R u7 Z1973 7),Z2840⟩,⟨⟨Z616,Z3903,Z616,Z616⟩,(R Z1426 u96 96),(R (R Z2193 u44 44) u59 59),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1552,(R u112 Z2356 112),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z895 u81 81) u114 114),(R Z4004 u115 115),(R (R Z895 u81 81) u114 114),(R (R Z895 u81 81) u114 114)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2395⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4084 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1842,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,(R (R Z1292 u28 28) u58 58),(R Z2035 u48 48),Z2906⟩,⟨⟨(R u70 Z661 70),(R Z3927 u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1482 32),Z2258,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z947 u81 81) u115 115),Z4023,(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,Z1699,(R u112 Z2418 112)⟩,⟨⟨Z391,Z3696,Z391,Z391⟩,⟨(R u7 Z1124 7),(R Z4116 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1900 u69 69) u97 97),Z2767⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3861,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1339,(R u57 Z2081 57),Z3097⟩,⟨⟨(R u7 Z697 7),Z3946,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1506,Z2280,Z3335⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3569,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z4044,Z987,Z987⟩,Z1749,(R u112 Z2470 112)⟩,⟨⟨Z446,Z3742,Z446,Z446⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,(R u70 Z1946 70),Z2812⟩,⟨⟨Z583,Z3883,Z583,Z583⟩,Z1404,(R Z2165 u105 105),Z3200⟩,⟨⟨(R u71 Z732 71),(R Z3966 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1537 32),Z2329,Z3386⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1034 117),Z4063,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1803,Z2560⟩,⟨⟨Z478,Z3784,Z478,Z478⟩,⟨(R u57 Z1220 57),Z4166,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1978 7),(R Z2857 u115 115)⟩,⟨⟨Z625,Z3907,Z625,Z625⟩,Z1449,Z2203,Z3246⟩,⟨⟨(R Z814 u49 49),Z3984,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1572,Z2360,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z4010,Z902,Z902⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2401⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3653,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1848,(R u117 Z2729 117)⟩,⟨⟨Z521,Z3829,Z521,Z521⟩,Z1306,(R u112 Z2048 112),Z2910⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u112 Z2262 112),Z3318⟩⟩,⟨⟨⟨Z163,Z3547,Z163,Z163⟩,⟨Z952,Z4029,Z952,Z952⟩,Z1707,Z2422⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3712,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),Z4121,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),(R Z2776 u53 53)⟩,⟨⟨Z559,Z3866,Z559,Z559⟩,(R (R Z1347 u28 28) u59 59),Z2124,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3950,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R Z2299 u61 61),Z3351⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3575,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z994,Z4048,Z994,Z994⟩,Z1758,(R u112 Z2474 112)⟩,⟨⟨Z454,Z3750,Z454,Z454⟩,⟨(R u32 Z1174 32),(R Z4149 u114 114),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1951 70),Z2823⟩,⟨⟨Z593,Z3895,Z593,Z593⟩,Z1411,(R Z2169 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u32 Z745 32),Z3972,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1541 32),Z2337,Z3412⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4068,Z1057,Z1057⟩,(R Z1821 u44 44),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z486,Z3791,Z486,Z486⟩,(R u57 Z1229 57),(R u71 Z1994 71),Z2869⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,(R Z1453 u61 61),(R (R Z2219 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z850,Z3988,Z850,Z850⟩,Z1578,Z2365,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464787 ok2464787)
