import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2472232 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14093884496544365527102) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 138550545711156) (lf 128104984289445) (lf 128104984289445)) (lf 12027736550504854511682) (lf 53332690051153)) (node (node (lf 99516339658901) (lf 3277079) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 1071984270166999238)) (node (node (lf 6241361947) (lf 3424585) (lf 6241361947) (lf 6241361947)) (lf 12416606359) (lf 5839151171) (lf 139104127639725)) (node (node (lf 11476967587) (lf 3482023) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 14967087307) (lf 141303419347121))) (node (node (node (lf 368669) (lf 141304224751857) (lf 368669) (lf 368669)) (node (lf 10994736881380318609451) (lf 1835104) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1646665) (lf 141302345474265)) (node (node (lf 10671562903) (lf 3227941) (lf 10671562903) (lf 10671562903)) (lf 132503030849709) (lf 1695823) (lf 1117024664621465768)) (node (node (lf 14832345237) (lf 3539285) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 120960776315076) (lf 69826572574767)) (node (node (lf 3557105701) (lf 3375485) (lf 3557105701) (lf 3557105701)) (lf 140200551866527) (lf 68725718556701) (lf 1666398938913718322))) (node (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 117661971955796) (lf 3020251173) (lf 3020251173)) (lf 128106595147913) (lf 6913024067)) (node (node (lf 10330428900450345582600) (lf 3326257) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148170915) (lf 14966972619) (lf 130307900334251)) (node (node (lf 12819112095) (lf 3490145) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665770) (lf 122610110881943) (lf 140203907735759)) (node (node (lf 1324114368627269666) (lf 1245208) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13624729795) (lf 139103322218701) (lf 136904768684216))) (node (node (node (lf 29138736029715) (lf 3244301) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 13893214411) (lf 195720318058532)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782372) (lf 114912858317001) (lf 7315742797)) (node (node (lf 123705863954585) (lf 3457387) (lf 123705863954585) (lf 123705863954585)) (lf 855786745484361882) (lf 136903762043033) (lf 62129856946257)) (node (node (lf 31339370061863) (lf 126455112319016) (lf 31339370061863) (lf 31339370061863)) (lf 117111747322053) (lf 15101321423) (lf 1711436585126035516)))) (node (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 1585320401457348640)) (node (node (lf 810733705035423890) (lf 3195163) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452267) (lf 7315628109) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (lf 12819259543) (lf 51132995625029) (lf 1135039063399415980)) (node (node (lf 12013854883) (lf 3473779) (lf 12013854883) (lf 12013854883)) (lf 1135011022429913244) (lf 14899970250) (lf 9445818464107210014928))) (node (node (node (lf 1417373) (lf 1157564759124410608) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 2031736) (lf 102815948431523) (lf 102815948431523)) (lf 12101424440460528091144) (lf 9445746397716005191888)) (node (node (lf 118208171532435) (lf 3227943) (lf 118208171532435) (lf 118208171532435)) (lf 131953275027628) (lf 7449747535) (lf 1925227)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (lf 16711622825) (lf 120960574849172) (lf 69826438324271)) (node (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 15101305045) (lf 3080313))) (node (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 131955623329876) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 15504007363)) (node (node (lf 119307280507029) (lf 3424565) (lf 119307280507029) (lf 119307280507029)) (lf 1466515) (lf 16040845519) (lf 131407411765419)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (lf 94905178124557991190806554) (lf 118761685827734) (lf 131407411994799)) (node (node (lf 11745435815) (lf 126454038577176) (lf 11745435815) (lf 11745435815)) (lf 1613893) (lf 9298167940976408625308) (lf 8389615723))) (node (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (lf 15772262603) (lf 1612345298024710182)) (node (node (lf 10671595675) (lf 3178821) (lf 10671595675) (lf 10671595675)) (lf 11363464596172608667668) (lf 123709085556937) (lf 8389533805)) (node (node (lf 123156108132504) (lf 3309933) (lf 123156108132504) (lf 123156108132504)) (lf 68723570860085) (lf 136903762026697) (lf 1657386792661942320)) (node (node (lf 10920724719606218145828) (lf 138549740404776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 116561924366530) (lf 123710025162911) (lf 140754468831452)))) (node (node (node (node (lf 40134926082057) (lf 1153061708313116862) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 128655343566906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 123710025212121)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 15906480331) (lf 136904835915977)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (lf 101167016493206) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 8338730055520019054755) (lf 3408249) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 14899822746) (lf 9445818464106941382832))) (node (node (node (lf 385055) (lf 1157563659344281824) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 117661166649416) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 9445746397715736690848)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 6375989319) (lf 109412288176133265261609034)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 47834326425623) (lf 110621361578709332567638062)) (node (node (lf 94569275629730) (lf 3383707) (lf 94569275629730) (lf 94569275629730)) (lf 6644342851) (lf 14832804045) (lf 25233924152))) (node (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769540) (lf 1053968771877191842)) (node (node (lf 101715094446217) (lf 3359035) (lf 101715094446217) (lf 101715094446217)) (lf 31339638579237) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 8191210140627843104918) (lf 3408231) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 119311441764553) (lf 140203773452463)) (node (node (lf 127005338427555) (lf 138548666662936) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 53332690001951) (lf 8255266875))) (node (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 15772246211) (lf 128108608643239)) (node (node (lf 102815008776339) (lf 3342661) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 1008921229322191048) (lf 68727060930605)) (node (node (lf 3422855203) (lf 3244399) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 123709622395033) (lf 132507192107217)) (node (node (lf 10920724719606218129416) (lf 109963242962996) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56629748359235) (lf 17114587351) (lf 1153060608667254972)))) (node (node (node (node (lf 110512261243017) (lf 141304359002337) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (lf 1035941177416278210) (lf 141302345490649)) (node (node (lf 1252017190694215698) (lf 3359011) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1369121227842879528) (lf 14832738501) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 121510599237829) (lf 69826572574823)) (node (node (lf 29140078338083) (lf 3506553) (lf 29140078338083) (lf 29140078338083)) (lf 12819325103) (lf 53332555767837) (lf 1007667))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 131954818023496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035271) (lf 876643)) (node (node (lf 18143619751945) (lf 3309867) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 14027448519) (lf 109412288167125515646877738)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 1540282755446358038) (lf 132507192090799)) (node (node (lf 56627600613411) (lf 3506559) (lf 56627600613411) (lf 56627600613411)) (lf 97322144410151951708749891) (lf 16980353181) (lf 136904835801273))) (node (node (node (lf 10403111059) (lf 3227913) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 136353804124246) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769480) (lf 195720318304324)) (node (node (lf 7969714099905612644488) (lf 3277117) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286629) (lf 62128917192777) (lf 7584194667)) (node (node (lf 1297054836638056472) (lf 3539303) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 855787295844221098) (lf 136904298930391) (lf 9372026984762365821102)) (node (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (lf 11953868503918762827842) (lf 69825364418591) (lf 1711436586065690716))) (node (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 138554169589866) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 131407143526599)) (node (node (lf 837756402579759250) (lf 3293511) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 1080987069898653896) (lf 139104396091627)) (node (node (lf 3422904355) (lf 3375473) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 9150593986187843240088) (lf 141303419363537)) (node (node (lf 128104984289447) (lf 126455917625396) (lf 128104984289447) (lf 128104984289447)) (lf 56630687883331) (lf 140202699579599) (lf 1720444884832075870))))) (node (node (node (node (node (lf 548899) (lf 141304358887647) (lf 548899) (lf 548899)) (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 113812943986883) (lf 53332690051105)) (node (node (lf 117108525703317) (lf 3424537) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 138555109113976) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 1071984270166999206)) (node (node (lf 2214830101) (lf 3457353) (lf 2214830101) (lf 2214830101)) (lf 12819308711) (lf 5839151123) (lf 139104396091597)) (node (node (lf 12013838499) (lf 3359091) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 14967087259) (lf 132507057660081))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 1884262) (lf 96218878664867) (lf 96218878664867)) (lf 44535120453701) (lf 141302345474257)) (node (node (lf 118208171548823) (lf 3309861) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 5436465227) (lf 1080992019110232232)) (node (node (lf 14832607389) (lf 3359063) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 3557138469) (lf 3391869) (lf 3557138469) (lf 3557138469)) (lf 17114325167) (lf 12839366271999003951132) (lf 1859763))) (node (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 123159530176596) (lf 4094009387) (lf 4094009387)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 88520954929301) (lf 3277107) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 16040714443) (lf 130307900137643)) (node (node (lf 14966595743) (lf 3514795) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665754) (lf 122609976533143) (lf 140203907735727)) (node (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 15235342531) (lf 139103322218653) (lf 1153058409375531192))) (node (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 129206509478091) (lf 1892455)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 123709085573321) (lf 7315742765)) (node (node (lf 123705863938201) (lf 3178861) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 123709622493385) (lf 62129856946225)) (node (node (lf 31339370061861) (lf 128654135607336) (lf 31339370061861) (lf 31339370061861)) (lf 954875284611965122) (lf 17114603743) (lf 141304224653533)))) (node (node (node (node (lf 1597603) (lf 140754603065566) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 12986944728738600452128)) (node (node (lf 954848893111279762) (lf 3244315) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819226791) (lf 14027432139) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3293515) (lf 6241361941) (lf 6241361941)) (lf 12819161239) (lf 51132995624981) (lf 1080994218401956012)) (node (node (lf 15235080355) (lf 3506547) (lf 15235080355) (lf 15235080355)) (lf 1135011022429847708) (lf 14899970202) (lf 9445818464107210014896))) (node (node (node (lf 1679517) (lf 1157564759124410592) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 2064508) (lf 129204227498147) (lf 129204227498147)) (lf 1477220814650114056) (lf 8302034753247350751392)) (node (node (lf 14429642899) (lf 3309863) (lf 14429642899) (lf 14429642899)) (lf 131953275027624) (lf 5302214727) (lf 59930565173291)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 99517413499043) (lf 3506557) (lf 99517413499043) (lf 99517413499043)) (lf 4765294659) (lf 15101305037) (lf 25233924152))) (node (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 136353669906516) (lf 7315267629) (lf 7315267629)) (lf 128107668971721) (lf 15504007331)) (node (node (lf 119307280507017) (lf 3473717) (lf 119307280507017) (lf 119307280507017)) (lf 12550824099) (lf 8781650092566125297862) (lf 129207851638955)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 999917878962077846) (lf 140203773485263)) (node (node (lf 127005338443943) (lf 128653061865496) (lf 127005338443943) (lf 127005338443943)) (lf 46734143692867) (lf 1826911) (lf 8389615675))) (node (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (lf 13893198019) (lf 1612349146650951718)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740181) (lf 132505178579145) (lf 7584194637)) (node (node (lf 1335331) (lf 3342701) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 119311307448473) (lf 1657386792527724592)) (node (node (lf 10920688686960707141640) (lf 139649252048936) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 116561924391109) (lf 140202833862863) (lf 140754468831420)))) (node (node (node (node (lf 145138219417609) (lf 140203706269886) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034107016) (lf 131953878499386) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023044291) (lf 123710025212113)) (node (node (lf 47830433718291) (lf 3211553) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 14027432133) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (lf 104465954029718) (lf 1531274456545771540) (lf 62129856929895)) (node (node (lf 1351717) (lf 3424633) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 1810525) (lf 9445818463007429755056))) (node (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 123158724870216) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125765) (lf 9445746396616225063072)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 7449731143) (lf 109412288176133265261609002)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 52232641372183) (lf 132507192090855)) (node (node (lf 98967322140834) (lf 3408255) (lf 98967322140834) (lf 98967322140834)) (lf 5033746499) (lf 16980353237) (lf 141303956185305))) (node (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 126458199326806) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 7315677221)) (node (node (lf 119307280490633) (lf 3391803) (lf 119307280490633) (lf 119307280490633)) (lf 31339638579221) (lf 53331750395977) (lf 1062978719843958954)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 136903762043093) (lf 9372026984762366017742)) (node (node (lf 15503515811) (lf 139648178307096) (lf 15503515811) (lf 15503515811)) (lf 5167980613) (lf 69825498701903) (lf 2072701))) (node (node (node (lf 10182836931263069331474) (lf 3326223) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 10671579283) (lf 3162439) (lf 10671579283) (lf 10671579283)) (lf 103915996881045) (lf 1080978823360118984) (lf 8389501005)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 136904298930329) (lf 141303419363561)) (node (node (lf 97318121824421) (lf 116560312827956) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 14967038111) (lf 2089087)))) (node (node (node (node (lf 11275534473) (lf 141304358969585) (lf 11275534473) (lf 11275534473)) (node (lf 58827831861283) (lf 1638472) (lf 58827831861283) (lf 58827831861283)) (lf 1035945575462789314) (lf 141302345490641)) (node (node (lf 1252047977422446610) (lf 3522851) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1369155862660497452) (lf 15906480325) (lf 132506789159081)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 121510599237781) (lf 62129856897103)) (node (node (lf 3557072931) (lf 3539321) (lf 3557072931) (lf 3557072931)) (lf 12819325087) (lf 68725987057741) (lf 811091))) (node (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 136352864600136) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912455614601) (lf 811075)) (node (node (lf 10330428900450345598996) (lf 3178801) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11289668610479358230546) (lf 14966989007) (lf 109412288176132714901618730)) (node (node (lf 6375858207) (lf 3375457) (lf 6375858207) (lf 6375858207)) (lf 33539064487979) (lf 1540278906820018198) (lf 140203907735783)) (node (node (lf 56628003282983) (lf 92369177608216) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 123709890928845) (lf 140754200363224))) (node (node (node (lf 12013756563) (lf 3326217) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 195720318304292)) (node (node (lf 7969822190145161576596) (lf 3309885) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286613) (lf 12396644407632502292552) (lf 68727060930667)) (node (node (lf 1297089471455674396) (lf 3359083) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 855787295844221082) (lf 123709622509721) (lf 9372026984762097385646)) (node (node (lf 26940786663461) (lf 116559507521576) (lf 26940786663461) (lf 26940786663461)) (lf 112713432342723) (lf 12913153249393488019486) (lf 1711436586065690684))) (node (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 139653681234026) (lf 7449600047) (lf 7449600047)) (lf 6241755211) (lf 131407143526567)) (node (node (lf 1286173) (lf 3342663) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 5839167571) (lf 132507057873101)) (node (node (lf 6644129827) (lf 3408241) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 9150562459341049888920) (lf 141303419363505)) (node (node (lf 101716168335497) (lf 128654940913716) (lf 101716168335497) (lf 101716168335497)) (lf 56630687948871) (lf 140202699579551) (lf 1720444884832075838))))) (node (node (node (node (node (lf 141841429446674) (lf 141304358887615) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716705222793) (lf 1523770) (lf 101716705222793) (lf 101716705222793)) (lf 118210990497987) (lf 53332555735073)) (node (node (lf 117110136316053) (lf 3490073) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 1044962122311188646)) (node (node (lf 4093911069) (lf 3490121) (lf 4093911069) (lf 4093911069)) (lf 12819308695) (lf 12470386349580669698066) (lf 139104396091565)) (node (node (lf 15235063971) (lf 3391859) (lf 15235063971) (lf 15235063971)) (lf 851282596235411612) (lf 14832722075) (lf 141303419314385))) (node (node (node (lf 630829) (lf 141304224686305) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 1917034) (lf 102816082665643) (lf 102816082665643)) (lf 44535120437257) (lf 141302345474209)) (node (node (lf 14429659287) (lf 3162407) (lf 14429659287) (lf 14429659287)) (lf 132503030833321) (lf 5436465223) (lf 1117020816129196200)) (node (node (lf 8117414157133615939732) (lf 3408215) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622837) (lf 120960776315028) (lf 61030076833871)) (node (node (lf 10773132750418941878306) (lf 3416479) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 17114325151) (lf 12839492374438441746460) (lf 1851570))) (node (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 126458065109076) (lf 7315234859) (lf 7315234859)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 84122774184073) (lf 3375413) (lf 84122774184073) (lf 84122774184073)) (lf 1532083) (lf 14966972615) (lf 131407411962059)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550600218) (lf 122060287959238) (lf 140203773485287)) (node (node (lf 11342766243) (lf 117657945423896) (lf 11342766243) (lf 11342766243)) (lf 15235375299) (lf 139103053717709) (lf 1153058409375531192))) (node (node (node (lf 29139004465171) (lf 3293453) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 13758980291) (lf 1612349146651181126)) (node (node (lf 1270031589472165906) (lf 3547567) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11363446580124630417428) (lf 132505178595529) (lf 68726792478797)) (node (node (lf 88521290514584) (lf 3195245) (lf 88521290514584) (lf 88521290514584)) (lf 33539064504365) (lf 136904298930389) (lf 1657386792662171728)) (node (node (lf 31339370061833) (lf 131952670539816) (lf 31339370061833) (lf 31339370061833)) (lf 112163609419970) (lf 15101321375) (lf 141304224653501)))) (node (node (node (node (lf 13020446866) (lf 140754603065534) (lf 13020446866) (lf 13020446866)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 1585320401457250336)) (node (node (lf 954862087519248530) (lf 3277083) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040452263) (lf 13758980293) (lf 132506789404873)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (lf 104465954128038) (lf 46734814781461) (lf 1135037413930401964)) (node (node (lf 12013887651) (lf 3252619) (lf 12013887651) (lf 12013887651)) (lf 1135011022027194524) (lf 122060556288154) (lf 8892402629997261095088))) (node (node (node (lf 1679533) (lf 1157564759124345056) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 2080894) (lf 129205167038635) (lf 129205167038635)) (lf 1477224663142154248) (lf 9445746397716005191840)) (node (node (lf 14429708439) (lf 3326247) (lf 14429708439) (lf 14429708439)) (lf 131953275011240) (lf 6375989323) (lf 59930564976683)) (node (node (lf 4228128799) (lf 3539287) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 1761367) (lf 69826438291503)) (node (node (lf 99517413531813) (lf 3539325) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 16980386013) (lf 25233924152))) (node (node (node (lf 5570224147) (lf 3482023) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 138552693194836) (lf 4094009381) (lf 4094009381)) (lf 119311039013001) (lf 15772442819)) (node (node (lf 88520954912905) (lf 3506485) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 1712209) (lf 1071986469458690250)) (node (node (lf 14966579351) (lf 3506533) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 122060220711062) (lf 140203773485231)) (node (node (lf 15503532199) (lf 131951596797976) (lf 15503532199) (lf 15503532199)) (lf 46734412128323) (lf 53332690001999) (lf 8523833451))) (node (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (lf 129206509461699) (lf 131407277777123)) (node (node (lf 10537361555) (lf 3227973) (lf 10537361555) (lf 10537361555)) (lf 103915996995733) (lf 132506252353741) (lf 7584194605)) (node (node (lf 2617548835) (lf 3162479) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 136903762026649) (lf 132507192107241)) (node (node (lf 10920724715757726105608) (lf 102266661453876) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1630279) (lf 140202833862815) (lf 140754468700348)))) (node (node (node (node (lf 145140366901257) (lf 141304359002361) (lf 145140366901257) (lf 145140366901257)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 127008023109831) (lf 141302345490653)) (node (node (lf 47830836387863) (lf 3244321) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 14832771277) (lf 128108608430249)) (node (node (lf 12684861595) (lf 3227987) (lf 12684861595) (lf 12684861595)) (lf 104465551376534) (lf 1531270608053633044) (lf 69826572574827)) (node (node (lf 29139809902627) (lf 3449251) (lf 29139809902627) (lf 29139809902627)) (lf 1432179320012783646) (lf 53332555767885) (lf 1007715))) (node (node (node (lf 148439304618014) (lf 3187075) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167022243) (lf 126457259802696) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 1859683)) (node (node (lf 18143619768329) (lf 3162411) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 7449862223) (lf 109411845445267746617638954)) (node (node (lf 6375596059) (lf 3162463) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 1540282755446358086) (lf 140203907735787)) (node (node (lf 98967590576290) (lf 3441023) (lf 98967590576290) (lf 98967590576290)) (lf 5570617411) (lf 14832803997) (lf 141303956185273))) (node (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 128657222615126) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 6644342821)) (node (node (lf 119309428007061) (lf 3440955) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 62127843418185) (lf 1071985919098699946)) (node (node (lf 53328528793625) (lf 3457383) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276699) (lf 119311441764505) (lf 9372026984762366017710)) (node (node (lf 15503581351) (lf 102265856147496) (lf 15503581351) (lf 15503581351)) (lf 5704851525) (lf 69825498701855) (lf 68727732019261))) (node (node (node (lf 10182981046451145187346) (lf 3522835) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449468971) (lf 131957099724906) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 131407277777063)) (node (node (lf 12550660251) (lf 3211591) (lf 12550660251) (lf 12550660251)) (lf 846777897163571364) (lf 1080987069898670284) (lf 8389500973)) (node (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 136903761928345) (lf 132507192074449)) (node (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 56630151028807) (lf 17114587343) (lf 69827243663455)))) (node (node (node (node (lf 13423018121) (lf 141304358969569) (lf 13423018121) (lf 13423018121)) (node (lf 10994520702001000833058) (lf 1736788) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1035945575865450695) (lf 141302345490593)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (lf 1369155862660481064) (lf 15906611405) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3473749) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 17114325179) (lf 68725987057693) (lf 811059))) (node (node (node (lf 13825851550) (lf 3252619) (lf 13825851550) (lf 13825851550)) (node (lf 1053944579064422562) (lf 138551887888456) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906183) (lf 811043)) (node (node (lf 10330428896601853558792) (lf 3211569) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1482931) (lf 16040730831) (lf 131407546245323)) (node (node (lf 10805829787) (lf 3408225) (lf 10805829787) (lf 10805829787)) (lf 34638576115755) (lf 1540282755446259734) (lf 132507192058063)) (node (node (lf 56628003266595) (lf 98966247473176) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 139103322218709) (lf 140754200363192))) (node (node (node (lf 801725406134829203) (lf 3178765) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 195719646969892)) (node (node (lf 7969822186296669536392) (lf 3162431) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638464533) (lf 12396716465226540220488) (lf 62129722712109)) (node (node (lf 88521357631641) (lf 3391851) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844155546) (lf 136903762043081) (lf 9372022478413690945710)) (node (node (lf 31338833174565) (lf 117659019165736) (lf 31338833174565) (lf 31338833174565)) (lf 117111478853827) (lf 12913288357932668928030) (lf 1711436586065559612))) (node (node (node (lf 117108525670547) (lf 3162391) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 136355548954736) (lf 11879702699) (lf 11879702699)) (lf 7315497035) (lf 127008828350631)) (node (node (lf 1946378261) (lf 3375433) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 5704933443) (lf 132507057873069)) (node (node (lf 87650737709102135901454371) (lf 3441009) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 9150593986187843141784) (lf 141303419347177)) (node (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 12027664488512367419458) (lf 9371954918370892693662) (lf 1720444884831944766))))) (node (node (node (node (node (lf 1335443) (lf 141304358756543) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 127007083520195) (lf 1585320401457348688)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (lf 12416508055) (lf 1744981) (lf 1135039063399416012)) (node (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 14966939803) (lf 141303419314353))) (node (node (node (lf 147339658756124) (lf 141303956250849) (lf 147339658756124) (lf 147339658756124)) (node (lf 129204361732267) (lf 1966192) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142154308) (lf 141302345441441)) (node (node (lf 10671546515) (lf 3211559) (lf 10671546515) (lf 10671546515)) (lf 97318457409704) (lf 6376005711) (lf 1117024664621220008)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 118761551593620) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 12839492372788570325020) (lf 2039929))) (node (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 128657088397396) (lf 3288703013) (lf 3288703013)) (lf 128107668906181) (lf 15772475619)) (node (node (lf 101715094462613) (lf 3391797) (lf 101715094462613) (lf 101715094462613)) (lf 1466531) (lf 16040714439) (lf 131407411962027)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (lf 94905178115550791936065562) (lf 122060287959190) (lf 131407411994831)) (node (node (lf 127004935774371) (lf 123155503644696) (lf 127004935774371) (lf 127004935774371)) (lf 1017924579749298371) (lf 139103053717661) (lf 8523849851))) (node (node (node (lf 46731190509587) (lf 3326221) (lf 46731190509587) (lf 46731190509587)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206375243971) (lf 1612349146651181094)) (node (node (lf 102815008792731) (lf 3490115) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 132506252353743) (lf 68726792478765)) (node (node (lf 123156108132508) (lf 3244397) (lf 123156108132508) (lf 123156108132508)) (lf 33539064504349) (lf 123709622493337) (lf 1657386792662171696)) (node (node (lf 89462576903014139050622984) (lf 136350717116456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 116561655931074) (lf 123710025162959) (lf 141304224522429)))) (node (node (node (node (lf 1122313) (lf 140754602934462) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 1585320401323032608)) (node (node (lf 954862087519273109) (lf 3440925) (lf 954862087519273109) (lf 954862087519273109)) (lf 16040583343) (lf 14832738507) (lf 132506789404841)) (node (node (lf 85837127663781805736280084) (lf 3178833) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465954128022) (lf 51132995510293) (lf 1135039063399170220)) (node (node (lf 15235113123) (lf 3375481) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 14765605018) (lf 9445818464107209818288))) (node (node (node (lf 13691617436) (lf 1157564758855909600) (lf 13691617436) (lf 13691617436)) (node (lf 102816082649251) (lf 116561655005256) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142137864) (lf 9445746397716005126304)) (node (node (lf 963857191877664914) (lf 3408169) (lf 963857191877664914) (lf 963857191877664914)) (lf 1466419) (lf 7449731147) (lf 61030076801067)) (node (node (lf 6375612447) (lf 3195229) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 52232641470535) (lf 110620845065368920025317422)) (node (node (lf 810742502202319010) (lf 3359103) (lf 810742502202319010) (lf 810742502202319010)) (lf 5570601027) (lf 15101304989) (lf 25233924152))) (node (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 139652204838996) (lf 7315234853) (lf 7315234853)) (lf 128107668906121) (lf 15772442787)) (node (node (lf 101715631349909) (lf 3522869) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 53331750412361) (lf 1071986469458690218)) (node (node (lf 14966841503) (lf 3359079) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 123709622509781) (lf 140203773452495)) (node (node (lf 11745419427) (lf 136349643374616) (lf 11745419427) (lf 11745419427)) (lf 5704818755) (lf 69825498701911) (lf 8523833403))) (node (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 15772278987) (lf 128108608643271)) (node (node (lf 12550643867) (lf 3293509) (lf 12550643867) (lf 12550643867)) (lf 103916265447589) (lf 132506252353737) (lf 68727060930637)) (node (node (lf 2885984291) (lf 3211631) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 136904298930377) (lf 141303419363565)) (node (node (lf 10920724719606218145800) (lf 1474612) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 47833655337027) (lf 14967038159) (lf 139104060407996)))) (node (node (node (node (lf 145140367032329) (lf 141304359002353) (lf 145140367032329) (lf 145140367032329)) (node (lf 58827831877675) (lf 138550948364346) (lf 58827831877675) (lf 58827831877675)) (lf 963883583378350274) (lf 123710025179345)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (lf 62125695672361) (lf 15906513101) (lf 136905372803273)) (node (node (lf 14832345243) (lf 3375445) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 1531274456545656852) (lf 62129856929871)) (node (node (lf 2751766563) (lf 3473785) (lf 2751766563) (lf 2751766563)) (lf 1432213954964602910) (lf 68725987057749) (lf 1007699))) (node (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 128656283091016) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013063) (lf 843875)) (node (node (lf 31337759301641) (lf 3195179) (lf 31337759301641) (lf 31337759301641)) (lf 3959840803) (lf 14027448523) (lf 109412288176133265261412394)) (node (node (lf 4228112407) (lf 3277151) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 12617996332616565440534) (lf 132507192090831)) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 16980353229) (lf 141303956054201))) (node (node (node (lf 12013707411) (lf 3211529) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 131955757547606) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 7315431461)) (node (node (lf 6789122479188201341064) (lf 3522875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 62128917192781) (lf 1941613)) (node (node (lf 53328528777241) (lf 3506535) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 123709622509769) (lf 8855513644349823500462)) (node (node (lf 1035923583082487970) (lf 1376296) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 5704884293) (lf 69825364418639) (lf 68726792364093))) (node (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 136355146301546) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 128108608413863)) (node (node (lf 12550627475) (lf 3227975) (lf 12550627475) (lf 12550627475)) (lf 846777897163571348) (lf 1080987069898670280) (lf 110016824881924623630434348)) (node (node (lf 6644097059) (lf 3342703) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 8265118743802991411352) (lf 132507192074417)) (node (node (lf 128104447402149) (lf 123157382692916) (lf 128104447402149) (lf 128104447402149)) (lf 56630687899719) (lf 17114587295) (lf 69826438225983)))) (node (node (node (node (lf 13423149193) (lf 141304358904033) (lf 13423149193) (lf 13423149193)) (node (lf 10994736874783114616866) (lf 1753174) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1035945575865442498) (lf 123709890961617)) (node (node (lf 10268893331) (lf 3195173) (lf 10268893331) (lf 10268893331)) (lf 97318524526761) (lf 8707854109071898132676) (lf 1117024664621465800)) (node (node (lf 12684861589) (lf 3490133) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 121510330671253) (lf 69826572574799)) (node (node (lf 3020234789) (lf 3219847) (lf 3020234789) (lf 3020234789)) (lf 140200551866543) (lf 68725718556749) (lf 679987))) (node (node (node (lf 1204243) (lf 3260675) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 119310502125705) (lf 7181492323)) (node (node (lf 10330428900450345598984) (lf 3309873) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550840499) (lf 13893198023) (lf 130307900334283)) (node (node (lf 10805829783) (lf 3440993) (lf 10805829783) (lf 10805829783)) (lf 94902964506261946789871642) (lf 122610110881991) (lf 132507192058031)) (node (node (lf 1324083581899038754) (lf 102264782405656) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 15235326147) (lf 123709890928797) (lf 140754200232120))) (node (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 1486230763086635074) (lf 1603340847549022244)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 12396716473473078771788) (lf 8389501035)) (node (node (lf 123705863954589) (lf 3441003) (lf 123705863954589) (lf 123705863954589)) (lf 846779546229620890) (lf 119311441666201) (lf 1974385)) (node (node (lf 22542605918217) (lf 123156577386536) (lf 22542605918217) (lf 22542605918217)) (lf 117111747289283) (lf 15101321431) (lf 14020088513050138345532))) (node (node (node (lf 117110136283283) (lf 3227927) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3408201) (lf 4093878299) (lf 4093878299)) (lf 12416606375) (lf 5704933395) (lf 139104127639757)) (node (node (lf 11208532131) (lf 3457393) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 9150593986187708924056) (lf 132507057856721)) (node (node (lf 128104447402121) (lf 136351522422836) (lf 128104447402121) (lf 128104447402121)) (lf 12027736546106405347394) (lf 1843297) (lf 1720444884026638398))))))
set_option maxRecDepth 524288 in
private def p2472232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c42d34ca78b961622652c8250fd1328e15e82fa99430f242944c9f8dae1fba64ec599193713f427f8abe9933017c6184c97857a0bd264ac6390dc20f5c32c4c938d1620843de4c918f921b7c3ed4c8f878a1e92646c8210fd1322e31c8c898db21962569c005114e20de4cf883695772b4c01a48a9804e2aec452483d806a21b441e88a9037d11f635d86b308fa117a643c06b05c532163338ab39566253a641c6950d01320642e802698ff2edc3ee4a999532264a63ec4fb18f701bc2894c7987aa196263bcc430cb131d618e87ac98e70ad44194c7180de20d65c18658906720d44194c6f87ee14d2636c7a900de31ae4cc884f0a252ede5db89a698d301bc1714c678cb2319654c894898c71f64424c849134531861ea865912961442483c99d120d0e261de848d07d10e1e1c48029070d317e0bf830705f131763f687eb0b8e2f0262dc1cd042131660e8868498af1cfc62ac1d10d05314e24e802f0b861c321f1c49907c5314624c83e8989f1cfc3c84c4d863200440604c4b94ba154c5274c498a8e10dc2a64ae78b722b9a463c40b0d0122be45788c6988f15542a44c458d1a1a0a621cb0f0f5131061518790987f1e4c14187889233145448c8849909230f64c887a898771f3c61cc7fd186f26d461acbb90f51240e4c08902986706b4618c2bd05f130be0db8688985b2de44c84c2b86561efa614c3310f7d309e19887bc984b2de428b4c23928a1c6442989af100130860db8310983f1f6460ecb6f1341306e2b087c098331cd459248af934a22ba60bcb550a69249e4ca8926982b26c44914c139686251246fc035072a21bc4b988de982318fc5e4c3f70cc924d62538bc890e7267449a4847806a211c4394c0f90de210449b85da981b0da41a14c0b89b21832604cbf50ff1301e4a789b111f930163d186ce980703dc2c84c018f3e1452302c605085d2ffe1dd841897fb0c943e04bfb86f61fba5fcc0f706c12fde39587f8916326544584bf596de25125f9c14f17e30a2c1d34bef97062cfa5e0c70317812fb654b88c897d72a5c48d4be98e322f9e31b866497cb18dc3344be38c6e1c643334be1839a1a0a584c2c516112f7e2e787fc97bb131c3c84bdb8bf22f663a7880a97af10343404bd5839a2e125e9c28b0079212e425893e97a31a2c3dd4bcf87da19925e6c3250f7d2f2e2e9860d179312a43fc4bc7934a231a5e2cb5b0ff12f0e2ef8546928f26944a34bc18e0a00ba442c94311092efe38c87fa977b1a5c3dd4bbb87c214825dcc84b1325221e4ce8886976f212c4c987aa976b1a745bb4bb38ffa12d43fd4bb1857e0d6a444c99f11112ebe3748b3c975b14d425987f897571c7c3fc4ba986f60d6a5d3c2c5061d22ce15e8325061d213642688b2974b1e8446289b113052e8e2f78ba188de16425cfc3df0a412e7642989af0ff12e6e39d880c9733104c2a64b9793222e564d289a29727154c3e04b918aa61efa5c7c84912a12e362f9854c97172d3417048cf8b52162a428c851119d2e2648c8849170f26443d64b85857a0c84188484f909e247a5c1c5151297252c4c0891c97030b945bfc91f16fb250c4664b7b91fe2de64d2891896ef0cbc3e04b7595ea232a5b9c7190f621fec5b8c98f16df26c44d74b6d8cca2dae5a1898e96d32c3c3d74b67932626544be4b658be215325b1c3f50cc92d8631b865c96b72d6c4d74b5f931a22a25aec34111a3214c4684b5b90a6263c3d74b59881a2d3a41cc035107221aa482c84f12092d5e1fd8535096a199241cc839111203925aac927132a26d25a9c40d0d092d4643688f7931a23da5a7c5510a912d363d78b0d961a231a5a5c2bd064a0c425a4c68b104e1eea5a3c40d0aba15225a2c2b106d20b825a1c9b1129d2d0624c802e967f0f5432e4b3d8c6e196a58ec48f16392cee2a985469673241c4ce88e8966f131c5934b358ea2131c01e4b33846a1b52598c6390db21aca597c1c70d261a12596c7330da92cae0c982fa965318e436f86b092b726c44ad4b27851e00f2592c81b10152c8e31c86ba9643124412c802e963f0e744094b1d89221fa258dc3510b152c66112835c962f0e841cf803c962b192c3d24b138e822c4640b880a961f251c586c9a513212c2e4c08954953b2a740024b09873a0d6a583c05f0a252c16162835a96070e842fd881296030d6c0a7858a95ff003457ec0f70b152bee577880a95f30fb42654af7932e196457ac84d12952bce3cb83d50a212bc629c851315d32ba44914aef8bee2bb62fa803c95d7191c3d24ae990a6245a55ec00503462af2573c5b7005d2b96237803c95c70dfc5554ae185962b7e166800c95bb1b3c36a8265092200ba56dc815101d2b66234802e95af03dc0064ad58e9600f2569c86b15a3009c567c83910bd2b36146803c95971c4c333483390660012564c64d08e21b4a563c64d158b193c0064ac380d22b060388abf800a2af601388331577267442e4ab9902a202a557caaf10d12ade1628358956b248c559c8531563263c3d44aaf933a243a556c39d06b12aae38086ff005d2aa62378aa78bea1622552c7a315192a8e20685449543100c54fc46b078d2a7601a8837133e21aa54dc86b00692a663ec8a979096269a54ac9831362263a549c3bf077a1b32548c32701bd2a3e0528548951b07343424a8b83520be2544c0850a4d) (q (ReplayFast.packedGroup 6 0x210c002483f907e001241dc83b00092cce3278b329b2718dc6c94cbf80b632fa6dcc6371b71317e1638c5e9c7f1c4c60847c386661f0a6e6c2c71b9937e61998df897530afc5d44c578c96315a62cc64b18b12cb63238b2c965f192c5974e3d8f8e1fea594c7c9165137f612a8dfc9b2b12346ca4e3b835206b411c4e3984a60aa271bc2c51b9d38d609185c91c6700b41c64e3188de1622717c4150d1138b63c584bd0f2538ae21187649c5311bc32387470d99389e00c8458930311bc2654961930225824d1c9a30f59385e2ab854492bb2d6c6bf48c98d86163a435c9951191217e166835a8dcf26944ae46e58f8e3864393803510d6267c42f8e170dce1b9401349a393462642712c14906b5388e03080ba9c431bec37e802e9c3f2aac3f54e1d845a0d62434c8690069386e12c82389c3316741b887dc9c2f1f6c3ec837106de166c0134e158baa1ff2709c06b06e20b8a708c10b05c5303e607803490cb009c49c88649c1f1e6c32c4e0d986a25f2705c7c91c131b6c3ed4d2389b2348c6bf4dd59baa1d92703c7c70fb520de41b800491df24e44774acf8b2616224c2c299004e2b3c45e4955932e26044aa8991134a261431b86650f4238161da83fc980b30141ac48ed931a23b2475c99f11d5380e34e87bc9c031b6452347c38d3a15d43e14dff80aa044c0464dfd830206d26fdc189030e0d624d7c9af0ecd37e600c857501bd37de1b189a3934a268c3ed4df584aa0d626f9c745102537c634e855d0f8537be39187f8955f2abc01a4ded846a0d626f5c2bf06b137a620285449bcf17c44094de58526378e0db82089bc30fb426684529a431d944a7cd21129d377e34e8cfa9bbb1a743e04ddb89d61e326ecc6350f49375e3b38dd58fb62e544bd470986c20d6408a8adc8e0f1c1c01687089ba71f2459848f3933a23ca6e8c65b0cc218ec1ec4dcf839a0c326e6c1d30629372e01580290e1537262d987ed1b8f162c2c48265022a2c740174dc587ee1ea4491853c9adb269c49f859d1ada1f72664c64b1991370e1cd8b3697171e645c54dc18b8e171401745c18b82170c0174dbf805600b41c24dbd829e0e9a6ddc4d90e261b6c3b24db98f562dac3344db785f20bd46dac11f011536ce24b84f098c318dc6304db18d32335a6d7c9850f4136a621186069b4b36a440d85f1101e202c60c8743007a051c0a5858b0b2215342db8da49b5b1d0c6d5c39f101936a62fc8b129b4f15745de4da5878211ca6d1c25d070936862a985249b2f06846cb8d049b3f052c2a64d9d874a203a6cdc6370c7229aa6ccc1150b1d2e3e3d08b8f0cc921a64ce88689b2f2dd41704d95877a11ca6c9c665182619626c8c11f17812ba63d08ae90a69363e418880a92db26744b64d8d806a026443789731101362e15882e09b1314444a5865c9b0f0f542138b7b0a2136160598cd49b07206c3dd4d818f921b7c3ec4d7f8f8e32d26bec7c70fb135ee0db86689af30b1418a4d778dd20f545f5c7d917d6144248dc995123514ce299842c929326544a44d75855e1e92441c995110535a66b489b69ae71b2c2c84d718f8e1ba45f48d250fb124064ca89009adf15445514d6d820a18226b5c07f05ed35a658586649987002402c8cc29acf1f343fd4d658d960d826b1c2c901f135863e38c629abf0af43d24d5d8c6e1ba463c4d5b8e221b3a6acc3d50a2d355e40b873b1015355629a86651aa72c2c4944d5196e21fe26a7cbe919ea1ff26a6ccf50ff1352e0e386829a930c243d24d478e2a348c66f497f930225fa6a2c3f71a8713642134c2d8f5230b42884b7d85861e9248fc91f16fa0b8a6a0c3f717cd34fe36c8cc49a7b305c3fc486d90da00d269dc3f70a752db65b687a89283250c4a04d398f921b6c3ec4d37801203dc6614d35858a1e92699c735102506360c687a49a631ba432c4d2f87da34b6048853c9a57064c32d4d298f960da43ee4d27873a203254cc7ab0dd22a62692cb431341348e3b289af935e34864d889789a3f1d6c3664d1d983a1f7268dcc1d0ff1346654c87aa9a2f1c6468acc370ff1344e5ca893c9a230cac06f4d0f858e1e92686c7130c7e1992670c3ed19c1341e02f8d069a1701fc17d4d09814a311a683c3c90a4d34160d08b3c9a07068432e4cdf8f9a337a680c6d70cb12d465a8803499ff33dc42587a899fb1034348855d08b133ee2ae87c099f301bc1724cf789b2181a5c7cb8f130933d64da8953932a254a635cc6b0f5d33ce32386cc99e3029406f4cef800e00243284ae9924a26944c2499389f60fdc1ea853515d21442425c84b132533b61b187dc99d706845b04af189f62bc2491cc15131d214e4298091124614e2674c38f012222ca673c5930fd1339627d851099c706143d24ce18e22199266fc7150ff133761c787fc99b70ca41884cd998862cfa66bc32f0f79335627d851299a70554306485d804e117c483885c99a3310c32d4ccf8f622c3c32d4ccd89f62a563d08a950f5d332e0e986889993074c3424cc78b5a1fb2662c6390cb5330e23985909983205c3f44cbf800e002465ec6510f4932ee4a2865a99730fdc65bc7230cc932d62e787f88fbf13ec2cb851317d61f7a659c1db0ecd2a5e54b8948992f0c9464b4cb189b21d92657c4d90ed532b61fb866899571c8c3334ca987a61962420c5011065169e01388631082) (ReplayFast.packedGroup 6 0xd0c78fc0e30b153c6e2dc8f169e270cdc38882b10fd61fa41b18dbf0b72362c1c288c504ba095c468834301c63c4c3888a270e2a1c645128a230c8e1b3a789c78b0f1e1a5c27884b70b212d464eb81a11e263c5c2dc87ed06c6362c4628c1511962bd44eb8f07136a1ff41c986d70562365c5118f1b143e13ec29a88710c762d4478ec3d50cc13c6e36b866107aa286c78cc55d1d453c5e5e08aab1e1d3c1e4a4886b1b160d8c78387ec9e271c4419b87eb0fd20d8c2c985b91b160e1446288cd047e09745b7884f12821ff41c983911e2627047868ea90aea287c50d83d519c93c4e304860702ae133473c878f144d3c4638c8a229e1f289438a8a269703275c78785cb0baa174c2e78f111e262e0278ac63914a935660378d5897031fec1c882b1143e218c54d8f0d1102371c037859315ce0b945c0823f119a13fc42788850136145c05d815707ae2b42789c9b510d6362c1b187eb0fda25247834f118342275a787c9d70ff226d443589490342362c1b187ed1e0e1faa786c9c10ac23aa2785c55d08b53c263b38765052a39e2783c6d70b722aac51286390342196a782c64f04561b3a781c4fb0a713bd6158836700e20b8a778c7cf145939de7788ef5145525564aa8a4c985f0b8c07e834292ab173c52d85d30baa172c4f48a8306361eac4c88bc71dd2265c42689470562068477b836712aa1c447598edf14f229c432387a51ade28f476c82c7059227440068011082630bc0f6495594b6263c5b78997109a25fc3fd8391153621a44238ad1117623ec76c8efb0536274473b8a3d12aa35bc5384f01911222dc10f83471dff010c0724efd802210ba77acef514393bee37584d70ec93b7e0d086371a0a1cb476f4eb38c721ca4759460b82b2182a77ac9d71dea3be618d8a289deb275c19b8ef49def06845a68d8a9deb16cc3f687e904ca1b5c5148385023e14a41e487ad1322251c779c1a10cc13bc65158ef1143920e613a88389b8f1fb46e387e89de30cdc6e44eef898236526e4c5b30fda1fa41328dc91dde047c0178b1d0b1e01547304eef84ca16cc29285290ad2126c1f2802f077a3662776c7330d013bae2cc859515a13ba618d8ec785623b1a773c2e50a1b1e6c286865c97030c640378b8118f53b9627e84ff10653b8e2ca8ecc9dc301bc4dd4edf8cba2a6c2438ad09dbb28942e3c7eb0fda171c5554edb8dee009c4b54d478db213646a34ed98aaa3b5e05285469dab06ec0dc8a9c9da70554768c86911d13b3e2aa85209d9b134c3034ecb94de3ab44f04ec9814a0c3a763c365033a0b82762ca1b09b2289a761ca7509b228da760c90719013afe1fb8d549d7b18fc39188c31d7726cc3fc4eb9898e105a75bc4b909e13ad614a87689d67196c54d86e115a13ac61c9839115753abe3d1830e9d5b0c6c3d54eab8d161ef2754c7bf06562702753c56d18553a9643c88609d471a443dd4b5187221fe42598b5107fd3a862ba8c2a9d3f143c1734e9d8562230a74dc32b0f793a661c88d8c9d2f0b1c0eb4ce799ce1982748c63d0c7618dc2888cd507aa01a47484e9582b23a4e42288969d230ffc00288fa99cf1b5c6734e8f85622de45e388c305ca362c31d863d00e201a41b2883319023a362ca8e8b87ae1442744c89102b13a1e3048bcb0b2a2aea742c9d7063627ba741c2270da13a062fc85fb007939fe25d84c508b139f600683c30a9139ee11a87089cf3135c2688aba8887110c223878c9cef0c7c00881f09ceb07443444e73846a38843674e719c421b32737c03b098239b636a890b046d39ae34686809cd31f2c3e48a1089ef12ec27b4e67898a107a655c63f1955397e72f8e658dbe29ea731c7130d6139860a480f89cbf396453d4e5d9b36396e36f86589cb318e432c4e578dd21b7c53a4e5589921d6c729c0370bf9394632782c10f49393e3b9877d0d9939363e587c71431392e32687a49c9305340574e4787c2114a722c6490d01390e16087a5030a0bd2720c2f705fa0b040d84e3981f2163a6d7c527024214824c1c5b1130526c6055830e934b094c367499f877a0f7c4c44973800e0b0c4b9499d8f96265637487d8931b0da43e586e9130e2fb43ed498b805603e24c4c6cd12161c3a0d7c181035d261e0d08b44930716042da890b005d25ce03f896585f20bdc13081b0928711c4234858107ca148249cc569125f1a443e0492b858e0b24006491588e20f1a485c6cd04b21b520d7c255035d24260cf8b3c91c709f471c402791c6009a002c8e30009230647188c0915b238c456485b91c6216a01ac9390069210e49c884291f324e448548e7927223e2431c97310c521164b98844907f25cc41f4505931a141241dc98d107522864c688a090ff263443f4879931a21e242cc98d10b123964cf896491bb267c49748d7933e242245bc99f116d227e4cf889e90ef267c43b48d3933a237245ac99d116922964ce88a490fb267443e4875932a21d2461c9a51b5d226e4d288d290e326c443848679362219a0bec8e502f9014647280509133239446b43b992860ee2447c94312551e864c587a090eb261c3d0487193061e82437c9890f41141648a85048773239c1dc42bb91860aea0bec89b02f9219e44c817c821f223c087405190ea014201ac8710069218e4378034804f219c013486190c2009a422c863004d001642280049087))) (q (q (ReplayFast.packedGroup 6 0x2d761588369185d222e1588369110e269c4d0886b11a22dbc17183430ffa010c2ea80e5111621e47c58074910f0ac41b48d290fb6166c5ae8f6b0ffa26d44d989b9110621ac44d89411b160b8c1a1834115a23204422819500863de448888b510f600c40198131025201d410f86db0c1a02fc00884dc876b32044228861110e21ec7be807501ca0b9c09881950a7a14e41da883a985f38644d389a110d623446174f699ed226d2709ce1917da384a7c5c5d30baa0ac41b48f6b134e268443588d116de0b8c1a183410ff6018441c4f6b8ba6175415883691a521f6c2cd8b5d15a22a6c7b587fb136a26cc435889b1ef20d0a5aec2b116b902d605a89d69d9b166c7664c478aaa311a7c3c53d0a6a013404c40b59eaa0cdc4298e4d016a3e1c50e83191d5215b44e04f898082140c29c46ab95a21aac54d46af90c61abc43d800100e93e1e42983371c9a3d5477c80b49f0b06741734f7591262a6c0ac84cf0c19311e052830f188e0b1c16485210776003278fc6cf050a00f2765c5cb0b9e3b6452c40b59d963da405a4e959d52388e2a9856d13891aae2e98ce7126a166c74a860c85371aac10f40b591aa24fc4d389b51e4e232c46288cd15ea21344428f1f1a52166c1b487db1c32388c3fc8c1506d21f6c694859b0b26386479f893517ee12cc38f860d143a0e441c983690dea02d20f3c7a30d0502d61588c8110ca218444388a5117e0a6c0d08f75143e14f429a8093016a140407281e7107605cc1a34f758aa614841e481e91e92197279fc39107263dd454d4e2387220e4c15885d30b9e180c4318a9b111a22045688245068e039479f8e229e3f269c694859b0b260da43ed8e1911aa0e441c98f1f1ee23dd6694859b06d21f6c70c8f749e4f269c7c14ecb9ec23b2a357c863153621ec7808075008e010c43a86af068d3b2e7b48f8310a2266c465884d136a23541b487db1a52166c2c98e1907220e4c3d68f1f0ff21b9453b86f5136a1fe438888d50dae0e441c982b115a22a6c5fb8ecb0c8e1b3c10a8f27068d3c7e1c8839305620da42e585d315362b441228f1f068d3e0e4da88d51a52166c70c839107260ac41b48d8b1d8e3de40ca8ad110ca0d1c54d88b90ba6087c37287f89ef70e441c98f7a9f03362c7638f7f832a2afa7bec503009214e27bdc7ad13222f1c7638ad11536174c7b84f2795a2211445388bd153622345fb871f01ca0a6c00081a11e4d3de61588ec705c621140218f77911a03927bac6f515a13dc64da893f11263dc454d4f73969a3ba27b8c93502b218327aacf5514593dbe09686089edb34a47b0cf69134d3d5642983371c9a3d547b08a209ed70ac41b48275068223547b4c86b130d3d9e15889a7134221ac43a88d106860d040bd86af043e00840ce80e51ecb01a41734b5d9d8e09145ae88c49ec739dc50f4f618b2e34a44d08b6f0ffa174c2ea87fb06d20ac4468834104ea0d0c4d3886b12363d6c4318a9b111a039403882e70a2605bc7a04f5f80e20b9a7a9c1951ea53d761738513032a3d027adc4ff00d2144a7aac33710a639347aa8a209eb32c2c4374bad8bae2eb260bc5d7182e2fda7aacf5513ad3d5e0cd8f409eab165c69489ab128226845b789a710d60e441c982b106d2068417380691292339c54d8f4b0a1a21d27a9c3cd19cf174c67343cd90d20f3454d485390a627ba7a8c6470d113d3e31c89fa9e9b27f438c89f898d727ec38a89fc80cf21a454d8eeb1e8231ac28883d7079e3204033883697af1a345eb43cd99020f3441b4f4b8c7a18ec41b4f498c7a07027a3c5cf1e05214e4298a209e8b335424285149e4312d43e784fb0bb221c431e863b1e413d0e531871514c1214e4298a2a9e8313f427f88369e7f012404d4f23919a221442788cb12062bd4037801107aa3c8c302c60518993cf60c382369d330e4c74c4e778ac23b5a429ce771de2214a79dc07100d23204430883310b23ce60dc801503d93cde2c983c91859214e4298a2c9d1f13ec52e485390a63a3c79b8e8513cd3cde74788531df13cd6798854d1e6717bc01e4f31882a00f2797c71514ed3cb6423886d11f621fc04c806907fe3a461ea85149d0f3a440ac8e869e570ac43d68991178e0b9403780691d8e3bd44cc8941131e2dbc4cb884d11361fec3fe85d50ba609bc78388691536215444888bb19022224775815901ca183c1a484d309ae05cc00a829b03cd3ca642c80149e4f07040f44f258abe3b5a791c3d50a221e6c59f426f84de09e40f44f078f5a26445bc8f069e4320fc41d888d10da039413a83489e3721a454d8c811dd60f5c28b4f0790d221b454d8c811dd60f34783883a9d1f214c4eb8a290f5a26445e38947056206847738e8e9e271eb44c88bc71d8e3bd44cc894116f20ac43fd839110d221b454d889119023bac1e68f0710760654172806f1e1b27040ac80a50c1e151c269855f14353c1e27f806918d50f3627e83cd0a213a46448889310d23bac673c9350c0d2e064da8bb916a31eb451448538562275c5a88317063227047868ea90aea1ef450f801f1436173c27d8b81127e26d43fc81a107aa339c2c987ed0fd21b5c78b8661023e046c4a2885301ad339e4c98cf714461a2c5134b8189f6252448d892710ea14d41f981a107aa339c7484b5193ae2e040d082b116a2172c3fb8f131e0e235478d87ed06c6) (ReplayFast.packedGroup 6 0x327a087c10f145125d632385b31e263dec3d282c9058e25d40064f7b8c8e16cc3d28f950b11043e024810f10553dc6008842a9e1b052402e4ecb9ee6163a087c10f13ad25d673784710bfa25560a4858e90fb0b1c006410f80923e34087460b9cf2182a087c955021e25d443e4eb382b2218c44b487d8f9e1ff418d839107263ab44c8898f13322ee45e38c1512823b2c7bd887d10c6225c0ac8bcb8c1a1204304487d8ff212842598bcb02b2224443e8f87143e17cc7c949759ee21f3c3fe8c75063626445e38c87128e3c341c883930ff23acc2f985ef12ea3e4e3888bf70e4e3e4c5118a250c8e1be43d286cd1f2b0b24163847100193e4e53a8a6d0c8e1e9416482c7001a104c01e8f8f83aa1a22759cc75133225044c78c1513222f1c18d87cf0ffa1fe41588a1f1d660c6c63a8991178e321c4a38f0d07220e4c4ba4f71863631d44c8899912823c343e787f90ffa1c7c5e38c87128e0e441c98e891cf22b4430384851ee13e2e04880bc9d33024c41b850111860edc29a410f92aa3a640874edf839e0c3274cc31b0f9e1fe43fe82b1066e16cc2c58e99016231d478689911332251c5e38941190e3d547b985291dbe1c7c1e48391072639e4744860715a23dc62448ef29dbf1f3c3fe8c751332250418d8991178e321c4c78c15132e240c4a38f0d07220e4c3fc82b11ee2287c4ba8eb389662f2c29e80b31e5525d601a897503423b7c759872e9ee7044c02a80889ee31f3c2a88a1b00223dcc6178eb09d330c6c3e787fd07220e4c3fc82b1066e27043d68f0d1322265c4cc8bb9178e240c4a08f550ad6286c7658f7b1ee23a6426988910c0e21a424284b3084d3b2e3e787fd07220e4c15883671c2205541714e9995a20564269860c92ab28a408785070f9e25544eb8ecb063a1eb44c889971206043c3e78f0d1f161fec18e8bc7190e226c2e587cf05620cdc2d98f550b16038c1a4834306c61fbc13a85cb0b6616242c589470b9e174c2ea8f8f15363a6445b8a570e2a295410f8471155605ac7c8c0ed00193e3e13a85511436174c2ea85cb15363dcc5684f8b9e1a0c743d68991178e265c481831d190e172c15883371eaa173c50f85511f153e363af882e9f17172c2d9858b0ba6286c7588f7381620044269842d085e0fb41e4854d0a5202ac08980889eab16cc29085250b16162402f811300aa03e41de848d05c600e41b184731ea72aac3f74ecb9d0e043a708c2b11c213a6637c8a2503423aca743c5cf0b96270476c8a1e821f043c51049379ea63ab241cc2b105c60d0c1a08069026a20e22edce891ee6120456843cd87220e4c5bc87cf1d123a641e6886d10c62b4400188f7126e176c27d853b1186144432183d107fd043e0878ecb13ae3d547438a1c9c230d9c7084e878b3228a43e787fd07220e4c7868e869d973b2c4eb4f7d9d0a1eb27bcceeb15353dce3fb8e890eca12245684ecb943a28a42e98f0d1dd63a247654f61843e0d22087cf61021d3dae0ca82e49ec3275c7aacf551439321e1588367190d3d56514806f06320ac463a8f5393222f1c795c1a105c93bfe3e782b116f22f1c7ad8ec71ea60b92087c9d7021e287477f8a289e27029418783131b9a0b240ea800d1e6a104c5c64eff8f9e1ff41c883931e1a3bfc743cead13322504743410f943a043c5148ecb86361f3c0d08f2a821f273c0878eca939f2ee47568a28821f173c77f89cf021e296277fc31b0f5a2c3477a410f80e20d9c1c785cb014a151c2af801f1dfe02942a680fb061e0b1c164808d01ae054c08780e30b220f040064ecb927e3b2c5148f0d86363dca765c5cf1d96287a77fc3170fee174c2ea85cb0f9e3c4c5144ecb8722174c2ea85cb1d1221a456888911e193ad61b587db048a0d0274ac7211d693a261c98391153530be49a84b308592d7637a8908809301244f748cd80fa0492443c7fd07220e4c3ee87d90c0e339c1b584831575214e37a87da8853122c27843b987260e4454d86f315a107be3fe89b3172a221a0aacce70c1221a40818e888263047407040b5983a1ff2024cf55016a27ac527804906360c641dc8a8480933d5405a8a4f13d629a4158885306d20cdc72681ef16ba30bc542898711962314466885115ea240c4688885135a0d0c1a08d290fb609142cd8845111a012475389d3085215a451f8011017e02f40aa8efe809304c402480e487733a9c4e941ef9eaa02d44f58a6910a63d8452789eb185e2a141b483371c9a34a470c87db0b360ee446588cd15ea213448188850dea07ba625c1830f4907be5278ad11d4e274c2148c4b0ad228fc00886051c4609dc13681ee9c472a6c675c4cf07e610b2302c137025a02fa214c5930a4a1484214805f079228fc0088604885314841e48ea319d629ca1dcc5930562362c76382e3032a219402f88b91b4214942948a5d0ada15a41e489d3147e01840088f810a020fbc1dc86ad068e235448089270852180429a46ad82663de21dcc273043e0a6c35683b90f4130be1b48ef6816b02d45104b4d8b4622be4228930833b0674763824b115e07c2445c10b076b2d3417140b59eaa214c05a89d705620da419b8e4d143a222c18d8319185e1ff44da89b310d6249c44d834306822e541588369066e39346948e190fb6166c1228a291d520ed47114c2f8b9e3a5476589ce91172d744454887910e)) (q (ReplayFast.packedGroup 6 0xac44d088d1068209d41a189a710d600d44318a9b117222347b384ff1e8203940ca8f5e83cb2fb4694415586d21f3c1588393072228742cb8d29134e26844d5891b10d62dbc4a086ad1382339c7448f5d03ca0552372c6970f811ab618c8c6887732fb417141ef968a1ab44974049833a1f4c0878049105a07bc2e585cf143e3b644e08fad0632164c7b641ef86d21f3c15881ef07721ff44da89b310d62e544e08d290ada164c292805f1f410ee61b487cf05620e4c1c889c10ada0cac3e0868b0d2e288c50d81a10c6e0edc4348891134e2524435865d1a0e0b9a1dbc72b07ea35a45fb41ef8a0e1f3c18c81ef06321f3c37283b71ed21fe21dbc7cf05620c64709836907721f042a98569143e286c1db89a7135621ac493894105c63b1c76680611d623e042598c9f8a0214d21dbc0110632327c462886b16de0eda64fcd290b361f3c008839107260c647938f091202388a1dcc36905621a2c5118d970dea1cac1dc46e58dca261a5ceca231bde2892372c7cf118a2e74388839107261f3c462885116de26b43728f3f144a2fdc64f8a22985f34a46898606971f305447e492f868e065410f489186d234a470c87db0b361bd464043b78f9e269c7c188cb120630bc79f419d833a275a1b2c0dd01be04640b3419d821e01241b2819d14550a5627d853483c3029c187419d904206744488a27143a27040f081e58b96173c7b141e1938226e44a089b712fe26d44a98927120221ac458894913661f3c15883b7052a0c5c49781e11436136467b87690eca164c0f281e30dae1fbc21783631d3d078618b842103c2182c2688a2317c618dc6a781b9118613ec27e8f4111ea0ff2497c9c10e3e1c8438c8a230c16007c50d84d919ee18342cc81531d6604ac7818a1f014a158406f460b8aea24ba14ac9b9128226dc4bf89b3113626d4493886b0f9e0ac47638ef50c162e3c50d84d919ee18343b487650b263bac14a86d71eea1fbc0948f2d86c60d0a5c7c9b510d63b1c4db897f12a622c44a482b1171d182e4e0871f0e42182c796801f14361364306815302563c0c50f8d11814a15846884f2d8e32288c795c5750d220ffe19587c0876f27043e782b1071e0e4c1c8832b1e760edc1ff84d109b22a6c50d85750f821a445118be30c6e06e4789cf4111850ffe4e081e1143633dc3b48599052e3cb20f0c5750f821a443b48a2303c22f8a1dbc9c10e3e1c6443188471446220444b88fb1e26287c27d8f871e56230c1db83fe9e770e441c982b11d8e3bd4305871f171e286c67b8f2d9dd63dd25c7c9c1065610842ba87c10d22288c0d086371df62fa4172865d07563cea305ca9b10c63bac44b860a9123289c44885cb0b9e3d8c4e048918f9e0ac43fe87f9071e0e4c1c88b8f0e3e1c6450e89c11436288c434886d06563c4c448887f143e13ec795893f1236249c43a8f031f0e0edc7964f2b89b218347ca8158833b0ac418c8a27033a26d44358401943a01bc79543cb89b21da20cec7cf1f0a06743fe8bdf0ff62ecc2ea87210e32287450d88470022136447d8fa51196240c77e842d079610027d2c06f06320ac47954fa38d9a3bfe3f18588833b0e4c1c88a1d143613640ce85d30fee3a247d284d900de0c6449f897d0ed20a5c775860f02ae3bfc56888ff1f45067626c801106321f3c3fc871f1d1206747d2c86b12023c247d1c3d11df9067626c893f12fa33dc7758297033a1daa7c2c7cf05622e3c3fe8bdf0ff6172c38c8a1f14463dee2ae8aa2971f1f3c50e8f7b0b96174c2e787f71d12287c2ae85470a8a02ac1f68405081a0034511816b058e3d043d28635171d3dee3fc8cdf0e221c645128a230c8e1a44341868103a6101c7cc800c9e130c646438ec715a1327e32387b50d0625d617f87a486cb0d9451545a780860d221b2c365021e1f3c1588049104216cc4ba87fb136a26dc4dc894910d625fc4a08a270b4e27042b685250a42017c1e481a1193e0b9a2d3c50705620c646438ec71e12154c2b48a1f1436173c26c8cf70b4e1d92784c3190b663ec24bac049021e20842d98337144e25d438a87190ada0cac5128a230a4a24e47bd808300f2250c743ce610b1d25d67d18a2686cb043c0248e87136a26dc435897f1f4a28ac18c831707260e3c1588337104216cc4e08a270ada149402f897506ca0684173836306ce1fbc36b8f0886cb0ac41b28f8492eb1c4438a89749f4b01240878e87136e25fc4da890110d628ac1c88393056220842d98a271f4a27042b68fb18a4a017c7954fa58b663b1c15883370162321c73c8fa31e121b5c3f7836305c6017c29285290ad20f2477e8a1a9f4716cc38887151f453a1e1c787cf066e3ec47438fa514561fe43888821144e0cac66f89758e3228944ba8a229f631f3c19b80b11f4a172c2e78a2b143e16cc7d64faf877610d41f24fad9b423eae7b9858a9f5312fc2394fa59f4a3e9e2d98a2a9f4b1fe43888a2b1042289c66f8fa38e32289451186471ef61e9416482c7001a39bc238858f02923dcc6d085fc92ab25542c44fa183420b9a087c049021e1f4c4154f9f906e3a227cec59900e233527cdc6350ccd3e6616487a49d271824303812b02b2135c749410f821e3e5e61b8a289f2b136467b81070c19169e24485a6821f043c5104f93858e3e3632787a48137004462680bf00c2026a64fcef306c6) (ReplayFast.packedGroup 6 0xda43e782b103421ba43ed8dd7134e26a44d08297129221ac4bf8b6f0cb63bcc1738765126a11fc7448ad100ca3d2a07ec3690f9e289c07e86ad0ff903f6513819d01fa1f3c4d08b6f0ff21c7c1588369134e21ac4a4839107262a6c0d086e91122196a07ec7cf13422dbc3fc871f0e3203f418c839107260da437489a7134223444d4897f1292068432d863b0c7a3bcc43582b105ce22c454d886d11d63d2c5af806503821abc012829707b21dac21281ea81fb0e441c983690f9e0ac40f789a7134221ac4688b6f168a0b8c76387f919be065438f8a9b116e087c1a380fd1e0107be3e783690fb61b6c3778d291ec60e443b18eb10e3e1fe44da89b310d6226c0f7476387220e4c3e782b11c22040446588c5109a23445b783470ff21c7c3b18f7f043e3e8601a88b89eff06540b981e89eab1ba43b24f4989aa1d924d6cd29113322644d6409b8136275a76ec84f0f4102f627d89da8137026c70980bd1456172c19b88231dba15bc2d687e90fda36fc1328385022a046c2c6862f096e13ca76ec8230b960cdc76e4ea986323aa276ec5ad0c5a1fa43f68e9182362d461328384910716a429243b189f601bc74840bd8136384c51587cf144e3b742b985650ab215bc4e08a1d143e286c18c806f09f602f44da87fd0ff21c7c74483d516fe2d4205ec01109f601bc18c82b11236220c43588750a2a02f41728c871d8e0f441d880931efd3c5e1e084bf082d3b764118ea9144e068441187cf05620cdc18c8f17136a25244358d3f1b160b941b1806f1dba287278bc3190342208c3fc8cdf0e32288c7518a1b00223c5c50e806f07aa0b944658af5109a3bcc3b181f09e2f16f476e87e91b7e3c5c08d8f458c5a18cc25d84f29e53254c4938f829a7f068469f4b7f96fe1452790c3f7145d3bde3fc8cdf0e3229aa04dc09b13ad3a6648784da9a0f17a42f3803c989b322c0adcbf519bd026e709815b013628aa5a8c1a105623b1c77a82e515a201a40bb8f4b10df2bd443749cf92fe1d9244bc7cf072220e639087fa8bb70f5464544018b7a14920adc15b1c2628ac77c840114523be43e78a270f5626444c78947178e2dbc77487fd0ff2337c38f8ef706c60d9c76e8eb102ee2872299c63f11850f3626d81ed804e244a0bbc3d70dd63bca0adce130bb620a404dcef90136289c0ad8a290b961f3c3d58991132e263c5bc8bc7113625fc60a8b6f1d8e07b45d987fb1436270439083cd0562172c19b85d9153605dc50e84fb1dea2b441e8851500d23c820f6c5cb138207b41e6ca1f0ab63b5a0f6c9c105622f1c2e585ff066e0f3450e81778ace3d520adca271df228a43e785ff0f5626444cb898f13322f1c4bf890316de22147638c8702ee2ecc3fd8721143614cc50f89cf02b628720bbc7cf1436004441c81ec81373be43e785ff144e28a43d5809b131e270460a8b6f0ffa1fe466f838f07260e4438887190e3e28945118863110205dc1f68f87143e156c052841312560c540ea85470bd23cc20bbc64702ed026e3e787ab1322265c4c78999143621344818c1516de22143fe87f907260e4438f8e8910c6220444b809a82b701bc626812f10c6225c0ad49cf8022172c2a785450a8e0fb4048842d017e13540978d06907324d4258842c8a67321c0088ec70f9e17642eb81ed0ff61c844318a9b112e3c240ad84d50a6602fa0f6c7f71d6213543b284871df905de353868081372f1c18d82b10022321c784815b09aa02fc04d842d1d3214c40ca88c302ee07b22edce13139e20a477c8401880221444cd8b508803289c2008f490b961f3c2ed8f290e3227045118a1f0ae220e22edca2708023d243e785db1e532e043fd45db8bae176451384011e92172c21087cf05620cdc38a87211e8a2d444c88997131e2de444d884d145228744368f290bb53d262e58a2913820c6c3d5857113222f1c7748f491dae287a7b0c66b14453d263d5898f182a265c4bf8991178e172c15885ff066e0f347a4440186322d442e58991178e0c6415883371e8a10027a4ca1d1e8b158c7aa4839881a02942a545db953622dc4448ee906360ac427d8ef5107221c45688f4505620b7c03481ed01ca05dc7b043cd8bae2f1c5bc82b11dea176c7ad83cc9547155c55149cf8f9e3d243fe89cf13693d267a489b517723e167be8a289e930e441c984210f9e0ac43fc8a291d0a289c38c871f0f563a244368991132e21645af8947178e213477481a11dee0d9c7588f850dd6005432d8f4903d93e160d086eb05ca196c0308f4a9f070fdc7c0c6650f3614d27bac68b0f813db67b18f691902166c37787d89ed316741b687dc9dbf0b1c76f4f67927e35b47668c809ec70dac378c6f10fb53616493891b1b0a3c0a659cbe30dd232cc59e4f5f9a261f627aec6430372199a79fc5211e770ef4793c48d07c9384e70989ee9d6b162c74fcf730a51388e73b8a5c971f2e3c2134e13809228b26b4c4d7090e1d921f7c3ef193d353e2a885209a0f3c2454d4c698c6e29ca5f6c5b30a490a6e0bd829a925f2e5444d8d290fb63ad41a186ef02022d32024c049144122460d08f651e9506761b487cf033907be43288b906d20ac40f746ad93662e540cec6e90fb5012602489d682ab13644ec410f85321da2024c19d06d2043c3e782b10092055450e85971a5226844688b6f06861ff45d987fb026a)))) (q (q (ReplayFast.packedGroup 6 0x3faa7c0cb43182a3e02865c32f0662006a864c5f301e6162a863c5530a41170e24e8123005d170686185c30b822f04862c37d0fd5430e3f687e906fe2f02860caab07061fb27d2c94910d63e9432e50bf89de158c31450bd83961a0a654c6f3195142ee1b4836f072a234c64050b99d9a181c30484cf020a2aea85bc7ab161e322a85ac4d70b2a4252859c5990c1142c608f8088a15f1c4c4fd50ad901e392418a43e3888e0f8a83fc1a320fd327e1d58c9ea157048c08b835c9fcb3f9466a50a9956638fa853c49b07c942966218c8aa14715ac04450a184ba0aa284fc11501f142763888688a13716f4652509984aa08da84bc2f705f60cbc0d850958b9e181a55ec3d7079e2af2849c277203d423e31b9091211e424c84a508f967a242484750959daa2a6c0f4824b15a1424e0dd826f0ccd42460cf908f832e2afa846c19b05660b92845c69720ed42262b78ea2a10f13ec5c1c06f170507960f28b44a10b172c29e50838e8a2032840c817101941fe429836f171541f60a280aea0f71a3c5f04b8387aa2e0c5bf50798dae196a83bc56f0f7541d62f98546a0e70fdc1ea8f70a0e30dc403582e8a0df175c5fb506d924e3d1a5bfc1a116fe1e7459f506b8e46359a834c7430732204a833c855002541962b2881d0f7d418e40b880ea0c3165c672492f8d2624ba82fc4fb118541760e68dcf20a6082282dc58920b3132436650578e9617d44095055825a04bc3fe505385020aa2828c8130ee6203a827c0a50ab62f0a826c28b03ad37de31a866706b237dc4a8504b851a075a824c1b70629411e15a88c2a08b05340eb8314a0871f243ee5041914e06fa81fc17502da0b82454c8a9037d40f625284dea0770dec17d45338f9214ca81cc39f06b101460348050a06f165c69450358e6a20c2819c5550a4d40c61198360a05f12c4332502d84661b52815c233073e0d82814c23906bd409e40f880a87e7175c1f98534a04b1c546b35023908a24c42d250218d261f0280fc837139d247e037891f18f93c8e0378f2287730ee43ed501d9e822a6a80dc72710d140663798ef3090a1f62378c36f0de1405e3d68923924614ea286c2df0a1940562d9852891b30dd442288d89f8f0f547e344af895e404e1d6845e9edf17447b74373908a23641b94f6d8f963db2558c871156138563e783931c29404618e81c0890311fc2408ce4a01f04340848cd4a01b1c7c2e987f881fb175c07e500b8bc6203a7edcfdb0b15402611986cea00f1ccc5eb50058636068431c8ccea00706846675001829e05241ae4fff8bd62c4a7fecee5113a06927fdc63b0c7a20ca791c1a11e460b925bfc1a107aa2cfc172879b16fd3fe619987be9fef18bc3d9862a9feb167c55f4ff381c2037409f81669fe31be43664fef87aa06846c44fed8cea0c4a7afcf5f19ed3fae33480951da93fa63a18fe7874620327f2cf5b0346066c7f1c0711fc30f5c1e78abe9fbf21c44d04fdd8c7e35527edc4c10b1d3f660d18cc49faf021417b4fd5805600a43864fd38a76354c3344fd187ee00443348c0708592a761fc83fb15393f3e1c08383005d2d063f587e907020e0c5a04fcd86fa0dfc6e0802f09361fa27e5cdc90b661fb43f4837d06fe126c0174fc981de163a7e3c4fb00de247c28a4fc58776107a7e1c4ef0c653f064d38fbf929219627dec25906bd3eee1ad825706c13ee63b28b670f553ede09e862a9f6b2ec41af82871c351ab631a86ad0cb13ece4a3897a90df18e44378d3e9f6312045a64fa58f3a0b827bfc8830b523dcc2c589430b1d3c06314863302860592776c39b015d3b1e23c83d89cdb21bc32c4abd83362af26b8c3a5015d34f63238eec90a70dbc4294cb38c7a0acc46144238f8e1ba431b871919661fec3fc813b1a7a108c3328d931ae225444a98485128e2e544be8b3d0fb61d94086824d190224d443444238e321f1c65987fb1a7a1fe431b86e9084625f44bd8949172a2cf432c87d90fb638ae242810d049a13526ebc3250619108e3e3871919661fe425884230ff634f409d86370dd21d944348847121e23ec6eb865915ea26a43ec84810c02136a6ebc4b1075611fc1fe85cf09b532ce38c86370f8e1ba44da89b3136e25244a98b9512fe2cf432c8be319661f643ed8767049a1214135810d1309108e38c86370f8e1ba421187f9136a26dc4a4897f1c5619624bcc5530a89108e21187190c6e1f1c374897d12f625e44a48b9516de2cf432c87d90fb61fec12683d3021a34f426acad1139d108e38c86370f8e1ba43b2876709aa108c32c894515ea2dbc4d487fb0fb21f6c69e89cf021a09245684d3d8e321ba413b826d17c6253c3b34bff8bf21d3c4094b0d8c922b2e325800c939f12c409d8a9a925f0734194820e91a3018415a82e2919718fc56548b18f4639b2448c3e11a9d1d8e39986828d5f15242628bfe8d5b0f2429044258b5a07aa0f7c05f076907ae41287ec80cb01944eb41c180de31d40cecb0d05c505ee0b78241043d03f638f83f31a79026e4e789a880cb026c70980fd144e01940bd83690f9e0ac40d086e90fb6269c4d0894910d623445b7865b0686225c5d9813511222a6a0bdc3690f9e0ac42ff819d1366225c5d981a10dd21f6c4d389a1129221ac468865b05ce0d041a1817b0c7604d40218a9c833b0da43e782b1125d019651380fd0fee) (q (ReplayFast.packedGroup 6 0x16445b2858924b3045c8eb5257873e0d6414488129c4b053c71244cf87ea133c2164b8f971e14ea92ac5250a52158c1f245bb8b7616fc01752538592001c5a5832500a62592928c5b10b1d493e53f87c71501493636986cd051208da924c6cd24921b42925c7351ce21b4440692498c9e491e1438236a48b16dc2dc8fcf1c3d430686087e892af048417b483f961626dc4ab888f0e32173c41f8c6e9aa7354c29e4f0d8f460534786446d801611b411c524388d200bc2d7924181d2162a91fc6930d052d4e34a8b52a47b02ac18a523b806e00ec91cc417246f002405752358ea2204a8ebc14523ad48ce0a7922a92630f5421345a38c72324436f8d810e52196c654810d049a21145688931153617542d1523181de0d7a917c4090a8948b639189faa457051c2c55229874a489e1d1803ca44b01f402e52238e82202a910c21504cd487e150878ea43b06dc8a3521b8152003290cc9a71236339290bc14b00b942562cb85cf132613ec3e389b5136626e448d8927172a25046728cd50a6a35f43ee909507ae04241fd86f503d945463c8878b099a1b5c8a88606840b081400d5215896e10a2909c4fb1aed48460798dcd0019483e70989eca41b108c4fe520b84a60a9a904c4fb0be227d2903c55d236148160e3820ea40715642a2520187aa364a8ffc1d50d05346e3e48d1b1b0147f60bc821ea3f70fdc8fcc7231b2547de6a986669cb718e472d51f588de47ce2388416a3e30f548f7c3f71b25318627d8c60a3db123c23951eb944628845138a1d143e18dc2cb86e923d313ec8f3cfdf0fb147960d089d4a3c716442c4811701f1478601485c8a3bf1ba450951dd8fb2476e3e58a04a3b301bc1dc51d780b203e28eac80f236a202a6a1c3d51a85474e4fe89f313f235744f851d18c6e1962857c9fd215e27e2560c4fd03362b028e7d1cd0b22162408b84950b91473625b848b09e9472e1c485910b12045c24c85c8a393072418651c782ce05a408c801901b9471608f838ca37f0e8c8df51c38bf247063a5880aa37f1d3440651bd89f60fdc1ea84d9171e31ba8ddc28f0ead46e622b845909260fa28dbca3522de29b28dac14b166d46ce05685469e470c6479140658fe60192024c2cf009139763548e5c9fb31b8c7ec49b1859226c23aac113005d1d4e3a9803b0ea91aae3e386aaa1770dc485d4c658c6e31925f5c7c917d50196167806480931fcc0244ebd8f9a3af2801c31b2005267e1df899ea1af18e486b4f698f963da27b1c7cb1ec539be2648e6e996f18fc65b51858f96461273ac64b1ce9434e32790d29d8f1d147a84aad8a9e10021d6c3ad1d8d0a6e1628aac848b091414d4f3d850a3cf28d8c4bf227142660c09098a35f115c25c845a918f231c01e507d80b241f28d6c2cb0f4946ae82a90b8a3532de467251a780c20b928d2cd950b1138367068764a34715848d0c3310f81467e26c87131a4238fa8cec5cf19bd466e162839d06192d5629e8b5517bd466615e80a506460c428cbc0070111465638987649ef31c747bc5193857a36dc600800721a9464600480f887731f2c1b483b8a31f174c5fb518d838a08228c5c08523130cb417c518786420bd28c2c3690fb5460e19987c0a3030b343d250ed8c6e43b28bfc18103612f3e5e78452a2fb15ac292517b846a1b3a8bcc7950cb1383e5bc89471c1d45de0e2830ca2eb0c943de5173914a06fa8b8c2bd15d545be1ea8597220145b631e816d0cb52b4e56981bea23718e488d4c458e7631128b5c8e1072945a63968e3d04ee451a8b3c4d10e3e3ee246cc48711b1459618881830369458e1b1916190921f728afc19319a123be47788bea2bb264431b915b928e19628acc0090111383e7078510a2af34743fd51558b2e35f28a9c7b7061d45466898d7ca29f15b47ba514d87ae30b28a5c4890906183a8a4c0ab00b9451e31b8666a28b0af46eb51438dbe18e4648865b22830d8c0c982f4a27f05fc0d8513d8dda320289dc9271e0544e61e08418a26f1be43f451359e5226d2899c00701f144c63fe81370a7144be2d087dc87a3167c1e885109d2f0c3c74b8312a25b0e745d3512b87da3d42894c4fb1859449e1ea8c2ca24b0fdc7f588fca24702542ec8538975b30545b78bac98c71ba46315121936a1fe288fc4a7096a1d9288ec4710b11446e36c8cd098030be40298db683830c740e0806f180144661e18418a22f0f0c20f41fd862a07f418751158f52444e587865ca2233d74419510f81ee0d7a886c6df0cb5442e055854c99bb2dbc66e51098a42441e294910580f215f2881c10303db07b426e51018dd2319a5f5c6db17d543fe4d389530cc943f658589b71afd3afe27d8ebea1f715d42b4808ea1f3165c69c50f7877e0fa287ac0ab0a9143ce07b858ea1e336ec2cb897b172a34e2877c4d907aa1d947d98658a1db165c632c3d518c219643cb8c64a1d70efc1f250e9928e2492873c3bf214d3dae1598f6aa1cb30545b783f30e3e20fe3cb87f8857720fc15d50e38dae1e32870c2bf0f49337666e8314a1bf021429250dd88b23f1422d50db8d32436619487bc9bd70dec6f550d78db21ac2793ca931e4d4356188904d061d434e11a86d2a1a30afc17a90cf86ee0de4017483984da20e2866c69316ed1bbe3ec87dd0dde0db46404feb968630547c085350a7a1cac3cd85010a06) (ReplayFast.packedGroup 6 0x3cbc8fc539185961ab47ed834d01de0d5c005858908c20f94017869d270f338c9c3538f950e296c2e78a66a71b108c9c5ca5f0b9e294a9c4ca8114ae173c531538780764e161558266a7072a1c52d8a7914ce29c441f8e3e9fbb2a045368a751e5e1c8c7ee536d87ee286a797ca6d07ee28e2638c6ad073a002c1e483e907120f9c0158493088e10d43488c711e5d4d8e3e68d4ca6b729fc5438a5b14f2299c36c865917ea4672638c5e10bde434c165858f069a338c2e582cb000e46b431a87ef26c6022c17d935b140229fc52d8a79149a274436c84fb18e14d8e4168c2aa6b70e3c9c0935b26da26cc9b18ef726f74dec52e53818f8e1f2453d536da6da29229afd35f14f94dee5349061149d4d7e53b8a4b26be29929b8c59718593cbe869875309951ab69b88fdb06ae0d34797800b08c20f94077802f088e11bc3f782cb162a1a840d3826703f228a40c88a2b0f52395c4c889470d594dae52c85cf14c9493e53a89e514fa40144fe4f2fa6e23f6c1a687ef01de0d5c1ce82cb071e0f2486985890b964dac1f0802f26ce0e3c2e58e57249e395c2e5838f1e5e064c9bd86609e5f099c149937b1cbe1f1c3fe89b5136e2ee44bf87a91e5e1d9a927ca8114ea493c31c937f8ffa4dd65fa8658a6d71a7c353864b038e06440c9936b26ea4dac9bd8e570cc14df638a8d22a6f7251457a8b6f132e1ea453b902515094dc61ce800b07920fa41c483e7005a11249b85379905e1fa28f5c79d23d54dde0e28190a6eb2a0c9b9d11b14f14dc686985890b1e17bc2f08357069a4da43f785cb26ce1a841658ce3071e172c9b2936d0076071472b82cb032218d41548209062e196457a899714461ec42118a84a6df0bd417d832d01154db65408a6d249e295c53190950ff94dae53a8a7d0c7244529b4c64b23594d9e53f8a87189a29e29b2ca4f148e31345245363922e24745b78af51cbe1f1c3fe4beb985a2fac53b536194ae322c52a535f8b2e2faa9aecb150d3d4d6e72b8947172a45e49acc7d926af28749aac59714414d4e1bf802ea6a303bc08f835ea69f00bc2348e70a69b0afc36786fb1c4248c68679230a697052c0a28360a69316d46d04e6d8db218e4736534787ee13ec21389050f414ce699c9146a68b0b341b053438dce25429a0c6e919a12b0659f8f5b0a2e2b04288533f87021c143f5503b857e40ea99ecfdb1b2a163a0f7c1ef0a514cee7ed858f1b2a14a2902c1a924094ce65b587aea66f0ae443853358f460be2999c55521bd4cc62aa9033010a149424c8dc11f9e06b417e532f90ae004a819c08520654cb61c48454a6572c3434452cf813e0cd2717c3a50bda204a5edc2c9007a075491e467f8be219fc7178bda8cff442c33f83a3074a3cc233fd10b0592204c33f923c9c5f38bc409930b1b9a4c342a64e2f87460e944028e2f1e62003432492cf06161a225edcbdb2452203a994c285062942063a19080a64f0da470453258aa248ba991c1c906294c860cd8832a63f0e9401e531d8a4e36bc044531b83920c4a98cc529019214822fdc6190bf54c5e34a8407154917ee30a85208bf3442c2fd85f8a59f00f420792cea62b0e940538314a50b1d3c9425313874a4c460508312a61f11c4366530d88260032985c0ad25a117e688585f900794c2620a930787320e6c01e530588261a22981cb59260302ac58652ff85021e3a97ec4c9029e2c9a97dc7490e8e00f297cc73d0e7e00f297bc7910f12097c15352f591422182979c5fb015a19fc2a652f188e24932977c2bd0642373a717c1d30c9600f43a78e2ea5db0754975cf310a994ba6418880ea5cf048404552c58e864b1281ec42b207a10ba972c36305f94b8e01e83a3159a204a970c211041e096c15452df857a0c848e452dd9b6e4b6e045802903614b6634181d5118d4b5e25c8416a5ab159c2dd8524a5a707541d1830ca5a31d3c3a8803ca59f3a042a6462781ba035c08881670c4e202a921c5e524854b3639c82a30f19060e0c4818304194b2e27d8ae8a5931b44366818f046d406e394901a924713ec49187a8a58f36b440692c58e8200f2961c1cd06214b0601d802f08de4afc155870704cd4afe3c3877d04cd4af62c58589257703bc56c4c27984e30a42ba86a2a5730cac194801a9c3b0df470e52b78d3a15a495ac3290f814ace2b486971b054ac63f587e90b8a3f3a957c3a324692afe1a48345056e0ae41b6836b157d35363918d4d19554ab60d482f4a5571fb43f492a98e063f3a75cc6831d721a12118c23100794a9e31f8a94a54b1d4440652a38f0a18b2950c7ef253f0dfc94ec37d005d4a6e40b90c2a5330e748cd8813062a0c9c72445c1904a170294bc22906b14a56406880f0512132401e529386ae491a948c737251f1ce401e528d958e1b3436982890e6e00f2945c07922f94a26128837285c3068c59e825105c14a1e346873d250b102c3434cf1864e33c2941c6f90da14a062da85b1005d49fe042811d823a1492936c323010a49b2886c639221949f613081b4a4f70c9c764527984c60bea93bc5f70079319636f8c64a4eb2034939cacd062949c624d849d0a5149be4138da6a4db3f5c17c926b84c249a6091838aa4cf099413182fca4cb165c6c052638d22115422885750035498655586cea4bf00bc57384650b1146d61888685236a1a0a92ec4c324b7))) (q (q (ReplayFast.packedGroup 6 0x285485b8a12a8430cb417b53e7888a124c27853e18c3a4cf40a394110b1212341de93e6a79f1e1c34d81b3070e099a30ec61d07124f849e7541d8366099aa0dcb6f182a1ff48d6c7970f9a28dc8d68a6aa73729ec31c939aa8272b5c2c753cfa8261874356941b058a4f3ca0e541f93661ff2a0ec3e70d22194469a541b873a0e2471c838f27020f24a0d8c890079506e1c48588a8270e6430e53c194f62a049fc8a5d14e628fc4a28b431c7d4e969c093c127f21ff44da8bb90f564e9230ec61d071238e41d38389154e00f29adca790c724d6aa06ca4f14f628fc5438a8114d218e48b74c898b9617849d187fd136a26cc5dc8b950f52292c53b8a8324ca299230ec3890b1e187401b898b19121a4465f93dfa13e1fba644c03707121ab42c7861d0b125034a0b94111316111c2e5828105160a3c01d93f319c60e3c1e4941327be366ca0c87fd136a25245dc87a914ee322453e5419950a310ca0a53df8792505c67186950d121e8c87b87ef1b7e259418b93dea82f505c3e787cd1421505e50c87d114f54f7e9e093df282b29ec6458a80a8271e3c41285fd0a92475c08a87eea81b201c3f4461d87121ab42c785890c3a5032a08c055278d50361c4858f0b120e8c01b898b0b960a2c147803b071e0f24a0686911b3628b49af87fd136a25249bf9406a81b4d7c1c4858f1316112422385890b964fcc671838f079220a49b3940d0bfa18cc088816501f2475c02a80dd064e1a84a07c6890c6a4dfaa06c4470712163c671854900b20c249e9c00d279f0efc3d2535f9cd2285c3e88a7897eb292c5418a5909f64d7a30ec037131611242238281051e4fcc1e4878f0d1a1a6c34b838f100e2fd49e985cb27ee28b441593cf057a1ff42ef861d032626d45dc87ab062e502c06f896500aa36daa05c059015e4f1c07054099b364ffc3fe89b51292501c72b8658a80f29e46448a7ea80b395c3ed54038a9217f2a00c03700764fac2a085fca7ff293c51f8a8714e639948768a68a7fb108c53e53fb986e4f5a9fcce5f150d4fde5fa93f59d0a1eac4c88947275628aa4c5c3e707d600244c553f3888a124c1f553f1805600b41c54ce3886a0eec1f346ad99c61ab491993d0a6ff395c9bf8a2ca7df1ed47214ce38d5a48cc671803ca7db14fc20b53eb860a20b43df53e98db646129f1ce5727c5338e671864f27a9338e01b8ce30016001c99e80f9278e00ac9f3d3bf07c94f961178190a7b70e8401e4ce399c61ab41c493db029e4f429f1ca790db229fa9f0c7ef069a163a9efcf970ff94f763d48a28a7b7163407a93d1873200f29c0d38127a14f6672687cf142d4f5e3fe87fb27121c649c553d5851e0a1c3674ce380160fa41c4802b19c54f4e72693d1a7322a1a5facbf515094f3e6cd85cb0cba25145b787fd14594f064a28af516de265c3fe87ab1509338e6718e39829e051c2c64ce3800e38e2356c6ad19c64f042238039000e3f6c9e38524a79b4f0c9e5ce131432283c9e4c42314254f1e08980f8a78b27e44fa89f7140627f44f8883f27754f0e7098a16a78300e4356800b000e0f9401580f91fb532b652e8a73195a28fa9dfc4470a494ef69de8a7e981b0ac460653bd991629e24a7c94f1b754eee4fc89f513f638fc4f853279cd21ea44c88b95140a289499389ee811b037406f811901194ee631f8666a76f292427d8a56a76b291c31f8a4497d7165c5f553b3941613ec50453b1888e4ebe21a8544a35b31bc52a51138f5229da671c6ad00720e24003800b07d200ac71c4cb98bea1632356c6ad0596002c1e491130d2e0f94016848d09262a9c67185890bde13242e590d31fb60d343f782cb235a062c65c53ad936a1ff2874c949275532e63458d9b0d321a5c01d838f054e1e3c3da831105ea024487493990ffa26d44a48953275628f452d8a79197229c29d5cd9b2753197472e92c193f606844f150e9947e2a1c52e8a7307ee397c874853ca2273f6c1a687ef0d5a0e3c1e4839d2226172c26090d327464e64960868f18722fd2960cfdb069a444c26090d30d5a0e742f785e10976132496053a78f524e9653b8e5b15054e663e387cd14f14b063f7803b00160f249cb802d07ca1a349d251138d5a4e647ed834d0fde0e74077835700160e3c1e4858908c211bc26184b707ca00bc223868d0d364e9c31492c1032606ac6cd938717ea3a146cd91130f554e9e017800b07ca0f2499293a58fde0e3c415878f04b64e8c5fa93a517ea3df44c8898f128e2dbc9d38a7920d629c29d3ce5d14494e968688317274a1ec25faca7714de2a0c8358bf51cb94e964c78b6f144a1f34835938b0ff94e8e5428a870f522c3c72f53a1903e18a29ccc6ad00164e6434b83e6a6e32a145438a4f26e229a29ccc6ad00160fa41c483e7005a124c34d9398a73f263c5b787fd0f9a28929cdd39b14054e1e9c38a86a733163c2c4834d0bc217d42649398a73b4454542539b950a27ac0d09114a73300ec3f79397854e4e46415878ea70f2a144f58e652006280a638c2f505f60c8c04546ad85961ab46388b151fb60d343f780ef06ae0e741e493910b9617bc26085e121a64e5c34e83e1270e00ba9cbd37527054e5619792aca70728f49c18a7ea6eb366c72b938123f23ecc9ba8ef6a7270cbc17a4fb394d228fc53d8a731cbe3ecc6dd51f99cae2a045368a7514ae) (ReplayFast.packedGroup 6 0xf24a3d844708921114a3e85a90a3e16cc94083dd2902527ca4e939d27f63c141d393d528c600349f59498a73b4e749fdc28f074d4e762c9838f13023c14a228bd305024f54a31800d1ea218d43d185850d420174182820903264e749ec93fb2721527e2d985a90d2e524ca4ecf932937052c0a3800d05920172a40c35503ba51ec22284991f5e520244cc899068152663d1858500b9525e1b489eea92b01740065481874a0e8c56a9445930200f2a0cc7cb280318dc8804d4983ba0d546a4814f0b0217bc9bfd463007935261aa84991f5e352422385449a9312641f58f3b0b6a1464a4641dd86aa07742d494452902053ca0c937f2902053c1aa944503ba16cc28c85a909323ebc2f78549007a50041aa84991f5e077428c937f0a921a5c8758d48a6ff52042e5944506aa07742d9935f26fd524e1d3882b25ff0a3c97f5491905a2f32a40d481288a51fc1d3547b89323ceca3d83e4a9030d5401d8d9528f60d540ee85a900764f9c24c8faf0a3251142a292810b66164c1e483e529021a5c3488d9b05020a1c9af838f105a28b45e693d7070e26d41338949291f064c32e5481a6be0a04145828f10561e3ca409488a91b152ca41d1d70b215116a379444a90318d43448d9aa88b0d54a228009077a51e2a22c1dd28fe0d5494085b30a32147c2da85a909320f241f28449086a15141d1948129061a5c34e86912889522e65f80f8a88b059c155944512561e943288cef0316063c0c280af04ce2d2c1c35489a72230f4a36d3e328d9520e2c994732906363c3a784c3290f33bca3c54838d1a1d04328880b031e06143c3826706c64d7ca418a7715065216a148af51cb9520e3d48991172a1f745155481807a51fe01c81471b2a1642a39c92b0f494e46541910114f907761aa84990712338c62890f707d600242238b4f03ba4e442c854198bfa4e9601d83a6a72351bc0a783a70b5a053c01d85fd0f4a0c242a44c89929a2bd4427899718471ea45258ce514b107761aa849907d643dc62893f319c60e242c9838f07924d7ca39947f029e077401e8c890bc217bc34b869126b64f8c63341dd8b964d7c2c9838f03ba1a5c3488a2d1b364e4453f9407184629c29c8d3e326be319a0eec5cb071e4e4453c8a8715064d9c31c868d0d3629c44f48d4d274a077488a539185020a3c01d814f0b96164c1c793910bfa18543c793e30fb202d4a0c539185020a2c14785930bbe1a2463393911cad51fe1aa947d87123144a3dc00928f32d3c2c84c679b36319aa3aca4d14b644a4541547380122d3c2c8946f8bea48a2a36c947172a1f64a034b4f822e051c07c46ada19e0bea1aad46f24662d3ca39947528be0d54356946d28ef0f74006546d9e7651b2a3ac399169d51ce5a783550d5a51c688e8afea8df2d3c1aa83890b1251b697e9468a8d71a5c348875aa8d31b441ab858e9e4f38c401e4b4f969e48cc1d3835524662d3c737caa9007938e62c4858b1e7650449df4b4f8d5a0d5471c923300760a3c143828127aa518c5498f270f4611a40068447086a11149458525282201fc029807d0b162d3c2e583a30bfa39bc34e81b31e02208ca2b4e6f8a4a014c03f805f05160e3c73787ef06c60c4418b8a29033a1eac4c8898f178e2dbc3fe87990f9e519e17189ec833b286450187ab05620672a32ca8527fb2a0c9fe8a6e9cdf014c03f8281050e0a2c188945704060cd271cc3891c72518c01e85891cde132487b802d2491518e1478e832491518667a906aa8bf00f426090f2a8bb2bf45c08588a7d3285453b8a8314fa4fa44ff50a994f628fc5408a7321522972685c2c31a153dc651b89e314d629547b889caa89f4edc27d944e9c131f742cb8a471c122922878ca7b150e293c51f8a8114e643c45345453a8a6285a635cc6b14054f862a393e10a89516e50787191425516650a8a8500ca27faa2bc07f00fa0e1c133802ea8ab285c543945380ca2802a28ca0b00ca27d2a27c6db14a9513653d8a3f1502297453983f709f618fc3898d54a897384c5024f7187ee3dc2a24ccf5196d511e50f8a1b144638fc513544581b20c1407053d39c26286230eca2520d6288a1aac61d0d5a4cf407b835527a5510e415878f0d3d51062f0803ca6ff0e3c1e493a697030ef4006461d8c3a48cc1c7937f0fde4cf43f49411022a2fb407c91d7088e1ecc02d8f3b0b12172c4039417074e0a2c1888317145a2e043fe4fb3950e3ecc540543fa3ca27b2a07c54f281d48b691689f8a86729dc54191fb9476296453786df23f539965438a5d147e39948f78a72a86328644e989eb0632261a9d3d3a30ffa26d44a48bb9274d50be79d8588a81f151c2a2803d27c302ac207c40f00194dfe9f0861d24661ab41c783a7051e0a2ca1785cb286650c42ef803b28764d7c1e49367281e366c9bf540f8792503aa1dc435285950c601d882d0bfa50c4a1d869f0d4650f62a983290f7d50ee21a83dd169e50e6055800ca863172c9af83c926ce50c429f940ea86350c429254338c3a48cc9f083a7051e0a04a17803b286650d4a1bd33d2822220aa1ac6170c321e3aa19d3e70bfa1e3c4158da12863504499e542f80764692a16c3bb082d50ae02c80aea853265c9ee50059c26284450b8a1513aa27b436f9004a84f29e43918a70a84b4f9c3c787b310554f8699e814727c217d491354239422)) (q (ReplayFast.packedGroup 6 0x384c50a943f141e3a143d58b0f16c1030e6048cf3088e10d49e7868d125654d40ee95310a4a54cc23783e1088a38e42fe928f2a6e54f41c3864f0d96547c0d9802f257e099c3198f010542030c0678e96aa7b1b3c118953b044e00f2a9dc02f2a7301f40065537810e01fca94d529005d54d62a487a501562b12a99c5892a42163a679cf3b0d4a1ccc679553187d20e24015802d0b12163c0a48d6323ae4a44368952f9e7a0c529e7cc09279e12647d783e5088a26040ee8c51250254b639a90510bee1604741803caa57162c3aa80552a533c140065515a8220bea9e7c92b03ba302482885f70e6a2034a8a84470d362aa43d2864f2a3e54941f08525005e50442c795270d964f3aa93c07f001954961c4803d0da2163c14294a6aa3f00ac1f485250106021c03e8335194954560ee8c090e6a3cec1f286cd0da2163c015802d0f463cf4a53d1d7062950de52d8a7118de28f2652c30d001a073c01e4c09981253c46528c0929e25424a1b868d294e1a6ca7895152a3e28a2a91d33d17da54860a49410aa3f172ca0b951d8f52263c5b78b9caa2f28943918a22aa2b286470987ef1f9e0e0c24695138b1e543e65f8e60aa070fe429a5437981253c4a8481dd1e760f942c7802b0fde39848eb8dbf00aa016c802ce650d4a0c84a4e81f7062539963d2867106293026a539503200a3994223868d0d360f2451685cb282e50dc53b8a8314de39743918c08a86f53bc2f29437079253bc2f285e1145a36541f4858f005a00ac2e58e612822001c0d893f11f2e0c5c17e8e849f2f505ca874e65a94e540c80294ef03ba0f94015802d0bbe17846ca85e50b96505c1e495130d4a163c730803d000e0a8c0e4823b05221c447328f970ff1544e2c791d71ac600f4a86c1d506294016a8194a703ba54342238435088a1a3434d85cb0792544ca8a95172a3a24ac802926d21bd545ea8b8a28aa3b546c495900512e60034724831302fe0be428f80871cc24cf2a8dc5ef0be626c4a8cc03d1dbe0032a8bd417062e543e3d58991131e251c5b787f92a1e2892a8ac3c92745544e62883e90712163c015802d23ae05242a495118bfa00ec2649396aa1b172ca0b83c91e760f941f393a3005611d49288e6123ae052402d95110d1e54342f793230079544635283150ce22df4802550f8e463974538550da866366c3d48991131e2ee44a38b6f0ffa1fe488a8659049e509c72e8a1114aa29ac530906f1ada3ac29fcca7b150e4fe454b8d80aa17111c2228628aa07540ca7795098b1253b41c45507942250fc31c865caa0b153c5e15503a39628a4a7695018b2653eaa7fcf3b07ca12642c454fda3ae07f2a7dc7a929f32644a7bcb9529eb4bfc51554f383422802a78c5b318a153be2d48c50a9db162471c94eb80723652889c9491772397488954a783ba529c82885f70bea51cca74c651031e00f40c58743101a1e1c14854cf95ea50a2a53c68d0e763cec1f283e7101a204c015802d24a21e1c2fb85f501f2358c003803d28d708ec14886710f494bfe6c08a249a4b349438c871514d53496536872314e90d569dd8d25294d07760ee94bd06a90f8e2f084ca86ab0f8c1aa849925fe53940ee8faf07d20f9494084450d2208b4a6794c30c9e51aca73c46f260d51ae368828f28d61324601cc030019533e1cf83a11e67260401e4c679e6625e21f1c35509324bfca7283e303ba164c1e48faf07d20f942d485b30d220e749c08d9b27c60e3ca3689b30732533c9eb8c67150d535615f94d4a9cb1a5c1f254e3850e0a04133502987320b1481454e1991253845248c8b148d53866449361225229dc6458a7ca72329dc31c9390a9bf196457a8947135225ec3b38a7f1b0229d2576c39f15d9531611686d2a5ff077497f94bd877e34d29fec4cb00794bfe1aa94c5297a126497f94db07c607747d783e50d2a4ff2698ca811a622a1a9fec5b30b520e3c1cc94cf145a4ff43d4898f16de4f5ca6ec7c71455536e34d83e4a99b29542e78a60a5ff4bfca5e8355298a16cc0ee8593299951fe0a7947ea9b32b843d254d785960032a66c2c507921a843d286350c8e4fde9c09488a5ff0d5424c83e50d1a1114a5e94c5250216cc28f85a903ba0f2441592ff299a4fdaa6ac2cb0365534e3d1864f29294fde1c7839b27ee08b4a68c03d252211bc36854cf87363ccc2a254cda502532e15f90cf0d5a09540d594c995ae0d7a4c0c5f50e962602a63c5f10a891ab615f86aca98b31441aa54c3a7aa08b436786d308de1d6aa60d129143d52fe0a5803ca97b0e740ee54bba8a22972a5cc5810d9a13243ad43e38a320f8aa5ac5930a8a51f6a3e82bd293e20bca5a48998f96525c44c8d28a96f285469489fea96b49142e454ad8f4a3944a5654b3801211c4a3c54b18b5e00baa57c2c1295b0b0c00654ab949a339452d54a1948e528452754a99a52529e4fe8d3913f552965258a1514ee296453789ff09f6339431f82b11db9528e526912914b552868358a44a93f048409182faa93b0c846185493883200e425c9492a93334e450853bba77627f2a40ca79147a296c5388e3f14fd51f6a2c946f9c2628249d98c2ca88b0644006539d9412293c03289f297132e246724d49864630c20eec1dd06aa35242c0946327394fee0a78aeca7d71f2c880539d829e51bc1d34d499a9207741aa84991f5e) (ReplayFast.packedGroup 6 0x1784441805f2a66047c2348f3b005e3f3c224825d04c2095ca8486a128d61c445668209062e28a40ce87ab178a26443cc87cf178e519aa92c7a503fa193c9e7550996d253c4a458201181238e43f48619110654cc23485e12b01522e1008c0916d253c406181dd07d20e24aac802b0b12163c3508d6322f317842ef9552981308045b494f101860774604869f0d42111c21a91790fde0f845f687e91c723f3ca08811f105e0e147ed880304ae51ae57292610f464f3c0fe5179a9e20fa41c4802b0b12163c6b195750bea00f43a69524981308045b494f10186077471495592aba1a9c71c8447086a556c78f85fc84032da4a7880c303ba542410085e11b2a163c8bc83e9007a3024015802d0d42475c3f7838526bb0c8498d5179aa4618643f44c0998120fa2100cb6929e2542406182010d3e111ca9183e9071200aca45858e840308045b494f101864de2100cb6929e2542406181dd0bea17c46ca858f2a6645e43f78bed0fd20454223857d1006358c01e83e50d4e4d743d281cb005a36fc11d832d0522080499a5179a8760fa41f3803d005600b434a87511ac60ab473a946aa00b1794aab4d318b2e297a5b4cb6929de34c42f294ff0b16111c2228fb69a63030c8028b6918d253bc0ee91790b9617842ef95830d3e1a8401e84470892111469887a30c9e0034a9f83e10a4a54cc03e86c50d9600bc14f9576aa7f0e24aa0858ea8cb54fc5264d31807a53bc1e49585071200f4ac2846928ca1494ac38711051a0a0c69887ab062e0824ac4802f034e00340298312ab1304644148632ab0f56142348ae50d9e089ca9d55858d9a0a243695583a00a2da48bc85e1018653bcaac955d0d4e111c1f09581807a191c3a48ae50d9e089ca9d8524a2f32da4a7785891c720e22634d4ef0bc653fc2c4858b088e11141c4862b027a38e25b4d00501860f245b4955d22f251943d48991128e552c6344d319322263c4a38b6f18d24f643fc4c6998d234c2abacc5107d20e24015802d0b1e25548eb8e61000e152472a85fd2abf1b4401d8236a2f3030c8028b692aba1a7c0ee844722f210d42228981298e557c2fb95752aff4a04abec581007a55ee3a68e82aaeb030c8028b692aba1a7c2238435088a2604a6391790bee0774aaf83e10a4a55d401781dd007a1d34abcc29f044e55de0e48290aaeb01f401e874d2ae72b94006555f8bee31441f483890056163c6b19552a2f3030c8028b692aba557c34f91cb07c210d422383c92a56164c28f92810a8a55c4a329179142e29fc52d8a7114ce2a1c3e787190b9e3452ab8c1ad293955be0d38190aadb00dc3ad92ceaa57162423785251c7254acab5c0370eb545e63d48991128e2e548bc55698fc21f743e591dea2f3559c374917918c5559e5098d2913f955963a682270d9d558e079800caac31ba48c2555f81860774974555d8d2a38a432395591e760f94a7f86cd24a21d240a4803c96d3401406181dd07921a9c350843516d23c7e78f8df296d31a845b494598c8e52b278fc6471c52420c2fb88031e3e3b1a5b4d4551c2651644ea943f13da477c330831b16d1556e3238e290a8a17cc01e92fb0d9e1a241138f3caab3191c7148c5107d20e2401686d312aa08c492655578b1a18acaaac13d01f1500e9f19402aaa7550401e5551942246144fd4c77a7c631daaa0c1c9061a0c54193942aaa7b1d440e58688a9db204ca98858897d74f8c1e483890b12178c5fa87a91322251c9de86591cb21e6c53a8a4717d62982802c0c326be07741e490052a7a5504a76933d2a42052422383e50d3e30260158c08aa9f06b417a554d8bbe15127cbcf971451552e51195499456551e2118a26aa8b46144fb554385ee080c17d554187d20f9c1c4802b0d2a544c2c4553f9492108c522553d8b2612641f286951b365222a01cc7717e940169af80c303ba0f24353844728064014a90859329de54f470994551422284c31c9100aa7b1a84a9b935f2912003431a8b7caa6f0b0458a5521a9da4cf4a908524aa63130c6ca542584ae0bea604d1d71811500e06186a7088e4d7c0ee83c9200a41142c994890c6a51ca822d4ed267a14942fb9410a00b1a8462883e9071200ac2c4858f12aa398402c8c099ac63992061c1dd018653c460494db0d3600ac24694ff0b1e54cc4aa87ef1cc201646b190051b7d30266048cf30d1a10d422381dd018653c466091370fde1dcc412940307c22fb47e795332a56047c1c2846f1e0a095c93087a3284a17f401b9044a80753c41f48389005600b42c4858f12aa4b2473080590076500aa85c369068d50962a493cf80a60032572c64f04621b3a061d3cf18120f24061849918a2147c94094ef07ca536c222868d15ca5094388950b0d8a52b4587550ba9a6003407985910b960534a9e82c300b9534e327822b0da55096572882b259e3c143c7800d04a61b3c05394d295cb20ac948878f04a60a8457286d081874f3c60480c329b61a6c015802d091a0f9ca7f858f2a662554730800725221b4411b852500760a8ca1a9424a59f03a40799528a51f0c5418692cf0019030e9e78c0919e61a3421a844703ba54c41f08525125654d4061928f0e221dcca8585e52a6d54f67098a15142e28647428e4d1789542ea8595379452547e3d4898f16de32d65168a1f14424f6465a528f879254ac2f29537161f))))) (q (q (q (ReplayFast.packedGroup 6 0x28aca74ce5d152e3242870d0f307d2003401690d317f64384a888588a72f09fc3c750e1807200dc3ae93969f6f0774061838921e6080400690d3154e3edca7490e0a27f197488a8c8914962a0c2cb8a6484030bbc0618bfb03ba0e2487982bf07921a8400690d31b36500c2c489550bde0802177c3e9005a030c1f381dd071243cc15f959f2abe565434d928d05de53c4328858903161784652831506464e32177c2bf036244fc0c0835905de0c32a78c0c30712557c87982bf0b121784a78800cabab45a455d5595818607741c4955f19c64fcc87982bf0d42557400690d30ea60f8c100555f81ea17942c6555d8bc61622a95c8b3064a563465253e5a7ca00f2a78c03d045e073c0c853a18bc64e82625c735269d21f636695850eb5030e0ee80c30d8e21f4a7887e90fde1ecc3da88211046312c6df83e907ca2fb4a90869d0d2254cc08f952b098200bca8d8e550bfa3c14495814d21a9312e43e94f101861fbc1c18fcf091a0774aca88b290fb030c43e8c4b0d223cec1f284992aea1ee479d802b093257040ee830f23ae49429c6d58d015d312e62580c310fa1b1c9c6869729ca3cec015802d093255d42a985890b1e255473085fd000e32fc01d87372ba9394e01d8e52a71b312c061887d0d8e557479d83e5005600b424c955ea6eb3ecc9c191f9271a4dd2aafd5750aa616242c789551caa39842fe80072abe32faaeac2370da155d6a998524aabb030c34e86c718964f343638c4b105a030c2238bcc9897030c43e94ef0aca220c62586912a31555e0ea830c9897030c43e8565110653bc62586972a31312e061887d0aca220ca778c4b2a333ceca994c4b8186111443e8565110653bc0ee8c4b00fa0464319862b0f6a17842f295189897030c43e8565110653bcae586c701861a7443e83e1088a159444194ef03ba5574aad803d0aca312ca398edf0f46543e9e790d4a00b3944006487d8d8e030c1f386970d3a1a4443e93cd01860f9c22383e900560e249f98c5103ba312cae09595061d21f606183e70d221a5c22383e90056338c1c48c510d8e21f42c4858f2aea543a43ec0c307ce1a4434e8697088e0fa4016802b07124fcc62886c703ba4fc4802887d030a06c2802cc5107120fa4016802b27e20ab443e81b1030205fc00386d3200a555c3a985e1052200f2a26d44d149d572ea999419a67a365401c94109a3f561482d8d1e98971ed41958f0090fb5704a9982fa8d8f030c0ee8c4b0d8e1a4479d83e507ce00ac24c95c12a661e94292866d10f9312e06188151b9231443f446c783ba030ca0c86c71e760f94a7f802b093249442fb85f52a66398401e8525197e1d3443ec7b310191b1e51580c30d3a0774a0c95d52b960e1c1e4887d0b264a046258a05070e1f2cada89a712924eacabd94d30556075c0d9826712561e9418686c7270b1ed44064c4b8b024e1440981b32a621b14625487d8d3a111ca9085252a66575c02b887cabaf1e94362864f101a4f3c3da90d4abab206c82895d3901a17dc2fa87430079572eae58f3b07ca1a8c015849927e20cbcae0953305ed572e34e95cb0a3e574615e8325186257363d2818512c9572e22395210a4a39449e788b2a70b160440995310e9a1b249c2541983ba030c1e48c5107d20f9c1c48ce3088e1a5c34e94c72b965734a00d401287e283c5048a0b0c6e573aa00d401149a2914a0c8a48a803500453889e914b6280431b81a12b9f13ec6c454018f9656d44d3891b19ca294ca008a56ab9b4fc401595c1005a1e94a9982fb030a425aae5d00b2b932874510859714552dee5038a17141a283c5048a1316f6282aae3cd31148931a66348a5aab8b29fc2cb8a629a6334c453855c385f60bd4198808aab83163c4aa8d62a017207480555bf87da32daadece4d0fb956ee7b790b8ab733934ada54c1a9822872adbd1db2b6b56c43ee55b3a98e379c26384189a8b29c452d8a7f14ce351451e55b1a92e2812a40d35f1cae5202ad7c0a10079395e72b87d8ab031f3cac055ad80ca27baad5c2bd1d92464aad4c30d018e0c525b5c72316d62f22ad3c56721bd56964c8898f16f22dbc3fc95a30e4629c45298a4520c2297aad1ca7914aa29848308a46ab43131420c559f8bbe1622acec31705f9566e509806513f95666508806513f5565e02c800cab2b475c2c75593942e28342cb8a08a6e33a3c9b8558d829a56329b5d36b150956460a2854cab1f35fc50650a9a1522a12ac6c1450b193a3e7478a4eab1717942c592cf027a1dcc3ba862eab1304446b155878106149282dc46f20b508c61189444a0b311bc82c5583941a173c50555818ff23c467888a26a30f0af48c3556d8c021da2aaed55b0bca55b42c5555b88de55662f08588a88b1b3c5669444aa7f2b34189550b8b16163c2fa8d94aa1304cc072548b8ed2092c3b2546b868e0d0c139821ea8cf03a40174b7b89b20fdc8308b7b084d4bd63e5950a9f6f17dc0ee90509e3f01bc48c4c6994a2165c5204c09a5ea06925b4c919021630b2100c3211949067601e8e750019030e5b494f1018606744aa8f3b088e11143f48201105e17947db858a84032da4a78819d12aa0e2479d844717da00e46ca84690fde11247e78faf018607742fb8f1f0b161a8409e814515223dca0cecb6929e2030c0ee8201181231a4a4587ef0fd238e41b186190b96) (q (ReplayFast.packedGroup 6 0x10d258dd4bd009910d625d84c90f1d08c64aa905b2b0a00f2026c0c303f2077421a804d15fa1624a2e8b1b29fe0e2422385251a6a45e4858404d886a08c402680c303ba3bbc879858f06a246b43f487b50f4a340c006528d94d629ec51b8a5514c229d4692883f179146b6061843504623bbc2c7835101de43cc0fc81dd2bc21e940c591ad1c660fa28d6d1ad088e1494ad490b0a35b38cc1f25113903636b27d2d3811b36444c69287f9136a26cc4a48b95280a501a681c18b061910d611880c303ba10d4a2e95df05964a5a21ad5e105960d640c78d348463030c21a8d0315fa16242c592bd163603d4130846f001a193c1184d0383ba030c9c3941303ba030c9c38d6515be1e9221ac0c303ba10d495e822d156d10d60ee80c31bda46b4a09404d809a030c0ee8435270e4e6c9468fa5091a340a9cdc1dd0186013421a9387282601340ee80c3086a46b49c3d0d30b0e0802946d4131acb1e8c2c38d64a3f71e8c18a4ded859637b28d6c58715be0d6a681cfa50b0e080456f8361045a08cc017811f001a340ca2f4fb7a1e625549464fa58b1e0d4c369420185960802681c14d00b92b162fb82cd01ee40aca2f4435809a030c0ee8afd0b12162c95e846f045a10d4a6b8358886b08b407a8afd16360984562944487cf0a9c3c7404d9f6e575c21a95e301860774af385cb1dde163c4aa804d1a061a6c1f387ef1f9a0d4c3b98787038600f42f78a2d14521ea44c78b6f182a545c8d687f88387070c1484d03809a579caeb843503f21fbc2e583c906c64e6c0d789ff14ee279c7d28a6e835f366c7be8991128e06bc3e689fb1a06278a0d7cf7d1322251c6cd95dd245a19740d089e10e46278a026c0c32bce3bbc4aa85cb1f6e575c21a95e3059605ac0ee83c9270206bc34d938706b208bc01e85ef0bc24e8c9d38b6b23f61ea4a74804ca3f747ec53b54e99b361ea44c8898f1332251c5b789410ff2196472e827b0dea1f5c52a8a372b7629829c3cfb7035e536c01681f90186579c777858f227f03bc1c6404d9322263c5dc8b95182a1f6c36f86f514d6295451b8a611b8a0fbc6378f67009a20ca889ca7b29d22a1a0d7c435270207e406195e71dde163c07789550b96575caf182cb1b3607741e486a5270e57941ac8dfb035e08a40c793e5005e17bc2f083e1227e569489291130f52269c53b8a6524ca292aaf2c3c927eb0d8c9fa95e4abcf3edc21a80c32bc60b2c0ee94ff0b12162caef8447088a0e24a9880f501de08a41ac837d04ba1e3c415862b02ca1e942929179831656a27dbc0c303ba07e4aeb95e3086a579c777858f01de1a7c4aa8fb70d420b2c8bc9378abdf0714186820303213ede2e582cb07924e049b395ef280a0d8c1ac8229045e00bc01e83e10bde17847db55ef934e26844a48b6f1cbe57b669287f8abcf0b2c2c4858b071203bcaf355eb838a55baaf3c69f088e001c3d28525031656a40444435886a030caf181f903ba579c660950b01de0b2c5778743045e0d641c682a1052257a60c587a4abcf0774a7644358186542c07a95e30596575c0ee86a10d3e111c21a94c729da17d4aa955e594ee53a454155e381865174af0ceef2825577e2c4858b091a03bc01755dd9d0a2f12aedc7cd1789576607a836099e71a343478cf2abaf575c06186471a69575e061933d01ee54ae9b4800c935f337c38a89aea9e70b2c32593e503a200f2890c37d0fdd3e960d08ef90e461f347d29120a80707dc1485125a9e627a26fac32704110bbeae28a48840308d41b041f98186077415f820103f2126428f9281219e37d435641f98402030c15f81f905de111c28e87b91e760be43d290f3030a0032177c0c304020afc292807f271a0804292807f018607e415f81dd28063ceca7f82ef0bde54aa177c1f90186080486f81dd0a4a500c79d807f05dd3dc651b8a6b1396278c8928f70a807021c15f83e1219e00bc1ac87a5045208b4328538d962a0032177d38d116507e6061820103f2111c28e8f3b21e60bbca01559583524622a01c6a5280654460d4800ca80752743524e658dbe28920fcc0c30402149403f81f919c72c3469a41f98402149403f800d018608040ee8bfb21be1494043807f1cca338c246858907c2007435289550926544415f81a92bae2a9c2f784c9271a07e417a8207288507e635282f1288607e41894ce3857e338a732c2010a4a01fc86f80c3057e0774aca94030d1a3cecacf938d1cc9500e0ee80c304025654292807f28063cec35394ff12aa178400682bf0c9606a40e393e4ab2b149403f90df2b2a500c79d86a5003a53fc4aa85e1001a575e15f81a9007a08bc0e182a306b20bc410454038a4a01fc04382bf2805565603f80872a230afc34f940387c2338e867802f06b208a4006420198a208025b5ca83150e29c452d8a79147a1ea431f8b6a8403030c0ee838921e62fec1e483e907ce4fcc671802b005a080434b869d0d22500c00690d32b2a0d8c6cd93e30cb22bd44d495111455565615f83590302570aa88cc910fc253c65108597148d500e879900b2abe0034869875307c600f411782ad21c3073c1484fb797ea500c3d4863913222de4ad142018402030c1c490f305df003415f8b148403030c5fd93f307ce07741c490f3057e0f2417782010d3600348698fb721c216244aa85ef007a08bc1ac8363144a) (ReplayFast.packedGroup 6 0x12642c983c929de16a41df95df07d6561434893f91b364e04af6946d136510d621a80c28c27095c14841af82b601342c085cb0932164c0ee83c90d2e1a643458faf21d60fac28f85b30b52184c0d785f318ce561469a95d1270256949fc46139036574a0d7c04d02b6126434b83eb0b66147c34c90eb0d16172c1e481af1a6a574487441af809a056c24c869707d616a42d992810a3e1a64a72868b0b962a4c5648711045a57447098cb5140e282c89a8a0e82b7308c7cb85f103ba01342c1861315ce2b7cacc8b19035e0efc1dd85cb0792056ca0b8a850b961ea44c8898f128e2dbca0a87f90e223e3a542c5cb26ce1ea40adc15b15094d9e4c8898f128e2dbcaf69414a52f0a241428688a43f17d42fb92a500793e5e0269367035e308c2c983c929c12c3e14293a6835f308c7cb81dd009a160c3098ae715be2c3cacc8b19282e16b49b383bf0b9612641e483eb0d1a1a6c0d78a851abe56920d7d4170b9628b46cd83c9035e2e744da8949177219743d58193272d2c661be8b18961f3e5c02686130b722b9c9b38c2315be160c24c859303ba2c3a7cbc04d0c2616b457385f50bee205c9f3803d0e86487a587c0090b960f241f5868d1b364164a0b8b0f14962964a5295cf1f9e064c15e8c70961f505c3d4898f16de2e7452e9129149d184e9b38c23009a172c2c983c90c262c3c7cb85f126913e5e5fa94a3252e1ea44c88b79172a34e4ad14b0f809a12649b386130b92048c090802918462b7c00585830b96164c0ee83c9281217c41f593f90d1a1a6c0d88b05161e56747cb5445825a42e2a04c04d09324d9c611859307920fac346948528e94d9642495b48c274d9c61185cb009a164c1e485e30bbe4e04309936527224fe48948a55189a295a309c04d093216bc01786130c2a577c9b38c230b260f24150878f0e22178c9c085df0b9651d49fc94018ff226cc9d1cb9525fd4dc6a9e8aeea6cf308c02685b3299d4d269f193a326ce35840ad524d8b064a0482cc2c51f75308e56f83bf001601342c0849907922a4c56490592b0a1c44aef9599007a17dc9a48c23249a426401482570b924d6c43e83eb0d2a12642c983c928f94d6e72787ea984717dc2e58593045a2b9c9b894750f8e1fe44da891b1772308a9a4cadf009a16041df958520b200f42fb8a930e222b242e58593250216cc1168e4b057a3efe5158e4d2b72269c4d08bb916de1ea43fc8a8495bf01340ee80c309320fa42c19281086b0ce456f8fba86730b2c1148360809b013400483bd077e10d419c85889ba722cc9be4ca3ab762802646c56d21bd2c6e2b292a2886b1fbc2c789550f4a0d4484f4339991a01341de83bf046210d4005800903ba0f2458d83392016542c2fb85f12a66398484f80291ba60f7434e86910362328cae494009ba7542c730802b0be217dc2fa83eb208a15b43d987b91c9254fc40643399636323402683bd077e08c421a81dd0671262e9f1944514fd0ce66e98339077a0f244c5869d0d224d7c2e59533145a57b4ae89576931700dc4c54fa59b363efa6e9c3bd00120f749a485652a410ce69af85cb0792577ca28959926b64f2c34e8693281a366c69295ed23f23e945bd928d281226cc19c86e71ba54f2e1e4935b00160024af0869103ae45149e555e187924d6c9f1935f07d64df4015802d057a06c463883630fb6269c4a4891b1cb2568aaccc5ef0be600f2a28d5df077a00241ee9348a6fb4f8c9e98e1328a25664acd8a0726fa2832ad5c4c90eb14d261e4858f12aa54cca908e61213e4d243dc80292b563904a2555df8bc2575e2f2803cab7728f452689e914ce3c8c4e85447a88e2892a22ca79147a2934a228a66ab571a4c9ba5577a7c626d4a8ac9491de73bcc72c89fa9de7396477989e2a10f28dc4f18a5513f6291c84389ca991b10d4646804d077a0efc1188b1b26be545421a86970d321a2c2e5800b00120f24abb83eb005600b49f895c11cc206c4a8593ff2b8656965ce8e13136a2524a83557783ba013400483bd086a0efc1188b1b0d161a642e583c92aee15b42a987b31c92574c45990e8aaef01341de83bf04622c6ca9050e9945a4d7c51590e9136a2e72743c02b1d0d5456026843516360ef42f286972a2a262e4c5858eaa2b1594aba4435809a0ef421a8588a9d3427ca8a52a3a54618aa9efc335061d10d602683bd00122c6c21a858f12aa4f7aa67c3c91456289431c86df299e19629cbc3172b552fae5b78c15173a28fc52e8a731d1e31ba21ac04d077e0ef40ee8955046210d42fa85f10bc600f49cb8831254a1a7c1ee8beaa72f10d42fa804d077a255401e800b077e08c458d80090b1e3984014823b077607741e493970d1a28aca42d48514494e5e3a1939729ab0a8cabb53979f1e1a9221ac04d077a0efc11884350792172c9f18a2d02b61ea44c889471cb2289221ac04d16360ef44aa83bf0462163c0048e6100520eeca6a868f29d220ac21a803b0e7e4f9c9cb8688a9d3178401e873f1f1d53569af85cb145a5474514545d8ea23e3aa22c6390e2a43ba4edc9f30342276a0adca7714fa1b640ad529d8fde0f7c94e51ada35a28daa03d53d0d4d4e6e9cd92bea74f09fc133539ba9aa0d620adca7714fa056c72c529794920bbc8948a56a35b291c5358a5522f313ec637505b8fae145a681c2252806099a21ac03d054e))) (q (q (ReplayFast.packedGroup 6 0x7e40ad804d0932164c0ee8faf0672030c00483bd0b22045c8eb80f9027a2e34a678a9319e61c441f485a907ba1a9c9778b0487d34fcc1f591cb088e20a43184339809a056c0ee83e92502301c2c28338980f0fa40fc815b009a12647d785190a8a16a494085930792164407b8c0718460efc5654c23a98a4e04a44879d0f364e449a493891cda318c53c4c0783f2013424c868d1b2d2b6e4a4893e87d3013424c8faf03f2056c2c983c9071243dc1f584470d1a15148e594750b5e00bca62921f27f24f8c6b041f982b6077487483e915b643a41f4815b03f2013424c83eb0d3a0e242c885ad0b72077485591d71166512a1f4c1f9009a12641f584471f5e164c1e483e9298e301a5a0ca452252294a1f4c1f90712013424c83e902b643a42c885b900120fac22390f71f5e164c1e48c23291a03e401c8b4110fa53825a0c1f90712013424c83e902b643a42c880090b72308c07c80370b5a3ebc1f58447291a2b9c87b859316822b2412b935a96830fac34d83e900160f246cd823d1912340c5a08fcf291e4afa681d41728de5292611c1f90712013424c815b21d2164457393f321ee3ebc0ee837d298a03d461186a10ea6132c01e829f1a05308e0fc8389009a12640ad90e90b2203d4573837d07d64fcc7d781dd0d361fac3b98c23273543a60fc815b03ba43a4960900b23954b0696081f9009a12641f590e90d3a0fa40058009088e4fcc1c4815b03ba472c2c885af23ae03e401b813d03ae18c43da8312a58307e4026849921d206bc9f990f707123ebc0ad859303ba0f248e585910b5e03d401794c50ea6132c01e82250ea64f8c9c08d9b27f251b46928a2312a2199c0db82910526537a90fd3910f9229da89ac743102143a6026849903f2056c8e585af07120fac2238faf0b260f24855948d180d42ae026849903f243dc69a50598b9e2902587cb0f03ad3f0608b85909f7f3f3c6384fb3948613645174c07a98228a2542d0cf057e570a3ead3b90cd60fdc51b46c789ce0f8a0fcc15b009a12642c981dd079214642da851f250216cc2d481f9150a203c82888130f6a1c447d789791f661b1c00483bd07ba164435191d701f200e401b813d0eae036c564801d04ae094c12a82fd041206dc3ea8a5b147a29c46a08c071a891f565118637228e25444a38b950cb255a43ea95b49f6707e40ad804d09323ebc4bc8a8503ba203c3da85a92502147c2da85191b2e11241ee905901ee03d40b380e12856535c1874d97a1d634d2542c1f902b6013424c8faf12f216a46cb85b30b6a164c1e48a85018600241de83bf07ba164407c803910fa366c9c09383220247e2542c1f902b6013424c8faf12f216a46cb85b3250207741e48a850ea64dd419c844507ba03dc2c280f5001a132c1658229007a0d640e7825d05212a169408a85045a2b226cbc1f902b6013424c8faf12f21a5c34c90eb1e7616a42d985b50b2607742c88fb31a6a475c51688b32a2e365a7d9c1f90d2e3cec0ad804d09323ebc4bc869921d653942d485b3250214642c98a93298a393c3888bcd1b2f4f0c72695b5183a32d20fcc04d0b5216cc0ad81dd03f24ba40ee81f902b641420fcc04d0b66164c0ee83c903f21a7c1ee80c3150a366c9fb41f9809a14640ad849903f23ebc2a24c23844a4ff20fcc04d0b6616a4940851f0b260f240fc83dd0d4a308c9fc8b6b2866354e3d493a31321308e1df83bd15262b24a62871104aa5274582cfbf2a3e4daa0fcc04d0b664a040ad849903ba0f2406181f929b62a1419c80f7001a0b2c11493f506b10ce62c883391f760b345c04a85a50208b454287a30c9e2b5c7dd4a85a5021b4c2c29058886b1a441f541af8d2e0faa0adc15b009a160c24c81dd150a177c2f885ef0be606bc21a869d21ee00f47d98b0516322b9a582c5c902462c1221ac1af009a12641f541af809a160c0ee9281035e0f7421a41af809a16cc28c815b150a17c42ef81af09323ebc87585490f4a20b461141e593ca29fc50989fd139a068418c81e498470c043df4a85835e056c02684990b2607741e48a8518462b9c2d9881516821fac1b1837d04ae1b1c56483bf243e1e9415783eb088e1a743df83171aa6295452b89dd14a627d436c8d969aa7366c50e8ce509f6245c48e8af52a0e2b7c3e88870982330441fb8d5298472a142fb85f503ba056c80581af009a160c2c084990b260f2461185c9024643dc1f58691007a56146cd93e30cb2253457a884f13522c149af8e572955308e54285f5287617dc0ad804d0932308c34890eb28ba00f2611c1af150a013494085f70bea07742c185810b260f2482c86c707ba00f4abd935f27c6366ca3689511f825202542c15b009a160c24c81dd150a2b9c2d685b318460efc1f5869d20b23ece6af944a95bf4b046c44a85835e056c026849903ba2a147298adf07d243dc1f585c900161a743488029297208e485593ca95bf2a1402681af02b6164c1e4851f2502308c1ee8adf0d263ecca5e95d126fa514c9fc4fb3950a01349408c2307ba06bc2e5859315262b24388822d1f2f28b465a89b313722e544a093d91442395451e8cf714fd39563ec86e9144d2b7e542804d2502308c1ee81af0b96164c1e48e5515be366c9c18fb3251a349468d4c23809a160c0ee843495bf01342c08a930da208b40614a85835e056c02685810b96) (ReplayFast.packedGroup 6 0x19eb038066825f04bc511426f84de38f4136827703d13c9637d804d2c1d04be09789d68c1f13bc2ab8bc3015a4a44b0986fd0efa5722097c7a9025e172c352875f2c2a0c7cafc860f271e3c944e8460f932e2c2cb088991128e2d7430755f98b96290c4e185cf1e4a2902307c9912bea1f1c4cc8941131e2dbc5ca8b790b961084307960d2c362eccafc8a508c1f1f1c2e985d50b2e21a435587dd121e041426e860eac373c944e356198b9628844e085cf1e4a287ab0ac75f145626444a38b5d2bea1f1c4cb8b0b2c2226644a08b950842585452196178ba6175454d886915a2243c2ce84dd0fba041430756159322251c5ae80678842019c51049158c9a2452b09c5450a8e57fe2048405015655ca033c9971616584431b899116f2173c2e985d500ce57fc436412f8f521a9468a812f145558460dd872d228d51d652683d728ea41e62448658825f28744c895f5131e2dbc4cb8b0b22d2251c5ae87c7172a2de42ff960d0ff62ecc38895f92c1604bc18f9375143d04be0978a1e83bf08b4017412f824e26644428997161626444a386370b96155c8278545178627041f68409080a02ac334800d025e2b940ef9078ac1f1bec23485ab093d57d65ca89470de647442428d7ca08f18dc4c889472be62d744cb8b0b172a0684897865d15a2320443083cf11ea57d477290471075583631b8991128e57cc4c78b6f132e2c2c8b48b9516f21fdc09d86650962582e3e395f9181d582657392bcac0f16b4b02c825226d580e31a8d5eac0311a424f512f86e244baaffc8f72be957f60138ad112262a6c26e95fba0aa1832681c5631a0534061e48d0103f1238612a917e872b3c0c66684fb026e012c29a8035153a238415b839499e745542cb8d6d110e33ca68acd15144957e62ec8a9b2bee2b42033c5d500cd57de2d0900f0fb957d600181b907fa19a2af9c3d70de6196268acd15144557c625690129a2b1a9468a89d69ed71f343fc89b30dce2e544da89491a36443472e8c9116521214126810d09563b048094e2b9322265c4c78947172a2c2c5b7910d1cba36046488cb722d238ac8354d159ed61c8c68a4f6b987a366c21087a9132e263c5858b6f1ed632aaaf3c947172a450a7b5ccb720d61c8c3e6813b09621b9c0dd803510da238447b83951c0a3dac4614e05896214bc7024f6b85720cf476a83b3164531ce18d86f712c625a443280711ed631cc17255e5827a578e0888164a2d732dc2588cab0f5626444c78947178e2dbc7ec8c9520d604ec13b84d5006a3bd48b555e18a4214a42b58f72aba716a485f48eb91d60f62ae4cf970c5156ee0d0910cab4b1b9c5ca8d8125822ca2acec54f0a4155ee0558405001955a65078723142154fe4f791851455547e03f8528aa2b29d45308ec30ec9541e2f2858aa9df117435854e5973a28842e78a1ea9bf1174a9954db8b42167c64054d78ad62a22a67c09f001953363208664a983447c258897d12a632daa5ec54d087a151aa5ad18513dd23564c88b9517720da48c286d711a952c6a0d92811d3d4e460439390a94b03b42c54d5b908e244ca5248d591aa26d41a087fb042a356a097c139025d52ae1b482b1068104be09780bea94b10ac216847f09bd528e2ec8800a91f16a4ad3548591920d7aa40c6c306bd51f669287faa8df09641ac546d9616232aa28d5ed288b26d4a19c953288d50ae9408fdaa8374a042c54c7180523eec1bb80f718e150569fc8a3ca81311cc87953fd878e00329fcca2f0b2e28ca9fbd45f15f92c165828aa6a44717d491153f586b6160c8284d158f9a34529f3cb6f28364e2c83594cca7970b2c1b082910779443e166910ea7870b141af53a788e20f1c36684c710f94e6e869823503221d6e23786cf051a1d6a9cbc7ab005a0c5c8684c1f983e1fea9c8d2810a514df620283c6a6eb413c4e053678b1616240778465005d4d6e2c987d8a69329e46868a7ea583164c90fc45d0b11478607b8afd1f760d6c2c892811f2e048c24785c8a3574a04851c52921461482550caa1001943a6317844b0c5942ae27d8d3aa0133e5c95e4fed8e7240227cbc5ab2961374e8d8854c9b2f11bc39b86cc9ac3164c94087dd0c1208fca224d038b521482679d2890fb932263fe87f904f6164c94087dd0c1208fc8d54c238a4214a4042857c980f3eec9404867832a0acc0dc8866960b11ac0064a9388d600f24cac02d23c107765d8835f050e08e20adc41b058a0f0c3d240c394de32dc53b404d809a12640fc80c30d22056c21a85b51e7607742c88b0523ae265440788130f6a3fb24cac1f901861a440268499086a16d479d815b0b222c148eb851f07ca3ebc4bc85a90b661a2c2c981dd180e2a4c3888f9727124e3c7268cb513662e544ca4c078d161a4c3488dd32ba24f0a582c1f90186013424c86911b2d0fa6a8a89a6818707e40ad804d0932164c0ee83c9018637cc82883e90b660fac9d894e087d307740fc815b018637cc40995310e9e19cc4079051246a01342c9833924b60fa42d4883087d30f249af94c127210ef607a803c867300f407a8590818707e402683390b6612641f586950d1a111c2d683e901860eec2dc815b077a16448eb800901f22e34573859307925384564825529690fa602683390b662b9c0fc815b0932164c1e48faf071243dc1f594c5088e1a342a294e08673)) (q (ReplayFast.packedGroup 6 0x4a44b0d4bb38c9e08ac49595ea92cf259c286801517660a9401485cb2c52162caad91d701e6016c01e8227070e099c0fb8203062158a62e59627a23a0a941c381a7801a069c115826697671ea44cb8b0b0b9644745d9800d0c9e08ac1608f052ade1c44b11c1b7228e288a5d9c1ad0b160154a4e4967847e143435480150d3607643af85931766120c4249622890729c451e8a4d140218dc1ea8cd90f5230b40cd8991132e13fc27e883b1dca2de4707890312ce215428b86f700de120ab12c013085d588e2c995b8976721245d9560b8c9a11c44854bb3802a076434d850d27b208fc2ff82cf2c4206b41528ced2c16099c32682271b2e2ecab10ca71147a293450b863707aa33643d49129185a26444cb879f11362c2c7fe816d02de451c3fb84b50e5a0d2409a8c0eac1706b42ff82a5047e4f642e58ced04ce08ac113800d025e16442378bb3807a049c51187a9143a265c585898f16de45a44c88b791afa1bccb05960d176504be161812e8a1b172c00a869b0a1a1b5c37e8d150f5226444a38b952c2e1b5c6be85932579585e5388a3d149a4dde1ea91d0a3c3046c3174c0388d2434a286c0150d36143460185cb1a2a08b49bb85cb1a2a0a94016961d001a03dc16691e10b2211bc41584f10f1e0e6c94851639c325752601c5cb2c3a16a4467955b15fa03d4b0b800c8a1b005434d85cb22c61ea44c8894716f22e544cb8b0b0a1a300c95e5231871e0d82601c5cb2c3a48c411a82332c42300c2e45621824203bc2c8846f001a485e16691e1242e00f2918c5cb2c3a588491885c8ac4303bc09193c2ac3f487423486d2ac3b19342388d971fda0ce2601c4691805586e2789442a46311a48698c02a43b0afc918802e8a1b2654b09911d15fa487451a8a4514e234c44fc83d515e614443ee850d0a2d4876116800d0c9e0b2c782956f0e2248728b1c5cb002a40242e5822d054a2b248b18afd001a4dde32781a705964ddab0bc64f1fda00f28b1c22d1592164c8b18a2a8907004c241842ea2c71f1c8b18267221e069c006560f89da583ab09c377054a584ab0ac2350019584e11681ad04cd52167e787ec99eb0afc8679484818729bc53b87230f8e3dac3fc8cf5018557f601e80f51f76506a987c64d261d57e607b82cd23c22e8c1b095dd8be65726119803c9cf7193c1658e7aa9bb0b348f04cd3804e2b444898cd2a78f1cac1fd866499a72a6c26e8cd2a6fb01fc8024015802a28a29bad147036e0c32881c94711362d744328ad111722a6c09a834523fa0d0a68ad2812579077e326847126f900563528d15002a42fc0ef85b30df244dc02687ef013214846a78529104a15ac7b983352162162c7ed800700a617f4729923303ae0c4a0efc6a51a2a005485f875f03be440c37e877d0efe388494093c714464dd435253bfa5024e4404393bea78f158c31981191105440e5118d15002a440c0ef86a5217e1d7c9bac9d729ba10849ba8f7d2bba26444c789990e561cb44a38b9516de250451089ef1456386480c88532bf94dd6a6e87a91322263c4a38b9516de2fdc3fe838f14560094afa8b5d14420e5450253538b264a043ee822d06c63012881c04d1a061a920efc1df144542fe37d846909d60f842d8849e83bf53744eb87a9132e2c2cb088991128e26644a08b950d4a345400a85cb03be10843af8a2b14422d74afa9616a08f162c88e951f0a524b3c9e3450fa19e0afc1c7802083bf158c2d488cf217e4a8caad911d0efa1dcc088813d009a0594572852300cf01e400640159446005468a86a500ce275cb0386f9009a2424210850f143a28843cc87970c6e1be4354875f0f5226444cb8999128e2de45e38b0b12823a340ef8593208e181c39582e1894a19920efc7d30ebe026431b8e8513de0b840d0900303be4452823c59315ce144c3048607047e440a287ca1d121210843d4898f16de1fe439687a9132226644a38bc71282143a484c6f908d213ac2db849e8a1f2fdc31b86f90ebe288482385930b2a166404c95fd1212067c1288b610a1e3a1417489eea08f1824303905510d2243c26e83d709061962639c4690c1f13ac24f4603804238749a940999f9e1fba033c9d700ce005435284210ebe02645268a430f8e1ea44c88997131e26645dc89472bea2c2c5b789411ada2d74b088bf72bf90e567b48eb08133537404c424b9402449468282e116c2077e1e78c7281331ea400a80990636019c0ef8a2a83e3243c26e41df931e2dbc4c8899912822e545dc95f519e6288204cc067002a1a942108098825f015417d40998c6e1eac4c78c1513222f14396872b16de1ff41ca899912822e545dc8a2b144257d48238cf280cf0054033831f0c6e1ea44c88997131e2c2c5b78c152c2228ac3e38a1d17ee1ff49ba8a1f1e0613ec09b88c310da012c43f809880cf005409785df29ba28743d589971616584431b898f182a2dbc5fb80670ff904be68a86a5002a2874a6e87ab132e2c2cb088637131e30545b78bf70ffa183c033c395143d009686782bf00430d6c1ac80ef03bd005668a86a5025e288c4eb9607004200543d54021863e586200aca1d132e2c2cb0886371322251c4cc8885109a2de4b03842100ce00840128909033e092c5b081f1079e28842e785d30baa423c434886d09fe215447b801507fa018c33285130fea180c461804b0175) (ReplayFast.packedGroup 6 0x13522bdd3811b3607643af8991132e4dbc4a38b79172a240c2bd8d9b1322251c9b795f3131e2dbc4cb8b0b172a4e0416788a3248622842e985d51ed249948aa8a6b0dea5752451c2cf13222e544a3936f2702366c0ec85ff122244346488d81049a228a488c5ff1322251c9b793811b3628dc66c8c79049e4dda286c15f2702366c00a869b03b21d7c3d48991132e263c286894716162dbc5388a79147a2934b0b8cab196e41ac66c83d5192a1b8c951450d9322265c4a38b79172a240c9b7850d0af7458c4b38597146e27ec63c8853122114364c8894726de57cc5ca8b79066e0b3c28688a124ca165c8aa8a370fba0f542bd905a9143297c7158a608a1b0b3c4c88947066e14342d088a112cf1b7c63c8e2b146922864c889472be6172c7cb8afd146e336463c824f10c222840d2816b05b34d9c00642d59b361d7c11f82d505b229c453c8a3d149a285c66c83d50f5226444cb898f128e2c2c5b78c95195632dc83584d584ee05b425884d5207a3a2216cc23f2702366c16c87a91322265c4c78b0b16de259c5b58a5f14c2462452149678f52263c5b78997161626445ca823f27020b3c921937727463da44b342d9847e4e046cd81d90ebe17fc9cb87a91322265c920894716f22e548b189031616244432d91851c0e0b645088a0922d6283a9cbc5ff047e4e043d49377859e366c0ec89912746228c9b7ca451c56291a451c991128e228c63c8a351c5628da451c5a11322251caf9898f16de265c585889b0dbe1f5c5358a3714223204430960d22d22cfc45a88a102f6069415b834085ab08fc9c08d9b0b960b542ff89950f5226444cb898f128e2c2c5b788a316d629c453c8a3d149a32ac65b906b192a2cfc1ea92a384ee05b426a89cf207b3d045b44b6ba2c616744b348a395fa00a415f8377035a4dba16ad38105aa29c453c87a916d6265c4c7852d16162dbc6558cb720d609dc258813b181d0b5611f8d9b03b2228c3d48991132e251c5bc8b9522c6240c92089111c0e196c32c810d05aa121446185091699244636f86f30fae28dc52383d50b42070456888571222004c81e5241931e2dbc4fc89fb13e64626b06906aa2c7251c5bc8b951b021f7451b8a4713f62cfc1ea82df0a2d228e19b80290b960afc1bb81ad272e2644286859315fa4dba286c2cf16f22e546c087d90fba28dc52386f32311057e0af86fb1c421bf43bf877d0dae14349ec85cb002a1a6c0ec88a32502506c2c48ffd82263dde79d8528914703ec2e583eb11461ea44c88947172a3ddcb0b87d9230a564a7bbc7a91322251c4c78b6f132e2c2c5ca8f772486381c3ec836b282a259c52f93771485259e2e985d50b2e166caea8a4491473e5c31781110b15057e4b3804d0a1a4f6435485cb002a1a6c0ec875f1146057c5388a3d149a285c31b8cd90f5226444c789472c2e093c7bb82cf0562066c24188711dca12244b186f69eef293451e8a710c6e33643d48991128e585c12789971616226c5bc83d5142e1aa43af916314ce174c2ea80ff1d1a2da476d40ff8f3e13fc7fe816d02de451c3fb872d06920d0443180ff1eed458e5268a3d14e218dc66c824f0d521d7c2ff960f2c4200bc24480fb1db5228e940941b0b1211a43aa852882bf1ea4286896725e24f642e580150d3607644c88997131e2e545858b6f02be49048b185932b26589c4c78b6f132e2c2c4c88b95001a193cb1181271146174c7b485970b3629144f9916910d223564298c80914726445ca8a5f1486228c15888532c1a23528b1c7dd1afa09448b15241a5e201342e5960f1f2e00bca5285cb248200320afc9670a1a172c00a815f29264a8cb13c58b0b1203b456c52a38d360b3c4c892f10b96076445192a30b2e2872951c991172a4bc49ec87dd06c600349519241a482588e3278d971765228e4a38a5f1466290c00686372bea0f540b58c79167e1bd40d28ffd1146550e5b48864a48726445ca8a0714122834ac98a0f21da490c3ee5493802a14349ec896713222e5497885cb0b26524c3ee82c306c6550c234802f2bdf0484af7949eaa870b0c2c880552a8557be10182f6a5e3002c32692f0a92714349ec8991172a164c3ee801506c600340d482c1293e4a8e16081a926dd490e379899116f2281c504918987aa145c2bdc1092511057e02685cb2c1e3e5c01794a50b963e5c88e804d2c1e00bc34d9243001a057c3b987750c5218bc0b1857a82bf193c6cb82c103521a6c572815f254615ec0409188a4873e5c88e959f2ab6490c819c00d176700f439c8ae492cf00a4026850d27b2172c00a869b12ce2ecc8198a71271e18dc3d48997131e2c2c5b78ce12bde003405582c90a9a524c0fe55ef8c9e08ac78287110ff60e3c49595eeabd7003403f949c99c3193423883c719c239c2819c5cb0a1a259c5d9804d002a1a6caf5858b2066589c02a8528ac3742c42945163a2c61f72819c589054a00b482381ad18461c44364852920661ea413382f1003a265c1048b0b2c4557ae2e5850d12ce2ecc11f93d9002a164caf587a91322265c4c78b9516162dbcade91639afa1bccb0d85d30baa458c694836d2baa27e2b0dca0d1a5227da8b1c9ed22c6283aaf5c7a913222e540d6859319da461a5d9c02d0b52233c88e958b282249524b3c5cb12ce005434d8995223a0a940168bb3001a162c2c480f308de)))) (q (q (q (ReplayFast.packedGroup 6 0x336463c816d049e2a6c7a08eeb185912d63d48a1b0c6e26444a386a90fa61d7c25a872d1442175450e8cd918f2093c431884715363bac43d896b00e5326e3d48991128e18dc66c8c79049e1bde775807281731ea450d85cb0c6e069c4cb8b0b131e2dbc2c980b90ff619948a3813b04ee12c450e83d519b230b40b6901c81732b9c15285930c6e1be435487f7096a1cb464d85d515ce08fc2c987d30ebe218c4238a9b10f625ac50e80738c6e1ea44cb8991128e26644a0890316f20f5466c8c79185a145c37b84ff1e82008c269914b033610bc05c807299371ea44c8889b141a290c60783d519b204d461681930f3e0d0c1a483632441322642388fb1c0907e67e7850c834f1be4b0e960906fa0a940d3415f8b5a20946e340c382be07e464480c3150532260af81f9270254725b5ccb7144926e651b87230ff23daca24488187ee164c940823f110226d44d989b9124e254c5ca89411f0614f4ade86090e5a04ac85c488187ee1f1c31b83b70ff21ff470a872d1262218c492893d11023b343048f8702ae3ac24b4c2c722ed24c64a38b9519520e52241c0f717464c1a0fcca29186e25a40fc93d902be310c24180150f5226644a08991172a251c3fe838f0d52288c51586371a022dac49882bd0a52392ca924b6b94563224510496983f24f640af8483002a1ea45118a2b1322251c5a087f90e221aa431b8d0112d224c65fb89ef126228124b4c5a90a4214a40438e21005e411c15294348a1f16a4acf8f3b19e507e661b850f12d2120c0af80150d3607e453886370f5226444cb898f128e2c2c60a8d01193633d43cb943716d657e40068e7b04021db407a962296d7143c0fc815f0f52263c60a80150d36120c4b48a710c6e26444a38d01132e2c2c64d8cf50f2e50dc4cc8941071e1ffc3888b6b1ac2003457e90c91c570e64a2f4d618c9e08d459982cb1ce61b3c23780290dae345459e85f303262f4c9f24b6b94ce1a6c2c992810c0e1bf41528b6a99eb1fe43fe8711071e39ec00680f7059a5374afc8fbb06b6394c94093f7029a48941c64c9b88e2338407785b50b1d07e628789691886120c0af80150d361f1c3fc87fd0e220e3c3d48991132e26645dc8b951616250467a81f91ac2288c3e387f90e221ff41c78b9519ea39ec13d863717ee326c42987c714423d9c43481371b8a287a64dc38f193627d407b82cd21e637147dd8469012248940174d618f8e1ff41c795f90ff21c445ca8cf51cf614841c7800d058a07f42a0911c99eb4a0437e9352993727dc0068d6108e23f246704969890625a400a450f8906057c00a8b410a1e30dc64d8a2a99e716a4ace4c9b8d3616a40fc85210a9e1ea44c889971616288c5ca87c70ffa18dcafa89ef10a60e3c3e385a92ab62d042ff8507058a00841b18e070fba1b5c5a680fb005e33847dd958b2aa507e60fc8f3b1f923882287c2d50a1d25a615f82d52502143c37d846921a643cc4b1ce4b0019143e9408025243a00bc1ab939119ea07e2241c483145113560e4803c89071aa40af80150d361d7c287848309a924c615883691322263c5ca8bc7113657d45b78d290b461ff47448eb1116e042c08082e7033651aa26aca35148a29c44fc87c70f5226444cb898f128e2de45ca890316de214c89787f90ffa09ec1e88c8112da1cbc25984a912610f46654879b07a1120e354869b03b21d7c31b8c9b147a293426a8a0107aa33640d1819b0906122437b896312d23b94aa14c9b8d361ea44c8898f143628744a395f5172a2de43e3863707aa336463c824f13de44bc0cd8c811dca21c416b85148a1f28ac511850f27b20b3c0af863718860edc71587a91322263c4cc8bb9172a57d45b789410ffa326c5218a09072b168c1ca4c9b8ffa57d45ca89470c6e31e437a8cf319362832715cc430a1e4f640af8b411c5600bc07d8c370c6e0edc3fe8a1d0c6e1ea44c889472bea31e437a8eb1140938ae61b823f27b218dc1db87fd140a28743d48991172a57d464dceb10b420db4ade4c43802a1a6c50d4b4189da3c92287c6a9002a1a6c3af8b4114e228f452684d50c6e0f5466c87a9049e26445bc850f0f2e2bcc5b484891db5143e00a869b168228f452687a9133225044c78b6f09aa29c431b8cd9049e1aa40af875f076e1fe4287872d14ce3b8c37b896312d221a4432905521652d0600a82d502be1a6c3e38c43146a29141ea87a9131e2dbc3fc87fd0e220e3c73d802500561bec9a7804d0c9a583c0068d312bf22d02621c15f18862872287c7a91322263c4a38b6f1a021ff4b07850e98871f1c31b82cf0f5226444c789991772251c5ca95f516de250468087fd071e0094679960f14412dae266944296bf166c3798d7c82bf057c5144ac1a28e259e13b87fa92230f544a38b791581228e28b851100e2326a16ac6fd2c25069e116910f034d057e0af93811b36005434d81d905aa29c453c8a3d284e1ea42bdc991132e263c3738b0b16de32ac65b906b04ee12c44e783f1027621b446b8b5f08fa05cc0df42d585aa057c00a857b0f5122861bb81ad057e0bd22d1c6f506d6381a2bdc69b132228945ca89470a0e172cad287230e4e168c51a450d835a461a26acc432c2d0b560af8d9b002a1a6c16a850d0f5226444cb898f0af6251c5858b6f14e229e451e8a4d142e585c6558cb720d633641ea8c950dc6) (ReplayFast.packedGroup 6 0x1b9c5b792451a4a289c951837b282e2e7451285cb243e435a951cd9b2545491600a86a10d3e42cc3d48991128e16b4922802b01321b5c9728193167a288a972c383230d4a8e3f786d722be461a922c5ad155601343f785ad21823f3c3f2924389d25802920c7ef2842020455551e1a166005434f86a123c242cc00a882f0d4248840fc8dc70fd21fb46e5837b1f9e2c74a895225857a3b5c8cc8ec90bde17cc5e95221a48a43028f0d1e10aae177c9d78d02a3c3155c2ef8de90b5a567c1c4904f23c21e94190854519de0f0c32881851b6d47862ab85df1bd216b42c5959f03be11a47e780990e022aac3aa80ed2a220bea595c4691f9e026436b870119a21d5459551899216345216fc6e90b2e1ea4631934113221e5c5bc8b950a260b7c3f0518180be4b928bbd267250142ce8598a2ca2c70b5c32e514b91424a02894c42314c5448e4d88969001924ce49985a4a1731fec461827702ea20f2859ca23002a552282dc11902360bda6f4cde9295d40f6524842314993dae52b842314b53d9e6c887e89eaf0ac41b48b4505c6066c0bd804728d65424a554f25808e01d2214c78f08521b42773c56b21bd3b8e772933710653b361f68be49c571bec6014181836206140c0961e9bdf08a40d592be802b00545164d619c42588a670c2cb06bd327613e878e98871dfc8f08bc0984b0a1c1ad4b57856221c2488c4fb0c6e2524493895310ea39645ab912319560ae4472c3cf1da9218e158891e8feb08941ac457b8b66317489b87e91782364408a933a89a7070c4c844b592b653ba1a7ce210e723a0a0e1c947178e3b9c461415f800e022a07fcc25132102e66779180802b28a405c80150b96030e51187a9131e2dbc4b58a24802b005451140738562066c4888c9d1185005605c8073282e00546cd81d91886030c3d48723131e2dbc2bd896a818702e451240738186005434d80b900e62bf42c585891b8e03d43be87730f0e1fbc1be929f06a60d349b38461001a070c01e40739b3607642c985b715ce16b42d9823f0f52134ca0b898f16de26443e981d90ebe057c07f896b0ffa2fdc51b8a61148e28440398e8882bf2de44a38a3514d6291464a83d519b2244428b819313f2017ca4e40ff931e2dbc4cb8b0b1322251c0af87f5132e2c2c481899107aa336461684b50f3e226c5308a11069e174c2ea82cf01fd134e3d48d9b133225044c78b6f13222de447284d312d628dc5308a471dc60f5466c89110a2e064c43189fa92d71f346f748e596f2251c51a8a6b148a32541ea8cd91222145c0c989f910c7017c35644d3931e2dbc4cb8b0b13222de44a3815f09a61f345798a4689a726444a389971616263c5b7815f09a61fd625a8a4689a7265c4c8890316f20f5466c8517185a064c02f879f20760d3c25ac7230af50d3e5bc83d50a2e29844fd891100de1fd426988572c49057e51b8a33145e41ac65b8cab0b9e174c2ea8c9504ee211c4348c8111f60ff470283cf16d102e651480b9018600541a7815e834f2b9c2c08583034d0d3e511869b096a1be40268637069e1fbc3f485290f0a1dcc08f87a9132e263c5858b6f19c25804017837d04ae1b3c3d1886310ef1f3c50248638ffa0e3ca92434f8c6e1aa43e9869b0ebe0d3c43187970f9e281c50487a907aa33644c88b69185a251c4b58c7890c71a6c1a784b50df201344728863143a1be404c86a910ed239634d84b52c090d3e25a87a9131e2dbc37c88e50ffe0e3c9c3834f0ee644da1a7c6f9069e180c70e802b08d235849a748e58e222394015802d08d24d3c5998d61a1e633d6326800c91cb1be41a7860328d2053c2389623029e38ac006486388d2127c3c287e8869f1e8c367834f0fdd1fc694f87f0896b1be42c98ae70b6616042c187a91322263c5bc8b6f034e33d44318a22834f0df411694c50f460d7a0afc0b901860054511869b02be1aa43e9875f0c6e581c3d489911332251c4a088e50f2e1f3c51081a7140e28241ea8c7919b23b8c25a48e59ac2239264dc2d7123123960d386f90d5216242348099143a21de3d4898f16de1ff45fb863713221f4c3af8a051d1221dc4728ecd1936286a766ca3313ee33cc1ea87f49ac3288c3d4898f16de26445bc8593034e218c67ac7cf140e2bcc50448638b5a2b9c11f85930d521f4c3af87fd17ee286c5028e8914422874039c87711ca01ca05cc0b914511fd64a388c31eae197205cc0c3017200520fccae70b6e07e205cc5cb0172057e37c804d0b66162c2c487ef223a1fa429484690ee61d54967837d282102e634d86f9009a057c05c9607271502e63d48997161626445bc89470d521f4c34d875f0c6e581c37b80b90f2e1fd45108d4114820f5466c8c791d1a12d65b488628173581c34d80b9096933ce50682b113ed1bde51885cf146512d63d48637131e2dbc4cb8b0b0b961be435487d30ebe162425a8a1b08d21fec33291471a82026450e827713ea294466c89cf034621dc47286f68173581c34d85930172286c2e78a4307aa44a20afc5cb0df2057c2d9858b0b12148429484690aaa02647b9415f9446172c3d4899116f2251c35487d30ebe18dc0d3815f0f2e1f3c5038a0907aa33645798c7916d225ae2448863849e3b6a0afc5cb0c6e1ea44cb8b0b1322251c4c78b6f0a5a057c50d84b50ff619948a3813b04ee28742588c0f07aa)) (q (ReplayFast.packedGroup 6 0x54350869f084242cc0fc8ab304e221f436b81d906ce34942ca893311d60c0428380230f510306292806b91521482011c991132e266436188d1243e251c58588850046272c8e88be9063a055c03583ab01820f6400b885b11e10c063d48d2503b2265c4c786c311a225fc5b7876506021664300896b148d23ae692859511d62a5499e844713873dcc2924933802a1a7c85981f915661a84210827110fa0d9c69285950dae07642ff8a270f5223464c889971386251c4bf8b0b00462cf43b3876517d22f8c0cd826b094a136c8b9890e91533dcc99e4367802a1a8434f8421216607e413886d703b22aac07d89ef06ce1ea4361c7191322265c4e1894712fe2c2c59e91d10ece35a45f1819b034609ac45443679266005434f86a1216607e455982710dae2aac4f78637084221f44e68c751322265c4c78cd1128e2c2c5b78c15033634048e883670a52353c7b9811f2712295c2c58fdb0b1e327c9e385fd0d86400450987cf1bea4f5c2818f9e86cf1b5c4e68cd1034631d44c88bc7063a2aac07d87d314920d9c1eb8abd066e219446888db06e924ce00a869f216607e455982710dae2aac07d89ef084217fc49987a913871c644c88997128e25fc5858b3d23a21d945f481a308fe270a499c5ff0c6e1f4c4e6831d0f5626444a38b791a022cf48e88d03034629241eb8abd004e24cc7ad49c3894a0f3243ec6d703b2164c2d98ae70b5a1c0418089f9139231d44c8899916f22f1c442887c8603354469289fd13ee27ec4f987cd0f5226444cb898f128e1b9c707897f16162dbc64a90d70ece2fa4af6906b201a404c41c88d7139d09c655981f92166005434f804d0602349413889c314da27e44e48a6b063a487c3d549c393864de254acd25139a29d4475831d0f9a353c9c48bc49387349468185950fde0d8c4e188eb1322265c4c78b79178e2c2c5b78be917c6270418e903f11a2287480881c10f320f3c77b909328f9270e3d5831d138123ae6928e05149116564fe924513f509c600a83011b362acc0fc90b30d3e108435085930b6616dc2d68a231a4a076454a941706ce16541388a431386291c504831d0db20ac485b92a716e63ee48b383af1d1211fc47545958f5226444cb898f16162dbc5f4859517c52a5694f8a9484e31ea44c88997131e251c5bc8bc70dce2c2c5b78be917c632244e587cd0db2322c598896b20d63d6c8b683cf04e2407a702c9cd14ea0c7463a87cd132e2f14585916a9aa3289c3d48991178e265c4c78b0b16de2fa44e08a1d19130c740378c6d211a1e5c7a08ef711ea381254ac82f0fd50c061808a2290fb272418e85930b662b9c2d68a45047e297c0378c6d211a145c7a08ee507ae215c640801702ae0302180c0150d3e42cc0fc8ab3009a0c0454a459590fa165254aca9524864de254ad3791a061fbc1b1929f138227bc50282b1217116564f687a90f9e35421b3c9fd139a298c5248a1318ea0c7403787cf0562264454a81c3076a2de427e84ff0336068c1b3883b157a21842ca851686032acc0fc90b306021ea44c885b30b26270464489eea173404450e4c89943a2de463e8a1e90fb12c44fb89ed0baa1f3c44b8c892171113e116910e860342cc2d680150d3e20bc9728a2710fa113c21e87a9132e263c5858b6f17c606dc18085cb2b022812180d0b30b5a0054417869f009a077c57386a10fd64a8c88594bd06022f3e7c6800c90fb00540fc90b30b661a7c02681df156616e40478ae7179e17bc2c1858129a621f43d18e1fa29200325e7c0150d3e2f3c2208544979f0054350869f009a077c85985ad105e289c9c3921d0b722b9c2db8e1f04ae097410483170f562f3c32782c72add4e1e0e2943929794b962db929f0fd53aee3e78df51d7549163d4921f8f9a26444c786e716de435c66f8ca788ba329a74ec21516612f3e4c88997128e2c2c5f48bcf07da473427a84bb0b222b5ca464df58f9e3a72559ca291446005492286a10d3e2acc51380191bea1b5c5108a250f52263c90f8b6f0abe4b926fac015248a20bc350869f03f22acc51380192166289436c8df50fd14dde2b58520a48b288c00a8ab3144e49149a9c6d914494b968ce8a1e9beb164c2d992e5143a28943d4911b132237d490f52e593ee27ec3d4898f243e2dbc2af919d13e937d67078b790abe3f9450f4de58dce2cc2559ca2926ee2acc36b8a23002a1a7c35093530f521c6400c899712fe2c2c3b38be3064e3792559c0151bea20bc55987e921654a8e130825d041137d69bb92a3002a1a7c2b8937725ca2acc350801903f242cc0269243253e288c6fa838502c6047c19380e09beb1ea412e8261132e2c2c5f181b71be94dde00a8a26a6df11a494f52e5956642cc00a92e5105e1fb29a9c19314464cde31b8cd0a5cb2acc8598015144e1fbc951c6d71446491600a869f0ae21a8400c87a9243f1c644c88997128e25fc5858765099a2f3e31b87191a022f3a6f0c6370e322cf44a28947168625ec3328de10ec92ace85980150d3e1a84573921d243e097419380190412289c51181b715662f8a90fc015216616b44178e1f8b72387a90ec015216616b44178ae70b72098470f51e18dce435a0fcc1f91451232607788c9243907e685980150d42478490f882f244207e43f6837b282e1ea44c78b6f29c9487e85985ad002a1a843d48991131e) (ReplayFast.packedGroup 6 0x205c40f83e707463a4a484cb3f14990f9e39a8995031a52cc0069249248e11a42c286cf005e1e8c0908c02825f005439a812f102e0f9c40881a719810f9e40b83e6825f009400a8735025e20341f3c39f07cd04be39a881f025e24245598e4101de25bc6444ab38e6a38d4602896f84662bbc8284909903e0e7c1d088072c46587448493f70019242671a800d059a1e943f8c0f71ae6443a125c025002a2acc1258ae71981092e00a87350496488c405880d0bee489a125c015004a1a943f8890915660134639802f25e21cd43af881f0f0e092c00696230bee22261d29050849703ec3f9803f01da2aa42c7858b0bee17c4403803d04961b2c7cc424b9d0a3df44c88a1f04d2265c5858bc7128e1aa436782910c6a06dc62595931446199c33484b30e620fe44b78889116e20dc15b8d27149a27a4a3a824a9a4f564c44d8bc7172a525c3e58e051186333437a8f5713e5312e7be8991172a56dc5154909804a1fc455980150e6a06344848d27022e0484625880c831b193c0c686ce9a4f005401287f115664bc439a8909022e0484625905720a217dc2c0803d1c9e1b4414287a3251d312e978800d0e6a491c36787a3180701740a583a329a124260128ab30fe24bc400a8735189600bc3d1846924921b4479e928e8fe3009455986a5009a0054601881712122b9c3f84c03804a2acc00a8735180639040778d27002a3e7c2fb85f50e6a201cae48c898d9e1e8c1b04c03802a1cd47cb8e351a4e005439a9011005611a46018c4b0da21e8c64493f4a02300547cf88070b0200843d18e4e9f3f0054799c39d20a12ace00a87351a9a2acc40b9223101620342fb937f0b023302559c0151a9a1cd478281b3070e2acc911880b101a17dca71803c9567005455989951a9a0e1c39a8f0503664afc1138aef1d2741449158f269a9b0054097c735045a1b3c368839d1aca4142012c0150e6a04bc012877d1c421bf437d85b51e424efc46490e71e760f9436a800b1a990096097804d004a3a4c790c02927213a4e02680151d2600b423485b11c82216a749c02f035a1cd4782850d04ae2b24af54025825e1a9485f8025277e00ba012c015025e1a9402690bf0e6a00947998e931016488c7904f33a17e1cd42948aa92a3e411ca9985f708e240ca749c785002a1cd4782804d1d26415ca964f218bee55f2749c6a5002a201c82694b3001a01fc29382c3262a0e8c21e8f32804b0e7401243e787423542097c015025e1df41f34e058fc21f6c3e595929a9b491c4064b738be2202a1f3c735237e2034911931e86f33e7c017412f87ce00541bc812f00524bc45b9869b0f52263c60a8e051a9a001c16081a9064236da6a6c00d00f63532702c02925e202046a682c12b2935367c8800d0586162c02e85cb0be2024450f8f030a7a3c845224b73802a1cd474986cf1b2e0de4097802925e201345b98d4d1c0a588c2fb90109c0b006c3528029248e38126a6c12f0052005439a8e930d9e45fc6a64e9386f204bc01492f107ce01345b980150e6a193c5548e930d360034076858b0b1e17dc365803d054610a440392de9d270054352901f00363a4a80fc029036235360408d48825f0de41f3804d002a04bc01784692c021e14925412f802a04bc1f3901f207e2aa46a690510bee4b7c01e501f8e6a3c1480f503f8d4a006c00a873516e60f9c026864d15523a4e7028d4d9a9a489a702c01520a220346f38e670f0a38126a6c5f7245504be1bc83e7002a3534749812f189600bc1c587a308d254cca10412f8e6a3c140d6903f1b2e1b3c366956504ae04ba81fc32d0c9a35a499a4e93802a1cd402683e70d4a31cc0178f051d26407e6cb86cf0d9a559412b8255025f11c4006812f007a17dc2c54e938f4619340068077064625921bcc0151d260de40778b089d270f9c00a8e41045a0ddc14d4e41809a1cd401784692c0251a43c2880c87cf00541f38d4d902e48821f3cb73132a00541f386a51a9a4bc472081231d260b04af74e938246003416195ee9c83265439a8c4b0b92193c23492490da24b7c11b4d4d857e353409195ee9a9b265439a8c4b0b92193c23486d1046635341d08c891aa3488c01e43e796e6265400a87350d3635441f38e411d26365c3668581202348a48284e41932a00542e48e411f3f11a492543e78d36265400a818107ce390408b8123161139063c2869b0036265402680150e6a312c2e4864f0c9a11a43688c8920a2379c7338e058af2114a6a8c69b16e600546a889951c0a048409183231c813a4e3d1864f0362527a702c99525e2312c1c587a30c9e06c417d8d6980ee00326a8c01516e61a6c4ca81811aa20f9e15f949f132a1cd42e484eb1b5a0f9a6a8c69b16e626540c082bf002a1cd4a4f8c4b0b92193c23486d1046632246a6d05724ee4142644c807252616425b9c0151567207c39a8a958bc6202a4d7c08322f925ee585897f0e3a451c135876692671bac640908d05ca3b9432b851491d73a4c78148d180d22af2451c6eb1145005600a8a2c90fb16cc3f687e906f63f3c24d849110b754cc29446c391f222fa300c5ad1b8d165636c87cd1a9a25ac4d789b504d60a644a4891b117645b47728c7a86cf0ac43e78ebb1bea21c44bd89170eca180463d4301955616e4138cae30fd907e627d8eba80470b2405594bd0b06017200aca291446))) (q (q (ReplayFast.packedGroup 6 0x36470b516b8282052c06f4e17a452204a361c6c305313436126837295f329b450795c7133923be3e587d8915b009441840d9804a1a840ec869f094203646cd935f27c623bc8b58e1715f21c443d48991132e251c3738b0b1a1a29fc5388a79277a232c598897b28ea435c8098173037e22b44864d0d804a03648bf4af9804a1a7c8b584e301b24f8c9af8d9b22fa29fc5388a790f521c4c4c889970dce2c2c86b8d0d08ba2be28bfd3e326be366c8becd530b1211743d48991144645ce3738a250d621c4c5134d538b26354a70bc4091c2d45ae01286a1002a45ac01c88130986164455381171ac653f28b5c8051b1d30d69b98a7e91df009406c8707009a1a7c350803926be366c0ba859311de29b46318a7091df141c9f1935f084207642c99281291208fc61a895f12fa269c3ec8a7f142e29e438986b30ece435c10c829911de0eb21f1d4110a45036600a802507c645ac34f883109c6260421e84410812100c06c4c7d893a162206cc039125620c42378aa90b22164c7cb85af0c4a475ca08826504c6036417d8c7c87c700948b5846f002a1d2c01d80390d3e1b3436887a30c9e426411b8257155216440148593132a188c8eb941107c6188431294bd05f6110406c8c7d8f5226445bc8b95138245cc5268a5b18fa28028b9d567133a28128b5c0150e962aa48b3c5a91b1d452640b857aa18b0e8c82850b98742537400650b3827a5042849c1150715411e2478590a08b1f2ca55503f857a49b2819c58b0a52051ca08501f95ce1c148625011859a1e12257c947172a1b9c2574fc188de3ccc7e08aa89f3f11bc8c44def86ee37ba7abc2872506160489b4a95902e2a5271cd47b1c713cce7108d96804b00945144e938e8620326a8c3a507463542720c57d0a4d38163e88b569ae72904528926514b504be1ce92c6804b00546b985f70bea00940978dad007935ce00a8f33025d301e4c88947172a1b9c5128a2b095f1f246c08e5d19221b7c886848506c6043412683591902085448386b3095e1ae23c2c583180d009600a8d73100e205c3be804d0f0a04bc01287a913222e545128a2b058a17dc2fa8c911b020d8c2c9835b0536161c077849f005e089401e4d73802a1dcc58f812e9a9b14a44b282f903564a02392d4f114f104be00a8725025e17d42fb8d33807a349e1d1908098971f445124c05945e28c44f884fb16ad04be00a812f15f5300e5228a411a8228ba392c12f002a1c942f18afba4462bea5b9c14700791c9601289770e4a28aa57dc80b20a225c63a1931e8e4b1ea457d842112e2172c012935f1b361d7c4c88999128e2e54373894125fe2acc2c98ee70b26340439294df0a512bee00a812f158a00946cd87a91322251c5ca92ff1566164c6808c2292e300540128afb0f5226445ca92ff0b2625c4223904495f71ea44c88b9525fe164c2c48f3b12e12b162f88b73244641443a1803d111317c40a5814711121642097c025002a205c40f8977002a205c3d48991172a28ac00a812f0be2172c012881726be1df4026881f1b361d7c97f85931566308c294842129ae54cc3d4845d132226644a386e712821c965028a250dbe39748868c9116521ae4242824d06da288c51089c104321c946694ab38f5239941f3412f804a005440b881f025e25de3d48991172a28ac4b7d2ff29e228749328a20825f25dc09780150efa0134790858b2a3e25bc07c4977804a005440b9500825f005440b877d009a207c01287a913222e54097897114564bfcac994b50dbe27ec5309037148d25c62c58529282225be0a39050911352f46e9412f972a164ca7a4025802a04bc3be80251b5a1cd457d4505873e39ec0064025825e1be436b80250f5228ac1f3c991172a0de6a5a8a04849738e40bacab30b1504be09781750af60f9c00a8025025e05d42828c030bee178c2fa824b0e6a0134444869b007a588c0d98387046200344b78c4b06f125be1c3873529c62032444c6a509e21e3c151803c8a0b005454a8175825e013401280150e6a205c3c283e7070e25bc35281750bea17dc4039623180608c4b00803d001a1414017873180fa14a2282c787180a089ca01417587ce1e14097804d002a1cd40ba911d0b165804562417587ce25bc00a86a503b2205c3c2812f0e6a4a047828d2711121ea44cb8b0b131e141c354875f0fe600f425089811b2e0fb41e1800d0c6a106c01f852d1446199433482790e6225dc4b888ad037e000c0ba850510e2476c5154d27802a31ce1d18d3292df005440b802507ce0e1c40f812f009a1a6c4b785f50bee588c0d98c03046200f485f800d180a00bc625c0ed00fa148c092856b02d1301611392be980717dc2fa957e92df04bc85f83e7009a005439a896f223a162c562d2cf15675044294496f802a41440979281002a205c01283e7070e1a6c39a8f0503664afc11387852966003498f804d130211bc21e859100aa149a214c39d1a650f9e09780151a9a4a0495e8ac504622aa42fb9032849700ac0168378825f005439a83e7025e092c34d896f152a17d42fb803d05461e3c21484f1044e00ac1bc4a958e6a202a4b7c0150e6a2a541f3c12f04961a6c0128015102e207c3d48991131e2e5460a8a1b07ce41442e585f1143e2acc9ab896e956729c48bc8a4c92df288cada879718dd08c6326847104610f9e00a8807025e) (ReplayFast.packedGroup 6 0x1dfc50286971436287450f8637104e1aa434c83f709f6305c61589bd0fae275a615c57318551f5e27d83d50c6e41cc47f88fd128e2de45a18c15195219646728d412c2231bc2d087d70fee440a4dec9bd1376304615881a117df21c45b5c945167d2d761ea82f705ea017c0c98bee95f70e54709494b8efe384a462ca1d143e165c77e477f81b21dfc0084801941628245038a0d2b263bf205ec0bd13b91dfe34c83948dc303640088c1908571a641f8c39528950f4ea348546872b0c9472882bd2ba21e9486a864d279d00465118a2b00221df402680d9104e1ecc57d83f10a42164c516839525fe26845b78a250e4632d21cac97907da4bfc4d3895316d50046511877f0dc22bec06c8d9b26be1a6434b8395142e2a1c53c8a3d13d2299ca13894b271e296c1fb8bc91d4e3e046088b0b13a2231447e8091136e0044400842b19d60e3c74483d311663c24500494b8aa6252a1cacafb072a28b2498cbc9110356944a843b79676517c4bc439581b21a5c34c8afb0dc21dfc6cd935f1262346c6558a1114aa29842e783b71102384c6468a550b9e0fdc4f189cb1ee23fac1e9894513422d741ca8f6917be32044da892712a614f4b08809510d132ae06c869726be1b8434c8afb0efe24c46558d1b8dee26e2655c72301b21a6457d86e10efe366c4988cab12b6384a655ca0b17922c2c4db958e92b71c8c15e95a512a226cc655906b036e0e3c6eb4931a6be154c4bc83ed126228444a5cbcd1c2524c636f8723196e364c4a883c9172a4d6c863477f8dc2036434b877f14be29ac5228a3514e21b7c1ea8905a4ca2a5c72c477f8dc20fc451544779cee464a1f8c0d915f61a5c9ff8a1d1b364d7c34c875f0efe286c51283d50dbe1c8c72e9201128a253457a83ed07ea0fc45a1895b120a26a42a28cab16521acc8aa856102e6277c5068477138d1dfe9af877f126228dc51f93f928861bdc68d493187aa24c44a58a5514c21c9477ec5cf1325252e36f87231f4a47bc4d38c691af924c69bd894b1cbd1dfe6cd8a43148228245178a4f286a173c6bf83b7136624c4a2446e181b21b842d485650c5214843bf804c8dc3288c06c8afb0d2e51d42ff8d9b143a3bf452d8a8714f228f427d83f7284e0f546c986650dc21b8c4a890b396f2500c6724efd943628745128a1f07aa39744a28b4307ee32dc51644df87aa4eaa23bcefd1dc611dc48784de963716a44678565163642cc2924fd39fa614ec0db8925061a0abc4615403a8061452a3ac559178651a62a2945fa3624962a24cd9b179225445858947136e1feca5083d51cbd48b69168a02a88728dc3918a3ea86b291c3918a4e95f7036440d8afaa84316cc6e353f590164fd440754038216408a9bfd37f0a4d4fd690f91baa487567c92192598b1249642c853e5a23a558c2c548d180e2234206cc0d9145147a62cb91e8a7af489c40953af9c0a27ba9bfd4110b214d5e50e89ef19f22702595c4c308e5227615889ee840716cc0ba418d8b5a20646e340d9804a06349ab871101b2162422e87a913221b9c5128a27140a1f4486b40d9a6ae1c4401286a103b2063406c80150b2616cc573823f040653849d787a9132e2c2c4c88947131e366c5028a250fa24f5c9bf89f913e6451c1e7911b0db205b45958ee311394dfe3d4899116f24dfa9ebd3b71c0a27f2101cae70406487c3f187e70eae0a241418267277f064c51293b1a236289a9d7c3810a194d5e012818d01b200549ab858b270e32fc84f80f92747372c3f75357802a4e5c9ab537f944e28749bf8a24a72f0e8c4095357802a4d5c9c8c03d270f0e94409535781b216e49b99356a6ff287c9bccfe522354dce01c800908d603e42c85357804a063406c8a05007216e449587a519de03e42c8845d0f5226443738a2514461f4451393158e26435a963c261022a00ba0c6c025031a1a8295fc38503fb04542c5418d831a07f488e85890d8a51ca0fec015031a1d343a581fd257b4c7c40741fd831a07f4953c637144507f606c87a9132e2c2c00a880515ce1c0402685b90e2207f43d28a23125619941f6891483fb1e8c362948303f941e6056803ca0bf121483c4bcf8c6e27e20c6c01501b206349108e6f10262aa49144b2b93f2069459e418d802a0364012869f0f5226440c692a710262f3c5028a23143a27bc50f86370562417a0c6c795002a036495380250d3e202c0c682bd1cde162c59585889cdf2b9c313c7e70a19063640983a5074639bc40983a50746202c2c987e3031a52cc01e879708de00342c8805900aa28744f78c6d138200641938626979f4ec40ef94bd01560c245e752a78b66162c125911d0b1203a42348aab259d4a4e19180aea4db4fc4239525d89861d5a925c4c709864ff2923c7a9132e2c2ca235245807200dc3ab52438c422f0a915c1630c55487e263925ca43b0c54661c05919861644247858aa31309545644e638c7e398a8bfd4a92932559a8bec46f1215080e101880e9c2f11bc4c448ad8e964c7a06cc01501b2203c405828f263e1d2c26185910b1232fc5a74203851e222459b925d007903665158025144645fc00a88ad01b200943508e17100a080c3d446c9807a028415e81fc840726444cb894716161d343888637228e340433281b707da245401e892b061a07f498a8203001a193c0c886c904563e5cac64e17802a)) (q (ReplayFast.packedGroup 6 0x140c0cd8ad297df03640118011191a29fc51e8a8714b618dc1fb8be912a220fc4a38a671a0241aa4dec5a920d6092c79d89548047008c0fb801111122fba312c7110c4a1c4450e8c050dd226f46554c058c6e284c52b93b7147227f43e58d4105623d62444c0d9111252f42ae80ab015a1514204840523aa00f400687b507463b7a444c88901b12fbe5158a1d144e281437494b50f96269c50f863709f6227443a49bd8dd218dca5a87cb134e26844a48d5d180910e650987cb1379008e7d285ff01b233ac34e81f70022008c6cd93e30872480c1f68bef149a28f46f0920097df3064a5a89a712922fbc32c8a4907aa28e221cce231d2d008e7d280d919d61a7421c8c9907d6008a7d2c01101b233ac34e8f4d2396008c21cd11d01b21a74008892b0c4610e42ff8c111d2d188e88e85890f4a46c4327910b001910e621c8623282a0bbc72686e1149e29a431b916e99d700440fb907286ab566c540402380460d52630ca571492318451c43558b263e942ff801127c64d7c0fb80d920e61a74a3a8a1d1a3630641aa82b119d5346e53f8a3d14b6378468d5073945a566c21194529f4b07dc00880d91e9a1a749e64f4da7c643c47d2898a9bc329fc38c8a8699d718dc5f793b723cd2efe2c8890b00b603e401c956a8c4b29fc5268a3d1a36296a011c0d900461a742c981f700220ca467585ff1f2e51d42d78b2712561e9431a864f001a18940478de108de161436286cb00ba029c01e81c9053e0a441c78bbf1d2f29fc5268a3d150e296c38c8d1a977f393460c95b9134e26844a48b6f23a60ac443a93b7177e3a3a6f0d2590b220c3c18880f303920e9a312c329013e30ac2b983110c4a07fc06f4ceb8b26265421c876925e2448ca39864f001a442c8d89119098e49223b4c49d0e1d10e621c862391fe293221cce4d0dc22a045278a3f24262972011c0d90c461ee43da80110d46164c0fb8ceb25720cac7cb85af070e079404784390c6a1e8c326864f03660034011939d1bc211bc35f86cb222e099c2298293099a51547268c192b7252ec4d389a909f621d44bf82b10ed23d345014de183660e1c92c859101e6578c31884cd09c600f46eb86d71bc23934adc809b134e1c6443594311405378654391251bc1375e5879463062910e63d282c70592003448a847108721644aaa86308c47004435180d919d615bc2d587bf0c46375c3d1864d0c9e4354006809f24b2006c23784530156107a6ebc7a5058e0b2400694b308e249644c48313051a3a5a675c1f700224f32593c91526e61072215cd250e2629ea0fbc2bd01b20c940fb801108562c9c3d28ceb0e0e33bc0268f211fd619440c581851696375c61883a5010a02ba7f5c2bd0f4a4dcc1e2922924b222ca675c2bd1ca20e54725869d29fe24c43d995270a4d24c6675880e88573fac383804d20d610ac2b4949088573fac383804d20d610ac4989382a0d716a42b28520885710ac498c553292110ae6cd928d08562a0451f8a5d0e2624c27f5c2bd064a39441ca8e4b0d3a53fc0068c33aa3e01fc61992809fbb12dc24584f29bd32d2c45981b7071e518446547d794ae4edc9c48fdc83ef004406c87d7164e37a45438a7f149a1c647f5869d147a07dc9f1920107da480c4c54feb9bd218dc0088a7f0fae2c9c543871901b21a8c4a5855d27c615141f68be712a2251c32d819308ef0c9423b4de98fae3234593c0d9002237a434e888987a61ecc40793f5101622248e18b269bd3036400886a30aba52f42a28de924b2102420291d50f4a1ed47e9864f24da4fba7e9d3cf12c93e968788423207a28e48768a629ef30f5451f41f781b2394434e82bd0f4a1934006910b015646c420c8b4b0b2200e40fb941129393c2612d825d05f51f5e3eb8a2a9a3713ec1ea8d4123de254437686eb21651f5e3eb80111a363c246464f718ade2f32784c0d92016207440591bb09860af43d294870b11388e6a28423207a28e41ea91f89a8b293c51f83d52781346e3eb80d9191a402c40e8ceb901622b63a688ac9957282c8f88a06995322cc0488fd2993311a42d585888137026c3ec4c8d8022304260cd3c9143130465138bef884628b23ebc7d7145523fe5338a5b09f618dc53f8a3d07aa0fdc26c91bd1a8a361c2e685d111fe23f44a38b43167e19646a0824f1ef11f5e00880d90fae4f8c6cd935f12de269c4a4865b03260c9415e8c3105ea017c1b18b7b143a28843bf8a1e96f7295c52487df14c51f5e00880d912961a743eb8a09140e0f545bd47d7865e1f5c58dca5714a228c45208afb8dd243b23ebc7cb143a1f5c4deca3905de0f5490c8e5492970e5406c47d794421dfe2cb8e55134e252448d8baf19aa064c64c46e18fe63dac81e84232b8a28e49c489928857108c4ad8a748023288c00880d918321a6421586e116360e549e946e181b2004460c842b0c6e2a1c7268a190d2e28fc34c89eb149e1b84a3a8e8f072a304450146e181b2004460c842b0d2e28fc52783d50c6e2a1c50c869913d629a42cb877f14060ac40d08f232b9e388c4e9442b8022036460c86990856285c3708b1b15f51b862158a4d01b218dc34b8a3d142e004460c93d90d321b84a3a8a5b09f60e54500912505622fba370c42b01b2285c0088c190d32252a215c01101b230643708b1b08551b8606c869700221b84a3a8c1927b2) (ReplayFast.packedGroup 6 0x3648f580d9143a165cada89a7123625244b8879f113a284c4f68baf05ae144a4b8c597195d036606c881b101e488c4b88b249a43157401e81470296374c2c84c61864a0ca4839480194ce297c8948a6881b331845108a2b100203640028a1d0f82165c2ae85611a4120065118801145524466fa89b29003036450e85970c6e244450240d9944603646ae880098cb286c6328a249b0f32b417b82f927e24b1a6aec0050f8215846ac48019456036400287c11002356615e858b0f4a32b499a82f72ba206b484948018aea20045164cad80aa044c04540d99446036451044258ac2460a06cc005084a03642b0855d0b2632b4690cd2113dd32b606c85610aba32b43db899524d23562583c2af0f3e2c1c17b4d59857a0bdc090808b0012442c05589b108322d2c1458039074d036665680d9000a109663087c081b300143db80d9140a15dc2c98a1d084a18dc488ca2d27b227bc1588caf145510964ca9269057a0bdc17a812101161724003800900a6126424a81b1169622cc0fa828b08aa0e9c01c841e81b315d421285750b26287448882af0f3e0ac406c89f514063bf44f840d98aea2654934859305ee0bd402f80c9024201dc2898b4b0b92245c48d817f093230544d3800d01b22c9c4b74d21943a28ac72695b5134e246c675ca1b1ab22702657d5b5134e21d44c9c4fb143d244650e8911143a200452d938f132628f2656c00519571ef4630c3250652512a488ca871d1e28fc7268637118b0f544884801918a286a212c801143103669c79436800b036400284251b9216cc3d985250b161484089804d1556572a60cc3f709b2361a456cc6114d91096212800501b22ae440a8c19101e22b48dd84c30b1216dc621947899330ac43e8886f13ad323636c89fa988732fc5ae48ad915a203a610d37318a1306600280d9084a301655c8815101e0a3c5f7cb13263d2d760048b2b0b2123f62db8ae71f9e098c3f546018156435223bca03147e27ac79189d28857284c5408a6d14921f3c31b8476884b0364002860101b22d74194869d084a10ac00288fd1cee0f4c3d98dc70b262b9c5168a23143a288400e8a1b0e3218dc1ea90ef0dae1fac95181b717c625445bc851713de2e3e03789c091fb03645ae869d065210942158a230c6e222450c8a0314ba28fc7478a4f14d20ac41fb83d509b2350c6c39347171e23f42c9941701222d0c88e8cad1256308237bca0714621bdc0fc4a2f945e2904521883f18052d76212875f0856036400286a32896208c2d68cc721d23a443f449bd9c26283a212c0d9084a1a64513447794ae4e2479792ca884b288c21580d9084a11dc34b835488ef036473b842b000a1a8ca3a88211b8e164c23b49119dba144223bc6371c26483c50489d5140e50fc50689bf07aa3c8c3cf8d88884b03642128697144d109600280d90d46208423b84250b5a310c3f4447781b200143518821085618dc9e984771c26164c50593b3140e283489b83f70b9e55a46aa47d7940628fc4f58e8f1fdd11de9e98e13141628245038efd141910ae2158a22888b208c2d68cc70fd23f3c2488c7c88570364222869d000a0a4c3eb8477122210ac300c8230c0110ae2158d9b251a1b644448a3f149e43bc534491188ee11143eb800501b24884737832f0d3a244431b82bd147e3a3c5278b5d129f3f3c4a5c4690b112446910882311112266b00809891131c6450d8a1f144220fc6a04477888a1f5c06c832f0d3a11da3ebc2bd01b21a7400283d30f4a1ecc9108dc719de16dc2dc8ae7035a3efa23bc63701b200141498a4914720af49db8b5d1f9e16dc2c48469163a208c3eb41f784c6499c0fb82f4888b252c06c800505261a8c44c84771112111223bc2bd01b20c9400282930d461e9423b94bd24b206141e28fd29133208c7b8488985261a8c44480b1113124065238a551e8e298244cd417145a287c50e8a252c3253946f489b5012244ea444ca05282e28b450f8a1d13ae28944e094e50db224444da444581b20014513829390424cfc57392aa84eb4aa43f641f780ae022a002c0051445008e4fe89f713e24eec4a789fa802350cc4d340058022001444480d9004607dc00882750d3a0a4c9e6427581b2008c1db80059456036400881f7004609d41498a27140a036437486370d3a15a421085070f9652d450f89a7135225244a9897b175e340432c85210b2627bc1588d05033621d44ef85010a06210c00288ab11e206fc1ec866908fe14bc61742938b52340c2228ff7119e04f41254275945609d4374863701b2008c5f789bd00221a8c0fb8293141628c452894b509b2269c4d4894912fe34046dd876514aa1c4440588130f660e8c1d28527007a50445d0429386521ba44de8293140e283426c88991a42350244cc7110e26202c4098a110f660e8c1d2803d1c7211bc9bf42938dd218dc0ec87cb296a269c4d4894912a625ec5d782930562066c43a85010a0620dc45381bf26da19a2149c9a712922ebc0c989a912fe254c48086e90c6e27dc4f884d9195e0fdc21682930cd2003c6f1427597de004452b80110c6e07dc4fe8f2f1472284c06c80230d46076413a8d4112a2251c5ca8d012ace164c2c585210a5215b47b9427586d20ac431b87cb0e22202c40987b3071e0e9471c85210a4e164c02f95b51132269c13a886b12a621d417386690a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37da7acd5210a412afe3e58abe8ddf1f2c37748c9919200ba79ac0f7242d32d63f98cb48047198c0114f3180524022734d3812819395e7348e569e47175c8724c1787f6305a300c2c90c013bf62d995e083bb0afc0ee4e97828a502a748c0372a8139cea918a2e8c870afc7da41bd8c8606f2737c5f51f8138e628f95ca9c47141ca274de98be2496a1dcc2b10771014627f80509bc7075479a49af8b6a26ba6f0c32324490d3e014834e8a0b1d3428248678c86219a6e9c2b125e936ee2a7954c9b4f52cc88e4c0d8f963032576c14f15d9332e16093949957192c6654bbf83aa3cc257dc64f1ce528be2d9852088f311e4af8494f898a4fb2236c03b08d924c623c9012907f04f4ac445c384ca170a312cad119022a6c0de88328b2b0ac42cb87cb1fbe34a2222cc811e0e20cc2e89502885701cc514436792d207141d192e0837b1c740de866683fb173c4b54043808651aa06ccfdf2b6901ce00280d903fa0d9c222842b00e6165491082bd072a39bc31145958aba151c3e09259219647341c4845a80e7281451181fd01b20d9c0028445126210ac3128595144e384c50e83291436288431b871921de1b5c41f8073071e448a039c07313dd20fe326911d08e24bc43d285b9177d01ce38c863721de1bac37687cf0ff626d44d9894900e62cfa312c4450aba151c3e09259239a0e2457d4445904616b42228cc70fd236fc555811502361eec2c6862f0ade11bc279442b83fa03641b389310b2a1894002842b244232ac51782bd072a253c920442b88562224511442b885627f2312c005107e1894655c83f01b20d9c9108325057a0e54737858b0b1232b42348fcf05ed20fe2ca81fd1446289c50287190c6e28744f781f99442287c2e781f886cf24c406c80051956208c1b3883f18360ccc198944a907f0d9c06c8cab104607f4498800506561f042ba8a2d1a4a366c41f8d89948a357652f8a6d14d6247c51a483f944e288450f9447107e286a58dc547240e15322cac93114590d9e1b38595064a0af42c585890f4a32b41e28651030a0be21b3c59501b207f41b3858b0b1232fc6ac802923ae03e42a3854d0072157489c43679262036465588231b3616540fe944b145a3494194858b0b1232fc6ac802923ae03e40a3830f055e2c6c513935306cd2c6e5078a0d14164ecc58d4367945a28745138a21138227bc50f84fb06cd356646287ef022a0e12462c4910e15165606c8cab000a16544628a2f86621f9c5738e6f057a1f0417a82f70356032486a48c58b2a32ac06c87e70b720c9415e87a505ee33bc04546f78aba151cabd85448b2b164c06c8cab104624c4a0b81fd000a366c2ca8e7706561f042ba93c5180a34942158a2f0dee356427d88c51112283a6acc88914a5231615888c48857284c158842a980b293c6028a808b2b036465588231262512c49880d91956208c573823f0b2607f400281d906521f042ca8d218aba33ee5168d25144e366c50e8ceb9442289448f8a1a8b2b28745168a2713de28844e08a25143e173c2ca8a22995724c406c8005195630662d68445198e1fa413292be980b29745398a691d1e306451f4a2f948a293ca1a8a2e923f1b6487741fd92620364410829303fa44dc2d690db289507f606c8821123e16b466387e903fa2f0248fc0d91042001448f8da719d6371a48fc93101b2208400287bd062e3a6c86d8293180a164c2db85b915ce2f043f5836304ba1e2c716875d188600dc147828d015e0c541578e131412282c4f6891f137d33ae2db85b915ce2f043f5825d18431e4c71684f0980b20846e3493181b2205449880d9102a203c55c83a5166e00143de92b91d361eec6028ceb031a46ec2bb84bd08aa2ae426185890b723082602cc0501b133ae40593f5101e470c3a68d20935728ac4d58a1c995f202c40792230e863482630c4d9013526ae5118a21145a4d7c2cb95b9135226844d5896116de25046738b9d144a175431f872313de28145b78d671c0a0e4427e8a9b1823235c7a0821b08f92e0e58383632b7921062818840963728442e78ebc93c3209c8ba49578ae6255a1ffc57307fd272631795e30b19255e19987c491ff561484c86d28c4b15d48d04439824a05040b440d99456288c21c80d90ab223fa21cca2312ae10e406c8625103a3042312c439182200148ba80d90bfe18944054957944603642b788ff8872001447f881d18c21f023bfca5313f227844e4889d146910e606c8827000a10e42ac87ba887303643bf8a1d104e00141928329065610e49d989ed13aa26fc4319077140d10e606c8827000a1eec3bf80d90ade0c941958a1d062e10e44f748ff800a1eea44ec4fb10c70c645c1477f81b2001441387bc88730ac4a4b8a1f13823f1c50d40d981b228aa16bca710ac215d447f40d985ae0c9451082d7000a1f0406c88630ac215d450e85970872283c5368a53146a1f2c90944398b2e2c6c27d84391832281c3e5877e90c70b5c15e8d591b0e16444ca848f24d2255c2e442d781b20b5c00288632396473c73b8a2310c6287418b889d141a298c67989f7138e1ba48ec489d913a2bee2ae8971a572116a431ca21143a0cac2cb8317140a27bc50f89c1292e218a16bca2305ae001406c8cfb07a6158450e8a21113b165c44e89a72ace2bec50d489d8b2e252448d8ceb23a50b5e5108a2323b6) (q (ReplayFast.packedGroup 6 0x6dc7cd417d8bee0e844074177807a17dc407410593de28746608ea1182e1f4c3d386c9066e288c50f8a2d1442289c78884fb0b9e22244eb81a102ee24fc4be89b5216a1fe43ff879904da1bb40be80710b32404c3048921020a21420bec1a10b9e18dc27d8d5507f20fec56888651902236c1ba884f153658440dd827312a225640be8bc71eca20ca427c13702663d1c494892d16160144888426d89f634143b28767128a25341368297182a213c7a39013026e39e20bbc5cf0c6e13ec6aa83f907f6252448d892712a63f7c0bb8fef20263d1cb088f5d10c22a6c04b883a9113287c5118cc1144e28745108ea1145a3c442e78889182e1e9c36490d9136a46743ff906d1449055e2cc81570c11214642882e6a1b3249c86c50e3928e2de47f750d99e8e1c640488953228e06dc84ac2c519b541b634e838f058a0ca43e08e1d0c060c3c186857515ce11a4ac680af03924fda750c9ef182e1e9c36488151bda0c0436b8cc1143a288c50f8a27144a1c4c8f88a1b20da275c69f89451686451c0db82c5073a3a84856907799de3e62836ca23144e289438991f11436205486c4deda5ca1fa260bc9ef19821e9c36483371bda305c5154ded9bda28aa815c3a11f85141628282cd01ee40aa7e1c0f50402407a6f6ccc1143a1e9c3648a23144e1ba47e189a726b228843e485970fc20d8c5128357162e37b480f803d0466443c282501f806e17dc7ab90b89f871ba431b894912362ebc32c8a1f1442165c7f24f6f8aea1a748c14f5788e20ce2282c74d046614143268f2f88e21b521abc5f520ae11bc3a58aa70b2226543b483570da136d631b8bc90cca3bec1fc83d8982f200451694651446108c60b8f6a9aff26543b44cc18f4e1b246608d339042407c8614cc19456287c6608a2d143a1d7c3d386c9066e28845118c178b2e1f1c60b909517be3dbc09b906d127d305e27d87c7182e42545ef8d7f04f6237a676c7fd0ff20e3c3888e7a8dcb15d43724cc18f4e1b245f5d1131036488c93b8bea995300dc07a858b0b22123c71a89950b920d7c0908f35195211cc0058238995311c4b0a4beb9036444c9ed880e9373281451189ef1372208c2d687ed1f9e2c7486080730bca34ca4dcc0730bc62dac31b89b896d71f2c3e78a86937326e4aa480730bc628b24dcca1d00e6178c2e58827064a45d461590db0d2e0e548c98193145a28ac5f58b6b13711b263648a2897072b9c2c54a0ba5be0af41878edf1c963f4a13ac817267e2b9c13a8cc08d931b24447960313dd1b265118073111e1b2450589ed276628245068b83142632a47298a191b7a1c648a288b3036e02448fb8f46995301cc2e585f50bee00f41d192df228a22cc1468091101a14e440a8925142e564c5ca83951cad2e0e1928a0b141228349d98293142e564c83b8e53143239346de88b301223d1c4928b79172a2e0c46146c9911e287450f8ca90d9201cc7298dbd13de22cc04884fb0b9614e449389b52b0228b2364cca900e633b42fa85f7102a27bc3649221057a0c94613919311fa1e94ae887ed19de36d2364c81522ea43a491386c89c070cbc7014ced80e617dc2fa8ca90b9633b452d8a01007a29fc27d83a325be451445981b7012214e44948b0b11960e5453c4ced943e01cc2fb85f50b9627bc510832509f61f2c2cb803d074622cc0488539124a2c1e5bc8b95118633b45834ef18d3a436419487c1100e00f42ba81c906260c3416480ae995301cc7788ca905264392654ce531b7a172c4f788b3029a00f425d84c9145622cc8a282bd064a1f2c50f84fb1e5e286c1fb8ca89e5f13ec04886970f8215d429c8c01124a05fc5ca81d71d7607cc8714ef1a0ee01ca75dc7cb26aa1f6261fd2df07292446193931a911f07e451447a19eae42020fcd2a703f110ae8bc8a3c824b03b409241f99446281421581f90bc6172c48888230b5a1fa43d08a1d111e287c7788c3e911f208c50e86d71de2264c1588871128a436468289d68f43208c2d687ed059e1fa4132838502360ac437c9417143a3aec50f84fb0f42223c8bc8a1a9d7715bc7e14911885607e42f185e10bca172c4884c3f856213ec57483f71e5e3aec51f4911943a287c27d82b1059e28ac3e587a110e2223c4d09179296a00f436b8a1b1222209c34b84ef187d07e695381f8a07b40f45274e938f2236cc3c541f983f2288a6fcc3a30b2934ce2c78cbf213d165640d8e9283f328146998a1d0b2a07e2488c911145932662ba80190d3a39fc2fe814d028637e2488c9112b0107e65168a270e3207e22cac42b1a6628742ca85cb193243b450f491f8e26247a876ca2b1442289c40a91bd1d42286a64cc42b0b2a17dc2fa8d33143a28ac50f881509f6289c01e90e9237e326451250e9865243642bb87bea1b31a7486c4d33940a165469982cf1456439670990b39042436a699c42b0b2a17dc2fa8d331455424e24b84f48b2b165450250778bea17dc40d8fe90079165650e89930b2a2882839c50107f22ba2713c57109de389a6a8cd51101d404e03885990a253aee38c8eba9fdf3a347ef8ad11dd601c42894fdf8dda068c59e4beba82e2faa377cf630ddd3f1e05692e28d934b7c3644fc1aa361512300c0070c0139ce2d98e729f7f17fc0244fb5865a4cc2028c2b500a13e96164923c9ee320942d692aa92671bb44994df78f46) (ReplayFast.packedGroup 6 0x1cc2e587c1145a289c5028a230f9e1c6431b87f9136a25244a98d010cca0fb448a85492a6a0c247e041f3808a0f6c24181f30aba25323a9c23906b90ab62c891ed0b1507ce1ed8483270220b43a980451002305c4a68ac7055a172c51693e31a4a07ca156c2c50a8a151c37b8409015a4c1c01e822f039e0d641568290958f0ca46f8494d982e366c7348f4d1a4a3572241c3db008a02e46908482925b366c6c44901923e2872241c92d07b61d4c02282c51a6a120c480959907322dec2a18a2d143a0114acc85ef0b96006c69a894d158e2bc43da8ded2126114c24d90f696f739f4583c18b06292bc622b83bf23712b1e1cc8375036e2a165119363144925366928d9b123d240669a82c50a8a0f0c006818b031e2404204930727960d64156c25d055924062a382c50d4624043dd87c10fce0c141ac4483808a34d41ed83290f821a744ad95990a8a0fb41e1800d12d20e3c2418a45149e253452344839b36120c692891e92b70b141cc91c8929b518465b492d89d6011248fcceb144d236e64689fc8907366c5398a69150228fc48f8a7a889f03dc27580ab073201741ad811f011d0f6e02283db057e3944725844f09050f6e02283db0fa6236c326864f0907003424195f8920315148d8858891b70f6c02288db29b123f6141821091b71f4c238894d1afe44742c7959901de08cc36a828f156e2146132838c87b701141ed8a2a89d70b1473b832b1d9217bc98343db9a6a0c043d18ac701ee0f6c5d1835f2bba1fc2180c3011bd90f6e3f3929f08d243ca15dc2c51a6a0ca4725864f001a26c407b80ab07362e8c0eecbd3062106062b08e77014a34d42f791190a9105e676e8c7a820b11bc2c74045943e1e9c3648105057e06040ee8293008a29145218a47149a2fac52781fd064a579c4d9404583ba1e9c3648beb020a07741498181270213ec1ed8d9b0f4e1b2415f8337064a13ac192804514d22984533895b2bce172c4d9896a808b4e046cd82cf115a05e42cb91e90fb2269c48d906119aa0f3c02f804512ca05ac15d43db943a13ec0ee8105065e0a4c0c08d9b21b6206c9c083db09d7297c5398a712b8e2c1c49289b31e8e33a45ef43db820a06040ee8293065e436c40d86990f4e1b2415f88ad11b629a4530872323e228cc3728d3519de36dc0d481ad001a21441ed83c309d611540fa91451dda2d2a46dc7a70d920cdc082818103ba0a4c19790db103622b49c08d9b059e05e42cb87d9134e252448d8cd500be34ac6184179a70213ec543938f14f2509c75e81fd136a26cc49386e71e8e14d4359804b07f205e415d48ad9cca28aa0eeca1d0f4e1b2408281dd057e0c948cd95e9020a1e9c36481dd073a22cc0488325233606dc456818111b64f8c15f896503ae017c1468285163e0a6c2e5836311fa29fc53a87c916f523f65788d3109f614e4578892928da1c92456c1dd020a1e9c364832f11fa22b41ce896891fb041419781810f4e1b240ee88db057e29145248a47149a1c4caf38951037522b6082818103ba1e9c36482bf073a4b7c456823904aa31c2456c7a70d920cbc8cd81b7073a22cc46d93e31b360afc1b0934b197e554c83e85f5160a2c7c2c98d350e223dbc45688fd21de47c452f48fd946a28dc51e87c91bed236e15f837b102a1fac3f68dcb15ce23f412c910f2b8507760c081dd1002305c9c08a2d27c634942e781f38ff226cc5ca9155145507760ee81050f4e1b241bd83251c8507760c081050f4e1b240ee882d03e60afc19290d512ca309c600907d11c20b5e179835e83e720b46cd82d683bb06040ee87a70d92041415f88db19de0dec0f980ef2b8623846f5838f143a06c41318bfb0b26064c19290d52ba2024402f8af12712335448b891d15ea24045398a7b0db22cf2480cc1516de34946b3890083bb060446d86510f4e1b24082837b1b360afc197939305ee064c0d68ae703ba2fec9b38cad0dae394c64c8e3b145a37ac1c793e719751f0e69287fe83e70afc0ee835f005a00a44708a8483031e9c3648105030207cc1a5c2bf0c9e08d43e1934d0e6e00f407a835f1c56433a0f9c105072a24b408281810c9a1e9c364800d03e60e6461f41f3980a4a44197864d057e00f49fb846f03e64e4c99a85c3279e1b441a588b283e7301401e80f708de164425d92910d320cbc32682bf1982443c17b86c1279e1e340f98b4a9983301401e80f708de164425d93f725221a642e194d10f1a0d2c0f99144980b0e6c05388b2813b01dc04e805c8f871ce4119934c83031e9c364810503021f0c1ab88c892b3407c01e48c98a0a1f7e815803c8f87205491041818f4e1b2408281810c6a1934327844f105a0b5c1ca46e191c206c4130910e85af305c400832f1c061efc2bb82d70b2e301437087c7236d113e1bd87c3089e00323e1cae717f61bfc46441818f4e1b2408282bf125a001c0c0882d12b24e6c1ca8c170dae1e9c36482bf27260cbc1b182f91b6e017c3e187df1851305e81e8a448fbf200416b85970fbe1f1c6024959820a24b40d48394830308d400382bf06f637ac665835f01de2aacae194c3030124b63d386c9125a04124a6c4711a3e4e9cac294b9239524b615f8f9912c524862fb90b891b71e9c69a86c89113467c50d4851a19e00bc07781dc909f3eec11c4375858a0c32136c3f9299906ee194919b1a6a))) (q (q (ReplayFast.packedGroup 6 0x1efc18b80b91c920c540db877f14e6297451f89eb1fa2274a16bc4df02b600ec20e8011008a1704413875d035e170441382c5185602e47248315050a09fc1ac836105ae1e3a0d7c23316820fac0d78c8901ee1b1a3aec7910f1209f415083eb1faa1c34428849109360d6488787a305964ff21f5c6fb1c420fac07793450d8d1cde1628c2b0b570c5483e836089bf056c1cc85ab02b600ec20e8011008a1704a6e873727e61b1c00880450b824e04a6e815b006e2b1441382c51856227405783151a6a06dc14281cf0ca20f141ac858906c6164c3ae87dd134e254c26f8a45286a300a26fc94909bd1d7651a8a31288628dc44087d48e6f209c4ce8f97044a0a843c785c3156d16ae0ad80110b560112363ce7b122a00322d5c0370b82209c1628c2b073253740578315050a09fc1ac83610f160b5e077885082b72b140088045104e056c15dc2bf008a30ac16b415b808a00442e08ac52bbe27a40ad876d0eee1dd4388875d071e209c1628c2b0576227401e84c30e6e27246cd85930b5616bc7cb8c4302ca02bc31887b9062243540bf818704ce0d8c58287d7149d056e0228011158a577c4f48045104e0b1461582bb007a139c363878f054e0974014825302b51b1e27385c10576209c61582c516f63f545f5885102b705941af8ff70b0a056c363475d808a00442e08ac52bbe209ca6e8b3d0eba0b146158d35015e0c540c581d6967b01140088ac52bbe2cf24cec99d0ae618a25f5ce1b1642002c01e841b0d8d2dee7988e20967b01142e094dd104e0b1461582bb15f200f405784e7062a26743c781d70b8637ea4f4c011008a209c8ba8011008a17045628b3d113a209c15d87bd062e00f427392f70e221cdc84386df16f5227652d8a4d147a28044f4889d13a12dee50e8a23143e47c450d4b3d802201144138c2a960b1f1c8ab4af9854e094c12e83588ebb00e41f8875c958b004402289b9904e436a4d5c263036926763178901abca162a16ccafd045e089416c4011808a1e9c00881f983f226e2008c0450022178448085831f2e0b149838fba920300442e58901289a26749c09450933b2404008804510461fb43f48c2b253e12448798e4906f6172ca2682c5008a17942f0858f069a0c3c18a9553062e06dc3bfca1d210e4d8c3bf4901858a011400885e11c964c1c69a8d650c9e504a180c823060110ae526842b14e113ae9a186b0892f1f1c60f440f9ed6294a008c901008a06ec6a2938100220e3c27540119a6a240405c804503764e0416285ff182e103c008800d031e062c1b08315092e0dd2008d3e3078a16242c980110fb1240602281bb120124b6aa38a2292030b147258b1b001a03dca6e94e70b2113ae69294450ff5125e195907c881f346c53843f186ae03d4a6e820100190d5e01b80391ead0aee07a82c507363eec7cb95068377208c2d68cc71bda0dfc94f8497163a18bc314955f0ae60592022c04503e617c403981bb0aba531c2a38409080a475440a881b239e0aec01e839f1bce5374566800d0596472c2ae81dd07e2466c00d87b51e1506ee02281f30be206ec40d8ac5195e1eea15dc03916060e847e19244837701140f985f100e626741628b1f1a6a1c4431a81bb09d60aec20783571201103e2f8839d101e2c7c566911923361edca6342bb807232a20ddc04503e617c40398181003a2c7c388899d073a53744078329081e0aec4b4895b015a00f49f1892d160a4f844ca87b30552084c0c98b3d182606ea4cec5f1102a25361ce880e92132674ab3448393f2280c9068a00889f0a3436a41dd814a0cac0ee8ec885270a8c0e4821083e707cc2418293008a113c03985f30bde172c192894d1356505c6cd8af92326064c26a85410f821a5c4848b9d27fd24264da89b312922e544b7890914352be62b08de0935701140f9844f00e617bc2f98395129b1a645bb85411299120e22784831356113c0f990b32895120e022844f00e607cca2585f30bde1a6419484830f812b1e612835e8c47193423895990e7240b2227c0450c4615740f986970f8234cc1628d35064a4ae42278af101721024202800d260e063c1ac8b7b1c6a150c2c491cb08e6122c785444f858a011458d8e4b0dee003422795988c472b1c02284eb0c451fc63c9878905060a9a275c2bf09d60b5e19291932ba2238465682d68c47188c0f98d33143a288c57c8a208c4707cc5f58045058a392c58d86230be617bc162803d089e0032311c045058a392c69a8b1b0c4638d43f8800c984f29344e88ca3140227a451e879f10c52fae4108300958f01145638bea980b1f7470386df0e492c6e1658f8c881f301419482c5212a153458d830f038a16441cd8bd301ee103a5f5ca2317d62882602c32912b656625f5c04503e60aec8598a1d15f328ac2cb8c6494c7116422b849309e9226657c8a708c0318dc59e865d0dae0f2444c43db94c628cc2ed8a6083e707cc0228beb07b63014a2582bd064a464c3d286012ba2061496d4c058aba02941958c1b180a11042a444d589aa2d2a602cde1014a0cac300808c97d701141ed8ac78aba0fc24a6cb8509ab2f4c45943db87b633ea1f8c3291bb90f6e0f983db07e111de50c8a4f14d2280c158847687b701140f980730be617bc19483db0907150426a831106261e8c16382c9074e0a1c1478f2f00190f6e194804503e6) (ReplayFast.packedGroup 6 0x30660e68329236a373a562c82318312ae63b683c10ee9262e34981cd065248fc0068685166e0f04189898b24b110d60088435009927a696e896493171ef430c87c08ea71d2436a44bb8b22162408b93728377004404781bb0bee0e8407a817d1be6402c40a84bb05960d6c1b089e9158912ee07a83a10bee00dc30d82bf0b162b144ca87528377023c00881bb058a0e7455c84bb001203dc4c581af06b617d494a803d102a4b4c282832502b52ae61ce864b03a64b448cd93850d0512ee047839d058a004425d8ab90bea00f496987b5254912ee0478011097617d401e8751001a30fe0ea86490d0530c6005803d082e1d4473a4c258662182a3eac64b059600f458b87510fa9307e3a8800d080e39125edd05b02cd2ae600881bb13162c340dd898b0022023c440803d011e00443a7800d153e2ae48e5498b8022023c440800701ee2bf401e85910e9e11bc2308ab9131522061cf92348faf1f246bb8a1a8977023c0088b0d001a08e45a09235007908e63a784110d0106ee047900b0022178c40e8bd9162d023e00881bb1a6a19243258647011e03d40a78c1c811f08e40478d3300221a2c69a86470c9619243d181bb097617bc586803d07322f6a25dc5fd1ca6003426284bb099203dc9fb86870c3626540e682a720521b862e1878c84730044047868b1a6a19240dd85df0bc208e4aef84170e7e0fa60ea868682b727ac71a9408811f004469a81bb011e19c4586815b0bde4f447d2415b802234d4047815b161a06ec72993f71a6a1e8c00886470d222c3407b864b0376394c30d838f0b261a4c33892530c6a0fa4573837d221e386c6f687b51101056e0088d35011e19c434986470c921e8c0dd85e1161a03dc01e8ac701ee00f492986e1073227ac0d78fbb02b51b8641185ad253e0aee58e90f2811f004469a864b0c921e8c0dd8c1f05761314006803d0bfa03dc2a1853f158e01743e082f1023e077404742bb983e004469a86470c9619243d1863503760aec01d85ef09761324006868701ee4fdc30d859318a2073418186e10f7a20b43f387d6983f004469a86470c9619240dd85df0bc208e420b82bb85762f4c59e868685770aec01e8687001a0a140d742bbab560a2415d4239802206ec69a861504721784323864b0c921e8c2b787bb0f82208c006803d01ee43cc5638eef08e6116c86589ea983b00dc00682cd0c35305e62b803c98271f1c68e87f8980713142648680977b295c9db8534886b126c21a484f8bfa4c343ba461b909e0d8230bc28304fe1a0a30ac6170c361eea308c28505121a0a11cc6110c2a1eea0ddc011047234d45de88270d161ef4323864b0c9206ec4c98b0c8377209c34581bb0076003439e84e729ba4bdc181830521292ef60088d350c8e192c3248bbd17d7264c0064bbd847206ec0088d350c8e192c324800d01ee537457e8591071e130c25f8beb0d261a44338925317792fae34383030f7a18843e0486390c627f25deca2d143a3c3c9c08a2d0ff655dc5c7c3d51435218e52493b7139a27944318a3895bf105490149d9834227624e4c0f50559267611686fd0d9d247688689c8891f00342388988847300442478d33123a192c3238b0d01ee2bf44c98591132a00ec2308238932703dc5f58afc923b0044247868b1326267448e4ac59c6a162a4f5c02b1c65264e008848f0d16247439e876d0d0216442088ad6923b123c4f580110d160e6c5a0448f80222ef401d8d350c92192c323800d01ee2bf42c8848f123a262e4ca82398b9208e4091910e923b2ef469a80110c96192400680f70b2212fc26191cd15fa314424785930c8e1e8c31a803b13d62b9c94f910f1c3609546f6910b0fae1a4c34886710f6a494c440c311013e28b44408a1d0eee2e3c63547d78d0e0c2c18181cd00ba0bd49318a1d00be1f5c440ca1d132628742898917123a2dbc57a8ac50eee31ac59f83d503423bcc56f86d913c90fa69f193811cd2262c3ec89a107d22dbc56287fb0ffa0f5482c888097f308a41af4beba08e34da5ded30713d52dee21f820c96831dd45e98b370d052cf61478758960b102c9314a9f88222a7a562ca31146628e48ce8a36956f130c25f8caa93d7004469a87a30c92192c00680f729ba2bf47dd8ae693d3061c8a249c99e3a28da4cec1d300e5255e5278a3f140627ac43189d2923f5374671489d8d0a1a04146875891033d0c53447d58d0607440c395d900791e9e1948e368eff28743bbca250c72247a3bac685159a1a023b6c4c3097e1a02039c683098e1a12008c0450022178c039839d20151d760fc803c8c63209c34c895683f30ca44ad4181897e1142008c0450022177c03981f90bbe480c93791b10b22209c2ac8d3503024464af284e70c610fae16593cb06b20d8412e913e83f3004402285df00e606ec26f4011808a1e9c0fc8045002215bc1f5882717791cde31f86b28d8f119424f43eb808a004436383eb09bd1b1e0228c2b1046137e515892d14590fae2b788230b5a1fb41bf929f09d23c0215dc1af0019056e7cb847302b506be1668bf8802301143d3801103f1056e1a9858e802300440228827158a0aec0ad8011008a209c0d78289051e0a3439b41af82b60e640d742d78f8e1ff460e8e06835f137c0ad803b083a0044022882705ae133430b87bb035e366c2e58ac50022011441382c51856)) (q (ReplayFast.packedGroup 6 0x8c4e181b3145e1484293931d0b623dcc1648053047a17d42fb803d07730e8ca86423d80120ab45ae803b164a08f4155870728ad079e192832b00460e7416281e70f6e31ec0be86f683cf28bc290931d0f0a537206cc02301b20ee40f38f3b1c72135428c933d0b122554553907d11fa50b43de8775100e3aba26acf750f822fb463841e7804603641dc801d09aa19b42fa85f711fa1ef44038803007a07540f3955691fb17dc2fa87b30def00f433ac3a3254919b601189c3255e1bdc3de881510361c1c47e82ab0cda3c844b98feb001919b61c389632961135601187c10a4e19d433685f50bee392426a931c93870b1c58a4963847a50720f0c1e123c50556a8a876513de34fc0aa89de91fb073497046f780461ecc365cc7b257919d601187c11b5e149c336931d057a3fac9c6466d85923e64029867106210ee61ce8d35058a192c18792d320fa186a06cd065004615b47538a891eea1f0440a8707009a1484293807901b20ee42e58a2b144e288461789ee87734abc08c8813074a0ede8f1803d03c32a4c55b800c82334abc3a78675262600f206cc023073a34d416287850cda204a011c023102a206c06c85f11cee154c59d80ab015a046499286f7256e48a47e3803d1f26379c8a282891b364f8c6218fad263a0a6c515859307920d8c3f089a712924ea208cc0d90be225e42a983b7073a34d41e195b281b3008c40d8815103a07842b492b701b225641ca8119062e0cac3da92b907720f2422b8aa90b26079451588fd140a16ae4c689d688af3f1453143b982324ae401187b50656078495b80d9072a3e4c0d98569263a1b2c22b80091ccd04660118815103a206c0f092b701b20e547c989590ad21f041dc85f7100e200c08c85ab12c60f74026800d1f3218d435f95750b26079451583c927d628124b1c527263a0b24029830e8b5716ac1ee8449001a01e407045ab8a42149c4c1807919e903660f092b70ad2008c40d881501b20cac192896307920f742d58e390a4a164c0f28a2b26be366c88045ab873a34d41628651031e062c2d540d98046206c40a870703c24adc2b487c1009a14841dc85f50bee201c2c0803d249a258c06c8a2a92c741dc0f0856919de4c7206cd3e30ad21f0495b8707009a14842c9935f25fe269c4a989491dbe09a494085271b362a2403c81b3070e288c0068b0f143e0ea418687a3055e0f1c06c83ed0a06199433490af22da341456943b9800a2c7c69a919b0316412a0f0c023102a28ac65d8f93004620544ac81e1062e0ca43db832503660e1c4b185f50bee200c4a19575250216c44c187a30c9a43ac0068527007a017c0298dd70dae0ee24b1c023102a0c947c983290366206c3db8d0f12b2207436594ff133e4474388859303ca28145108ec50f96525c56a48fd93da2f3c9f546cb9386008c40a8959070e206c293931d1ee63e642c886c50d7e1b2c409826707460aaa0f0ccbb1a1e3e4c011881512b2206c68d87c103c2172c2fa88071006340420e839511fa3cec28c899f0b1e003483e82c921a923f61c381b3122a003416490d5061a024402985290b264a0458786d723ba269c4938a23143e4db429e41e18046206c40a8cbb12b2343c68d87c11f2620741b381e1072a52c4016802909f22c9c20d8981001a0b247cc90d524b2029c36293d683c3008c40d881512b2343c68d87c106ce3e4c0f082bd1866258a1b3d4ff0a3244720f0c023103620544ac8d0f1a3600741b3881d296200b401484f9164e106c4c0922911fa24ac0f0800c9a371a8c68080049a1f008c40a8959103615b419587c10d4600142fa85f7100e200c4a1803d2aea0724665928092b30e742828b1b20ae256265dc023103a206c65d4d018bea17dc403803d03920c4c18682c91c9133be15e83250f4a33bc680818b001a0f1468781c9077e3c845778feb22961622687c1d7051a413486a8e491025340619282bd169635c41864cfb877653fa08ec5f50e9611bc7cf85910c9a2b5a08cc16702320472675c7c90e263752621c9c3005a491462191e32a624c724e1d41b2502270a47ec813000a23f482b84c319d3164465f91e291fb00f456688fc985f281450d84d9185e164c2908f3b2ae9332e113829f0521330603c8526951315b486f8085066245dc2b68331151201343e04cbb944e289436d8888976b15a45da4ad58dd237521dcca05077227ba011c023237e2b54407905724ed2b568df83a527f62b5440542eb9e760bac3684caf922a3286a8f800c85d73cec87386d480470bac2fa880f073a008a4d6c56d1ff1222651388891449008e17585f52842488c40584c30b1216a42c880e30b2600e401d880f166e319c1c7800522ea1eec2b48a051456008c4d68c0c85d70bac0bbd31f02ed0bae6508df905d532a6873804c994316a483585e323490bae7f38ea705d532667e58a2e85d741dc6468c990f4a32842b487bb0f7e1c1c026931d05d6149a650cc990f4a00dc1478acd05060a2483b8c8d101e17c472482c51a1e22cc1898387062e0ca450293e30e0e28ac0d994b50046099c4d383b92502252402f8ca12755328e858835c993300dc1478acd20ee203c2f887a3215932362d9887d0fda3f2cb0d4c89aa1614a2011c02313f122265118a211112287a63dc5f517b131c6383804c98d71d2485e4c658e8e385a628c4170ee9) (ReplayFast.packedGroup 6 0x202c011823c82ab04643a286470bea17dc5778155031230fc61741898e8a191c0c48471082e3b1c5e9828521061df436741898c8e1d4c7278287210505562fa85f718620464323874513062bbc06c80230312105c0aa800908e23a1c2474189a80e1dd20aac41707761b8451741198cee036401181190b522d742c4845d1e7640cc4078813103e314208cc1190cee036401181550b66062467d94ff28f63914407873b106106260aa85b301b2164c0c487110e76008c9f1935f18c106260aa85b30b26008c08c867701b2204c569885b191206241d183b6991328a463dd4f71d0a2e1a42dc67702322b4c5a7885a95a700e45694b4f90260e8c0e6803d097e1a1a42dc6771026036401192590b222d3c0a3941100b64b0c1938e40876b202c011883082ab008c08c867701b2162422e8f3b1846055481988130e221cec42d41558b123cec2c580231aae40541018d5900be00e4569802d08e61c4432483c10f4a0abc55281550dae236c3f78363076a29dc36c8a7c876b3a141da4155a49e3e144c88997128e25fc0aa4c6199121ea451d8a6514fa318454147878b1200ec01b8d9502e9046633b80d90046046439d914920a21a3c405881f0f0e1df40269033250243141d2803d03c20624003838712c5062681f807f1c81046606c80230232164c2d985a926be4f8c63d871103121ea4644c991132e2e544bf87d914fe299c6588a3c98f7008c33b81190b66459a638c7511b1d0466011867701b2162422e8f3b02322d745928c518e2230cc4c893dc98674d7c3738b9b165228925cdca7f21ae29e25aec8192841046633b85891e76117401180d91846046442d8711164b40cc409485ba7c64d7c42d87a91476299453e8a83142a27fc26c83691ba9216e4c889970dce25fca8a86390d61046601186770b123cec06c8a2f202a40cc2be80d50232204a33bc85b0bee17d439d8677007a30fc1f4c41707d119de42d9149004619dc587c593132753e49ee467795de19dc4c990a70099264e2fa85f7186219dc00680230bc603648838f588cef216c2fa85f71862036433a86490e7617dc3c388071f1e00241e086770b1e0a4407c80290475216e01185e30b960364587885a91fb1d440e5868311fa1a1a42dc9930bea216c324841715de1d441f4485b932617dc2fa80d9185e1dd455c83bb10b52c6eaa28a0c9327008c2f185cb01b2264c587c5930b664d7c9f18b0f1476299453e8f5f15052c3e3d48991172a1f6453f8a6719fe28f24c9c5f50bee264c01e4aed8db238324c9c5f50bee30c42f180d90046264c3248ca91eb2441c006499381b2264c01185f50d4e1c1ca9e804d082e0f0442d49938ea203647398f8f0dc3253c1dd83c12a66405206ccb1b01b219b219cc07f161d08963248a9f0079036606c86e10bea17dc6188339250216041128aef073e404400642258e7619245768aef17360894150877d0522013433b83c6867317dc2fa8c310bc60364370833915de4a6c0118dad001a1df416680f721e601345638473184627aa370c6e10cd925c61b88b4c8dc317d406c80230d4e1b84a1d8ca926e11b862fb85f5007a008c2fb85f51862178c1cf92a5047a0ce400680f71912441429043398c9234d211ec5b31061036606c8f3b067217d42fb86e1182e50b439d87751c8a08f219cc88129fe3cec11c83388dc303642fa85f71dde1f54a1687750c922d74a0940d981b219b211cc649047119b64408b1f073a0b143a795fc83134f8c51d8a7714ca29f454187c918c1036601185f50bee178c06c873b164a00f440381890a5214842be82c503aa56a217fc4f10f19079653b86df1505062694085b10b06089415084f10dc20d7206cc5e30bee17d4011803d0ea219d40ea88310d061a1c3368a2e80470364011869112720624323874515d60bfc34141898046036449c8691031207943a792850606204a0f2c18901b2008c2b486910f764acc40e893912e20f7415681e501e64abc01e41e58ad21a444e18c708313036401185690d221eec40a92b31326207449c85f5100625c41ee81e5001a192c58a81890d0507962b48691127225c471c85250b260f249af8f99256e2ff4195863503ca4404515465fa87e197a4b8c5690a4216c427a8970932703642b480230d221eec40e92b326d230cc62889930e9e2c7a4c9c99318e351dc29085b1001a13d4203845098a330cc011936901b215a434887bb0bea17dc403803d183e0b3407b878517d74cf429040d9804603642f88b3b12f210542098beb18862bac1848df29887496423982ad0056475a5f5c0230be225e4209841526d22fac619c02316372bac58d8505059a04740068aef1ead30be2fa85f718a12f3e3da804d1f961c1a5aec5b10b6643ac383804d0ee92c9e0e58686964b36ac01e4b0f857e1ab41bb825506bd2b4e4098147055a16444cfc3c11c8923f632484168def206c75546cb8c921e92336c649129d079e39d8b2481b3008c4e180d90c8e1d145758f991a6a003423888b1121646fc6fc9281102a267c42d40d981b2008c0f38f3b0cda1b2c2fa85f7285a1bdc2d89575007a1edc33a46f7a1d6517457746cb9e7633eca7f8649097648a43d2880f05fe1ed4342466d9e76008c4e18d350c9208f687585b12825079e19283290656008c0f3823d0f6e31ec33a92770046135633a86ca847b)))) (q (q (q (ReplayFast.packedGroup 6 0x35045284ad5961628f46a08a5a89f30364408890912861c44247ca3514be29b45078a71091e13643e58ad488370d2406380d9155211bc25d85b1083613e44c049439022242401183491b1d24261a480c70b6619dc7c993e49023031c1a48d15121220443a588c89023008c06383491a2a2424418839d102124262d98701224123be50788ef14e121460118349018e14143a680371b1e19de2d98203223a53fa320c64120e5148e2c989088693008c1a48a2887cf3cec1f286d10926148a1a4c5f50bee1ea401e8a1b0be2172c4c78c15132e2c2c1f38349143e0fdc6e28c6f01221e6c15e83a3209219a2300c1b717c90f9e06c8a22869318041e480c70bea178c1a4873501b2008c0128677229217c42fb85cb047a21445118a2b007a286c3d48997131e0f9c5858c150dae588c0068a1f07ee371463780910f3619a41d182c92091214611886d713d6288a300c0c70bea178c1a4873501b2008c0128677229217c42fb8c230952180233bc5b5250216c42c08e2109e2197e36882530f1918063d4841d122a28ac1f386d72c464424006452384fa1e321a4c0231452008c1a485e3018e13ae2fa85f7106246fc01e44a98a0a00f21a4c0c70b660d24213c7e90fda2aac08a811f0b1e3cec80a43498b66178c27b80230be20364063823d0692308c79d8a232a6655d42be87a91322251c428860087c70c8c1874349818e08f440188070bc617c42e580d900460d241f1857d12850f8e063802301b2172c2f885e3100e200c11e834908d211c479d901500f2020c5559528869316ccaba857d1436288c50f87a9131e30544cb8b0b1206264444d8947016216cca9990150792163c07183f71b8a31bc2138f8101221e5c3cd879f0a0612a433481b704f20c541898d8d0f460c9c09b86cd0daa1b5c10a83490cbd08f62828aee818f08f406c83e30b5216248d88dbb047a0f8c2d4858908ba2d7406c8023018e28ec53b8a6f150629642758a7d103e3542275c63f0f921c4c36d84eb1c7d031e11e83e30b52162406c80c7248e207c29184e71b2a40cc40744ed8cee29aa063c0d9047a0f8c27680c7057e16a42c48c5106ee2c7c92b925c98a308f41f180c7291e233c83e82bf01de03d42d48589005e118458f839d24e513b646780f50b52162440f852309da139c2398a93073e44d2291c81f119e16a49d0862f0ace5792063c023047a0f8c2d488cf0b1203d41628b1f073a130ca988acd061a554c18a8335018e159c2914c3f95664a021f1c3e3185f008c5144b518b6616242c580ef06a62c7c1ce8deb2a623dcc80a4b3589b24652559c39d15650f8e1f18d531f4e0f8a581d35f26ca28aa569cd8114d52ace1628b1f1f761d0c3a083bc8cef29546a08a3687c708f406c85890b1646c41f186770a9a05149628b1f1e7605d233bc23d0b123cec33b485b93de1e1e44d8c0d140919de33b823d2066008c61180d90cee08f42c581750a5214847b980d51b364c4c40981b70e223214511467787c608f42c580f5258a2c7a1f1c67701b208f42c491b10b16008c1f1854d028a00f42618d8f163e3cec10146b582ea4914592435386a62c843f746778cee08f42c4803b1b2a00dc83481748cef008c33b8831047a162401d8d95006e05d41cf880e8cef00ec11e85891b2a00dc2c59015145e05d40898055073e0b646f5808901aa00dc01d8b1f159a466a11ec023145208f433b8593229253ea33bc023145219dc11e9149004617c42f180d90f0e0f2471c86b50a4a15f46cd885a93d745743d4485ba22a21460c98d488f0f308c35acab3145519de33b8eef267a43cc06c85f10bee17d435a82bf0f4a2bbc1df865103160e7c65283150646392235ac0ef047a036401180252292178c2fb85f5058a04bc01e88030f0e13c435a802e8f0f0f7c4f586e18cda003235ac2a11d261e34403885128dd19de2f185f1004614a4290857d263203548964673854a084c131878c8cdb0b2c01e822f162e0d62247c9f906d229c21f1c0d9248d0ede6e58b50876b32fc84f93a31cc108f62f185f101b2008c0aad24714ee29f436c815484733f343f641559476296453b8a6514fa467c53740d981b2055411e86471cde17c46f982391b4e53fc1da85b51c424f5498f43b5a06637ca11ec15501b217c46f982391b4e53fc11e85a92a0a233c2a7814b07c508e63a286470be222047cf8b030079055606c81550e76379c1d280d9076e055439d8de7244e07862f8803b082a442c0f0417d81e60ab20aac3b7047216cc9af802301b205f49f181550b26123a11cc155076e03642f885890b163cec0ba90c9028a2c345c68547082600342aa8b2b005a1e9416094b082ab0edc06c817d02aa17c4569866d047253fc10183b48cdb17c4569817d004600f463885b30f0d0ede06c85f10cd905f62f89505119e36ec0a2841508262cd46218b171bcd055601181550b2616cc9f1817d26be0edc247c71118c10ede2d9802301b217c46c7417d804605542d980d90be231c46c7874f007a20c40be424b8f2a1ad20aac0d90be216242c58f3b02aa0edc339959104950ede2f88b2482ab17c42c5858911022bf407a8a932a55046601e874f1b1d036608c80d90b52178c4678aa9223a37cc0a3841717a63b1a06cc1190c8e03640aa8df31b4e53fc11e8e6f082e3b1c1d28bd2847b37cc81981898e8a) (ReplayFast.packedGroup 6 0x23a401094d7007a2a8400683c31b1e12f4286848e8feb0e7c3fa4a0f9242008c0638803057e16242c580f5141e00b41bb82d915262b565958d8e85b30b6481c4a0f8b16162429480230eaa118458b92e89243031c401802129ae2d42474c2bf004622043d2864b0c9223a46c7892111df1d3c01e48e98b66328243ec7c90c7234e488089a912c203645944809874203d47dd4803900616cc0638023073a4ba2401c0c70b1603bc2c48afd0042428c35bd531163d19b69af8a2b1446289c51286db0f5218fc8b989908497092c35b43b58132372c3858d63141d0e5e1d18314818f30bc2fb85f5018e00f206cc3ad167224c2063c021018e200c06c88090bee17d43a8887d072e0f241ee83e11dde0ed42c7859311d24d7c56a8c3c876b32fc00682c10f4a0614a7490cf0cd90e5e43e80c70ea209a4010880301b24f8c40487110be2172c28394d70f5226444cb8999172a25fc5858941072e164c474935f11de1f6456a83b514fe299c52d89d11b6a18241fd8ed291d30afc3c2439790fa17c40118021018e200c06c87a9132217dca6b88090e2217d4294951f1c920e5ca99845d18650e5e15f839690fb031c3a880211006202438885f110fa03642108507249a23a243ec0c705121d44010880301b2202438885f10842141c43e81af11d121f606387511b36008440180d910121c442fb85f50be21084283887d07920f7499e800d11d20b2c58d89912aa63df258dd3e322b521f606387510042200c06c87110be21084283887d11d3366c20d87a918ee26444cb8485172a2c2c0ba866507560f644748907163612ae255893096371b9c5ca935f27c61ac4aa88b9a90fb031c144802110121484294856b1ee6328a06cc5b310fa1fa43f680d904ca1c2a56ad3e3128e2e543ec93bc818f17dc2fa803d018e16cc01184ba94032c3462a441ba6be4f8c3d48991172a1f6450b8a010562106a279cb0d10210ed64c88997172a2c2c3ec9348818f17dc2fa803d0bee17d4010802309e6031c161951f00fe0f8499e80ed00b200bc1da8a0f81323f3c93c40c7804213cc77385f70bea17c40118e49018e0af41dac3a3072d031e06385f7004239cc50783dd267a111c219800d18b20ed2507c02109e621f44038ee7018e17c472485292a660af418a87a5039e250e1e2800c92130f0473348d3890a11fc303485194f2285c7028a008dc318e453c44d78c0e299a20dd35f1b361ea44c888c314f229fc5338a5b0836140c26b86e082eb05d45384811880e0f1a279c0c7004213cc9458811267a016c2f8907d00460e8c1878e91066920460118009000e17d4294953300ae11cc24885230cee32f2370d35f27c61ea463b8991172a230c1d783d911d223b4370917f280a2c6c2ce886106d60dbc4f646e1986a4c845004677906219d2291cdbf0fdd13ce06385f7004213cc1e483dd1c724cf400685251cc2427c2198dcb19561fbc27ccd9b18ed13ce01080230a52428c08f8dcb0fde12ee1d18252891f1a8400d8454885300ac1f090a2818f17dc2fa80c70079106e53f8a710e262bb21cbc83124e90d9e58687a4869327ec4fe8e0b1401031e01180c7073e094e418880c818f094c1cf802117f61fbc94f837d06fe0f848d580c7202a001c16681af279e4ca217fc6950415094e1cf85f100421c1c6e582531dce0afc6f58ba920fa4ca2129c39f0bee17d401080c701b211cc94f90f30dc103661f084911dfa163a063c00907ba46ac77e8b188043008c5148349018e008406c8735204d036606380210b520d2488e88cf01b203cc0068e510692008406385a91552162423484f3119e036409e862b0ace4474a7f8eb482eb29b44fc9561141d03661a480210b5203640ba80c681b3008406385a9155212a2010c349018e036401180210e6a00941cb82ff00720f4c2da92810b62388478284f10f1a094c12e825b1592342c00642ff872e00841b380c70e6a0d240ba85b52502388417f83f59e0a00ec23784bb001a1b44458807f213250921cbc0c700421cd41a4839710250f4e88e85890b1611a40748e21259d0e5e1d28397018e00841b387a913222e5417f8aa90b2656da17fc02106ce03640118025007a031c39a834905fe204a0bad11d29fe05d217fcda7050253fc81985b50b62388417f43cb828e204a1cbc0c70692008454a8a2a86cf031c1a4842880430d24063885106ce00841cb8e5107a60f2c06383491ca20f4c011803d1062470a1e9c5b327ca19da1cbc3670046031c1a48021072e214420d803d07970d2406380231b1e0af47c98e4b295a003436280f30b210e5e2d9911d29fe308a010c36710a2031c1a48d1506ee00b415f8021074200f408ec74b08de2ccc08e436790a20d2406380d9102224241cb83d30aaa250c388874b007a123c3d48991132e2e545e3897f16160f2c1fa859306ce27c46948a0687eb44742c58419028a2d921b3c0c70e2203641a483d30aaa0fd41b385231d690fd65068a1309b2477c3b243cb824e28045338a3d14fe285c4e8831d190e1364a4583cb0c6e4ce477d866504d632041fa8868872f2044484834910a21fcc20d89430e2200f409384f90f5226444cb8b9511362b546288a39146627c45038f6d1a52234c2c9858b01c630346e98273072d314638887a9132e2c2c6288c611a82295a630c7a9132e25fc26c8f5498a3)) (q (ReplayFast.packedGroup 6 0x17d48a480210046148485184290a5215ac01490b10226163c239800b161208ec5148743145628941d194d51efa26445ca86df06f1015604e85e30042233c2b180a900aa220a054c0c7013a178c2d4911d02e90276063802102320f8405f844703120474161807f024a1ab4002848f096a0fd401c80f303be162c04e805d0a3202a422b82f900350fd601e8f270e960fd494044b5804204641f080bf023a031c22381250969123e11e870e824b001c2d993e50249111e05f802102320f8406380230bea17dc08e803d0e9a049425d423d84ca098c685412580fe00842d980991f9e4a2c0b48125155502fe22380bf023a031c011823d0d8a363a11ec023088e02fc20d80c6831300841f080c7031237cc3238745155248cc11e4447817e047400380c70b664f9479383b58e9a4e5a19fc01921b908f65e98b411f5e1a2205fc0c70bea17dc01e8023017e08f2094c5f50bee00f43a680210c8e2bac4c18057076a149205fc023145204747cc86350bea17dc01e83a30592008c2f880c702321d3422380210b664a2c2828269000e0f741e486a908421ea44c88997128e2f1c58581291d0a0cd4947830f036e024483e858f0d7e1fbc1b18a230cce281432e80bf13de068464389ba817f1ea44cc88851d0a264444d894713d619744f781a1056226ec05f89e48253008408c80c7023a17d42fb803d0e9a111c2f885b325163e6431a91bf07460b242828269007e0f841e486a90842141c0ec82032aa634040e480910b1e0c5c66586bf005e1fbc07d8363144628143d4899716162664442899111362f1c4a389eb0cba093c4f7819b0252451c0df88a715a220dc375826d14ad04a612782b105c6123c51380bf849e1bac38d8c8110c222d4434885902f6005c05f860502520cfa247c9cd00ea1bac75244478042191c575805717da0ed621984470d01077ea33941a82eb200c063411d8042031c08c83dd100504660638021004604641da92810b6216cc0c4817529ae077c00482c300fe149c2a8811d03f60be4247874b07e9123e27a841f091d0be603f957083f7170c93c411d8a0a047479a41df82ea031c01081fb03be40120fdc02102ea535c0638119076a06242d89281004613ac002867b09ea0be4228851b03f50be688b8d5e83f7245422a848f001a06b432782c104560be40fd819089d716cc063850509f105d63ef80c702320ed40ba84eb0d8b1d2c01e80f30b221b147cc46b58ad633020bac3b5018e046435a8023031216cc2c987df0e2205d41f6891510073e4c006417582ea1ea45418a6f296e18dc87f41759322265c5ca8b0b17ce05d23efc023076a16cc08c8d8e8d6b031c1da85b30d5b0474464467b807211bc8f144f9818e04743ef44eb818e16cc25ac02308371d346c743b58232031c88e83b52a3e40121dac50d0233008c08c84eb018d08f641891be840b00ac01489890e1e11c4ab9420387464c8a08cc5f70bea17c40638021004616cc51790150ad608f4a99847108d204641018f2115560262101c909239a123c7c9819d0f4a1b1435f87ef0fd2047c1c288072af200f20cec05700190466575874500ae003401e819d087a2802063c021018e16a42f18563119e2d742c4870702323654026803909c612fc31584590222059406688828233031c6818020818f008401180c7040a046427c8a7714fa28543e8820307920f8420d8d9b076a29bc36c8a830e26440472e8593128a12d42c444f98042080c06382050232106c1f083b5079213e220dc02107c20ed415e867b0f490ed671c85b30b161624a7583b48407046410280c70046080c6c782bd0f4a19ec20d9077248a16c48f183c5165519ee0118d8f18e21d3c324867b055a310c5b983148837081406386b4879729e453f8e6314e1080e08c8205018e16cc2c58203079616cca8f8b0d1abd04660118a2902320814063802308361ab46c79077248a54c48f146ad8836008408c83dd040a031c0118c711b1e1d3c01e82ad188651fc908441b8232081406385b30b1616246ca8d59007200a407c8cbf0232031c2d985892a6200841028e3917da111c219858b01c60f24011868729da0e3c0e68e850f5a508c4c889471136312c77986d711b61fbc1588f2c8233081401084210046141c35685930b664f8c9af811914ee29f44ff8a83142a4fa41b489a912c2106c53787131cc633ac251887c8837008c35685b3018e31c46c7874f007a0e9497441198d5a16cc2c98205018e008421085070232001440191cd0b0a23a42288551083523a625f83c10559200e08c9077040a031c01181190d5a16cc8f192451b1d046606381190b22117410286ad0b664d7c01185931b1e1c4461e93e3172a1b9c3ec8b9a8233008c35685b3018e31c440180f30231200e356858500422c343d2881112551ab6063850d867200821e5d245079512f6232800c86734ddc75a420590060afc06380231bb212f453b8a7d040a0f2419c8a830a1a1f242c9910086730ce401044bd90060afc6ec80c7004208141f084bd27c6143428f915f0d59143601083e107ba008c56a8588897b200c01080c7067316cc7738b50840b200c15f802129ae24843838a0f250216c44048205097a03dc19c4205857e0ddc3fa8229035600f413390d10d5a0aac102851b040e46ba25ec803057e283c94083770fea20240118921018e) (ReplayFast.packedGroup 6 0x1b6431c816882fb28e46d48bbc82d31ea44c8894702fa33fc0b489f082fb31e451c41698f5226445bc8cff19a23f9451841559f66292207dca3b14ee29f45328a4b19ee2b6c2ed40f98cee008c07c80fb100e04a63f683b70fd103e62f885f50ea2008c07c87a50c920fa207cc5f50be217dc3a881d501f103ee2fa85f10bee30c43a880230d4e072c07c80fb03961e9458686490fde36fc239858f01da0e1414f861281f71a9c0e5875101f60a44092c259047503ee353820725a503e63d18689082e0f04004858f2b82427c9d140238be2008c3a88154817f092c2558e5880470e7c2f8880d1062015c01180be80af2b9c2c18b188047008c1cf85f50be2015c00481af082e0a14343405780462c348ff4023873e094c2fb85f50be2008c618869e80470e7c27b80210be2172c011804d2542127c3638587001a4d141428056817f491c514407d94be290c519917914a1015e51482cd0f5226444c78947182a0c540488a25144e287478185db146101561ed8a4280470e7c40687e5004603dc42f402399c61a7a010c02100aa008c2f1881f2ba5008e02a80570e6a01f49c380570046008402a811d017e03e439a92810b6a388401e84e508de197a07cc057155202fc03e80550e6a0f4c01e40bf80fa0154639805680fb17dc2fa803d00ae015405f8057237e17dc03e80211dce05a401185f100ae141413485cb00aa047485f873522921d7c2108507100e394407c83c907ba0034161807f16fa04a42928635024a03ec0be80ed06c601740488a0b062e28a43d68991131e26644a38b95182a281451191d114561f2c3ee8941222a093c3798b4d143e270429e83fb19a50496710802f0542110a07cce510a0a17c401085292a3e32bca998c1f121101f602b805515de01f405fd2810b020d3a03ec057237e17dc010805500ae01f41ee818502d2452407c8387024a02fc0be8802817f008c010805500ae17dc03e83dd030a42fc39a8e21005e588c2219565001a14943d18053017d061694589af1ac20032092d0bf0f020a84b11802f001a26bc0b4817c80fb015402b807d250216041a78aee80fb17dc2fa803d00fa46fc02b407d8bee17d401e880700aa452407c83870bee008402b90bf0e6a049403e8e21005e588c113826729aa06ca0bec0ed119901f602b80f90a5254cc03e8471100504963c082a12c4608c40178731001903e62fb85f50952015a04ec00902f9015e04e80570046008402a811d030a4a0407c83dd0a3e077c15e8d5f03f63c24092873b2a621d04328925924522c1a092c05500424e5c409878d28fe139401e40f98446008404e94d7030a4a0402b802300aa04746af80f90e761d0c3a0803d074a203c3bc812503a2445a092c45108aa146cab8801a81f30af402a8021272e204c1d2803d01f241dc03f928503120c0c6a640f98b6a4dcc27294d72502478c07c800d11d204940d584550a36527400d4223830a4a0402b81df956601520c2c09d00ae008c0108055023a16242c581df1b2a00e41118e39045e32fc5c0909f057a357c0c282fa845f38e42c580211dce16246ca932520fa12fca988cab17aa4a14a7682bd06062592111c0570b121adc0efc09d00423b9c02b858b0b1201546a7907d03be1cec3a18741077a40cc15e8d5f062a0f140c5865083bf015c0ef8b24813b008c02a9149161e02741118055229200841e4802300ae04742c4858b1b2a038ca76838f145628a411787a91322251c3c38e5d13f508be0c48f7d10b62642111c09d00ae01540ef9531187e16220efc057163d05f60be803c83a315448d9409d813a164c01180552292264a0c4c1cd250906060a3817591d21642092c4e5030102a63a19396813b143402bc0230042015408e809d0bea17dc01e80570e863bbc054812507c24cf4879957501da00bc150823d088502a6011802100aa047404e85f50bee00f402b80a9024b015494082a100421d0c1d1907703aa1a1c148843104b21e3208ec68d004902a62fa85f7013a00f40108057267a016402d8023251602fa02bc0550bea17dc04e803d0e86008402b82c32a3e01fc940852703f60a8483b868d03aa02a4089405780aa17d42fb809d007a015c94082a1000e00243a1802100461ad483b82c9074602fc34692d303aa044c9e783350522149c6fe8b7a817f0e8c05f40a9886e1e3202bc09d0bea17dc01e852900a6015c1dc9076813b17dc2fa803d004202a41ee809d00aa1d0c006812500420f7400685f11dce0472054c0a915dd044e39d868d0d0d02a604e802129ae17c472480230bea172c02a91490226164c2c080a9004a0af46af83a3061e080c88b83170036115426681750f5a299454186071a264bfa0bac99113322e544a092ff09ad044e04e85290042535c2f88e49022654cc6af81191285044e1cf82bf061e0c54178828506b102762fb85f5007a008404e83dd00aa1d0c0068113024b4a04150822307464382089c09d00420f7400685f10226047672481198746073c16383148227027401083dd001a3bbc2b5957500aa1d0c2fa9149073e08bc0e783ea813b2bbc0108055013a16040548023004a17c4940914914520a842c9874318f60e8c06381c929aa39246fe822304b2080c106800d0f1a1e8c21d83c6818f0c9c00c829281532c3405440bf84064f7a054c811188a0744006409d80aa))) (q (q (ReplayFast.packedGroup 6 0xc5c98d8e84825f13ec3d4898f182a00fc7c4800d12320f2448a40fb8046141450240d18e9a205c3d040bd94521ea40b485f1143e008c4c78c150c8e1d342e5829507da3e3a02bca771506292c52c8a6514fa43e45ca80bc80973c0c03e8608804b176c51e40238bea00840118743004a00442ca881b0d160a2c1408bd10d0e3a4c21b8c4e804b17c450f80d10be2008402b86c90b9604bc0128a1d0f524d7c4c8898f13322ee40818c151282288c7818a2507f62de427d82690c7e230c510804b0b2e18246b68cd500fb04ac0598eb28097012c157809104d2285c15b83a3153a0c3c04a832313a10096010812f01a217c402b86c900fa008c0128743143a13ec07d8f7d0f5a0c5c0638d011fcd03ee4c8898f172a288c07d8a61142227ec81b8a7881f74d7c31f885101f6056e2cb95b4825f349c011411da75e281207dc9f71c0a283202bca290be2287c011805701a203ec3d4839f057e366c60341139a622b4a07dc02300fa17c406880250bee03ec7be87ad062e04bc0638d0081f700842e580230ebe287403e842104d226444c7899916f230544a082951e06288407d859720c2181c30488d3094a13740958aae81f7008c02b8a2a80fb17c450f80210b9617c4068807d0d92287427d87a9131e305450d8c6f144501f651485f1143e044c07d8021004609d42f880d10b9613ec3d48991131e2e5460a91ad00fa4994a1b4113873e03ec15f8021004609d40688a4b148e4ed452687a9095e264207dc5f101a200842e580fb0d9228740898a2b26be2c0c50f94150e4a34c42cb84fb07ee18fc6798ae88227008c06880250e8617d440b8e930502420207dca290042008c02b80d11b36172c2f8839f0e860b1483b80fb1efa26444c78b95182a46b4257842b1ae503ee16281c92531015e1cf80572535034601085f10046172c06880fb023a315c60f82c3143a28a40ea92d302260c5c1f687ad0207263c60a810281f7008c0688275004217c42e580fa824b1ea45cb896e81f7287409287a9131e305407d8a1e824b299451d8a8303ca0f544828a7681a3008c2fa80d1023a315c60f800902b604940ea83a305924a3a0c2c6391999049662b87430546072c0be8185041a10ec1d194d5024a1e320c2c7431bfa06d41488263100e1e2a0adc00900420e7c07b82cd2102056c56340d1804217c401185f70bea30c40688185143a0e8c8408a2919123df46348991131e13ec5ca896f0dc221420c2c39f058a075469a8649251d034634788fc8047289c5128023004200442f885f50bee06ec0b480b90ea2172c0688691140a3bc40ea83a30cea1a0c34388150f460fb49698315062e02440d98185124a251c4f78d3f13ad06ce4fa89dd131a296a0c2c4fb0a6d034606888150ce9034650d93e3140a176c57a89a92a7d02e619282bd25a5008e0c280d10046172c53780210be2296452584fb14fa29dc389863f1aaa0fb4364839f017a2e544a38ebf1476299436c926523a2196c54183c9032602e2068c5f1143e289451381850046172c0b484fb0f52263c60a85390122265c58582bd07460c540db88cb144502e61cf82bf0bea00841bd8ba900ae40ec05c82f50fde03bc04580d501a2424c2294185945217c450f802302d2172c3d4898f182a03ee78183a301220af4a864023804628a205ec92512a203ea011ca270be2287c05e80230042287427d85cb0f5226444cb898f161630547818091030a27ec85789ed13f24ee43e8863f036e230c1578396830b289427d8a230c7e381450240bd944a17c450f80230b9605a43d4898f182a265c585839f1e06024451180bd119505a60108a1c81f73c0c4658091017b06dc6bc4097a236066c3d48991128e1b6464a8fd919160cdc4c78c150dce2de414a8f0311a228847ce8abd1902025c45a89071e36087438b80be8047008c01085f10b9603ec05e8a7714fa27fc50a8a4b0fa20ac452c84fb0ea218e44378ae913ce0fb40be40bd81f6008c01085f10f52263c05e93b714ea27f450986391c0902f62e587a9131e30544c88751143a02f44fd89ed13ea48243e886391e06230c04882af077102f651287a9131e305405e869503961a1c1f68103852a287a05ec991128e263c31c911b1a7e479405e8e0481f728a451380210b9617c43d4839f0ea220344188023020628740b480fb144905f634a8b2681f700842e585f1143a16643d4898f182a26444a3839f0ea217dc2fa80fb0faa307c01f81af050a1a1c1f6817d052a4d820bec5090a6a077a07dd0a50d2a0e7c3a883c901f605f20b4c98f182a26444a38a5101f213ec34a81cb0a6a0fb434341038042172c2f887a9133225044c78c1513221b9c5bc839f0ea220344188057004617dc2fa94e1030a1f5460f803f035e43cc10a8611050a117431a868707da06cc0e886090c0e040c14a8a54820705a43cb85130a6a040c0efc9f5157a446a0e8ca6114a24de44fb41b3933225044c78c1513221b9c5218a41148e181c29a879702d106160118751073e203441885f1004253841e480fb0d2a05f61b387a5000e0024338928e82d31ae43b086ba81f71e8c16682cb001a101c27986890b0e1194142929f06b903e653089f71a7e277a011c0210be2008c07c92470d9103e601085f10b9603e42c980fb0f5253844c8898f1332251c60a894100aa181c761815502fa) (ReplayFast.packedGroup 6 0x8bc4818096845f2f9c52242238046015c0ed8206812f288404b8a26840f01b40118057007a02b45b283ed037e379c10387111b362db451142078cfe01b20dfc14b028e05d45b2416da6164bcc5b28dcd1f4a4c3207dc0ad171901b651481bf00da008c07d816d0e96415c40581e51061081650e8ebb14090796237874b004219ec5548591132a03b4710924883bf3d8ca6d86ee82db008c02b806d01f64c7c0b4c813206a203a07dc06d037e05a401081df143a287c3d489991282263c60a8997161626445bc89470046015c07d84a109f628840b68a2313de18dc7468fdf1f3a19ec554803f0b26339463688eb079e174431240fb8e9611bc409880b1b4e24ac01c81e501f62aa42c886d10fce504484c82fa83cb11bc3a5803922fa1b547cc8ae7213253a465c41df80da05a43a5802308de202c3238fa283a331e450d4169943e015c98f806d0046015c0ed87a902d2265c58581bf03be1c4400281e503a2107c101892b0e222a540108d41228e06dc18a80a10af249648e6838908a2286a101c057007907463d48997161613ec0e883ed17cd0796011805703b6288a0efc02300ae4e420edd31f1be5074688e8f37122906fe0368057004606fc1ce905707e200f20dfc06d00ae008c0df41af8e9606bc40541bf873a0b1482b8e1d0c0600f4573846901ea16320d7c46f154e58243f1822d0da1049631c8ab080db28a4036802102490696325896480db01b4515418590260e945a78aa680db28a402b802300da05b65138bef20c501b650f802100da288c5108a1d144a1ea44cb816d0db225ea08cc3a1102501b60118d57144e01b451440c5857a0612036c1190046355c0108057143e28845128a050fa2287427d863922361ea40c98991131e251c5bc88c3023a322c64a82b9018a0f3c4eb90910b32335402f806d1a9227020c2c0a107c504be15b8ee2818b0af45ea81cd293a461c1908c01018a428410441198046015c58f82c50e9e00f407a88091705043e32581c700e502f61ea891880af008402b80bd0021015e02b8a2881532c2c5f2405780460ed401180a900ad03ee35f8efe812f350c50d4057944e1ea4512803b006e008c04b80fb07464e5c5668fa523c636548e6845d0e2202f4002805704d200844c889970dce25fc5858a230c7e199c33283ed16ca151462180a5075215fc21084550036076450287d11cc61aec36e821b037e22ac45288e711760ff4252810e8227176c50d40fb80ae287a04bc0230152025c1cf802325d1025e1cf802300ae09a401b803b030a04640b48097163e0b143888acd051203ec8cd8315035e0dfc1be831724be00340b58a210f5a26444cb8b0b143e1e940528635144e0cd433381d9037e229c7a090e313dd025e01188811445015e1348023004214b404b80bd022629bc3648505073e02a45418a770f92292c532852d14fa015c5fa90f90db617342e889a9108e258448689311cc5044e01180a9025e02f401181130042025c1da87a913222e5444c86e709f64d7c6cd93e311860694a0287d92b8a1c94ac9871306762cc20d2c26914f20744533412f804602a401080bd012e29345218023083604ba089c113004602a2089c021012e02f428281a5066e14b41348d9b27c61ea44c88b79172a044c51081d12b461c9453c8a7507ae1f8466882df201e34320e8c7a913222e540b6926514fd044e0898a70834b025c0118505017a00845218a4d015204be52387c9148a29243d486db0e2626444cb8b950dce25fc5858d391c12398c3b3876504da166c2ce82490946217204bc0230232289c05e8169012e008c1da8a250a5a008436487a9132e2c2c1348a21025e288a04bc023017a04640b482690a0a06145148a27012e2884512816d8f52265c585812f8e26232c3d4899712fe26445bc894722361b6464a816d0ece076c1238299130a22f47ce889f0349025e3d4899116f2251c53589f9025e025a0ccc2bd243a065615e830d25260c520c2c2bf06f603ea097ca6b192a29ac52f89f90ba217347ec8f9d157504663a18b108207473499640fb85b21fd457340bda55e008e0118aee80970ac40c240238046012c0108011017a420c40a85950c8e1d3428285f70bea17c40ea8f8f0d061a443da84171f324b4c238960b040a56143b495c081a3191c3498c6a817b008400886470e9a17dc2fa85f105160a1c5a08ec70daa1a448f9407d8b2e26444c7899917722de460a89411ada335414a8f030c0e1824252807c812b2ad414a404b804217c4011850504d2172c05e86c9012a05a451187a9140a28ac3e58a210b2e287c4c8898f13322ee40818b79182a25046b683fb0096335204ac02301a2008c28285f1004202f436485f50b9605a407d87a30c9a193c88b87a9001a26444cb898f007e251c5bc884d161630541d18a21143e281451182951e0645e41fd83f90122286c1878203062e275c3508095023227ba04ac4fb1d1a3e7404a908e82330c8c2bc801b15e103ee0b480230a0a17c401080bd0d9209a42e587a91322263c5e38c150746357c07d8a21143e288c4f784fb052a3c0c1fd82b107da024408c81d1025e025454d8d8d153a31b467c81991dd502563d4898f182a3c0c048899116f23e7414a83fb22f213ec4cc8941132e21345e38269025602545e589c11222275c7748ad1088a215c0ca8f3883a3)) (q (ReplayFast.packedGroup 6 0x6fe375913c836707345a941af8882007a0ccc5c32561065634987bc831b191c3498c18831303248a28c5f12c906163b6847282ef3cf4227416d829a05a601085fc802b008400a412f881e297208cc1a9038a083a089c31d056a469a076c9471fb22e5431c8d811922417c4b840e39e42021c0158fcb1f9e1edc17b40e1810e0cc42b6927f01c1026e15f82f721a2021c131802e812f4624978405da01e0b8a02bc0210bde14fc44e4025804217bc206889c80473de45274021804a008c2f1881d0042135400840259452009401185e300ae470402e406d8dfa26943c5405d804a015c8df817680af008c40f8a27004a015c237805d0046025c25080211032207c2ff87f300da287c5028a1d0136288c3d48991131e2e5460a81df10e603b450d84e313020fb449181190529026e01d80230bc6026a04bc0230bc6490a02ec46f0e96008c2f18b3320121644b058ad680af008c40f8a27004a015c01185e3076a20644ac805d004228ac50f8a05143a288c01e87cb1c5e1ea43888991132e263c5ca8b0b03be09b404b879d025d025e0108a1d0f52264427d87cb0c6e230a02bc0230bc60ed402e907900ad01766f983a303b5015e01185e317862d942ab8621223a1062012ca2900ba008c2f18057004a025c405922301c6164c4248e5681c7130caae8022804b015c012817680bb015c01185e31299015e51280570046207c04b87c9144e038c02e8a2281c7008450e80230bc62a8c3d48991128e044a02bca25143e00840718a1d09f6212404b8023103e289c0108a1d140a1f4c9af81df00ae0ae415b883328520f3c57a8c8a82ab275c18f89c081c7038c51240eda2f2046485540e3943e025c3e480ed01c61284011881f004228745138a230db618fc38987a916da26441fc8b950dce34e47058e630e6e16842cf845f04863b0208cc1390bb903b6071874f0046178c58f40e38046207c01285e301c61d5c08c803c81c7009404b803d0fa6008c2f183a1123d025e51580230bc60632036c023103228aa012c0230bc600941d1880e80bb30f436d80230bc62e543738d392582398a028c2991182244a012ca2900a2008c40c881f006e178c1d19397246a0a347d2802523c6117433640258046207c5138023103e206402885e3074648d49cb8711051a466c18b82c5004a28945db806c804b008c2f18021149a29e453f8a710f5618fc4c88b6d128e0fb42a285570049014601080231032207c02e8051012e038c44789fe81c728ac9938a26812f008c2f19397051a0e8c01b803b0331014601185e3272e0a3414483a300ba206440f8037058a537414d919b062a0d840ca8363062e024407180ef071a08fc5148a2b143e008450e84fb0f5a405c4c8899b172a0d24511805107f228945ca87c90a66410c89782b31fe901b601185e31a72382c2c9836305b1017601185e3255d015e0928a24804701b40118021002201740f3809700ae026e32381db08de38a463e8c6480bb008403680110046017404d81bf02da4e1a04dc05d0046026c6ce40bf8d26335a04dc0bf100a026c04b806d1036017401081bb0022008c8e591cf007203b40aa8c4324220ab20aac691080e192460c926281db24ac98b840724c5026e05f880500da206c02e8039012e00840dd801100ae008c8e5809b0b26162c4aa80ed01e70f0420b409b8042025c38893e300da06ec9af8777013503b6383814501e603a44598dcd161a0e1c00683c7097a00bc0d98693154a306204dca4d1492055404d40bf80ba008c9c3405d804201b40dd801100ae02fc02e81af007902fe03680210022015c0118bd90079017604b806d0042004402b802310360174348803d0312472c8e78b0480bb00840368057017e201440d80970022008c8e5822500ba164c2c480ed156e48a202ec021143a0084036801100ae025c01191cb044a206c8e781bb017e20140b48cab01da2654934803d1256132c00684610b0a1724090909700ba0c2c04f8687144e1a4c50f8c2709f61f5c51240ed8e0e00840dd858b0b12504401e800d08c203b401781852ba20e1c0d9418580420044349818483670aac4b14169804201b40dd809726be206c0b4801100ae008c8e58225082e05d425f892b2822478c2c49259000e26549349097036601b40108011062219f47cc41b3862e0cac194908710c6309c3eb84fb036505a69d98a13142e35dc50340bf80da00840088057004623bc4094097804601b440a880f074a00840368011004620545ec820280db28a405f802300da05a490f8de7012e363c0f2802112ed06be01c81e0817f025c0b48023073a2c7c40787411061025e0b4806d00462c4c01080bf08de06bc6f483ed08121ea44cb8903012e287205fc16900462c4c01c8207017e33a422e87a91322289c3738a05144a288c3e89314817f008c1038d9b02d201b45898021094214b41ce8b1f101e1c4426184c70b122d942a28ae70fce02942bf829b1a6a1ea421082150452264432889470dce0ea45128a2714462db41fe88f511ae1b6405f420782d201b402b8bff082a1d3c5b285f906164caa0b4c057004600f41038223074a05a2111c057007a0e940368de70e22088c02b803d015a2d941f687a9132e2c2c117840512560c540db8f60845f008c02b806d040e088c6f38711152a00f40568b6507da00843d489971616) (ReplayFast.packedGroup 6 0x8ec2bb89571ffe12ac7f4931e88ef15646d28476845f3d3c31c8049142107ce27588210f7602745e084d70fda045438186f91d3607cc41084eb013a2f0426b87ed022a430c38186f9158a0044aef86150bc208bc2c7864908e507ce3f9857703e6163c2c584c108e617cc279c649157113ae410857a89bb4be4620803c895742042559062870f0ac41c344d7813a1c14573449594320ac450140a7814e003204ec09d10421fa43f581230f7a1eec24a802f04ba1e4c30f8c210ad210dc01081f312ea1a1204ec8210fd21fac09187bb092a00bc7e7825d0f261e2c716861f184215a487d8437004207cc69e92f90e7e2c34786809c892b2084091802d0b8a12543f881bb1b620e1226ac28d04fe1e2a265c693154911e610e88b911f211e225ec7a91096302a098c9f50b9e00845014081810204c203bc07706460bda03dc07b001912ae2f584aa897713240b444b58b9e02445aa44af8d261092255c5ed007912a620b92d717b902ae0e6868f1b9e4b0c0a591b525f22c3432586870156027c25492d7003a19cc0da820e895307343478687250e00f4151829305fe10ec4d5878c894b0c9c98843f18016192c75c42e98f821efc34b882c83ff0af41958ec923322fcc0ff41c198ea26445e38b7900de0c7437682e9123207043cf83f085d301bc18e908d0cae044c174810d1fc1050641187e8827f050409f8314893f1a5419487bd0f82123e2b7882c85c31c6c170876488af0e64818445180724e92227caa52585111e51c8a3d084628d2222d02906b511062da8010885708d467043918e5a0e443fd4429880e0f74228441f8c92104c2a285e70a920b642a2441b810e16fc29241b184c606c2207cc030ee910269868681249622721fcd30d0d120fe45e943fb8a9a151c206857e87f3053c6cf43f5887e1a1a074c0e90b1d0fc6086893287d7073434783d287d33a24a518a9a87c72e8c23785ef0b12045c3a386471c52242c7998aab0ed10f6e2058e6a87a7191c3b143b98f824ae473f43b786463b221aec57100320d721dac0850757159c20043a5864222846e08bfa87471f3c12343a1906e3d041d58514873f10343258649001a157487a439d80323b5c0528cf10286471a1cbc58912aa186442743898ff209ec3fe4387943e275c1bcc2cf143a068427d8ba526ad038e19282f680ff01fc07142438a42149424d875481c70dec3f68021013716cc047407f86f6208c41081bb057e16cc5fd86d701c60cbc0ed82f7013601fc37f849b048614842b4888881c7208c41081bb0b662fec36b82bf070e0de43db80e30ad225cc555824311110de62d98bfb06f60de451743878b662fec1bd90c706f3126c192809a84a3154c20686911ade39fc53141ffa34615841609199014a07fc0d7854a82131e543cc8b8b0cb64454172810904a223621b3cce71d6618221aec4ef0d3611621a4c4e91c8d0cee5b881fc863f00a4116926086070c0c3df40c9865e0322181c7c10d3220b217ccdfd11c6082216fca4f0b2e2a1a16cc543029a1dd2165c1d300a50b0619882bd1a223b240a08bda85571a4c15e8bd52602306214dd0fd17910a462b28882848f00845164189864a03266498a2b0312091c06482911eea157450e92ff134e252450d8a2507aa396a123c68b048d062637b823d0312288450f85cf145906261488a1d047a288437b8a2d0192324c51582cf0f8e062448b8b7912362dbc49e89a71ada0aaa0c4c189143e1a2c0648f7519260a4451587c70aba2e3c28b829b00be26cc5ca87dd06c60bdc16082c325fe4c3469e429ba346145c02f87fd071e0af44598dcf228a26c462f89e88313324c51586f7145a08f47ba829b14421f1c16589a116de2f7c1c782bd1166373c0c442cb8d160324148829b184a4bfc69e83ed1436287414a83d52352249214dc23d1442032437b8c93052228ac16789c1145a28743e3829b0c12055c6c289a7136a0aae6be87dd110e1bcc944429fa50e00f214dc93b16de24f45ca82bd0f8e1f745ef8363071e0bd46e79145116605fc02942918522453c49c801d1eea154c34587bd057a30640e692c30c8e1924108907d0ef61a1c4a7817485230a443248d5e852325cc144d5370019032619282bd01920a244b9836685130c94064914f1272007434586f7057a164c9778c1925860a4c0a58b0d27ee0e9a064c3250dee0af43458bfd0b2608f414480c918324b0c1298059161903260dd82bd064a2ff4ae880c9062222cc14881d5028e0e9a148c1bb057a0c942c98311116607546de858a851308f41928c9303761bdc15e868b17fa164c6c38253051209b42a085f31bc60c42144c593064a0af464981bb04eb361c2c5405392ca014c4f4426d857a0c947298dbd228a22cc0e98fd300123922129d2c30b16163c2a084c102d9091e69e841328b1090e15f8366847b1a2c4f0423b80423a3a117c617189d0576050815d0102035a112c69916ed088e7dd91c506b5078608d813d02cd076e2a992b50aa61a7434981db014a078451742158b26431a101c6d90ec9079e1658bf883b71a4ca1e869d0aa6079c86381db0c4e37020f3d43d0f6a079c15e82031b821f9caa74203a87a1ed415e8da1010e080c7e78207aa9e00ba101c49b0099079e2a9869d03cb3cec5f685b31d9507862a986af1675076e293931d00a6002459d95a10a91))))) (q (q (q (ReplayFast.packedGroup 6 0x156029833300221a4c0048021032a0ffc41640538022014c02a807f8d260ca46ef89c3003a015e497805718b5015602980110d26015400e8059865207344978c5b07e2015e12d81b480ab002402980550022008404780570ade2d2202bca2b12de26845128639143a287c27d811c80ab00440108009093e015402b800927c6014c00889ef143a270450d83d5143e01bc27d88350c6a016202ac057002201542ac85df17862b7c661405580124f8c0088021105a289c5168a2b1e3225bc4d389a9129225fc02a8a1b09b23c3c3b240778f46373a02cc6930592306202bc01100ae01dc005805900222c343498021011e262c5f08039006e1d6203bc00b161a1a4c9868a8c80b3015c0088b0d0d262a3420385770891015e0088b0d0d260084006810f038e2cbc3418759167a00dc02c840d00ad016601080110d26043c0e386830eb20a0c00e81831831015e0578dcc80a700443498021019243341978053161a01dc02c8c0300ae22742bb843f080e4814006405980a60164046859080b300440648693004203dc02c802b011601fa046c053002203243498cad00fe0164010801100a632b403f800b00ee2c3486680c90d2600248e58811081215da03fd4af0512003203bc32f002243343498cd7019218642b78621003a4814006858900b3008423280f680a70cbc00890cd0d26335c010808f00120b0c02986190c4209d2029c009004200440648693004b20b466b400980fe014c5738059004a0e0400481ad065e4e4c17e82c325cd002603f802500b200440048073864a0af44e189e90f4a19c4929400980b2006c03f8053004a16b404e80110042023c00482bd0f4a2c34ae88bfd04da494c65685770cfa040c2c8400980e601fc0128059002200840478325057a57444e189e9136232b40048451055901ce03f802500b200442f985ef007a0c940ea9253057a270c4f4402580a616b403f80110042023c0398693048e00941578c19065207343248b0d1b9e4b0c212845102da330a012c09d00fe0044039869300a616b402c85930956289450e89c113de3c3c31c877f00ee0e7c0128f7a80ef287c27d817880e7014c2d6820280b301fc008805315ce01641c082bd192e01dc0d584d680b3014c2d68059013a01fc010808f095607dc5128073144e1c543bf407394f608ec24a80be80a7027403f8021011e014c03988230ae630a4094407380a601fc0088021011e016419589c3011a027c00f8f990f4a11dc34981cd20420034265807307820e5a046c05300fe0044010808f013e1e9415e808c813f0cac01087a3161a027c18784f70621023603f80111386014c1958021011e3e6404687bd0f8207fc2c48c03072d07fe04e84c301ed023604e807f0022270c7cc800d0f4a014c02c81f7065600840478435153e02343d98128811b02340b6858b107e3a5a0fbc32b002200840478561095e029454781ff1836007c046866f1f3102fe54080231cd9016603f8f2b0021014e03f801103ee002405f8823077252bc0038021011e0c9427c805300b21a4c1298b7689f300844598b4b09ef48cc5f843b9817e208c0fb807f0022008404784f70b1e25542c4805b00b20ee427c8de319b6512a27cc577289611261949020877300843488b47089205a46de9153077113de05f8823004201fc04781f7001200442618b2b08e612fca25869309eb073434344c38922148a05fc09d00fe0044010808f025202fc3f487ed04ca2314a9995d083ef02740fb84c31b9636643f744eb8056372c04c44c383ee01fc0088021011e570426184d78d960032261c1f700fe0044010808f2b822c52224c0211ca61622144c32f151507de04e802100fe004414480f708ca003432581f70fde023c6df94af0f490a260fb807f00221a4c0a082030132119414441f7813a01fc0088021092203dc349870b1b9609943f688230f6a07dc101c07f00420616047944a81ef03dc4cf8acb030903de2618759165600dc5868ab8818328fc8cf8a728113047c13082f3070901fe03f8dc9104616cc04e8021144e28945168a211e1e022471c8bed1b4215a450f8a1b233a13644db897f0405022603f8dc9013a00845168f0f104628845128a270b6612ac8639015143e54cc8ce845d23c226ca03fc5b3013a01fc04d8823018203dc2248a2f202a15b40444449944a026c4118a21013a289c0108a2d0182287c2e783c9189903062d9807f0136208c2a990c71b42030499e808301ea059c0528448818316cc06040f78b66001c07b4089811242c49d14449865634d43e080df089232a2255c021059b28943e68a2c857727ec3e68a0281ef008407b82cd15fa3f6c72985fd2466186a04dc021013606ec64c87ed0ada4a7c15d8c8c88ef0ccc0ca4319938227bc18c89d6884b109404e83291bbe007410892e105023b7c1c3cfa500190a1e0e38b5282b728ac7268a1d02b62882079c647050e3e3c079875286f30c3c1868e49000e075a054c0a91251027604e868b104215ec00841f398ba16f47b38400813b208404e86f909ae430c95590b30f7a1eec18b84eb03e615748458575070e1fcca0b822f13de275c50f8a0505620de21c3d0b31042135c95587bd013a1eec0f985750aba13ac18b90c30df20084a0b8a0314f6286431c838683e713ac41087bb0f7a42cc26b92ab218607cc195882108ee) (q (ReplayFast.packedGroup 6 0xc407245bf8c6216fc51343ff8c8e0ffa312c7a913222de47ad8c2d20263f82310c3dd22b2149a30fce4b2a4d03fe7e782f505f60c5c02f80ff0f59185e4aa81690b11184e3d48b670ed5184631e860b856e21c2268c4d10e2e2bb2304cb791146383a138c2710fd103a6091811f01d211c4a4a4607aaae56bc187460595ae163c9b784c0844f1ce43678227269d123e0088691091d17c637985f12be507fe0dd81fe8c070eec516448fa2ea123c5fe45fd993200422fcd30706b117de413908a842b112410a81cd0bee15dc3d180cb19b506ae19581aa8bef24bc10a81cd0652316c3d1830d04b6414a24cc5531b42126429345f58c92192ca9345959e1e091a1f3c3d5242613ec2cf85a10bea269c4a4859507ce32022fac4fb03be3d8c43485951d6217649d645f1952e35f224fc49f2ba117b61628e4b1a6a3e4ca388ad70556163c7ed803d246635922f5c3d51cb115868b88e12886b10d41018413122901ce3e985590aa601142b0807f030a01cc0228189105a45d2260c5eb158e162c2c784c1007917ae07a8b008bd31f3438a90d68bc71a5462d45dd9ee6088a2ebc5cf048d010e03a80010085174634a8be08b9b1844905878c81c70af4071419d833a1e922e4c64729b1170e14794be8b7f1ba4a5a45998fe6384a2cac9491236196428a80631ff50eeead68a04842b1a4c5f04179928e2e5432c87d90792085208cc723053503862b6832b1d4e453c3e086e51036209c6cd8699003e038450d8119144628945108a2d0e46012414d8a0502f2287a08cc56d245a27dc4fc920f14060a6c0bc89f481930cb406440dd8032046427785711c4e116c1dd8d69299e03722c3c5e92365126624c90ea84f319a413c86648b0b0c8c7eb4583809a41aa2bdc06701b915e626284bf0b11156e2ad803c8aeb32aca1c830b0c921a2227ac68f09e9157e0ea91fb1f1d156e1cd82c28a974be45e9868682fb073494380eb0d1a373c961814b007a4be4140829302fa10ec3c64537864e029422792c3082624aa291c5d922610386042856d1d4e03844138ff28a371a3427287888a332fdc395902e8a1b46d418645098f522e5c89745058ab62a3a27cc72b16c513de66a85111eb63f8a26bc1370ff9132e4119088898720b475143ff8d2630640c683ff058e0af400e8056895f15945a442038c8e080a24fc2bd092b270c3d286492a4d001e0a58006890f15b48ac44778ad23a8a0c6c0eb0319115e2b98c28888f175c5d541998b8e06648604379910641ac2d495188667394c6de837886070ca418141ab8ada1f02097c56d03560ccc004812f0b6628bc5f69575155602241c2804d04ba084c00c8f3a884b2a2400844098e222f820e1c19b038632ca1fccaf70f5501c63cb879520be453202ec79900e201721f8c1cd01d60c521f3c6ed033e3c721e5c55d0d222ff21dcc7ad13222e542cf8b89090e35f21dbd5f52ba90e7e2e58543213a1fe21cec5d520aa18221cbc021282d0e46193855f0739070e3cb879b0f3e070a197c6490c964f3a129c7d304a50c069cc8c0485c318dc17042fd8e720f9a174c92b2a690b7ea578fd28207040c00a42c98f9e0e42161c0af18390ab6180800885570b1422b40f1857a0eda075d31712550036075800c815f03c4006405b80b6003201fc03f0019001e00380ae8513043c03fc2ab00fd0a0e00c8a9084eb1fe4ac0945a84db32c450d4253ab263aec50e422585be29a2101cf991005077663581dc83ff2dac7268a1683ef13ec5d641dd807a1d1c46341c78f361e5c3ec85090cb106be3d183110316435203ec98f00fa2dbc1c441ab810616d42924183810a35220bcc0a506560b145478179035e306a0c0c5c706fa2b8c6e087e8806700c4019872e82f30c3c06f80dd22d6020c0b3412f8ada00242d98bed01063d4a03cc07919c5043e19585611dae2a3c20a810f029e04bc3d181dc821f26c4087412f8ac22a3c20a8ed7029e077459b82c705920fe2087d30d0a863732068c14f16810236008808d004a0f8c068803c8207009435140f7a5021484292933d07c21d52064c0851fe503062b482e880ef009434c80530aca209c3e2805306660cbc03b40bf8aa60892012c02500a6002438380c90d3a0134010800920d620049f184ab017e030409790c70b261f644d389a91342254c4bf8b6f01ee29ec5408a73166a28fa07bd3e31a4a111ca8a8cb114da028e4b580a3196d03069f18d9b01823494223829b1a4629b2064c32900120084064882d0f7902fe010800910024f8c6cd80be818329ec0608a808193014c2b287c0817f00240108a870a0e12ac05f80c9271d02fe53f8a71284e29e477b8c4d136a26cc4db89530dce25fc17080be8193002453f8a7100422a1ca138a790a0e12ac2e594c112f20fb45f48d9312a2254c373897d017f0f2c3b284d901b1028e2e583ed12f1023e2a98302804b014c00480210d2611242b2808f0192009204fc7a31ad62c32047c05300b301542248569003a154c349805881174be434340578d260ca402b4077852241ac2d488a880ab15b4199902080a7004402983330c16014c19980110d2600840478055013e022c5f083a700ed027e349803b039648fc3438649095e105a02ac0530022008404780550e7e022c97c408d8ac2028c83a408b86661a4c01081cd014212942278dbd0301) (ReplayFast.packedGroup 6 0x420c2c2332461037e367920b0f1d025e0b080a101bd02362f38ade80a7014c03f882721b602340718507002206ec5a4868b1d5628142ac8317030a399484394b5134e252443580970bd627c204bc5070c61014e0108a2d0a0e025c01085070fa6014a046c7d30a0e0084029807f1856209c0108a2d011a0eea07ec0fd07cd0616323873307a634f40368f3d23ea2cb2071c07f0bee1f4c2838021091e27bc03f80210ade02340718021145a1f4c224954a81c728140328a2c80ff008403f40b981723a040c292290e9e038a0c2c325057a0a2445982cb2289038e91484150aea153203fc07f0a0e1f4c00881bb031228140298e12811b141c0dd407f8a0e00442838a2d00fe023404bc1bb077502363e98329105a065203fc28f00fe288451687d30a0e07fc2cb808d136a26cc48d8b951afa1f7436b836301c6325c02f85131c4606ec04b8202811b01fc28387d3051e0af41d88a2d03fe1fe45758f0e80ff141c00887d3055a01fc8b885950eed01fe28381850a0e01fc283808c80ff01fc00843418b2a5002156c55d09850a3e283801082830db4758409b9456208c04d8a2b099628140a088231436270414780091b92331c9108a1d06c627bc03782b107fe0c644eb82e316ea0d020a0c8230ae6115c04e85ad00120ab466381411b7e2aac0b18f44899728ac265828e896b3e247fd405380220ca4029819507d60ffc4164441858a17b40a68e4b08824a049488f931c4208b433a41b5865214b400384e1041e06d45a59145071e12d20f8c93510d207c2128c2511ade33f434886148cef439c3d245998b32281233ac6d115ae11bc338c2ab0079103e6b7840d0be6103a336ca7b216e2a022bdc31b126d032619394cf0621020600c832d01020322205c87f10d9051620584e508b104f609e814501bd116e00c832708b600bc8d783dd09c20714a67857a89c3083c12d821088b70f84270845a828739fc0b681690286037a06ec69b01b9197e38f8a9a80af270c02b4657807600dc0b442d997ae35bc5ac868d0e7a0b6230fce510c3d0b1e2b288271799001e16380068ca724aca1c90d48c4f24ac18a4617835252722c2c2bd0b09183ea9385248bfb1f8cac38aaa8baf192440845bf8b8a1c0c1f0860e860f24ac18394948a5721a474c450b8ad614aa1abc719132e263c4bf8b6f10721d9a178d0cf158d09960868b4c840356640ba8978829b08040a6835708e219344aa9281045a531413290008403053400580f5006e0b141cd861a830f39943ec40e981ea00dc7dd835b0c3603a41c6414d81ea0534a0d8ae107363eea0a6c18715c2053c0a68785040225520c3cae1007227240a7878512aa11cc01580f506c20b0c0c38e2501ea4cf4294814d029e142c17883128a1703d499e85210a5205340a7919701aa0c4a100c0f506b63eec234820101d200ba12ac255159224ac13085f9299211bca6944c980424daa1b3c93f06cd12ce17982f10425122631b8a4488cf0f5459f8659049e30221d8ca210bae287a129c2530fb1001e18880070619077634a864703b90da6324864b24350d9e1c48d6d06cd01f63e3807c86874be496c434180de2dfa147c0110aca208c2fe40f388a20e9c14780f285fb3e44a4a42eb857a0734977832117aa46d419782f6846b1e543334131826227da073c235045a02bc0738467005d0b9e2cf8e8a801b0034017429984b2090a122c7cd0ff908de042918b035a4b5210fc92b03cb0f7429041b99cca268a0adc64725f61a22099c839053103967ae81b917ca12cc1fe40758c8e401a034c02f0b762eea030c2d10f59013e0f28a2e8087172ca178eb4806300845168b950f96010c89780308087013c5ca87cb06d21f742c991850086226c5e382b10062040470883431ba60c5c18e838f02de270450e8c4700d2287a018cb95230a1f2c1b487dd0912010c127889b05622114329888d0061013e0268a288063230c018800102de01841a0403180862e548c2824f0f960da43ee848910ca22e4422888d11360ac4648946b009e0394018813302b501a6127889b172a1f2c648865328d6230c45c85030a02210a023c0d701b615c400f4043978e0ac41b482e7172a1f2c3ee810b1b160134021850b008e01a403a831d145101a65ca87cb06d21f748c2848910f6214c4224061868e0e4c0724043978e0ac41b482e7172a1f2c3ee810b230a1224461804300c23fec46a404385622e548c28e650d522f1c1b482e7172a1f2c1b487dd02164614244889b0562214c659884510ca223443d88b9008651ac5ca87cb225e0da43ee918511360ac42858069118603940999045181a189c122415b82f64112026c021009a28b2068cc0301a101361d8804d02b6209c2b28bc71372275c7548986809b28845ca91851cca1f2c1b487dd0b261b5c1d8815b178e0ac419b8231043e0b9c02f85291b421494026856907ca3cec17e94ff005600b430b925112aa1324899823705d5087e5ca91850dae1f2c1b487dd0b2608c442986a90912386444d82b10336219442288b9111a51ac7c9803f01ca00c41c9821f20890ec65ca9561144d056e00887f3178e2e545bc83690fa60ac4167833702b62874ab08a270d16209c1d887c5062e0b8c4c3806f13ae16fc4e043b18ade15642b98a1b143e0ec44e0463186d20ac41718b45059e261c77089da8c4f))) (q (q (ReplayFast.packedGroup 6 0x287402a82c700aa026c257807f13dd01560a68565009a01545da837880ab053408180550aca220c2d480771ee63dfca8381dc829b01340a6856506f1053604d87d3004228b40a689392a9505361928021009a180a081c09b0fa6008403f848281ef3e8410e40e193ae34fc51240b5804220b2026c2c503760084516804d1c9617b410185b30882552a026c1bb058a00240708325065602d42ee804d1f764a0499d404d801228ac16281bb0f4a03dc070832b064a02d42ee849905220ec4010804d095628b4077907d062a062c56b8649077e121c0eb85270b26288413f828d0f6e1ee48a88340816b03841928009145603dc195804d09560b140dd87a5004228b40a6838f073200f405a80ef1ee60a4424c83b1035e149424385290af21edc3dc8ad707920f948738cc9005a124c3f895770f8502d60048a2b0956008451682011fb6164c2d483b1016903de0dd856901ee00a4070832b064a040c8cb852702d606ac34b8bce82d70024515802101c206ec192832b0ad203dc0148103232e0a4425582c50f4a14942c981871352258429383c9031e062c9b4816b1cca08fc31a8a2d029a0cdc1b08785062a0d6483e854506c60974992848f07da4f2c01e871104d2304c2ea85d3153622dc10e86b31b2629aa0d5c0091456008407081bb064a0cac2b480f70052040c8cb8291095614942c9818713422dbc95c8a2d071e4c1c1828e7f0a8e0ec43fe410381c20c9419581bb0ad203dc014862125720b143d2814d0ca22b5c3488fbb07320c1401e94951fb6147c8d740e1801206ec01080e10ad21f0434b87070b060302070c04d058a06ec3d280e10aa62e4c5c88ca9218e149c6d7928103560f0c3379119098a194c0818e771bde465a0d5c1bb029a319c4bc8399249903860dd82c50f4a03842b2906b19521f02070c00914560ec425582c503761e940108a2d029a0384325864915ae06ac1c78399007a3f6c0d7c593016b02d40c341ab858a555c30d40e1809a002451582c503761e940a681af03f20e3c1ba818b0ca248dc0d580e1020507e60048a2b00420ec473284ab058a06ec3d28635145a4f9c16b894513420d8c32d8659030e064c1e48593192e14a498c8f73098101360048a2b004228b40dd814d058a4adc194875d009a0e3c0fc81ab0f822e4c00e856506164b0c9f389a1071a164c97f438d809a0e3c0dd92b7065207e45c987c10aca008451682c5029a1d740d5801d06164b0c9f389450f4a42540c58009145618d47ed80ef15ae0d342438e651a56461a185c30b20fa1384a1541f98d321a4c081404d83f20ca40048a2b058a06ec3d2814d0f4e25a4187861b15ae0f0c0128c67009a41f2091c1230719123e6cd8e6514c2297c0bc80a2890f1e941df8521090e14a2133c37d045a099a0f2cdc103c9099e1528266849f1e5c3ca90131d1a31e41ea8cd915e6093c78f81a11dd63b6c42b84d92c4911ee1bd8fcf0dfe0e5a183c64f22f50b0e1628d3515d6192c32482c328724bb418a40af814a0b1476b854d08264c2476483151b9a035418380af177d11b63cd86551231118e46983d888af1fbc1b181ee883f0ad441d40338baa00cc3fc41c187aa18dc3d484d919b227ac4c889970342068c0cd89030c1210bc0e08eeb265d105613b88de87ff0c5472594388083010441b43e7882a022a1ddcf9328710ee63d68991178e2e5483f81a11902044c7fd9340847b21a48338d5a83cb079411e433580ce549c19a439d83ca183a170c7ab1322251c7ef8997161625fc3738d3f0db242dc358876705c225ec361893081cf565c18a400d846608b4073803d08c611b4006424b8d66092c322847b095a21721b3c031283d0ce65cf860e85e70bcc29241df912e21a40ef43318c6e14641db40818ad602047734303a0be0992165d063162648a2156c7ad131e1f1c5d683b915750a6e2e5928106710a3e18591b485131d6c369423d8a4214941f0953a83ff2b8430240fd977203f41b341d1a9162b420d2c63717ca09e441e41958aae10343468cc90233107ca1c8548806b00d445f40fd933225044c78b6f073901360708010809302345118053143a01fc16787d3143601242b68553003a0ec450f83f7004228b43e380fd140a384c0268699124a26cc29e87fd196a2e740488329071e1c441498969061e24ac23888b081fb008403f8a21145a286c5118053143a01242a98a1f0762023407e8c6f0f36110408c8a2481fb288c49389b512d611045124049804203f403f8a23145a01245028a1b13ae02340298a1d144234d431a8441144a1c8c14d8a1f0146251cadd40a392a226cc05140fd811a01fc3e986991b060c0a046c92d048d01fe3e98021145a552c51180110bee008451680fd011a1c8c03f8a2481fb17dc03f8e64811b209c86d85f71436275c31b8d05128a2d0c6a08665143e0fb46dd407f8b5241ac14885ed2a31014e283823d00a6191c008405380fe014c0468331047a1e8c283801100ee038e32586491ad20692046c07f011a1564071823d051e141c0dd8a050c8e01dc0108a2d032a399431a87d303fe03f2046c07f01c608f41478507037628143238077004228b40ca8e650c6a1f4c0ff808d01fb03f44a481d081fb26d450d8a27143e27044eb889709f603f2046c6490c8e02345e185df188508f66af8052832b014c283807f047a) (ReplayFast.packedGroup 6 0x516c3ff40538f9e1ff2004c009140a56640298e2101de0aaa029c16b0012014c50240098042177cacc873900b21be402a8009050a1b4423480990392384a004d5990e72016437c8055046217cc2f78ae500124f541c34057a8720c52004d5990e7217cc2f780590df22b9402a80770c8e005401085df2b321ce402c86f900aa08c42f985ef15ca002404c8e1300ae4b34151820d031213c203bc6f90f4608c419b8739005a11a492480e70b1d016619b80092b321ce42f785df004205ac37e80770c9a11c41e381770daa1a2413e801500b20f740548e9280b305ac36b804f0bbe011419b805880ef3e4c495816b1c423e44a1c8077033a52520b5d5990e7217cc2f78ae50042177c0b587a30c9a191c00a8178831311341744179a87202a426a878b05020c520b5c0092b321ce43679297002a09f43c580210bbe02a2002c0050669053600284c8825f00141fd410f800a493a00ac0050029040e0028c2281f7001485440d1800a3be2065c005105103060028a64817f001441740b9800a29da05ac00514f902a6002882a81470014541409d800a28ea04dc0050af9023e002857e80ff001434f407b800a1a9a03ac0050d4101ce00286a480130024027405595ce160474140538be617bcacc87390df22b943118072809f00145144009800a14fc2a183ed2b321ce42ef85ef0be6014c0278075080a005400482a300aa1be457292cd0876015c0e4820c80af1be46fe927d250616043f74055800a00842ef95990be617bc1f685430a7e014c0278075080a002415180150e72015c02a80778c9e1e8c71086bf1f220bf4090858e80af013c20294728013172c01080091c2601dc36b8e2100f6536402b407b8f46193c360807b26a20bf203bc005002a008439c85cb15ca01dc3d1807b04662b5c1b0828100a901ee709804527a626f44f689d51d5a0c6c6dc898f036e337203bc0211c26011411395851fda06742c089bd13da2754a1f82fd0a4a3ab418d8637055e134c50440098e721be457286f9001201ce0d381fe809f013c2098202809f00142f7804f2b321ce42ef8021002a46c47f895850daa36cc13e882b0f21015e4de89ed23ca4cda029c0052b321ce42ef85ef0042014c3268471082610147f886d5002a09f44158e9280a7150c02b8e5100a501663d48991172a094c5154057800a566439c85ef1c42089c323804f002a015c1a786d1005e09f46ed4057800a566471082270c8e005439c85df004211a42c0802f01320a8402ac82b0f15014ea57807b05f9013e3239118809b14a477383e480931a6c19f400d8d9e00343664045804228ac3e38a2c808708cc1cc94d4804b34d4162801115ae5252008c2c503164c1c18a40098b32091a002c0050a0e004402180050a0e014c5158025086a0022012c043000a014c51580090c8e080c1f1841301f61dd2002ca1d008a00945118043000a01345028059021e0c640248a2b0b5627ba024c0430092043c02c801b04a2154c002804e808b00940248005009a29b4524805900420d52012c021004a0ca40218663011e0042021c0430022010c02a807700920014026807f065600840398693039a112410a8057019601141898679098e105c0688da7167901fe03b804300aa15dc224802480ef010c0108a1d00a628ac004818d00e501161948693089d010e0248a27009a0094024800500aa01dc010807f004a016495b8049000a01345028a2d008a1f3c2d98a1b008602e203fc02500b2288a03bc9ad004204bc4164073809a281402a80051c250126010804d140a001402a8e13013a28ac0298a1d009201660028058809302740088025008b001451592b7009227ba012c0550042026c002c07f015200140128045000a01cc05f8010808b001402280a9095601cc0108a2d00ee2e744da8953016a1a640518a1e816b02a4012800480ef01541d84005804201cc0548045016a28ac0028077145a015419282bd09560ec45ce89b32bce2892002c0b51456014c02a8a1d004220b400285531799001602a80b5004220b4039804d064a0af48ba8333000902d60548008808b02a40398055004201140048325018102a6039801101522ed405a40a980e602a408181db0729040e0398a2300e602a404e8199102a01345028a2d0f9e0af47258103029a02e450d414d813a289a081c5cb29fe4df480a40b98e3209d44da8f29143d02a601080a900e628b405a8db12a9502a60398055004220b419280a9011e01da054ca1f009a281451587cb004228b40398055076220b403f80b5015226d44a98699014700740518a2314360fdc30081b4815301cc3fe8a23143e286c1c783f71166451404881b7015214f205ac073072901fe2128073829a01fc50f80b500aa040c349801f058201cc24f80b880e7062402a8a2b105a01cc5e64103a346062402a832522ea2e4c05c882c816b0f2c515805300fe01545208477031202d2071c7a301c501fe081814d00fe28aa0a6d1710011040e0c4852d22e201540108a2d0146013400493e30b2a20b465a8477136e25fc1368a26811f01540ed808e81470154510409b809a512a03fc053143901de04e8a2b00a62874511809d00ee01fc5c8881b145a026c05183951449026e5158395009a28143e58e651b3605e203fc32500ef015402680770042483a03bc09d009228aa02ac09b00a6)) (q (ReplayFast.packedGroup 6 0x1f4c0228e1882ef1f4c02287dc82eb1f4c0228a9881cb000c072416b8fa60c020b3c397173905061b5814082b315ac22d41538f9e0fa20a3c82503e5028e61a80a280d3158c034414586120a3a064c92b0191037619180dc8287341ca07413d8d1a0512096c649260904ae16285f882231cf428d41058e7a0f6a07ec563069100ee193803a81d3171444840c78c960a1a055c47b008901de0248a23048e3c4431b8b6c80ab14842de954a809327bc18e89c100123a1418b800f0092286a007c0190ae2025c0074049862e3a144f7831d1382008451681cd00920284252814f028e4b0c1cd892b00aa289c1f5868f02ea113a02ac38f0f52263c5b790251b4e2892024c3171d0a00244f78021145a07340248a25059a015403b8a270f5226444c786e716de359c3fc838f0b9638dc189925908ba17a203bd2f90155015618b871101563c3a024c317063a270401d8421004207343d48991131e30540248a05058a38dc4ad92c302b600f46e18f1708222ccca674049943e073419b8031145603cc6e783131256024497d8f5107da16b4842911c801f073400c818a80133a1418b89ef063a28844e080091446003c51387a9131e2dbc60a803b0762091c01d8a1f039a467451280490122028497d912b0a7901260e692c306260b141c78053140900ee0528176806f006434a816a802b1ea467f84bd1322263c4cc859d0b362e545b789410de20e2482a86aa801f3a144f780091446073418e89c1062e0fac34780ab0a6e1cec97c8a1f076228b416684a5006e031c515400993de198c18e89c10f52263c5b7800f002a012401d8a1f014a01dc2a682c5140a0e8c0108009173a28b201dc0150076286c3d4898f182a265c5858f8300aa1cac123407793de0c744e08e8502f201da02ac01513de00ec50d87a9131e30545b7899716160c741fb8dc518de1e5c3cd8503004209e451684d71b19012600a800f13de00ec3d4898f16de2644331831d13823a1418b91b10092131420e911900aa0b144ad818924f5015650283a3006228ac02a8a2d102e3fa47404055973a1fe43888ff08093005400789ef144200ec50d87a9131e2dbc18e89c11d0a0c5c0248a2b059628b44b58a250df2015450283a300a638543fc838f02861c4450f86cd0f463b2202ac7a9131e2dbc4b58a250df2434ca388ae704aa099a024c01513de28843d4898f16de264418e87d3006201145028021145a03f44b58593144a33b4a38401593de00ec3d48997161626445ca8b790cc60c744e083170b960ec476c80a5143a15341f691b1159e00540228a2b22c256d416d82c50a260c443cd8d7a802b00ec33185cb13de0ec418e89c1014a3a142a691b107da003c3d4899716160b2c5168cb7144a1be400a858915ce16dc1528eb70f1a1c445f3400f93de288401d8a1b0f52265c481831d1382289c02480a5001e172c76c854d143a0fb46a1400f93de0c744e0803b1436289c02480a5144213643d489991282265c48186631d0a0c5c6058cf702a6164c02a83ed236210b40078cf101ae155429f8dff0b1901564f7803b1436288451387a9133225046058e8503b20c744cb897f120633dc08380e9025a01244c78b6f0cc627040bc8077058a008402a40e989b20564449889510b2004c267842f1d66234c38e81d0809328843d489991282263c60a89971616287c1d88dc51f063e54605871d0e3604ac759403b8cc6005474289ef063a27041c88317007606dc0e480e90122028401e83b10cc6012409e40e9807606dc4f78e85063a27041c883b1027a03a44f78e8509ca0c744e08391143e006418b803906ca15ac50e84fb07621ea44c8898f020a2de460a83a3052a28141f682c508aa0f2467285150b26017c06b81670222046c2604105862e00e41b2856b143a13ec4c8898f16f2305414a83ed08aa0f2467285150b26017c16980d710e2059c088863f020a2892074c03b1d0a072401e81b713de0c744e08391076203a409ec7a9132e2c2c1238a270cc63c4409e405580aa28b2074ce85007607144f7831d13820e4450f803714561ea44c8803101d20e6c50240e9945600c450282c501d1031e1c7839b06ce281201dc9ef063a270418b8e850076006410784e122c900ee01d80c70722198c04880a1007a01262728ab50762287c78180490ad6287201dc01909c208441c883b1143e4b8482987a9007624444c78091182a3c0c29e8a1d07da15ac531418b8d2a05ac149829e8313053c262803c82f33a140e480a52b3215320bbc1cd25860c4c3d1892b08264c1497e854c827b08d468b40379d0a0c5c18e89c1014200dc51181cd07d61a3c2278313028e053c0ba40378042198c18e89c1014214b41d88a21024e00dc7428317145a050c50d813d0ad6287427d86370f5226444c78df516de28140fe839b144a3abc0bb41438f520fdc4c78c151f023e1c395872d081504f634d80c7003205e45108391143e050c1d887a9131e266460a894100921334272860d007a054c050916b027a0542024c0190d36012422c803907da34b41b241798d36031c00c809709de389c412803d098e13143c486730c521be46294177858a1be46cb803d07360c3a0b5c1cd01d6178c27090531b9d02ae34784f517c20f0c3d180aa81cf153425c8c49083101de0528327062101663d1864b03aa192402b4055ab02) (ReplayFast.packedGroup 6 0xbea01cc04f00fe1fbc7b887b1131e2dbc4cb8b0b09d61fb415e807b0486429c29485fb2a66549c2c58491226600e42394243991e16242c78149232101ee3f78f7109d61fb413c807b0486429c29485fb2a4e16245908f171bd633241c78d251ace13b2121c7ef1ee213ac3f6800b0c860aec095835304b2162430c8242857711acaac42918a521484043854f05210a2e042828a855f0af430f8aac8553002c92a42a18dce3a746f54279857a0c8413c82f6851f0ce4017428387020e0c034427f88d254ca11ece4b26fa0bea03fc02100fd032615e81a904fd01fe064828f00fe0a0c074804f047a055214fd291250501fe02780c902aa0a3c2e2807f00560dec1d282938fda0a465e080be85070c5c02780c902aa0af403f828f0b8a0a0c14883e10a4200b4149838f053e0c4c9ae8eaf038a549c23285bf078e02fc154843d087e12cc3f6429f8056475ca99846102da162a14ec2bd1b9e4b0c2fa869502890a4e1d88a05187628b2148c5c50136001c19c42838506083e04d852481930a3c2e2807f057a0c5c0c180850b0a083c0d4852907be533ca4a81e101ae07d4064428b87c2142a107c183057a021418b95cc80ff0ed4148837b1ee216f4147804f00fe064c04485290792123424d93b1222a289431a88fe80ff0a3c015802d062e013c0aa8069003a0a447b882bd20ba007403f828b041e072485042919ee216f4147802b009e0af418b82f51ea64efa147c04f057a0c5c7e7858505ee0bd4043802f035a0552146c08717810a2e00e807f04250a1e3f68b1d06f654ca141c2f70a520f847e74007838a001a11ec5b3057a0c5c7da801d047a0dec7e782830a52185c79d83df2872162418881c92b310a0e15e80892a6609fc2329526847b0af43d2831705ee08f43f687ef010e0efc5e085210a9e02fa13fc1c512d20c44104814b05020e9a13cc0870b660dec45081bd0fda08f4017849107be17ec2c4427398762812136c5b3076a3b9c05f81032562126ca42406192922ee443a80610cb509a631b871b16c5099e12e8f730b1e162c24685fa84bb14942948619091a162212ac0fd0cb1094e385802f1b82149408f87ee84a33894a20424987ba175a0f7c5b31ffa3d4a055c5b30fe602fc3f687e906c6371c2e587fd0f3202ac43b8009047209c40f782ba848f1ae4359872708bd082e104820b0d36007211ed4af255a549a11ac0ef261e2bec56b42318c96352a113c7210cbd087656c86cc842b1b344ce8ad88423136410687a90c261c8463189910b3a166c5ca898504921f6a106c7a916ce32c2100cf972ab500d601a813281a31c643d48b6d1562345c4cb84fd09f613fc25885d5161603420ffc98f16de265c4bf89910dce251c28384210e2a1f346b38cdf027618e436c86590bd22cc488f83ad04e63b420fec0bf0fd907e619d87b083e716b42c441dd8c163b8a0edd4110b15075e27385e10c5d074607a95068397178431541bd8b5a2fea0ddc3c11f51001649580052a1d06d668495a11db103de13980f6835f2a6c46b87cd0c722c8c23e83b3196d06ae9778bd50d1e073422880ad0b86305c0969438834f19240719439025d0676777848d1e7654c42c58099088604546d1418d8c961924033417d8ad62eea0b1c64b29b1056630d86570b15051e69a82c30c96016432485ef0ab5018e0318fe081fb4d4c51340e38c96192415e8323299e4b0c07140d187fa23d447d8837037a211a045c68d057a0254188830d250e05140a58649065e00f416f82f7073205f4045870327e1025632581d30a19022e19083eb02fa499c017870d07060baa03bc1cb0115015634781cd07cd01262ab8d07245e00f200cd199051603c2000c9ef00120c744e08001209e287a000c0091d0a012451189ef063a270402a807701a214b407e8a1b0d3600641ae857109de43742018e67004228b40008147012a2872000c4a113820d7425f84c709de1a6c0a38a1d09f600020a3c57102b216a491540018bb227042b880770f52265c4c78b0b182a32dc29d8a2501220004141863502c639c207ec00913de034418e80491446015474289c100ee03f209cc567028d03f63af85ff0f52265c4c7890316162dbc60a8021145a03f43cb879b0a3209e411e85d909ae371207ecc6f1a760fcc09c80010f2a08f439689670cd500063348279107a00046c6407787da14141ae936d143d01564f7831d13820124511800900aa286c03b83ed07ee141450f405580aa01da04bc5a90b11015600489ef063a27042b880491446289c1f68505143e025c0c680fd004201520c6c7970a5e345c12340fd812e0f244f7831d13823a1400c800907da03f40c68a26831f0e8c5ab418d8092288c31b800913de27ac88a86d70dd20b445158ab10b7a0e8c3f7929f1409025e0248a230c6e289c00489ef063a270418b8e85012e012451183ed0a0a1ea44cb8b0b1322251c50f8a1d09f6062402283a3140a00845168f110cce06dc0c683c912320b7432e418d8ae2006422984e909c60be494f812a812f01245118e85001227bc18e89c107da14143d48991128e287c50e84fb0ae20c5c00c809705620b441698a0512320f242298baf223613a42718a2b144a4a7c01e82330255015602a8a2c8313287c50e84fb156104ce099829c80fb173c03e400d860e00320a2c30502890576191815c82f3)))) (q (q (q (ReplayFast.packedGroup 6 0x24acc85cb0b660e5c0d885410a7e1eb44c78b6f02ce1ff43fc838f0e22157a012cd350c9634d4161864907320e6ca1c92ea802328b4014805f007216cc03a85f32b320094008804e804b16cc0c08233017e0a7c37c84692541004616680390052017c2d980750bde004429285290a823cec11c8fc9017e2f0494e8024802300a402f85b300223b3c04181fd253e0f7c03381630369004601c80290b6601d42e580090f5a263c5b787fd071e56642f78f73267a163c2908541058a34d40a3932300220f1400240758396162c2c4855501f5017e02f807f1459017e2d9805f00ea00a401c91370df21fbc6df811f070a368c12b826103c214a42909533013611c406980d500ce193c56e87730426512a03fc04f0052017c2d981b1013601d401c80090f5a26444c7894716de01fc29483c91e764cf42c481490b9605a425d8167098a13d4709822f287e197203fc039005200242d981b10a3a020c5e0807f02ce27bc0c68d7508ad01fe2d981312b060ac422b405f8b6601d402f80798df21fbc94f807388d23eda035c23501ea4a4202fc04f145a00a403a807f178207f494f805f0a4a14a404d8f3b267a4a742498589069a0d4407a8ad7129e195c25d8cab00d62be4039878c80d70c9c4b4405f805201fc0fe83630072017c03580b1013a3cec99e858901ea172c32b803d094201e400487ad131e30545b78991178e0b345e28389245a2894171896b0f3e0ad452985230111027603580090f5a265c585898f0a424c6406a807927ce0e3c18981b7150a4e2c3fb91468113363429c406b813601aa03fc0ef267a14a42908083013501d62d98075005202fc2138039025101d601480bf145a060403f85b3007200a400487ad131e2dbc05f82390a5201d429080d5263228b4055838f174d01d62d9807480ff027405a80b9018205346a340758052026c05f85250a423cec11c9532805300840148139005201d441285bd0ac6067203ac02900ea3cec2e085bd0072163c0f5909b022a1c141c24075805216f429485bd03d6364484d4037864e00da014c04f007201fc01485bd0ac614841ee8401043e28b403a808300ce01a40668aeb1ea62aac327822b01120a240c840cd80fe16f42b18039005206c203ac877080200e47b985bd02fe162c57585cb186e09d2014c5bd0ac614841ee83e108024a7c3f7802903ca019c03c819904a6035c131825f09c617842c4862b0376033c0668459231a01d2014c52107ba0f840148f73033101fe03f85670b7a0eac2908f3b2a6616f403f85670a420b1479d83ab0396163c2f285e1007a0e6406b929f07be019c0e795a881af1fbc14c812a80ff01fc06b85bd007203a408f8dbf070a2aac12b87e903c214a42fd8faa823f047c08a85291e76163a074c5bd0b8e059479d81ef01d10596a9985890c32149203fc0d7007201fa07bc39b02a101fe0c085bd00fe03dc7a940d7807205fc0fc85bd007204a430c816501ad07e601c85bd03f201fc3f741f99b9616f401c807f058a07e4016849b0a523dcc8cb844483f30b14017825906be04ac7b982bb24a907d6239858883cb06040be85fd2541078679d90eb0da5072e79f8588833b13bc7808633023607aa0ccd29f15c2094c7de87ee80533dcc014811f06fa465c0f240299ea610ac01481e482ff16f429088a9080105962c480fb9ee63dda07bcfc901de3cec074c5fb0b15035e2c5933d0bf501fe2de929f04ce2c747e68e9f0b1d01ee07b8b308073008401c8fcf0b8a01ec999838106f601fc074807b0646060c03f80391f9e1714999828b010a0e0c1bd826d039614a4381819d267a16240f091d70cae36f406b831303ea007a074c199017e1bfc2e284690b12163c32b814925224b2203fc0391f9e01ec04280fa80f7008403d80391f9e059407483e10b8a0dec027807f0a5254cc23484652a4e54dc5168a251442287c0fc8a2282cb083c0b282bd00723f3c2e2838307020dec027807f0f5a265c4c78b0b16de08a45168a2502fe0e3c12195171446059c9dc85cb036e529c2c5417f84e618742e5817f1eee1622121c37b1f9e0e0415e82290f4a072c38185c502fe01642949599033a1622114c7a50e061714234864f1c961624a1c85f32b320a7ca31952e841f01ec01c8fcf06f6026c0e5c5c5036209fc292416580f600e47e780bf0b8a0a1c93892b080f700e41418f71009e01fc03d87b1132e2c2c01c8fcf0b8a0dec07d81cb2a661194a939537288d01ee01c8fcf0b8a0e0c1bd804f00fe153c15785210b0e0e5c1e4849302ca19b431585cb00f5072e7e785c506f611a4a9980fa8363072c292417f85da125207dc5c50a52097424d92b0807316cc01080fb004216cc0bf8ee7007105fe2d980390362083c02787ed0fde07f42928529017e1b5c3be876f07ba10cca5782fb03264cf47c8817f0d0e366c668420f8b7a158c29241b18b66021c0d881fd83fa2f043f741e785262fea0d8c0390b7a158c0d881cbaa66506429041b1807216f42b1839d010e01a411481e70256579427181ca807316cc010803901f71fbc37c8f53010e00ac0cc80bf057a0bec17b8321055206c201cc021007101ee5ad8f0f0ff100e615e87ed0fde00e433b829080731fbc3f685850072083c14680be80731fbc36b82bd009e01fc7b887b11322251c01c8a7b0c7203ec32d8193092a) (ReplayFast.packedGroup 6 0x1436b8dcb00ce0dec15f804b093a00bc0fd95370f4a017c3248d6880cf0cdc516807f00120cdc3d68009145a27bc5128a272762068c4c78b6f132e25fc4c886e70f9a019a03fc07f149101e61bd87ea80df28b478782cd07621fe2025c01706f6079a00bc04f002e581c516806f00961ea400b88250b5a263c5b781670b96371a025c017104a16b404185c11ee20e5c00280791d0a287451289ef140a012c50f4079839a1a3c2d688250fd201e427787710f0641ec34386490951020e2ef8dc680f718e45234079904a16b43f687e91782046c0eb862f0bca1372037c5c1002d016e2ab840d2a99014624083cc802f016c02880170aae177c041854708e20eea00bca2d002e013a02ec6470d2a0734075850c802f017443b805100b6001403c8a1d144e287c50284fb0f52265c4c78b0b16de30540fb86110ff6225c291838f10d2005c511863717ce2a7415c8188802f21540028a1d0f5226644429171000256b421081d9006e4bbc1f88017138201bc4f740798e220174028805b140a3c4432385d122e256b2038caab016200b404c405d80ba013a030ca9b10d22b440df83d723a1017619b80510bfe00143e98a1d144e287c27d87a91322265c4c7894716f22f1c5858b6f182a02ac0448061144600044f786371fbe4ce49e3807902120174038819b204613da03cc4fb0ff6148c20a406186f60afc2d681bd1ea61c04077809d158e0942028c05b000a018403c804f145a01441cb84210bfe28747878a25144e03f400089ef140a18e46678fb90f56576c85b819b094e263c23f83cf09b63b8c4874051872e10842ff8a1d1e1e289451380fd140a01ec4da89b3136e25245dc86e712fe325466287ab0bd22cc43b287670946086410b84db03c6014203dc4210bfe409444b82bd071e0e4c07880bd062e055418792df015a012203cca2d009e01840028a27144a1c541cb86390136062450287a9067a37944c84061945a016c03080790172289c0278a251b361f34692807a817b1f347dc90b7126a0f5c29540b9817203f4087804f1efa26444a380e113dd019e0e18066817310342ab80c70d2a046203cc1bd00c2372c03c8263118a020a03cc37b057e001403c40618172001407e806080f7288c00082e113dd018619b804f145a018452a8a571e2a27d43e6807a80c3289c50e82cd144a27bc27d8125276218e415981a300c2257c4be89b500cd01be0378f8a80ff01fc5234079a07601e417a40b9809e28b478782cd144a289c04d87a9071e0a844c8409b9e1e289461b8d6680b7016c02740898c8e16b406080b90bca178418f80b1007a0dfc0778233158e1b542388ae080b728b40448a1b000a287451387a9131e2dbc2ff87d3019a026c0678a05072602f43fc80d3143e28141c987a9131e2dbc44b8997161617fc607805b04d2288a069c7a9131e2dbc44b83d5132e25fc4c88b7909f63c8c672815316d221a446e85a5037e3d2205ec393144e001450e87a9131e1f4c2ff80cd1e221fdc11380d30083305427d83ef1e0602f43088040819f026c1c787d30bfe001450e8a27019a1ea44c78b6f132e2c2c1628e1d01561fe42e580d5019d02ae38880ab1e2103566a080c11445033e0678a1e81371f4c2ff8005143a289c06687a9131e2dbc04d87fb1e22034e02d8a1e819b1ea44c88b79128e033204dc005143a0f5451387a9131e30545b7899111362de44a386a90bfe1f4c27d8f23017a2da406687fb0ffa148c7888721044e172c43488b7018206fc04d8a04819f16b42ef80832576162a02dc5df0b5a020c2c58f9315d611c402d40b98e921d1caeb80b8819b01c43cb879507aa2bcc63c8b690b4a1bb445740c18b5a191c05c831f013902e63a48747007a03d42c684690d7a4a8205ad2ef17aa052c07940ab8c8e02aa058caab043902ae18f82c5013a17942f0803d04660e64384409d8b5a07cc2348471253e00bc57f80ef085502260448a2481373c7463c817b0f3a169c7a54089800a289c02787a91322251c50d85db1439020e2ef81f280ff1f3470089f30c7201ee00087ab199e26444cb898f0346066c373897f16de019a03cc32300bd019e66f90250e2a447c09d807a80bf057c656864280730acc20f400580420012014c2a31d2500460cd9114800b28b4027805f10ee01fc0088067007200a4004805f16b656642e585b31a9e0f742a8852503621ff41c782e9043e01e47c985432646001203fc01100ce16cc2a885250072162c76b8f7280cf017c43b8039005200243d68991178e017c4c78b6f0b660ec44f78011182a019c3fe8079144609d431b86f90fde0d8c5fb8a05143e0ac4744818f1b161904281819b106d01e6575892b00eb11c41244067805200e41cb83b10ffa1fe40b3838f0e22281450f8f0f1c2613d469783f080bf28b40278011005200e42d9806700f2017c2a88d4f1152149202fc0290022019c01c800900be1eb41628075071e4e7a03cc56b02fa149494f808303f901d603385b3007201d494f837f07c205f42948f73232e056203ac5b303fa03bc1ad40678b66060403c80be80bf16cc01c85cb0b1603bc0fe837d253e0f8414d4011945a013c01c80290012017c00887ad131e2dbc2d9807500ce172cacc8a05074609cc7098bc5071e07243888ccb00fe09d437c87ef023e0e1203fc647025a51ca033c0390052)) (q (ReplayFast.packedGroup 6 0x11b4172409d8b3e17c204dc0450e5a2b0204cc045128e2de45ca81c31186214c89782b51fc2458c28a4013808a1ea44cb8b0b131e2dbc8b4851913222e54429890307ee0224280850317ca1e7c04883b710d2356c76a808f10aa0c740094091808a176461c81371b89004628085030021023e0228371111631fa008c027190223c441983d90021022602287a9132e2c2c4c78b6f22d214644c88b9510a630545e38ab11966148c15a8a9d076e14ec0d28d8d03420c6c838406b81de388403540838bbe155c277807f920218aa038c7af1322070c02287a913222e5442989470a1257cc6408ee515620ad47f08c9b2229018e02287ad131e30545b785230559018639986471cd6101c101400f864e003a02bc0051455011600280448097174c3938bc4805b566401640418f56263c5b789910dce277c4f187cd0e2a17a485b86d9201a083406c402d9c620ef42c5402b8d2a191c207402595c2101c641401799be329c2f4400994ea18e41fc40058042013c012804b002e00140488a1d145a288450287cf0136288c3d4898f16de3854164802b001227bc15880888057001400b804b004a0244502809b144618dc3d48997161628b43e7898f16de14644cc89411322288450e86f90ebe0af40158317005a0e3c02b87f900821c4450f930f00fe448c0aa4057871e1fdc9ba402d80560c5c15e80252442005c0258091140a026c51187a9132e2c2c51687cf0df230e42e583b100c201fc2dc85b70fce081c0aa402b857a012c0128091140a28b400b8a21000a026c51187a9131e2dbc70a82c90c6e265c58587cf0a3221b447b8a9b133225044c88b79143a1be43af802d071e015c3fc80410e22287c987807f1ca22704a1c8157061e0c5419081b713ae2f9404183ed1e821534031802a80af0e3c15e83b10fee0272016c2bd000a005c02580250122281404d8a230c6e1ea44cb8b0b145a1f3c4c78b6f0a32288470a8a1d0df21fec61c87110b960ec4987806100fe164c2dc85b71ca200bca1c803f0a9a151c07383ed011e36e4a5e81b70f1a2e1412d89d711ca03fa015c6f9013211a4016809100564b24142928280570264234802d00560af498780712592193c02b8656813b4ce40db8e5107fd0186030809881370fac2b040918df201ac04885b700e5024615582c5253e0d6c1af839b045a00f4017846f0b723f22044c6370f5a263c5b78991231e070c80e8ab0810703940cb8cd880c7164c2dc85b70a22144c017823f00c500960278025145901fe04180192b31019e27f84fd132e2c2c4c88947190242444798ee5167e039202cc6390dc6019a012c02501861ea45128639059a005c5108005143a0094025875f1322263c4cc8b6f128209143fc8389071e1c9c0208a1f00b201fc004809c80832dbc1c48c1516f213ec2918f47052a230c7468a9b11be0ae415b80411b1a0e840f880b30c19016601287cd048a1fe41c78711012256640ea8059025a0e7c313407f857a01fc3d280592b31019e0cf865a804b001403385d30baa00946cd8a1d059a289451187230f522db44c88997131e1b9c5858b6f2772187413b89cf11be06bc19e821b1e25020e8cc80a5036e3b342a640258106019c2e985cb002e001450e82cd144a18e404480090f5a26444c786e716de026c6b380250122047474484fd1821026e50e80090f5a263c4c88bc713de289431c85d50ba6172c3948a9b004a024408e8fbf05623d0401d819b26ad02460128a048113005c002807e8107005c1d8407faa6e0af40d387a480c316dc4a5404b809e01fc0258017017e28b400287d3143a28845138f1114461ea44c88997131e48844a38bc716162dbc00489ef17c601845e295810ffe1e5c084827721c6066c0d0904080c307043d48991128e3f7c4cb8b0b17c6263c5b7897f178e2de431b85d30baa020c3cb87cf0212404c0cd80610c4a09acab640838baa174c3fd80d104ee0ac446f407f80ce012c32386a9002e02fc51680050fa628743d48991132e263c4a38b79178e240c5b7807f244200244f7808901061fe43e7824f0212286c0d081b313ad020e00b8a2d000a019c50e8a2700fe1f4c02586a9017e488400489ef0112191c2e585d30122281404180af0e921d1c83c812e81231ea44c78b6f112e0272044c7a9131e30545b78997120626445e38b79128e0ec450f87f90ffe3d1c3e7824f02120e3c0488a1b03420fc44eb407f80ce005c0028a270096191c05f8a2d0e221c7c390809b00fe0024044809d93de28743d4898f16de26445e387cf1c2a3efc1588ef5038600ec78381a326ad026e5138017145a1c8438f871100ce001450e87a9133225044c78c1516de265c4268991178e2de44a3804b017e1f4c1d88a1f09f60a5485a83ed1ea206dc0e689d724420024ad689ef1f3a068408481e90a460a5c55d4089940a020e18f80b10b7209c203fc04b002e02fc9104079a61e080a033c0171441012e02787a90096366c00b8a2d1a4a00144c88997131e251c3738b0b16de28741668a25144e03f4511825500ce57b459890d727620d5c333833702e6090423c405f8dce251c02f8c8a8097001400b804b145a2874033c39714423c3c5128a27140a13443d48991131e1b9c5b78b311c2a225c6b3833d04362a6c7a0812480bf24c42f4404b802e02fc002804b00f203f4033404b802e) (ReplayFast.packedGroup 6 0x57fa024c0010f5626445bc86370642012450d80ad07aa33642c985170326460403c40498aae1a6c2778587259a0122063c7ab1322251c31b8b950026263c05c801123a20db413283cf1902071c06340d980ae03543d58a23145a26445ca82050dea263c5b78997161628140668a2081af00040d681a90b760a3a06ac0d101a7153c2d485250bbe161c0ed40d180ae288c5028a2d14421ea44c88997131e2e545858b6f0b460332006c2cf0003013c000800c819f0744aad803c80a717641c98052819b2e547b48e1500c5032e155803d0bca058405080f6815b177caad8589236211c42a680ad176650e2025c1d100d6556c3384045808a012a063c04503b9030e02282468183011461c40bf808a092a05ec0450c2102e60228d1881670114afb4005800a22b2058c0450a3102a6022852281470014935409b808a4582048c0050449023e02281f681130014aa54079808a31fa03bc045071101d600280a280e300143924065808a395202fc00505dd0156022946a80870114a024041800a32d201fc00527e100e6022906e806b01144d14033808a230a018c005019500b600280a8805701141a24029808a0d1a012c0050715005602287d8802301143ed400d8042001400684df001a288c00a8071145a27bc0028a2b008a1eac4c78b6f132e2c2c31b8519133225044c88b95128e1d7c28380132bea00a40319055004a00442ea860d143e02440f640258052141c01240298f5626445ca8179144100965108045000a1eac4c88b950c6e251c00995f510ca22e44308879131e2dbc4cb8b0b00c63204018809b178e17545e287fd12d628945028711071e088467682c5005200944eb806b00860d6c7dd8123005900a602280050062281416288c3007201ac1d482231c3d00963cf857b004a3c92013c5b10df601ca012c1a110ce2d8408983af1065004631b801114a1005601080050bfe0034038850700ae00542418025004e24b45404027808a18dc3d58991172a214c4a386e902ea0c0c3ed40118022023c3cf80888023011421187ab132257d45ca8853002100964968a72802b015c0388a2d008a1eac4c78b6f132217fc28385a913de00c40768a05144a0744035858b0b1e172c2f084710ffa00f457081848027011437a87db049a196a008c63700260044044400d804228b4022807113de003402b8015005200940ec86e902ea1eac4c88997131e251c5ca897f16de30540138a210422286a013c0450dd21f6c1b886f10c8e076428386950056009c5af8865117e04cc2048766804f011437480ab1f6229443cd8f550ed6111c291872100690096283804502ea1eac012859b1322263c2ce8b9516de1bc48068027121a017c5124029800a011401486470bfe00540ec8057001a1d7c4f780710a0e1ba40ba87ab1322265c4c78947172a25fc5b786f10fb602ac1b882651f6211d42428f550ed6198438887210e3e04cc0c98989117611c423788691ff6049c01f94f32b6100a62ff805713de01c428380258f5626440768a24802b0114014802513de003402b87ab13222e5437889470ebe019403885070dd205d405c87db04ca0dc44308ad111da00cc05e8211041a0ee411385d5002900ce3d58991128e2e5405c80710a0e108403a8dd10b924792014c005008a00944f7800d00ae1eac4c88b950de2251c3af80710a0e4f8c07c818702f2166c43088ed008a1eac4c78b6f201a26445ca81790de226644a08997109a251c02081a104de374455d84d90baa57ea012c05700e200344f785070bfe1ba405f400d945a289c002803313de015c03c80a9018e0fac038800d0a0e009434781cd01864be402a8029007900960228e65016202cc68c400d808a141c21080770f5a26440188a050162191c3998025001a1b5c71089a30b6a3f2407783632901003603a87330c8e044410a800d060e16d42c5953902da5252058c0450f5a26445ca8853133225044c78c15128e39940c389a3143e28940588e5880f301c406380c10b52074497c80788183030403840c7ab620fac02281b880ff16a403f40c3858a03d405685f3073604fc0a840798a1e01e2060c3eb0d1e158c27784290b52074497c823115ae2faa03cc68f20f613d411886491e2e504a019ca27000a011403889ef0cc6141c03c80a900ae01b43d580bf1a3226444cb898f1332268c2cd859d128e2f1c4268b6f12820dbc4eb8c81034256ec137900312da3fec01981130d5502ce50f8a210b3602ca036c6d71cca191c39986cf0d9a01b43469215193a037a036c6cf00da1e2c13e82a680f317fc4f780710a0e015c03c80bf808a1eac68c8991128e2e5442987db13ae406413240af8c8e1ccc05786ce80ef1a3c16c8d6f081a2d641b480772b3102f64ec8dd0817301145af901913bd02ce02287ad13222e543ed8d7d021a214c4c78c1516de2f1c4a38265190221842e783ef007202cc32d84b505c902ce022895d17be09ec0cd88410a4642ea058c10d090a099443085cf11da327c23140af89de1a342e640ab821a196c82f824d169901e636b8e650e6601e2038c04f00e2287204cc00509bd01c64f78057000201c2031c0450661014602287ad132e25fc4c88b79131e13ec0fb80511d2a018a038c7ad13222de45e38b9520fe0264055804500e102663d689910f3a1e7c04c40ab8f3618f431d82e71586))) (q (q (ReplayFast.packedGroup 6 0x9c2d88529267a0f7c56b400f800200140358bb1071e0e6c060803d0b962e82004c0010f5226445ca800506c6433c04d816b0df6164c039400580420012003c00100164504668400580120c5c002800702aa28b402b800f144e287400d8a05003a000415e8018803b287c27d87a91322263c5ca8b6f182a023c05481de801f0134003c001000e002400f8005062e02640e692ef17aa11442e1814b074e0a04014801d001e0824012923b0326056c03a402980020024002809925de2f540a583a70502073418b805d277e0bfa003c0010012007c18b82bd145a001404c81cd25de2f54037838f08a2170c0a5800f000e48dca9384170182527417b815b0b9600fc05181f4803f0004002801b01c600ec01b81cd25de2f5422885c30d1250b400f8057004b1ea44c880290089007e00081830b0a028c98c401b800a0262005c7a9172e0042002c00100120c5c012801b0072002c0aa802b00ae038c51682bd000a007c3d48991008a1ccc01a860701e60584050815d0622011c71081d3261e35a201ac5e108de00d2002c00101c60af418b868d09de15c40828343012a181c0b080a1029e0e3c06d862b1ad2164c20386811a7a1c4400284968017000400d8009062e009401c8057143e28b40aa82bd00fa02142c2818312ca00fc051800b03a6022c1f281028073000415e868f00c207349778bd508a246d40a5854b01c648e200dc001057a009400483170072055400ccec9003211446de80a51732006a01cc1ab0001009600480d1004a0554516904f143e00ac02b8a230f5226444c78b6f00722e545bc8a05143a168c16480532bea02cc55d402ba91e0002012c057004a00ac5118a2d0f5226444cb898f16162dbc5bc8b95140a287c50e85a300a602cc031402b81a228b40128a2303b21ea44cb8b0b0056286c00687a9131e2dbc4cb8b0b1322226c5ca8b79128e281450e8637167e0f442d1808309f2018c2338eb1000605bc0608135157d00ae0338557144a56fcaa6402581a228b4511800100120c5c01282bd046e16a40348a1b00021ea44c78b6f132e240c4c885ff0ebe002418b8a05143e270416480532bce00e41fb8d5b144a02dc01585cb1b8901a600082bd046e158c1ce841b038a06a403482a50415009600082bd046e153c2c3841b01ae0bd401282a5041607140e4814280fb1ea4510807d14390136000800902aa16140c180a3007e021415e831712ca002c0264065891202aa01ac5910b12045c738400f80020c840e68bd5007604b400e80c92871002602b8021001e002401a8b87008b39944a38a25143617ac50e4035801e399400480450f5a00d44c88a25128e2e5497f80010b26141c31c8e5901560f242ff8102808b034c0078e6501721eac4c88b9500220434512898f16de28141b58a2d14422d7c02240498046397a022c0451c2a0124640405186c6025a014c0b50001006e00080f12332074c5e98d692935003e03b802880130084004800f00ca006a007c0090052019403f8081001e28b43d58991172a02e4008810d040a17fc2108a0506d6275c50f805114390206374800f801e289a03fc00106420172032c009001e00a402d87ab13222e5403282050dd2017a037c001057a0c8434a829d1b9e52745ea81cd00ba0bac2288b3d0296062c05183f505e5002600780290f5626444c78b9516de01942c980771cca28b4512807f00de158c29083c9216e002203fc02900ee353c0ff83c9001101de8b880008083164c05c400f8042003a00dce650f5a26445128b9500ee0052007c0290082003c3d68991172a065400d8e6525fe289403bca2d006a04343d68991131e2dbc3738a0506d6287c50e805309f60ab403b8729043202fa00dc0010d1a0f4c0e98647068634f420380a700c20af42f29563015e162ca4a81211c41003e0308563001e006c09e856309de1a342d4807f0112179460b406180020734190808a801f000415e868d001e02b2020c021005a00a402087ad13222e5410286d712de1a34323873307d647fc3c589a5054d010601680290d1a1d7c21080930f5a26444c78999172a2dbc4a0808100c202c497f8e65002228940868a0506d628b451083b10082166c03b872719a502c6000868d0c8e1ccc1f583d31a7a47fc0e9840725ee549c21b84310a4d020600082bd010202b60428323012a259204bc2eb0001018601480930f5a263c5b78991172a274c4df89c7138a014c2d18b5f1ed201844ae8c812036272a049d30305b100a6010802880f3004c1b94055abca18ba024c141203638f2019cd5f000100a60148056805700042d4809708e211a49be9254805328b451180490c6e1eac4c88997131e251c5ca8b0b16de004c0148a05143e014c0318083143900a600087ab131e2dbc31b8997161602c48b48991128e2e540098999110a57d444d8049140a033406386df143e014c54d8063116e0db403c8593021604040838a212b4e270405d809300561e7c2988055005205cc5f2402b982a226c31b8033017a47f454e802b0cca1fdc29a40898002158c1ce40838b420db40bb40498092015a033d04f01be020c2d78e20809328b451180d90bfe03543d589912bea28140638e65011228742ff87ab132257d406386d7128e18dc5ca80130a5a012406f80ad0b2601e44eb8a1b06da019c89340df8aae161caa68bc32522) (ReplayFast.packedGroup 5 0x34d401b85b10051000e03b800680030004732801500161ea44c88b9525fe04344a38005066e002400185ff004a167c00d40038002399400a800b0f5226445ca92ff021a251c3738005066e01c4001863900b2004a001c10d1cca01c4048910d0c72093482f8c81001a241c001816f0185006e4eb801b144900560008e65001e00240aa80b90b26001c00280118066270c01c864915ae4cea004c0070d1e000473280510015000600f800700021ea44c88b95000a191c399899d002200b403680150012024200fc3eb000d000600280230001006e02c8034800f00840034013a0be00d2003c01b000e003c0aa87af1322251c5ca8d9b1cca001419b80b90016004c82f810d0069006e04c800500d6007c0258f97003608b49e1401f945a0024002800700030074013806b00524f0c4708000800f008400f80070056287200fc099000e001400f8009145900ae6cd8e65000a0cdc3d4800b1322251c5ca92ff0b42167c0098034800f008400380230131001e0028d9b0056007400c800680571ba47328a2700470014007801d003e00ac013806b005200bc1ad80230b6a10e2007c057000a003c01d8d34801f003c0464001847a000201dc0e3000100e62fa8000806f027c000400d801a302201ac00d06e500ae16a80008053433c0004023810e000200ec2bf0001006e1bb800080330c84000400f8042003a008cf970095003e02b801900520074002904f00361ea44c8894716f2003c0118a4f0476012428885930095003e3d48991172a251c2ff8005001e164c0258e6500220434012859f001a001419b8d0d1239003e3d48991172a003c0024029800a00a400e802b145a1ea44c88b95000a00d4007c09b25fe0d8c03582ab001d00d63d48991128e17fc002859300963994005810d004a167c0068e650016366c3d48991128e2e54002833700f100ae01a8000803b000400e87a91322251c5ca8a2d000a0afc191802a803b006400dc001010a001415f83230b0a25941b1801d003500d634680e306860e6c062402b80124bfc8a194f080530004042856b1dce149c2da85b107ba532c01740198032015a012c07b0155007e00082bf05aa01ac7cb858f019e11a417840198002001415f8019046e17fc0ec80dd0f5226444a3801f00520094024402980020cb43478e3717aa038c0a24025801a399400587a913222e5497f810d128e366c032809d19a2004c63c81c7181228dc51a81710a65007e00082d500d60804065401d8696000200dce6500150066000832d000a006451680090002001415f87a913222e5497f95e700e10026002806b055600240074019800202142c28617219e)) (q (ReplayFast.packedGroup 2 0x142c9800f003a002c0e8801320fa0034aef81d507320c52006d5e500621624006862d1fba122c25b844b09e611ca009c01d158e577c2c540118b26003c005805b0bbe567c7ee858b001b00c402a400b8b2628b4038801700bd00260018009000a3994003800f002205540204009800e000c00280190022) (ReplayFast.packedGroup 1 0x9e015c010800700121ea44c88b9500064bfc000804306c6263c5b786e70022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472232 : (runProg 6 (evenMask 217) (s2472232,get4 s2472232 0) p2472232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u109 := (R (R (R Z4093 u32 32) u45 45) u96 96)
  have u50 := (R (R (R Z4095 u32 32) u96 96) u114 114)
  have good : Claims4 f s2472232 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3237 u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4061,Z990,Z990⟩,(R Z1772 u3 3),Z2437⟩,⟨⟨Z459,Z3427,Z459,Z459⟩,⟨(R u71 Z1144 71),Z4164,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3654,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1351 91),(R u57 Z2078 57),Z2788⟩,⟨⟨(R u65 Z824 65),Z3830,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u109 Z2304 109),Z2900⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3301,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1028 u5 5),(R (R Z4094 u32 32) u96 96),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1799,Z2473⟩,⟨⟨(R u91 Z506 91),Z3491,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1193,Z1958,(R Z2695 u114 114)⟩,⟨⟨(R u70 Z677 70),Z3715,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1403 91),(R (R Z2164 u105 105) u122 122),Z2815⟩,⟨⟨(R u50 Z860 50),Z3873,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1576,Z2348,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3324,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4113,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1835,(R u57 Z2502 57)⟩,⟨⟨(R Z553 u44 44),Z3551,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1251 121),(R u71 Z1999 71),Z2733⟩,⟨⟨(R u71 Z720 71),Z3762,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1450,Z2203,Z2840⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4019 u32 32) u96 96),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1679 65),Z2369,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z424,Z3375,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u109 Z1880 109),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,(R Z1291 u58 58),Z2038,(R u50 Z2759 50)⟩,⟨⟨Z772,Z3806,Z772,Z772⟩,(R Z1480 u125 125),Z2259,Z2862⟩,⟨⟨Z956,Z4042,Z956,Z956⟩,Z1730,(R u109 Z2410 109),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4079,Z998,Z998⟩,Z1777,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z468 u66 66),Z3443,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1152 71),(R u6 Z1925 6),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1360 91),Z2122,(R Z2801 u114 114)⟩,⟨⟨(R u65 Z832 65),Z3839,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1530 u96 96),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z2906⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3312 u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,(R (R Z4099 u32 32) u96 96),Z1035,Z1035⟩,(R Z1821 u44 44),Z2482⟩,⟨⟨Z513,Z3501,Z513,Z513⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1968 7),Z2700⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1410 91),(R (R Z2168 u105 105) u122 122),Z2821⟩,⟨⟨Z873,Z3877,Z873,Z873⟩,Z1640,(R u109 Z2356 109),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4119,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,(R u121 Z2528 121)⟩,⟨⟨Z557,Z3566,Z557,Z557⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z2004 71),Z2742⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1454,(R (R Z2220 u105 105) u123 123),Z2845⟩,⟨⟨(R u91 Z929 91),Z4026,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1693,Z2381,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z431,Z3382,Z431,Z431⟩,⟨Z1110,Z4146,Z1110,Z1110⟩,(R u109 Z1886 109),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u109 Z610 109),Z3632,(R u109 Z610 109),(R u109 Z610 109)⟩,(R Z1295 u58 58),Z2048,(R u50 Z2764 50)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3816,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1488,Z2263,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4046,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1744 u66 66) u114 114),Z2415,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3261 u125 125),Z161,Z161⟩,⟨Z1002,Z4085,Z1002,Z1002⟩,Z1784,Z2462⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,Z1158,(R u70 Z1941 70),Z2681⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨Z840,Z3859,Z840,Z840⟩,Z1549,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z2910⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3316 u96 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4103,Z1043,Z1043⟩,Z1826,Z2486⟩,⟨⟨Z527,Z3510,Z527,Z527⟩,(R u57 Z1223 57),(R u7 Z1976 7),Z2721⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2185,Z2830⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z3881,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u1 Z1650 1),(R u109 Z2360 109),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z391,Z3339,Z391,Z391⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1846,(R Z2537 u114 114)⟩,⟨⟨Z567,Z3589,Z567,Z567⟩,Z1271,Z2019,(R Z2750 u125 125)⟩,⟨⟨Z735,Z3786,Z735,Z735⟩,Z1460,Z2251,Z2850⟩,⟨⟨Z937,Z4030,Z937,Z937⟩,Z1704,Z2389,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u109 Z1895 109),Z2624⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,Z1307,(R Z2059 u72 72),Z2768⟩,⟨⟨(R u1 Z800 1),Z3821,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,Z2267,Z2888⟩,⟨⟨(R Z977 u52 52),Z4051,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1749,(R u109 Z2420 109),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3293,Z187,Z187⟩,⟨Z1019,Z4089,Z1019,Z1019⟩,(R Z1795 u67 67),Z2467⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3477,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R (R Z1184 u8 8) u32 32),(R u70 Z1949 70),Z2691⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2154,Z2811⟩,⟨⟨Z850,Z3863,Z850,Z850⟩,(R u91 Z1571 91),Z2342,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4109,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1831,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z538,Z3524,Z538,Z538⟩,(R u57 Z1235 57),(R u71 Z1991 71),Z2725⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,(R (R Z2193 u44 44) u59 59),Z2836⟩,⟨⟨Z902,Z3885,Z902,Z902⟩,Z1661,(R u109 Z2365 109),Z3098⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3353,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4129,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1850,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z575,Z3602,Z575,Z575⟩,Z1280,Z2028,(R u50 Z2754 50)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3792,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1476 u125 125),Z2255,Z2856⟩,⟨⟨Z951,Z4036,Z951,Z951⟩,(R Z1715 u2 2),Z2401,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u7 Z1129 7),Z4160,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2632⟩,⟨⟨(R Z627 u69 69),Z3649,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R Z2063 u72 72),Z2781⟩,⟨⟨(R u1 Z809 1),Z3826,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,Z2272,Z2893⟩,⟨⟨Z984,Z4057,Z984,Z984⟩,Z1760,Z2425,(R (R Z3232 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3245,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z992,Z4062,Z992,Z992⟩,Z1773,Z2439⟩,⟨⟨Z460,Z3434,Z460,Z460⟩,⟨(R u71 Z1146 71),Z4165,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1921 6),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3656,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1353 91),(R u57 Z2080 57),Z2793⟩,⟨⟨(R u65 Z826 65),Z3833,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,(R u109 Z2306 109),Z2901⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,(R (R Z4096 u32 32) u96 96),Z1031,Z1031⟩,Z1800,Z2475⟩,⟨⟨Z507,Z3495,Z507,Z507⟩,Z1196,(R u7 Z1962 7),(R Z2696 u114 114)⟩,⟨⟨(R u70 Z679 70),Z3716,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1404 91),(R Z2165 u105 105),Z2817⟩,⟨⟨(R u50 Z863 50),Z3874,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u91 Z1578 91),(R Z2351 u45 45),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4115,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨Z554,Z3559,Z554,Z554⟩,(R u121 Z1252 121),(R u71 Z2000 71),Z2736⟩,⟨⟨(R u71 Z721 71),Z3763,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1451,Z2214,Z2841⟩,⟨⟨Z925,Z4021,Z925,Z925⟩,(R u65 Z1682 65),Z2371,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1881,Z2594⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,(R Z1292 u58 58),Z2042,(R u50 Z2760 50)⟩,⟨⟨Z778,Z3810,Z778,Z778⟩,Z1481,Z2260,Z2863⟩,⟨⟨Z962,Z4043,Z962,Z962⟩,(R Z1741 u66 66),(R u109 Z2411 109),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3258 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4080,Z999,Z999⟩,Z1778,(R Z2459 u64 64)⟩,⟨⟨(R Z469 u66 66),Z3445,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2678⟩,⟨⟨(R u6 Z651 6),Z3668,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1365 91),Z2124,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z834 65),Z3840,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1531 u96 96),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z2907⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3313 u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,(R (R Z4100 u32 32) u96 96),Z1037,Z1037⟩,(R (R Z1823 u44 44) u52 52),Z2483⟩,⟨⟨(R u91 Z516 91),Z3505,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R Z1214 u72 72) u96 96),(R u7 Z1971 7),Z2707⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1411 91),(R Z2169 u122 122),Z2823⟩,⟨⟨Z876,Z3878,Z876,Z876⟩,(R u1 Z1644 1),(R u109 Z2357 109),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3333,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4120,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1842,(R u121 Z2529 121)⟩,⟨⟨Z562,Z3568,Z562,Z562⟩,(R u121 Z1260 121),Z2005,Z2745⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R Z2221 u123 123),Z2846⟩,⟨⟨Z931,Z4027,Z931,Z931⟩,Z1695,Z2382,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4153,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u109 Z1889 109),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,Z1298,Z2049,(R u50 Z2765 50)⟩,⟨⟨Z792,Z3817,Z792,Z792⟩,Z1490,Z2264,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z974 u52 52),Z4047,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1745 u66 66) u114 114),Z2416,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3263 u123 123) u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1003,Z4086,Z1003,Z1003⟩,Z1786,Z2463⟩,⟨⟨Z478,Z3470,Z478,Z478⟩,Z1163,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2140 u44 44) u58 58),Z2807⟩,⟨⟨Z845,Z3860,Z845,Z845⟩,Z1550,Z2329,Z2911⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4105,Z1045,Z1045⟩,Z1827,Z2487⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,(R u57 Z1225 57),(R u7 Z1977 7),Z2722⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2188,Z2833⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z3882,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R u1 Z1653 1),(R u109 Z2361 109),Z3095⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3341,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4126,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,(R u50 Z2548 50)⟩,⟨⟨Z568,Z3591,Z568,Z568⟩,Z1272,Z2022,(R Z2751 u125 125)⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,Z1462,Z2252,Z2853⟩,⟨⟨(R u91 Z939 91),Z4031,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u50 Z1705 50),Z2390,Z3158⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3390,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1124 7),Z4157,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1901 u69 69),Z2626⟩,⟨⟨(R u109 Z619 109),Z3642,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1312,(R Z2060 u72 72),(R u50 Z2770 50)⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2268,Z2890⟩,⟨⟨Z978,Z4052,Z978,Z978⟩,Z1751,(R u109 Z2421 109),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3295,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1022,(R (R Z4090 u32 32) u96 96),Z1022,Z1022⟩,(R Z1796 u67 67),Z2469⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3486,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R (R Z1187 u8 8) u32 32),(R u70 Z1950 70),Z2692⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z2156,Z2812⟩,⟨⟨(R u50 Z854 50),Z3864,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u91 Z1572 91),Z2343,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4110,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1832,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z550 u44 44),Z3545,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1237 u27 27),(R u71 Z1993 71),Z2726⟩,⟨⟨(R u7 Z706 7),Z3758,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1433,(R (R Z2194 u44 44) u59 59),Z2837⟩,⟨⟨Z905,Z4015,Z905,Z905⟩,(R u65 Z1670 65),Z2366,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3359,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4130,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z576,Z3603,Z576,Z576⟩,Z1281,(R Z2033 u8 8),Z2755⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3801,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R Z1477 u125 125),Z2256,Z2857⟩,⟨⟨Z952,Z4037,Z952,Z952⟩,Z1720,(R Z2404 u45 45),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u7 Z1130 7),Z4161,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1914 6),Z2633⟩,⟨⟨Z633,Z3651,Z633,Z633⟩,(R Z1320 u122 122),(R u57 Z2067 57),Z2782⟩,⟨⟨(R u1 Z811 1),Z3827,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2273,Z2894⟩,⟨⟨Z985,Z4058,Z985,Z985⟩,Z1763,Z2427,(R (R Z3233 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3246,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z994,(R (R Z4077 u32 32) u96 96),Z994,Z994⟩,Z1774,Z2450⟩,⟨⟨Z463,Z3437,Z463,Z463⟩,⟨(R u71 Z1148 71),Z4166,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3658,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1354 91),(R Z2086 u45 45),Z2794⟩,⟨⟨(R u65 Z828 65),Z3835,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1528 u96 96),(R u109 Z2311 109),Z2902⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3304,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,(R (R Z4097 u32 32) u96 96),Z1032,Z1032⟩,Z1812,Z2477⟩,⟨⟨(R u91 Z510 91),Z3498,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1202,(R u7 Z1965 7),(R Z2697 u114 114)⟩,⟨⟨Z682,Z3718,Z682,Z682⟩,(R u91 Z1405 91),(R (R Z2166 u105 105) u122 122),Z2818⟩,⟨⟨(R Z866 u2 2),Z3875,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u91 Z1579 91),(R Z2353 u45 45),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4117,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨Z555,Z3563,Z555,Z555⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2002 71),Z2738⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1452,(R (R Z2217 u105 105) u123 123),Z2843⟩,⟨⟨(R u91 Z926 91),Z4022,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1685 65),Z2372,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z427,Z3378,Z427,Z427⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u109 Z1883 109),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3620,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1293 u58 58),Z2043,Z2761⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3811,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1486,Z2261,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z968,Z4044,Z968,Z968⟩,(R (R Z1742 u66 66) u114 114),(R u109 Z2412 109),Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3259 u123 123) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1000,Z4082,Z1000,Z1000⟩,Z1780,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z472 u66 66),Z3446,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2679⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1370 91) u123 123),Z2126,(R Z2804 u114 114)⟩,⟨⟨(R u65 Z835 65),Z3854,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1533 u96 96),(R (R u109 Z2326 109) u125 125),Z2908⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3314 u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,(R (R Z4101 u32 32) u96 96),Z1039,Z1039⟩,(R (R Z1824 u44 44) u52 52),Z2484⟩,⟨⟨(R u91 Z519 91),Z3506,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R Z1215 u72 72) u96 96),(R u7 Z1973 7),Z2710⟩,⟨⟨(R u7 Z694 7),Z3724,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2170,Z2824⟩,⟨⟨Z882,Z3879,Z882,Z882⟩,(R u1 Z1647 1),(R u109 Z2358 109),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3335,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4121,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1843,(R u121 Z2531 121)⟩,⟨⟨Z564,Z3569,Z564,Z564⟩,(R u121 Z1261 121),Z2011,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3782,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R (R Z2222 u105 105) u123 123),Z2847⟩,⟨⟨(R u91 Z933 91),Z4028,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1698,Z2387,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z434,Z3385,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4154,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1890,Z2621⟩,⟨⟨(R u109 Z613 109),Z3635,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1301,Z2051,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z795 1),Z3818,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2265,Z2886⟩,⟨⟨(R Z975 u52 52),Z4049,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1746,Z2418,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3291,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,Z1789,Z2464⟩,⟨⟨Z481,Z3471,Z481,Z481⟩,Z1170,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u70 Z667 70),Z3701,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2141 u44 44) u58 58),Z2808⟩,⟨⟨Z847,Z3861,Z847,Z847⟩,(R (R Z1555 u27 27) u32 32),Z2340,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3318,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1048,Z4107,Z1048,Z1048⟩,Z1828,Z2488⟩,⟨⟨Z532,Z3517,Z532,Z532⟩,(R u57 Z1226 57),(R u7 Z1978 7),Z2723⟩,⟨⟨(R u7 Z701 7),Z3750,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u96 96),(R (R Z2191 u44 44) u59 59),Z2834⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z3883,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u1 Z1655 1),(R u109 Z2362 109),Z3096⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4127,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,(R u50 Z2551 50)⟩,⟨⟨Z569,Z3593,Z569,Z569⟩,Z1274,Z2023,(R Z2752 u125 125)⟩,⟨⟨Z746,Z3789,Z746,Z746⟩,Z1466,Z2253,Z2854⟩,⟨⟨(R u91 Z942 91),Z4034,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u50 Z1707 50),Z2392,Z3167⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3410,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1126 7),Z4158,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2627⟩,⟨⟨(R u109 Z622 109),Z3644,(R u109 Z622 109),(R u109 Z622 109)⟩,(R Z1317 u122 122),(R Z2061 u72 72),(R u50 Z2771 50)⟩,⟨⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),Z2269,Z2891⟩,⟨⟨Z980,Z4053,Z980,Z980⟩,Z1752,(R u109 Z2422 109),Z3225⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3296,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1025 u5 5),(R (R Z4091 u32 32) u96 96),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1797 u67 67),Z2471⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,(R (R Z1189 u8 8) u32 32),(R u70 Z1951 70),Z2693⟩,⟨⟨(R u70 Z674 70),Z3712,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2158,Z2813⟩,⟨⟨Z856,Z3866,Z856,Z856⟩,(R u91 Z1573 91),Z2345,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3322,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1056 u69 69),Z4111,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1833,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z551 u44 44),Z3546,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1994 71),Z2729⟩,⟨⟨(R u71 Z714 71),Z3759,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1439,(R (R Z2195 u44 44) u59 59),Z2838⟩,⟨⟨Z911,Z4016,Z911,Z911⟩,(R u65 Z1673 65),Z2367,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3372,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z577,Z3606,Z577,Z577⟩,Z1283,(R Z2034 u8 8),Z2757⟩,⟨⟨Z766,Z3803,Z766,Z766⟩,(R Z1478 u125 125),Z2257,Z2858⟩,⟨⟨Z953,Z4038,Z953,Z953⟩,Z1721,(R Z2406 u45 45),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z454,Z3422,Z454,Z454⟩,⟨(R u71 Z1139 71),Z4162,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1915 6),Z2636⟩,⟨⟨(R u6 Z638 6),Z3652,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1321 u122 122),(R u57 Z2072 57),Z2783⟩,⟨⟨Z814,Z3828,Z814,Z814⟩,Z1516,Z2274,Z2896⟩,⟨⟨Z986,Z4059,Z986,Z986⟩,(R Z1768 u3 3),Z2433,(R (R Z3234 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4078,Z995,Z995⟩,Z1775,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1356 91),Z2117,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),(R u109 Z2317 109),Z2903⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3307,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1034,(R (R Z4098 u32 32) u96 96),Z1034,Z1034⟩,(R (R Z1820 u44 44) u52 52),Z2480⟩,⟨⟨(R u91 Z512 91),Z3500,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1967 7),(R Z2699 u114 114)⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,(R u91 Z1409 91),(R (R Z2167 u105 105) u122 122),Z2820⟩,⟨⟨Z872,Z3876,Z872,Z872⟩,(R Z1584 u96 96),(R Z2354 u45 45),Z3052⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3328,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4118,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1839,(R u121 Z2525 121)⟩,⟨⟨Z556,Z3564,Z556,Z556⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2003 71),Z2739⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1453,(R (R Z2219 u105 105) u123 123),Z2844⟩,⟨⟨Z928,Z4024,Z928,Z928⟩,(R Z1687 u105 105),Z2374,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z428,Z3380,Z428,Z428⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,Z1884,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z609,Z3629,Z609,Z609⟩,(R Z1294 u58 58),Z2045,Z2762⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3813,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1487,Z2262,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z972,Z4045,Z972,Z972⟩,(R (R Z1743 u66 66) u114 114),Z2413,Z3200⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3260 u123 123) u125 125),Z141,Z141⟩,⟨Z1001,Z4084,Z1001,Z1001⟩,Z1783,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z473 u66 66),Z3454,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1156 71),(R u70 Z1940 70),Z2680⟩,⟨⟨Z656,Z3689,Z656,Z656⟩,(R (R u91 Z1371 91) u123 123),Z2135,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z837 65),Z3858,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z2909⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3315 u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1041,Z4102,Z1041,Z1041⟩,(R (R Z1825 u44 44) u52 52),Z2485⟩,⟨⟨(R Z522 u67 67),Z3509,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1216,(R u7 Z1974 7),Z2713⟩,⟨⟨(R u7 Z695 7),Z3743,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,Z2181,Z2829⟩,⟨⟨(R Z892 u66 66),Z3880,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1649 1),(R u109 Z2359 109),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3337,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4122,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1845,(R u121 Z2532 121)⟩,⟨⟨Z565,Z3570,Z565,Z565⟩,Z1269,Z2016,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3784,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2250,Z2849⟩,⟨⟨(R u91 Z935 91),Z4029,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u50 Z1701 50),Z2388,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u109 Z1892 109),Z2623⟩,⟨⟨(R u109 Z616 109),Z3639,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1306,Z2054,Z2767⟩,⟨⟨(R u1 Z798 1),Z3820,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2266,Z2887⟩,⟨⟨(R Z976 u52 52),(R (R Z4050 u32 32) u96 96),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1748,(R u109 Z2419 109),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3292,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1013,Z4088,Z1013,Z1013⟩,(R Z1794 u67 67),Z2466⟩,⟨⟨Z487,Z3472,Z487,Z487⟩,Z1176,(R u70 Z1947 70),Z2690⟩,⟨⟨(R u70 Z668 70),Z3707,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R (R Z2143 u44 44) u58 58),Z2809⟩,⟨⟨(R u50 Z849 50),Z3862,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R Z1559 u27 27) u32 32),Z2341,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4108,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1830,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z535,Z3519,Z535,Z535⟩,(R u57 Z1234 57),(R u71 Z1988 71),Z2724⟩,⟨⟨(R u7 Z703 7),Z3754,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R Z2192 u44 44),Z2835⟩,⟨⟨Z898,Z3884,Z898,Z898⟩,(R u1 Z1656 1),(R u109 Z2363 109),Z3097⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3352,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4128,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,(R u50 Z2560 50)⟩,⟨⟨Z574,Z3596,Z574,Z574⟩,Z1277,Z2025,Z2753⟩,⟨⟨Z752,Z3791,Z752,Z752⟩,Z1468,Z2254,Z2855⟩,⟨⟨(R Z947 u67 67),(R (R Z4035 u32 32) u96 96),(R Z947 u67 67),(R Z947 u67 67)⟩,(R u50 Z1710 50),Z2399,Z3178⟩⟩,⟨⟨⟨Z450,Z3413,Z450,Z450⟩,⟨(R u7 Z1127 7),Z4159,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2630⟩,⟨⟨(R u109 Z625 109),Z3645,(R u109 Z625 109),(R u109 Z625 109)⟩,(R Z1318 u122 122),(R Z2062 u72 72),Z2777⟩,⟨⟨(R u1 Z808 1),Z3825,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2271,Z2892⟩,⟨⟨Z981,Z4055,Z981,Z981⟩,Z1754,(R u109 Z2424 109),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3298,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1027 u5 5),(R (R Z4092 u32 32) u96 96),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1798 u67 67),Z2472⟩,⟨⟨(R u91 Z503 91),Z3489,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1190,Z1952,(R Z2694 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3713,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2161,Z2814⟩,⟨⟨(R u50 Z858 50),Z3868,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1575,Z2346,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z368,Z3323,Z368,Z368⟩,⟨Z1057,Z4112,Z1057,Z1057⟩,Z1834,(R u57 Z2499 57)⟩,⟨⟨(R Z552 u44 44),Z3550,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1249 121),(R u71 Z1997 71),Z2732⟩,⟨⟨(R u71 Z717 71),Z3760,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1449,Z2201,Z2839⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4018,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1676 65),Z2368,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1874 u5 5) u45 45),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,Z1286,(R Z2035 u8 8),(R u50 Z2758 50)⟩,⟨⟨Z769,Z3805,Z769,Z769⟩,(R Z1479 u125 125),Z2258,Z2859⟩,⟨⟨Z954,Z4040,Z954,Z954⟩,Z1724,(R u109 Z2409 109),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z457,Z3425,Z457,Z457⟩,⟨(R u71 Z1142 71),Z4163,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨(R u6 Z641 6),Z3653,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1350 91),(R u57 Z2074 57),Z2787⟩,⟨⟨(R u65 Z821 65),Z3829,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2275,Z2897⟩,⟨⟨Z987,Z4060,Z987,Z987⟩,(R Z1769 u3 3),Z2435,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472232 ok2472232)
