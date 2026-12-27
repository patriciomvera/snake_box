import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507191877809) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 1089553) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401632412) (lf 1810651)) (node (node (lf 1695879) (lf 1153061708313116862) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 17046757502) (lf 15906218149) (lf 15906218149)) (lf 5570601027) (lf 15369789603)) (node (node (lf 828746454143238280) (lf 3277089) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 106113677910173) (lf 3211601) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614182553) (lf 138554169589866) (lf 136901614182553) (lf 136901614182553)) (lf 12396576851988690042896) (lf 139104396091565))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 10920724715757726105608) (lf 1785861) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200686117051) (lf 1826911)) (node (node (lf 5570207763) (lf 141304224686273) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 1786001) (lf 12819243183) (lf 12819243183)) (lf 55530505183301) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3244331) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571364) (lf 139650460008506) (lf 846777897163571364) (lf 846777897163571364)) (lf 981897982156300482) (lf 109412288176133265261412394)) (node (node (lf 3422904355) (lf 3359079) (lf 3422904355) (lf 3422904355)) (lf 103916399583387) (lf 1728659) (lf 69826572574799))) (node (node (node (lf 1630343) (lf 8523849851) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1187847) (lf 102816082665643) (lf 102816082665643)) (lf 35738222010417) (lf 140202699612367)) (node (node (lf 10268876947) (lf 3350935) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446953) (lf 98966247473176) (lf 62126769446953) (lf 62126769446953)) (lf 56630687883331) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3178809) (lf 14832345243) (lf 14832345243)) (node (lf 104465551376534) (lf 131954818023496) (lf 104465551376534) (lf 104465551376534)) (lf 15906480331) (lf 1941613)) (node (node (lf 29140078370853) (lf 3457393) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 1761367) (lf 132507192058031))) (node (node (node (lf 1417361) (lf 140754468831420) (lf 1417361) (lf 1417361)) (node (lf 7315234859) (lf 14362402902) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 140752388325536)) (node (node (lf 14429642899) (lf 3260687) (lf 14429642899) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 109962437656616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466157489704943750) (lf 136904835916005)) (node (node (lf 10805829787) (lf 3522881) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 16644784248) (lf 16711622837) (lf 16711622837)) (lf 7449862223) (lf 68726792429613)) (node (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472891) (lf 8120770585) (lf 1974385)))) (node (node (node (node (lf 548899) (lf 141303419314385) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 11274616837) (lf 15503515811) (lf 15503515811)) (lf 35738356244527) (lf 14832853197)) (node (node (lf 927837191354318982) (lf 17249067261) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 11275477032) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 15772442819)) (node (node (lf 32437673631771) (lf 3309861) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (lf 1663051) (lf 9150666052579048063144)) (node (node (lf 106113677893785) (lf 3195229) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638710399019) (lf 139654083887216) (lf 34638710399019) (lf 34638710399019)) (lf 132505178595529) (lf 9298240007368016167084))) (node (node (node (lf 565253) (lf 1859763) (lf 565253) (lf 565253)) (node (lf 128104984289445) (lf 15435874309) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117039) (lf 14967070935)) (node (node (lf 10403094675) (lf 17249018049) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 15436226662) (lf 16040452267) (lf 16040452267)) (lf 125907571876035) (lf 128108474179749)) (node (node (lf 2214830107) (lf 3178801) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 131407546245291)) (node (node (lf 12013838499) (lf 3539303) (lf 12013838499) (lf 12013838499)) (lf 102816351084699) (lf 14698569923) (lf 61030076833839))) (node (node (node (lf 110512261243017) (lf 8523833403) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 10201653272) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 9371950412022486253726)) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645356941328) (lf 117657945423896) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 113812943986883) (lf 131407277777063)) (node (node (lf 12684861589) (lf 3440955) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 14631485526) (lf 66524816023605) (lf 66524816023605)) (lf 14832738501) (lf 62129722712109)) (node (node (lf 88253503491431971867082756) (lf 3391859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977629) (lf 52232641470535) (lf 131407411994831))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 15301927012) (lf 4094009381) (lf 4094009381)) (lf 106115557105825) (lf 1859683)) (node (node (lf 18143619751945) (lf 3178773) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 126455112319016) (lf 3959857203) (lf 3959857203)) (lf 5436416071) (lf 132506789404873)) (node (node (lf 10671579287) (lf 3227973) (lf 10671579287) (lf 10671579287)) (node (lf 12416524441) (lf 128658162139236) (lf 12416524441) (lf 12416524441)) (lf 16040730831) (lf 139104396091627)) (node (node (lf 8412526040113556504708) (lf 3441021) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021037) (lf 121510733373595) (lf 1657386792662171696)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 12482723845) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956063) (lf 139103053766813)) (node (node (lf 401425) (lf 141304358969537) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 3309863) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 117660227125306) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509478091) (lf 9150666052578913616040)) (node (node (lf 7084274890716363292816) (lf 3318163) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 94905178124558541550665754) (lf 16174948553) (lf 9298240007367613317292))) (node (node (node (lf 1613957) (lf 25233924152) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 16107044869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325179) (lf 14967038159)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 16107315312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758963909) (lf 1044961022799544484)) (node (node (lf 4093911069) (lf 3162419) (lf 4093911069) (lf 4093911069)) (node (lf 12416508055) (lf 136352327729216) (lf 12416508055) (lf 12416508055)) (lf 6241787981) (lf 131407411962059)) (node (node (lf 15235080355) (lf 3457387) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 14161584277) (lf 69826438291503))) (node (node (node (lf 237585) (lf 1711436586065690716) (lf 237585) (lf 237585)) (node (lf 129205167022243) (lf 12080701492) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 17248805073)) (node (node (lf 6641530511650192507012) (lf 3195149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 128653061865496) (lf 106114751783081) (lf 106114751783081)) (lf 127007486189767) (lf 127008828350631)) (node (node (lf 1302559) (lf 3211583) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 131955757547606) (lf 35737953443865) (lf 35737953443865)) (lf 1695823) (lf 68726792478797)) (node (node (lf 99517145063587) (lf 3375481) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 122060220809414) (lf 140203773452495))) (node (node (node (lf 647185) (lf 1720444884831944766) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 15704580202) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 6778806307)) (node (node (lf 84122774184073) (lf 3424537) (lf 84122774184073) (lf 84122774184073)) (node (lf 11289668610479358230546) (lf 138549740404776) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 14966579351) (lf 3227975) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703129) (lf 139653278580836) (lf 106115288703129) (lf 106115288703129)) (lf 14966972615) (lf 130307900350669)) (node (node (lf 56628003282983) (lf 3383707) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 999920078253867210) (lf 1657386792527724592)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 13422362629) (lf 26940786647049) (lf 26940786647049)) (lf 11732696719620923834398) (lf 16980353229)) (node (node (lf 1450129) (lf 141304224751857) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 13422960712) (lf 7449468967) (lf 7449468967)) (lf 8338874188302428700867) (lf 1603336999258325028)) (node (node (lf 102815008776339) (lf 3457321) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995733) (lf 128655343566906) (lf 103915996995733) (lf 103915996995733)) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 6644080675) (lf 3391845) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 5839151123) (lf 62129856929871))) (node (node (node (lf 581639) (lf 17181909176) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 16912449541) (lf 1400875) (lf 1400875)) (lf 17114325151) (lf 17114587295)) (node (node (lf 29139004465171) (lf 3260675) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 16912621692) (lf 62126769446959) (lf 62126769446959)) (lf 8412634141899923931268) (lf 1612349146651181126)) (node (node (lf 6241624093) (lf 3391797) (lf 6241624093) (lf 6241624093)) (node (lf 104465954128038) (lf 14631370824) (lf 104465954128038) (lf 104465954128038)) (lf 7315628109) (lf 1071986469458690218)) (node (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (lf 35738222026797) (lf 14765670548) (lf 132507192090831))) (node (node (node (lf 630813) (lf 141304224653501) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 12886007872) (lf 1417261) (lf 1417261)) (lf 106115691389089) (lf 14832771233)) (node (node (lf 118208171548823) (lf 3326221) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 139648178307096) (lf 132503030833321) (lf 132503030833321)) (lf 127008023044291) (lf 1044962122311188646)) (node (node (lf 4228112411) (lf 3375425) (lf 4228112411) (lf 4228112411)) (node (lf 11511308769138242289688) (lf 15302606948) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 7449747535) (lf 62129722662957)) (node (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (lf 95509714816837451367415836) (lf 999917328870719638) (lf 8855513644349823500462))) (node (node (node (lf 1433745) (lf 140203773386943) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 7181459523)) (node (node (lf 101715631349909) (lf 3244315) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (lf 114912455598217) (lf 136904835899593)) (node (node (lf 35736342749213) (lf 3195211) (lf 35736342749213) (lf 35736342749213)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (lf 1712209) (lf 139104396091621)) (node (node (lf 96218610196643) (lf 3539327) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 999919527894007962) (lf 141303419363561))))) (node (node (node (node (node (lf 548869) (lf 141303419347177) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 1187973) (lf 15503532199) (lf 15503532199)) (lf 9298010295745849426076) (lf 14832853197)) (node (node (lf 1433759) (lf 140203706269886) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 10200743953) (lf 15906349229) (lf 15906349229)) (lf 6644342851) (lf 15772475619)) (node (node (lf 828750302635278472) (lf 3178789) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824083) (lf 128654940913716) (lf 12550824083) (lf 12550824083)) (lf 1044945627757707400) (lf 132506789159081)) (node (node (lf 106113677910169) (lf 3342673) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405299277976) (lf 139653681234026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 114912858317001) (lf 139104127590605))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 10920724719606218145800) (lf 1785989) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12953575599) (lf 69825364418639)) (node (node (lf 5570256915) (lf 17249050817) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 15301640209) (lf 16040468655) (lf 16040468655)) (lf 11953832472922519257092) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3260715) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571348) (lf 109964048269376) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053955576194228418) (lf 109412288167125515646877738)) (node (node (lf 6644129827) (lf 3408231) (lf 6644129827) (lf 6644129827)) (lf 105015911276715) (lf 14698602707) (lf 69826572574767))) (node (node (node (lf 1122313) (lf 8389615723) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 1105937) (lf 129204361732267) (lf 129204361732267)) (lf 35738221944865) (lf 140202699612319)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 102264782405656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630687948871) (lf 128108608643271)) (node (node (lf 10805813397) (lf 3211577) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 136352864600136) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 3482023) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 6376054867) (lf 140203907735759))) (node (node (node (lf 1679505) (lf 140754468700348) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 1785863) (lf 3288703013) (lf 3288703013)) (lf 106115557171377) (lf 1153043565163184288)) (node (node (lf 14429708439) (lf 3293455) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320592) (lf 117659019165736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1646665) (lf 128108608659657)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (node (lf 12953526441) (lf 16913219708) (lf 12953526441) (lf 12953526441)) (lf 14027448523) (lf 110016382146554406048989228)) (node (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665325) (lf 189124053631000) (lf 62129856946225)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419314353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503581351) (lf 11275378728) (lf 15503581351) (lf 15503581351)) (lf 35738356244511) (lf 16980353243)) (node (node (lf 1187857) (lf 141304359002305) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 15772442787)) (node (node (lf 1270031589472165906) (lf 3162407) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (lf 1486230763086635074) (lf 8855486620552901755048)) (node (node (lf 10805813401) (lf 3277149) (lf 10805813401) (lf 10805813401)) (node (lf 34638576115755) (lf 138555109113976) (lf 34638576115755) (lf 34638576115755)) (lf 16174948559) (lf 8855504637150434525356))) (node (node (node (lf 1122437) (lf 1728691) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 15436128358) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117023) (lf 14967070927)) (node (node (lf 12013707411) (lf 17248952513) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 15704342545) (lf 12819226791) (lf 12819226791)) (lf 13758931139) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3211569) (lf 1946378261) (lf 1946378261)) (node (lf 12416606359) (lf 126456722931776) (lf 12416606359) (lf 12416606359)) (lf 6241755211) (lf 130307900334283)) (node (node (lf 15235063971) (lf 3359083) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 14698569875) (lf 69826438324303))) (node (node (node (lf 6198790635083801870468) (lf 8255266875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082649251) (lf 11274616839) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779502624) (lf 14967087313)) (node (node (lf 10537345173) (lf 3383707) (lf 10537345173) (lf 10537345173)) (node (lf 97318524526761) (lf 14630977560) (lf 97318524526761) (lf 97318524526761)) (lf 118210990497987) (lf 128108608413863)) (node (node (lf 14832345237) (lf 3522875) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 125358687682646) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 88255274378863047984037892) (lf 3424627) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 12617996332616565440534) (lf 131407411994799))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234853) (lf 15435874311) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 6913040483)) (node (node (lf 2214797333) (lf 3195157) (lf 2214797333) (lf 2214797333)) (node (lf 3557187619) (lf 128654135607336) (lf 3557187619) (lf 3557187619)) (lf 5436416069) (lf 132506789404841)) (node (node (lf 12819095707) (lf 3342661) (lf 12819095707) (lf 12819095707)) (node (lf 16711622825) (lf 131956697071716) (lf 16711622825) (lf 16711622825)) (lf 13893198023) (lf 132507057873101)) (node (node (lf 8412526040113757855876) (lf 3473789) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021021) (lf 122610245066907) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 12483338298) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705583) (lf 1810637)) (node (node (lf 663569) (lf 17249067249) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 12885426193) (lf 4228243499) (lf 4228243499)) (lf 14161600707) (lf 59930162274341)) (node (node (lf 102814874558611) (lf 3375401) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 14631256122) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410282221763) (lf 1925227)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (lf 94905178124558541550600218) (lf 8855378520966094717072) (lf 1957999))) (node (node (node (lf 1105927) (lf 141303956185273) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 16107217008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866543) (lf 17114587351)) (node (node (lf 7748434236364146507923) (lf 3195139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 16643981329) (lf 1450033) (lf 1450033)) (lf 125907840344261) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3195187) (lf 6241394717) (lf 6241394717)) (node (lf 12819259559) (lf 138551351017536) (lf 12819259559) (lf 12819259559)) (lf 7315529805) (lf 131407411765419)) (node (node (lf 12013887651) (lf 3195245) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 14832672917) (lf 110620845065368920025317422))) (node (node (node (lf 368657) (lf 1711436586065690684) (lf 368657) (lf 368657)) (node (lf 837765199746654370) (lf 12482723847) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421873) (lf 14966988961)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3277119) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 136353804124246) (lf 66524816023593) (lf 66524816023593)) (lf 5436465227) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 122060220809366) (lf 140203773452463))) (node (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 16107044871) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 7181492323)) (node (node (lf 101715094462613) (lf 3490073) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482931) (lf 139649252048936) (lf 1482931) (lf 1482931)) (lf 128107132035271) (lf 136905372803301)) (node (node (lf 14966841503) (lf 3424585) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184565) (lf 128658296356966) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 130307900350637)) (node (node (lf 56628003266595) (lf 3408255) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472877) (lf 999920078253867162) (lf 141303419363565)))) (node (node (node (node (lf 1597587) (lf 1007715) (lf 1597587) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 13422862408) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953575611) (lf 16980353181)) (node (node (lf 1712273) (lf 17249050873) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 14362001425) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 1603340847750348836)) (node (node (lf 120407194820755) (lf 3522857) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 131953878499386) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 109412288176133265261609034)) (node (node (lf 2886000675) (lf 3424613) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 1761491) (lf 69826572574823))) (node (node (node (lf 1122439) (lf 16712007864) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 16912523388) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751483038) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605737) (lf 17046683665) (lf 35737416605737) (lf 35737416605737)) (lf 1630279) (lf 1612349146651181094)) (node (node (lf 10805813403) (lf 3424565) (lf 10805813403) (lf 10805813403)) (node (lf 104465954128022) (lf 125357748158536) (lf 104465954128022) (lf 104465954128022)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 29139809902627) (lf 3375473) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 14094467220) (lf 132507192090799))) (node (node (node (lf 630829) (lf 141304224522429) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 13422362631) (lf 3288703019) (lf 3288703019)) (lf 141300197744825) (lf 17248788641)) (node (node (lf 14429659287) (lf 3162383) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607917) (lf 98967321215016) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 6375596059) (lf 3408193) (lf 6375596059) (lf 6375596059)) (node (lf 12953526453) (lf 15436824678) (lf 12953526453) (lf 12953526453)) (lf 5302214727) (lf 68727060930637)) (node (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 8120885321) (lf 9372026984762365821102))) (node (node (node (lf 1695889) (lf 140754603065566) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 16912449543) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 15504023779)) (node (node (lf 101715094446217) (lf 3277083) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 117659824472116) (lf 1532083) (lf 1532083)) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 35736342749209) (lf 3293515) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288604825) (lf 139653412798566) (lf 106115288604825) (lf 106115288604825)) (lf 62127843434573) (lf 132507057823949)) (node (node (lf 11342766243) (lf 1105925) (lf 11342766243) (lf 11342766243)) (lf 7084401006900703232156) (lf 1810525) (lf 132507192074449))))) (node (node (node (node (node (lf 286739) (lf 132507057856721) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 10200743941) (lf 11745419427) (lf 11745419427)) (lf 9298023808193998979228) (lf 16980353243)) (node (node (lf 1695903) (lf 141304359002361) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 10201735192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033746499) (lf 15504007363)) (node (node (lf 828750302635262088) (lf 3195173) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (lf 1044949476249747592) (lf 136904835670185)) (node (node (lf 10805829785) (lf 3359063) (lf 10805829785) (lf 10805829785)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (lf 14027448525) (lf 139104127590573))) (node (node (node (lf 172037) (lf 1666398938913718322) (lf 172037) (lf 172037)) (node (lf 10920724719606218129416) (lf 15301640197) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12953575583) (lf 69825364418591)) (node (node (lf 82814444134824463330082835) (lf 17249018097) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 15302008932) (lf 11745452199) (lf 11745452199)) (lf 112713432342723) (lf 130307766132933)) (node (node (lf 981886983818403986) (lf 3309867) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 828761849185206420) (lf 117660629778496) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398221003) (lf 109412288176132714901618730)) (node (node (lf 11208532131) (lf 3424615) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 14430134467) (lf 69826438324327))) (node (node (node (lf 40134926082057) (lf 8389615675) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 1187975) (lf 102815948431523) (lf 102815948431523)) (lf 96716463925156082222497824) (lf 140202699579599)) (node (node (lf 10537312403) (lf 3449251) (lf 10537312403) (lf 10537312403)) (node (lf 91882494582086001678942224) (lf 105563317338136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98530627489893313900199942) (lf 128108608643239)) (node (node (lf 12684894365) (lf 3359035) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 138551887888456) (lf 35737953542185) (lf 35737953542185)) (lf 14832771277) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 3539313) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 5839151175) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 139104060407996) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 1785991) (lf 4094042157) (lf 4094042157)) (lf 106115557171361) (lf 140752388227232)) (node (node (lf 7895918115861830975622) (lf 3326223) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 14631108648) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 12819112095) (lf 3178821) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 17047437438) (lf 12953526425) (lf 12953526425)) (lf 14027448519) (lf 110016824881924623630434348)) (node (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665309) (lf 122610379350219) (lf 62129856716849)))) (node (node (node (node (lf 1204357) (lf 132506789224625) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 12080021509) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956091) (lf 14832853149)) (node (node (lf 139273) (lf 141304358969585) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 14161584323) (lf 8634112179769926238370)) (node (node (lf 87421711769747) (lf 3211559) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 105565599039546) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 113813212455107) (lf 9150634525732254580904)) (node (node (lf 12953329821) (lf 3342685) (lf 12953329821) (lf 12953329821)) (node (lf 94902964506261946789871642) (lf 139654620758136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14027432137) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 15168323762) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 15704342533) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 17114587355)) (node (node (lf 10403111059) (lf 9482770506747171700928) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 15704662122) (lf 16040452263) (lf 16040452263)) (lf 125907840311491) (lf 1062977070778040516)) (node (node (lf 6241361947) (lf 3309873) (lf 6241361947) (lf 6241361947)) (node (lf 12819308711) (lf 128655746220096) (lf 12819308711) (lf 12819308711)) (lf 7315497035) (lf 130307900334251)) (node (node (lf 11476983971) (lf 3391851) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 14832787653) (lf 69826438324271))) (node (node (node (lf 7379382255801213173892) (lf 2072701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361715875) (lf 11275395112) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238511067168) (lf 17248805085)) (node (node (lf 12147957909) (lf 3227913) (lf 12147957909) (lf 12147957909)) (node (lf 106114751783085) (lf 125354526933016) (lf 106114751783085) (lf 106114751783085)) (lf 127007083520195) (lf 131407143526599)) (node (node (lf 14832607389) (lf 3277117) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 126458199326806) (lf 66524279119913) (lf 66524279119913)) (lf 15906611405) (lf 59930565189709)) (node (node (lf 88255274414894044026257412) (lf 3473779) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311917) (lf 122609976631447) (lf 140203773485263))) (node (node (node (lf 253969) (lf 1720444884832075870) (lf 253969) (lf 253969)) (node (lf 7315365933) (lf 15436144742) (lf 7315365933) (lf 7315365933)) (lf 106115288670369) (lf 7181475939)) (node (node (lf 84626873552489231146975240) (lf 3227925) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187603) (lf 131952670539816) (lf 3557187603) (lf 3557187603)) (lf 44535120437257) (lf 136904835915977)) (node (node (lf 14966579355) (lf 3162439) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 136354743648356) (lf 16711622809) (lf 16711622809)) (lf 14966972619) (lf 132507057873069)) (node (node (lf 1368103) (lf 3539325) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 122610245001371) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 12885426181) (lf 31339370061863) (lf 31339370061863)) (lf 69823216705567) (lf 2072797)) (node (node (lf 1187977) (lf 141304358904001) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 12886089792) (lf 7449468971) (lf 7449468971)) (lf 15235342531) (lf 1603340847750594628)) (node (node (lf 120407060603027) (lf 3408169) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 125356808634426) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 61030211084331)) (node (node (lf 2617548835) (lf 3514795) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 1728595) (lf 62129856929895))) (node (node (node (lf 73735) (lf 17181909224) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 16643981317) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866527) (lf 14967038111)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 16644186232) (lf 35737416622121) (lf 35737416622121)) (lf 15369576645) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3309875) (lf 4093878293) (lf 4093878293)) (node (lf 12819259543) (lf 139650862661696) (lf 12819259543) (lf 12819259543)) (lf 6241755205) (lf 129207851638955)) (node (node (lf 15235113123) (lf 3342701) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 14765670596) (lf 132507192090855))) (node (node (node (lf 630801) (lf 1711436586065559612) (lf 630801) (lf 630801)) (node (lf 1053937981860438178) (lf 12483354682) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 17248805025)) (node (node (lf 10268893331) (lf 3260685) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 136349643374616) (lf 132504104607919) (lf 132504104607919)) (lf 118211393151171) (lf 1071984270166999238)) (node (node (lf 4228128799) (lf 3309887) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023577) (lf 138552827412566) (lf 66524816023577) (lf 66524816023577)) (lf 5436465223) (lf 68727060930661)) (node (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 118211594469526) (lf 9372026984762366017742))) (node (node (node (lf 9961593105864873607174) (lf 14093884496544365527102) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 16107233392) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 6913024067)) (node (node (lf 101715094462601) (lf 3162395) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (lf 114912455614601) (lf 132506789388489)) (node (node (lf 8191210140627843104918) (lf 3457353) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101716973658265) (lf 131956831289446) (lf 101716973658265) (lf 101716973658265)) (lf 16040845519) (lf 139104127639757)) (node (node (lf 10846892702916925472774) (lf 3441023) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139101174472861) (lf 999920078253801626) (lf 132507192107217)))) (node (node (node (node (lf 1597603) (lf 1007667) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 14362001413) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691405487) (lf 16980353229)) (node (node (lf 1204243) (lf 141304224751809) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 14362484822) (lf 11879702699) (lf 11879702699)) (lf 55530236715075) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3162411) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 136351925076026) (lf 101716973625493) (lf 101716973625493)) (lf 129207314800843) (lf 109412288176133265261609002)) (node (node (lf 3422871587) (lf 3457381) (lf 3422871587) (lf 3422871587)) (lf 103916399648939) (lf 1794259) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 140754200363192) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 17046683653) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 140202699612375)) (node (node (lf 10182728842672787832836) (lf 3293443) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62125695672361) (lf 17046839422) (lf 62125695672361) (lf 62125695672361)) (lf 56630151028807) (lf 1612345298024710182)) (node (node (lf 10537361557) (lf 3473717) (lf 10537361557) (lf 10537361557)) (node (lf 101167016493206) (lf 126457259802696) (lf 101167016493206) (lf 101167016493206)) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 55528088969251) (lf 3408241) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 120960373522580) (lf 140203907735783))) (node (node (node (lf 9887797121271134814212) (lf 139104127525053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 13422878792) (lf 3020251173) (lf 3020251173)) (lf 106115691323553) (lf 140752388325584)) (node (node (lf 10671546515) (lf 3211535) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607913) (lf 102265856147496) (lf 132504104607913) (lf 132504104607913)) (lf 7896134315035445444742) (lf 1071983720075411622)) (node (node (lf 4228112407) (lf 3440961) (lf 4228112407) (lf 4228112407)) (node (lf 12416622761) (lf 15705260138) (lf 12416622761) (lf 12416622761)) (lf 6375989323) (lf 68727060930605)) (node (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 5839069209) (lf 9372026984762097385646))) (node (node (node (lf 1302663) (lf 140754603065534) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 16912539772) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 15772459235)) (node (node (lf 720660063086346376) (lf 3178785) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466531) (lf 14631206964) (lf 1466531) (lf 1466531)) (lf 1044949476249747652) (lf 128108474212521)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 131957099724906) (lf 136902151184553) (lf 136902151184553)) (lf 62127843434569) (lf 132507057823917)) (node (node (lf 127004935774371) (lf 1089543) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697964) (lf 191321264979996) (lf 132507192074417))))) (node (node (node (node (node (lf 548883) (lf 132507057660081) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 10201636888) (lf 127005338427555) (lf 127005338427555)) (lf 1564735) (lf 14832853149)) (node (node (lf 1695919) (lf 141304359002353) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 11274616849) (lf 1433647) (lf 1433647)) (lf 5570617411) (lf 15504007331)) (node (node (lf 1269787) (lf 3227941) (lf 1269787) (lf 1269787)) (node (lf 33538930286643) (lf 136351522422836) (lf 33538930286643) (lf 33538930286643)) (lf 1044949476249731208) (lf 9150666052579048063176)) (node (node (lf 12953329823) (lf 3293529) (lf 12953329823) (lf 12953329823)) (node (lf 34638710399027) (lf 138554572243056) (lf 34638710399027) (lf 34638710399027)) (lf 14027448521) (lf 9298240007368016167116))) (node (node (node (lf 303109) (lf 1859795) (lf 303109) (lf 303109)) (node (lf 128105521160359) (lf 15301910628) (lf 128105521160359) (lf 128105521160359)) (lf 17114341567) (lf 1576312102153994270)) (node (node (lf 10134659219) (lf 141303956250817) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 15435874321) (lf 12819226795) (lf 12819226795)) (lf 13490495683) (lf 130307766132901)) (node (node (lf 1286173) (lf 3457325) (lf 1286173) (lf 1286173)) (node (lf 846776247694688404) (lf 14631305280) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679437) (lf 131407546245323)) (node (node (lf 11476967587) (lf 3457383) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 14430134419) (lf 61030076833871))) (node (node (node (lf 79791760533807327459983364) (lf 8523833451) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 10200743943) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 140202699579551)) (node (node (lf 12147925139) (lf 3482023) (lf 12147925139) (lf 12147925139)) (node (lf 91882494649641645491191824) (lf 109961363914776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 98531217785703672605851654) (lf 131407277777095)) (node (node (lf 14832378013) (lf 3391803) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 139651399532616) (lf 35737953542169) (lf 35737953542169)) (lf 15906513101) (lf 62129722712141)) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 6376054855) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 15301640199) (lf 7315267629) (lf 7315267629)) (lf 141300197728441) (lf 140752254009504)) (node (node (lf 1253401) (lf 3424531) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 125355600674856) (lf 1466419) (lf 1466419)) (lf 4899528773) (lf 136905372803303)) (node (node (lf 14966595743) (lf 3195205) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 126459138850916) (lf 16711688377) (lf 16711688377)) (lf 14966989007) (lf 132507057873125)) (node (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021045) (lf 122610379350171) (lf 1657386792662171728)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 12080685108) (lf 1384489) (lf 1384489)) (lf 69823350956079) (lf 139103053766861)) (node (node (lf 270353) (lf 17249067257) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 1876069)) (node (node (lf 102815008792731) (lf 3227943) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 109963645616186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 9150666052579047833768)) (node (node (lf 12953329817) (lf 3277151) (lf 12953329817) (lf 12953329817)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16174948557) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 15704563818) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819325087) (lf 14967070879)) (node (node (lf 12013723795) (lf 3162371) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 16107044881) (lf 16040583343) (lf 16040583343)) (lf 15369543875) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3326257) (lf 2214830101) (lf 2214830101)) (node (lf 12819308695) (lf 131954281152576) (lf 12819308695) (lf 12819308695)) (lf 5436448837) (lf 130307900137643)) (node (node (lf 12013854883) (lf 3441003) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 14832787605) (lf 69826438291535))) (node (node (node (lf 7379454313395251101828) (lf 68726792364093) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167055019) (lf 12080021511) (lf 129205167055019) (lf 129205167055019)) (lf 11806208974138999439392) (lf 14967087265)) (node (node (lf 12147990677) (lf 3178765) (lf 12147990677) (lf 12147990677)) (node (lf 132503030849709) (lf 126454038577176) (lf 132503030849709) (lf 132503030849709)) (lf 118211393167559) (lf 131407143526567)) (node (node (lf 8117414157133615939732) (lf 3162431) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 128657222615126) (lf 66524279119897) (lf 66524279119897)) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 95119098552483) (lf 3252619) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 122609976533143) (lf 140203773485231))) (node (node (node (lf 385041) (lf 1720444884832075838) (lf 385041) (lf 385041)) (node (lf 90673421238059478307651620) (lf 15704342535) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7121298999747529801888) (lf 6778806339)) (node (node (lf 88520954929301) (lf 3277077) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840787) (lf 136350717116456) (lf 3959840787) (lf 3959840787)) (lf 12101424440460528091144) (lf 136904835915945)) (node (node (lf 12819095703) (lf 3211591) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703145) (lf 138553766936676) (lf 106115288703145) (lf 106115288703145)) (lf 16040714443) (lf 139104127639781)) (node (node (lf 56627600613411) (lf 3359103) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138589) (lf 120410684874907) (lf 1657386792661942320)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 12885991488) (lf 31339370061861) (lf 31339370061861)) (lf 11732417495893935505438) (lf 1810589)) (node (node (lf 1319057) (lf 17249067201) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 13422362641) (lf 4228243495) (lf 4228243495)) (lf 15235375299) (lf 1603340847750594596)) (node (node (lf 120409073885339) (lf 3424553) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973740181) (lf 126456320278586) (lf 101716973740181) (lf 101716973740181)) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 2885984291) (lf 3375461) (lf 2885984291) (lf 2885984291)) (lf 94905178124557991190806554) (lf 5839151171) (lf 69826572574827))) (node (node (node (lf 319495) (lf 140754200363192) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 16644087928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17114325167) (lf 17114587343)) (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 16912449553) (lf 62125695688745) (lf 62125695688745)) (lf 15369609413) (lf 1892455)) (node (node (lf 6241361941) (lf 3375413) (lf 6241361941) (lf 6241361941)) (node (lf 12819161239) (lf 117661166649416) (lf 12819161239) (lf 12819161239)) (lf 7315497029) (lf 1071986469458690250)) (node (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026805) (lf 120960373522580) (lf 140203907735787))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 1053944579064430763) (lf 12885426183) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744829) (lf 17248788689)) (node (node (lf 10671562903) (lf 3293453) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766697) (lf 138548666662936) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 1071984270166999206)) (node (node (lf 6375612447) (lf 3350935) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 139652339056726) (lf 66524279021593) (lf 66524279021593)) (lf 6376005711) (lf 62129722662989)) (node (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (lf 95509714830349899919622172) (lf 122060220711062) (lf 9372026984762366017710))) (node (node (node (lf 1302673) (lf 141304358887647) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 16643981319) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 6913024035)) (node (node (lf 88520954912905) (lf 3195163) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 105565196386356) (lf 12148170915) (lf 12148170915)) (lf 128107132035269) (lf 132506789388457)) (node (node (lf 1318945) (lf 3162443) (lf 1318945) (lf 1318945)) (node (lf 136901614280873) (lf 136354877866086) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 10847144907794593103878) (lf 3473791) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139100905971885) (lf 990912328639266970) (lf 132507192107185)))) (node (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920688686960707141640) (lf 14362386518) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691405471) (lf 16980353181)) (node (node (lf 1812111379) (lf 17249050865) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1785873) (lf 11879702695) (lf 11879702695)) (lf 55530505150531) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3195179) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 138550948364346) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 109411845445267746617638954)) (node (node (lf 6644097059) (lf 3539301) (lf 6644097059) (lf 6644097059)) (lf 103916399648923) (lf 1728707) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 140754200363192) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 17046741118) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 122610245099679)) (node (node (lf 99516071190675) (lf 3326211) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 92369177608216) (lf 62126769446957) (lf 62126769446957)) (lf 56630687899719) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3522869) (lf 12684861595) (lf 12684861595)) (node (lf 104465954029718) (lf 128656283091016) (lf 104465954029718) (lf 104465954029718)) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 55528894275619) (lf 3441009) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 14765555860) (lf 132507192058063))) (node (node (node (lf 1286289) (lf 140754468831452) (lf 1286289) (lf 1286289)) (node (lf 4094009387) (lf 14362001415) (lf 4094009387) (lf 4094009387)) (lf 141300197744817) (lf 122060556337312)) (node (node (lf 118208171532435) (lf 3244303) (lf 118208171532435) (lf 118208171532435)) (node (lf 7084346957107568115856) (lf 105564391079976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8486430125394151096454) (lf 132506789404901)) (node (node (lf 6375858207) (lf 3473729) (lf 6375858207) (lf 6375858207)) (node (lf 12416622745) (lf 16107913328) (lf 12416622745) (lf 12416622745)) (lf 6375989319) (lf 68726792429645)) (node (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 8120885273) (lf 9372022478413690945710))) (node (node (node (lf 1433735) (lf 140754602934462) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 17046683655) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 15369789635)) (node (node (lf 828750302635278484) (lf 3211553) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466515) (lf 125356405981236) (lf 1466515) (lf 1466515)) (lf 936859236700815496) (lf 136905372803273)) (node (node (lf 10625473221738958618640) (lf 3178833) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136902151184537) (lf 136355146301546) (lf 136902151184537) (lf 136902151184537)) (lf 62127843418185) (lf 139104396091597)) (node (node (lf 11745435815) (lf 1187845) (lf 11745435815) (lf 11745435815)) (lf 9298023808194401697948) (lf 1567320846287601692) (lf 141303419363505))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266a6c0c36105e60c826bfc7a50d7535f625086949af7165c4584d79913e217a6bbc89f10cd35d6421874b10a535ce4fa886e9ae319b43a18694916727844594bc5978a01d26b7c7250e3a14b42854d6d90861d2c5d54d6b81760c3a6b4c34905d20edc1864d678c7a2a82467c8cf00b92e8655e8797156127565d089d49acb1bc41ab8a889ac7101c1d54bbf8c5a2a82458c8b1177d358620383b508e9357e54e86291541357621384769ab70f2c42a4c758b4631d24bbcc490d2d0ffe4ef897687fb0ffc03283fc9ab316742f94c6d9142355c628877f18d9355e43188610c3e265266dc58f19b535561b18d53840608d2628c3f518a135462a385430d59353e3e082070dad35361b183389a9335246a5c6190f06217a6a4cc711a89351e0c6861b0cc1351642f88610c3631426a1cbed0a41348626d8d209a831534035861b0f1d34fe3e088169a73025c04d86649a6f34dc3c187851a7134f633d86b09a7734dc3c0877f1a73183c03583f510c534de42f886107e6183e308860e9a6b109c43f4d3386f634c60c781029a5f0fc41914d2d89a21b5248cc6310cb9231e1108919118e34ae4ec88309a5307ec19e4d2790560cea4bac9c312e934963188d23899e175a690c7bf0da924e649c88c31a3f274c4184d1d84120cf268dc6550205346630a8d17896a16fa68aca2d0e962892689c27f00d5344661b82249a1f0d0c41c4d0d9a122142685c3431075342662089e298a71e6c6294d0798920c524c2c9f1130934161bc88389a070b041124d019826265a4a9c075082e23844db895299ff15e43314cfd83be1bdc3574cfb8ce633e625f86b899ef19f44164cbb8aae32ea67ac36f190d316e1b78c5a99e70b4423748e585ea0f6c19048c180ea230447248bb91c222ec4c7862699e30f041c84cef90521ce2658c5a3196133b65148cdf144933ae24484de99d30d8441d4ce787ce2192672c77b00d5246e464891a99c71ebc436491793ae245a670cc41132d337e01480271871337625a86ac99b71dec40c49958efe265266ccb9f1275335e17d83ac99ab1e6c669c66b0d71334633586bc999f19ac3cd86ba9907106c6414ccd84061b5a665c999122933263e8887a998f134c36a4cc585560222661c6e71069330625d86b8997f0d8441c4cbd996e256a65dc55910d932e61b98838989f313c4184cb793ce24e265ac621196732844364cb18c52174a4ccc9e7133126563c0806a91e726544794c4590621e6c6224caf8c6621fa656c6ff106932ae17383ac8d831e943604ca98c26329e25885b4994b23144ea4ca3994221c247ac9df11e932864f788cb193f27444184c9d93aa275c4ae4c9b92ba326646289d51061325e3828c4a992b21c42b0886e99270ed44314c9185ea0eb247bc9e111ed323e3aa8c0e9913322449b4c8d988621c2645c7a110d9322646589ef10e1321e16e8476990b0f9c1d64c8385f60cea640c919088e231c4af4c7f8b16205263ec9a70d7531ee25b806a98f30eec42a4c77918e246263ac63b0a3a17e2639c6290be531c63c2806a98df1ef443e4c6d8c3a217a635c9d318d3279c4f24c67915220d2632cc41126d318e31a85d298c318844384c5f85e60d6c19d4c5d8b3618cc2e94c37986e246262dc2dd08f131663c986d698ab167462a4c578a3e17e262ac6010be524fe464893e98a7232c4f7886e98a30fcc0354c4f93a6279c49c8310989b0bcc1ae833c98970ddc41d4c49933a24f2623c6150b6931164378c4393a231064f889ee987f304c4e84c3d93aa275c4df4c3b897a1ae261cc66b0d3130de4e189d8986b0bfc17e801e921f273c4874c33871e2516465894498630ba4617c027004a0c42616c367107130ae2698c1e98531bd4613c4b50a0d237603a88b511b93096370883498471dbc43048b5916a23dc0854c2189a61b624b8c9cf12e1307e2cd85d497c32f8449c4c1d85e60d8419e4c1b8dce30664528834982f0fc443047a7898619cc3d386b8924723ec4db8922982b0ba41e0830c982727c44d04c118a9201aa607c66b0d2d3036447883897db14fc5f64c0b8b36174a604c97713be2592603c6b10d5e152c3be806a97ef15cc5fb4c058fa615cc0444c0384a21cfa600c66d0e861c725ffc7b50e7d2ff6336874b0e352fee336874b17561c6c5fcc9e3135727c44d54bf7855e02225fac687003d2fce336872497e3150413b806a97df15042fb4913934227c44894bed8a82217a5f5c82b073e17ca5f4c68710592f9e340882c97cb1f0c443887a97c726645f0c9e713a5269e4e189a6974b2e940054bdf8e0a20d25eec30d17b706e43594bd9886a191c4414bd78b4220b25eac3ad02e617ca5e9c11f0be52f4620f83ac933b231c4ce4bcf8a9a1cda5e6c68310592f2e35986ad0df6078a307c60f00d52f261f58bb4978f1ce439f82830a8201aa5e2c8dd17870174468c8b511a12f063ca86ba977f22bc0054bbd8d12147c39e4bbb8d121a2c00f4bb98016017445789df119d2ede25585b4976b1ddc3ba806a9767147432085f097630bd41ed83ac975f20a45ca4bad8eaa2eae1e588529753134c2e84ba78a3212625d2c0751166278446e4ba391ba01d25d0c851173f23144f44b9d891e122c39b4b9b86d2040a5ccc1fd0db12e5e06d85d4972b080c36c4b93819a16ea5c8c02d015204f4090807700d5) (q (ReplayFast.packedGroup 6 0x3b8e3b5876d00d53b865da88609dbf09241d548db91b601d276ec27704a93b6e05d83d3061d3b6609b830e917722ec03a4ed78ad61cda46bc05d1322235a76ac7410d653b4e4218ed18e8a214a74cce990fcd3b3e37d883a9d9b063423a4ecb9082214a764c2dd0e063a72459c8b300152346161805d11a224aa677ccef075525a64e789689d8f02d4187496793c2259a762c3e110c13b0e0d381e8835f06bc0d683aa9d8312ec36a4ebf93de1fa275ec04902053aee024850693cb279c4f288529d7309cc1d54eb78f8e220a75ac58d0cbd3ace3d2886c9d6309441d54eaf85ea0eaa756c1df11c93aae26585d09d5318f44414ea78b4620b2752c0491a653a8e2bc84fe9d431bec41b4d678eaa3a6a4d0cd67134120f6382883c9d3f135431885d09d3b22ac2c888169d371fa474cc85318d226f274bc4b30d593a561d983ab027e2f1a749c7410fe133963b787388f131df467247878f0e01a43c4496d93be25b2748c6970d3619bc2514e8f84060ce26c3c7430cda361c6ce4e8d84120d02745c06700ca1e2a744c59d0c16218c743cd590be20a0c09f8bed00d53a1633d84d10db13a0e31288709b231a1c6c84e37903a208471b886e9d030b0420684469b4b0bec41683ab076210bc6d24e7f885e2fda73ec6190c3601aa73dc46708ae0ce273cc06700d20fea73bc173087539d63a287e69ce720c461f86bc9ce3109406b833a9cdf2c641dd8b2c939327244124e6d83a61aba662c03f198939ae3e2843310f939a637988349ccf29940444e658de61ad2731c59b0b713986218887c9cb7071472d8dcc9cbf05bc2ec4e5d8cd619b45b948db93be236a72dcc490619396624585229a031ae468086949caf00b40a489949cab16745b14e53805a00c42de4e51829216e2727c2e90619393621883409c97210c3a588509c9321044284e4785821fc2700c09b012a12ec25f8e009c8b19ac6fc431d863a1ac2721c2fb06810ea61d4882c9337275c4cd48f193ae23c271bce3713ed390644888389c7f229c6614e3d914e32e271dc6f310753786420875519aa3784428497393ae25ca5ddc07900c2280c5228bba9c73031c1914e37934e1ae271ac4bb1c2538ce423886e9c631cd41d94e2f8f361e5c554868315592eee0da8bbb04a937f63b78dfc986b30d44164e2d86c611e261aca03148a30d2715c07700be0bec17f81209c530bcc4164e2785f620b2712c6051541386e3348bf51c362aa2711ca890e0a14126ddc7931b7538866e1886c9c3f22ac4528a95156a369e1a48db71b4d38760fe86d69c371e6c35c4e1988ae0c8270bc4070671385637c8c2699af101c2068cd69383270c4e04da79b4e2a32709c59b0ba1384633d81df0dca1ac2707c40d10dd383625f8cd29c171d0c6c54e098dea206246fc8df00e9381e36f86ac9b2f0d5c6cb8a889117222c69a4e058b362ea2701c8430e8a2142700c4ff153137fe5fc871c9bfb20ac28f8bbd075217e26fdc601154137e63aa86949bef025c04a8379118937d60dc86969be71d043574df186ce11da6f7c097012a177c54280cd06e204126f6c845078221526d6c3491061369e1aa8dad150a03540668da69bd716744164c79908a31e2613c09b012a309a461cbbf118537a638088349bcf177c5424de58dd21bd4554866b1549230e461807b00ee180432449d590621d544ea4de39b861afa6f0cc1313c537663f389ef93de359e4f889ba918b033408248c39ace2af430a8ab90c4217ec4628ab511860d0c6db8a950c9a210404c809708ee11e420383b510e2371668488549187230c4628dc49197342443648c39bb22ac46b3861515722af442086210bf6026c04c89d113a6232c46189ef13ca21b442887930e82193440a4ddb93aa20c26eccd670c2a2ae44628ab5157a21042cd86210bf619346ed83431bb20bcc17d8a8d15220f046efc8551bbb32644f44dd99082377446589ef1bb221b26eec343193d376e420859b0132025c6ed89e313ca232c46189ef13a621c42038477152a36dc4184ddb8132025c42a8851076a1d543a28479154a2ab454a867d1ab620b41798a8c918b23143268838918b359c55e8615157221042cd86210bf60d9c1b0836b152a2a3454483cb10aa278c4f488cb118a27bc4cd886d10e21e4c2068a9105f6376455888a50136026441a86e7102a1bcc55487411b9a2a926eccd9d0f362ab45e68aa89baf025c04a80db06da040a6eac7950ce61ae26e9c2fb0755368625d8da09ba3101c3f4879310f936de04b809506860d546db4dcf81b6307a6e6c1c5181d335e66b8a909b3b211c6ce4dcb8e821a526e4c09b012a371e26986ed0a0937164188ab49b8727d44d2c9d71349370606d8dbf86ca040a6dec737155936ee3cd879715522ab46dcc6830e6d36de5428db581b6040a6d9c01900361a325faca4514061a145fa4db185e636be33d882c9b5b025c04a834306aa040c5424dab838a30e26d4c2c10445369e04b809500ee2914072835f0209369605881229b470b043f44da18f261ae26cfc099012a0dac6a94d9d8f2e21b26cdc60b0be136661da88649b2f026404a83431aa536565f186969b27082436e4d9184121b626c7c60510c536363c588649b1719b434b4d898d1a20b24b0c9f90892232646489609b0f27bc46589970d2d36163d286b89b0708443f44b9f973e) (ReplayFast.packedGroup 6 0x27cc4364f878ae613727c2cb7d165e2ac45198d44945728ac5548b2b1a8a2dca7c1c67b0dc21b527c0c4b5168d3dfe2cf84af09313df633d86ac9ef71a5c5d1874d17853de620a841317893dde414833a9eeb0d344184f73946e2ad46a28b7e87731b9c41b426f90720d9c1b68ac48477070c1dc82bb047609ba7b8c36d10713dbe6ce8aec9edb23b44694f658dda20d26a2cf650c3e18745da8d449ccf2a847334f6b85d224ca7b4c37f107109be3a7826e9ecf21245b24f6590be218c1fa8bb49ec707b41114f6185fa08327afc74110bd3d760e28b58991310346448a0e9eb73d6c1a9834915b53d6e56f834d15ed283e1db8a0e9eb321245894f5784861cea7aac2511d293d4e06783ef06453d463c4806b1e9f12dc3594f4d85520ab40db4f4b84a23b8c39c4f499dc61cda7a3c0870ada3d1639f8a0304a53d0e37486d49e8321144218b189e7f15c42b684989e7b010401e85d49e7715c42704f3990862d726bfc6731afd3cc67988f3797061d2c5b84f358f2a1c6a799c16d02413cc65c18f2b16e13cbe72e874b0d293cb64e589b31e5719b434a4ec39d862df43a58b6a9e531a2c793c2f710593c96422884116413c8e2cf868910593c860b880e49e3f12c427f4f1d894e13fa78dc6850da93c66191832905ee079278bc095009d3b0e3a2875516d13ab651b8ab500d52e462ce867d095e147c2de8737140617dc3b88b909a932bbc58e8b0714aa2db25ebc01d0366148439f4a818d121a2c00f4a6d94d229b45894a7d806212bc5284a798b76052c2da4a7585f22f5a538c0e1067529b642983c115f929a64228b1294cb0b8413e8a6184e21ce252ec48b09562912517c01905f228ba52cc8451bda21443aa8afe94ab0f044228755147633644294a51807a00fc19f4a4d8bee291403381209493010401f86dc948b1cdc501879094871acc500c1a7140128fe33e87390d5e06cc5004a3b838a3052517c0c7143f0c94191827f03c917962ce851f0a2e179425c85b494271bb441d4a0f85d20d140e2830c940f147c24c4a038e6e09dc39f4a0184e6078a4fecb9d0cfa12dc290873693f7070c60749e79146352200fca33003d278650f89e693bf285c4f049d79476277a4e7ca3713ad273651f89ce939728bc4e649c99436272a4e3ca0f1391270e50389c6936f28ac4e149b3944e26da4c8ca0b136526265098990930f288c4c4497b9406261a4abca0112f500ee015803a806727f401940218042255a4f8c02f1d85022614e8eac809f00ac027404b8056012a026c02b0099008e04680350045005e00b8088802b005404440138026022200fca75003d279e530801e93c3296400f49df94fa007a4ebca79003d273e540801e939b29c400f49cb94ba007a4e4ca51003d271e524801e938729b400f49b794d2007a4d9ca4d003d264652a801e9313299400f4987948a007a4bdca43003d01fe03f801e80fb01f400f40418082007a01fc03f003d00ee01d801e806700cc00f495793f6007a040c081003d00f601e801e80bb255c02e400b92ae002a497c957125d01d64c88074917b264445e49799322261a4b1c99112f523564db88d4917f26dc45f48b9936e22e245bc9cf116d241e4e7890691db273c47648cd939e2332178c9e105e1253e4f089b2929727844c4494793c225e248fc9e1123d24164f0890491d7278447548e193be238249ac9df129d24764ef891c9217277c485482593ae2092052c9d7014924ce4f389c89263279c4a348e793e2239a493c963129509be4e1826e904b272c41248e7938e2092471c9cd10490bc649982f091c324c417848d9926a0bc2137c92704dd029647380a480eb238c03a48d591c201d202ec8d900b9234e469805c917f235402e400b917e002a45ec8bd001522e645c800a916f22dc0054c038d16300a680c66b1a0134ee4508d3a97f7210c5fd48af804e22ba739c66b1ce53a363ca8cfa8d8319cc3604e7f808239fa742c6e31d0939c617e8e8c9a9f0d947384c8585ea32126a3c6871a9d30164518d4697ff010460242c781220b1a2c0c68317fd0b1604882c485930244164417f811e05fa05ec02501790b0e04882c2839b009c0e641c9804e07220e5c027039507d601b81f483ef00dc0fb44c580721312263c039098d128e01484a2808f024c2c040238046011a78ac84117553c4e420886e97fb210c5fe4f118df220ea761c2731d853b1644e8ec49e1f0dcc4724ead81323c3a72cc36f1d5933ae0208cea9b3f1bbc6cf44e18082138226ec04109b9137e02084de809f00ec02745938136164a068c02d01a10b8604c82e085bf026416f42e581320b920c8c0970321012e01d804a809b00ec0264bf780822fda072c03d01c90b8e04c82e283d700bc0f5420d807e083225cc031097107a601781e883cb00bc0f241e7805e079a0f1c02f03c5240e29e8e58915f19ac33a86770016072c45789df12053c3e13882e29e1b0bec7474f0b80d21012784c4db0db93c1e0c7866693df27bc4374f058ed22182781c5750ace205a780c8110ad22062272c4e50fcd3bfe29887e69dfb147434187c90e6d3bee377883a9df301242824ef78b4617424d8c9c313613bd6310865e9de701240824ef183ba08da777c7290d5d3bb6186893b93ae24ea4d6c9e713593bae09d84729dd327944e94ee782da0eb2772c58f0cc5))) (q (q (ReplayFast.packedGroup 6 0xc4434b80b7203d439e373883aa0ff0bf483f50e58786438e3ae88529b07333c3aa8d83181d438616382670786214a86fc6e10d5d437633b81ef0d754256341876f0dc6425439c50db8b6a436624590d78a7a12e2748c9671786070c74850d5a0fa16f282fc6e320bd434e30585b4a00306e480050d1896a4332867c0b50b7943362cd85b4a19719ac5bd50c9819616e2480c90102fd431e4f98c69186540fe0d1903ea18b24ec18750c390920ba4860c871217f27cc85ecc69126237b4429906907221d6c0969054a05b235c49283c105d240b253ec67d0b3a16e42da882d01820bf453e4edb9db6415285dcc9510de06ec0ad829520e72e8c3cb9072a17314f42fb4a4d8b3a2bb4505886d1b3a1e4c3cd8aeb15d21a0c41682ff05fa29345284cd999b237b2857ccd9061d40b660a902d215d42de25a85ba948716745a78b4b0cfa20b417f82fd13c229f45218bbca16b0af43ae87e8a16700940138312a16302443f74fff84721e4c3d1823f124a235c5558fff154d42be1ca81bb047d42b63af84a2a1571b8441d50a986da20ea853c2ff05fa277a852c5a31751428e1a58d6b077a2f0a850c40d1f270edc7c9509f881a21c284ec4bb0931426e7dd8ad6972315ac2914a4d9722147c5269083a10617c284cc7670d59425e6358deca12b280435750938b560bfc41650918dbe19ec3bc86aea11f2dfc3368b6ca11b3dd45c54dab8b6a40cc24d8dab16d9422e2bf87470fcd422617e90878d1620b2842c2fd17cd131e26385ca9ef71eac7bd508382da17da480c8d51201420610586dca0ff081419c507d827a02a40684e538b3a182c72985b50b7235642f880b5027a02a4090848b0a7a0c3c0428077076a148c5da88649db30ba476c4f7b838a3dea83dc6e3198d349e06d8d271f7141e63b788649db30efc76c50778a722f0a83acba320e7247c11f50718ede1aca837c23f033608826b5c2e9077e35aa836c9d9134e1afa835c39504721ce2834c3c310a609841c75067882a104c5d150658ec227ea831c38f07260bbc0855061951a004c00b8015138d28fe51f882ca0bf19ec66e505d896a34f282dc59b0b7541662fd85b8a05b05648164fd785d23f5a619c2e9078237b4429853918664154096813707220c3c82bc93b129141562fe88bf1315414e09b905192720c3a827c5390bfa263402e89390779413600a8990a09700544e74c3385d230ca7b6cf6d017941265cf88528e33235438c88ef000a02f2823c2db103141163d28b76a087036c19d8c1f067e0bf417f85b5091200fa820c59d156a28dc5b690370cfa2e4406580c10b6a1ce44e784b7048e01aa81fc717047d40f652b8f69148d40ee4188ab2a07312d435a471991aa2e8c4778feb017a028404f88250e320e5281bc59d0b7140d634186d6a06712d42da503183762ee2817c4af0b6940b617483bd061e22fc04f88fb021530ce1de8261186624da815c5a31f713cce305885f10c616747998e86a05319b45815027960a1e6c580502596061e5c582502390c621843c2860ea043142c4a38ba2a03f19c433788b2a03b19c40fb501b856611da80cc67d0d5d405e0d68252a02b0bf417f89cca027036c80750118b46403410485d90c763fb2807c4d30ba9403610484db1fd9402e04680910449402614782990439120e2418932a00f28dc55a8d3716d940160838390a00732944a4500189361aca6ebca851bae2a727ffc6830e713ff650b8995176a3fd27fdc79b1655248e0858923047d3fe65948fc70de61e6c5974ff796d61e5c5b44ff5965a1e5c5974ff38b463a1a7f8c68b048e1ce27f7c16708e93fb600b8013007d14b638e852d0e493ec635886ad034a3ec27f5c8f7123e08fc1ca8fe9813e042a7efc67b0ece3f7a7f3c47505661fc27f2c67d0ee61aca7f1c67b1fbf1b7c3574fdd8cda1d3438e4f7b8cda1eb47bd4f6f9ede182c43183b510be167472983851fba3f7c7f08fe31a6e1dbc3bc8aad1b3a2ac27f1c59d0c16394c5528d451a762da46ce8b6a9fc3071449c8e4e9fbf16743058e53156a3dcc69d8d9d17093f76305886310be0a0c2ce8e5107f53f6e0e2869a9edf182c43183b510be167472982e9070a2a245778e871ede27d47ec8f5b1e670fd46288bed0a9617dc79985bc9edf182c2ce8e5315123a1c3108871081a2b7c6a28d3b1ede2baa7ecc93b1faf0c3c7eac0b50b71237604f812b052a2372743c8631d0e217a7e9c56d12053a26305886310be0a0c2ce8e531d123f440a4806b17da17dc799c0a91e653f462ce860b0b713f3e13f81e29f9b1ed436a4fcb869a0ef617483bc9f93069c3594fc796521b845954fc581b603fa7e1c40d06a6328a7e0ca17152a2cb443088630c3e2ed27dfc76500ba26d27decaa714d62f127ddc59b1f73036c2e94fb783e207bc5d24fb58f4a32ca7d9c6b10d5a3ec614081e29f5f1e5c5af4fad95de3e4c5c24fab8582111a7d4c5b510ce12dc6284fa781b60cea1dec3bd1f4b07041864fa3844a088c0ca81f69a871dbc6a18e7d10bd3e8616087ee9f3f0d9c5914d438f0a19f4430827f04ea1acc39c873d095e15bc6a14f9d87fe233a7cdc59b1cc616d405a86a5061e0ed44334f99919227e27cbc6f30d5d3e5637c88349f270b041a2844686ff0dfc41f4f91821602f447688f89f1f12fc59c4f8d8ce61e947c5c9331f13) (ReplayFast.packedGroup 6 0x285c87f8a2b21fe212417488dc943742ec87b4a178046285c7298db5070a361c64986211e2e21241a6883113a2310450d8d37144e1e5c437907b169637042cd8c051ef6174c07080d0a0f70d3441889d3135a3f841c48c00944f34dc5134f6f806a00dc53381c50441289e1a68a269a73024c8584d379fe6188469c8d371ede2d22803c84908263ea63d1886e9edf3dbc6028c718f0631c250dca1b0c423ea42ed9006a03b402c0e28aa2a037063c1b28472a00f0e147998b389437176c50d4fad8bb62ce27d4c09701362a8430286629ee7050c3334f6f8c2a166c7d44d879ede3eb45b681c51b0e3dbc7b9402fa03a19f43b7802f00621aca513c615144d3dbe1a6883113a231046ce88c31fe621241a68f6f1a8a2d72461c8c31a713fce01680310c2a16fa461c0970136230c3334f7b8c2a398a729cb8516823c5c1cb8b511b8217845694dc1831e37021cbcb410bb62e12011ca17004643fc1cb8a2b970e2ccc846840d193a43da1cbd0ff072e43b487e90ee872f43fc1cb8b85221a2cc21cbd0ff10920e5c886883113a231044368d9d0f261e6c5968b2b212a2ca47f088cd876a3f021cbc8492209008e50b8385004623341cb8c931715264e3028ff2872f1884424834d1062274c4ec89d1196e24c463b8c411456264c4378c950f261e5c3cd87a317022de434190a515ae0e5c0c78b550cca3dec26985870b1a17442d185a50a4229126b5c61510c528ae310834d1062274c65b82e9070a1854729865d14462a842c68c5110c523365c38a3315620e147998b5e8047138c50b88491ad628ac53d8ab7171642341a689d313b2274463b8c4110e221b46ce8407082a104c3c9879b0f422e0446f8ba316f22334487868321462b5c011818f06ca406c7d14a2b9456401a7d6c68f1f5941ce023805d130528ae424834d1455407661183f513cd401e1c28c929f5b401c5b04c93956a28dc7998b60945720c44e88c4110da36743c9879b087a18545158fad144f289c6498fe0944f2da45138aa51a893eb625a867b0dc634f47d981a50dad35ae4248b85170e0d346518a331562101c6b58ad3031e0d9423983f318a239f42c686669ad73e1465b8d6a9f0b0d3468f4f7b8cf641ea6b5c34d109226642ef8b5119660d346b583bd082a10f45578a3114e643d47c28f7b16d5285e42482e9203a440c45690ff11bb285c46e8fad20e629dc5598b31081a43e2839c6211062274c4ee88c921f643dc5918ac50bb62c948158b269f5b237487f884905d2441c53b8ab316622d0c20683b7058201147d6895d12b6256448b893b126231041128223077a0e441c78c9510de06ec14c815b20e5441e41889dd1192441c87b9108a20f103488448dda1fe21241748b8514e62abc597840d076e20c44e989d1196e24c4620830f07220e3c64a886f02b6237250bd0ff10920e14883910d1662285c54a8b231062442c4e88ac5188221c44368d9d080e1e4c3cd8b2d16561a0c88785db164a036c26c8e71214e29241a085a70416174c31a900ca21f1a0c36e86d504160824388876f0e72094c13a861520f14436424840d21ee3e64438510b90923f0c884c5e11645441e4248b85220b3f0c5975103914636d2880c5db168941be2ce86010be2197c28e85170b2536d65a28b8b1e2e178456b818f06ca41bc6da8b54a0df2d142ed8b8aa03b407483788ad21fa43fc87690ef927e32dc4ee895b21dd43fe1a68345166143b687e884921da21bc4fa89f9194a2324877c8311f5943b6876862105d20e143c987970f36394c87790f2a1fb1034598834d1062274c87dccb7081a188417483851ca62c9a87ccfad076e42ee4ae895b12b224ec4988c41077a393c1c890bb071d43de1db8faaa1eb185486850f3964e283c5ac50ef96ba42545ad50ed970a0d3459783b71fc22dac174883113a632dc18780b51a3141be310884911462e2c5c3908d13a627644e88cb7126231dc6208993192a21bc3cb879b0f462de48528ad7072e2d5426980db0bad0e5e7e5834d156e29ec31084e310920ba431288df17462d8c466891f004618048788d5916de041c0e2906f072d43a60cd823ea14b18842ef90a4932727044c98ad706ca063c4358407069a18845b1860121e2197c5b785791fc21fbc1da82b308dd264e2098415196e269c4cc8ab9156e29ec073804b21d22de487688c11326177c31350ed8c46157c5b18b5519aa168c8778b6ea1d30d346b58fcb14722adc53d862105d243b48338f7921d22dbc37185df16aa134c2e885031b22169c24689d6a1e318042ce9032a1df180481950ed8c42188c852cb63214a2d5280ec849203a21c44fa89f9194a232484688a31eea3eb659883b71f594076206901d13ea329484688a3166243ae7ad8830a03b1034209841509c62124174886d0f2643ac5998b311eb62cbc50a8a9314ae36743cd87a110622cb4595906711be274c4ec9095119a243c4cc8cb718ee2ca47e581c51fc20efc7bc90e90eae008c34b901d044143ae424886d0f26104c20a840709c60ba44518a7b156e2e2c5c3834d1b3a1e6c3d0883117022de483388df13a6276434188cd121e32dc63b90a315ae008c0c783651f460acc23783b51fc20c3c5b780b50dc603fc36b86d501aa082426689d6a14732dc4cc834d14722adc53d82e9214643a45b785df20f62d52874c1c50eae)) (q (ReplayFast.packedGroup 6 0x2526206902d212a42942098621078221241748ded10a643942fd87410eb61d1482a81271db204b449b8945072a25243119067123e08fc0d185c311cd290e56288a904dd252620684071292398c60580a71f7603424a4cb2516920d9c52148cd9d5a233238ac849129227d438a48cd9a9223324bcc8a91ee123361e082e912f227a449d88cc92f32abc5188c328bc70f0442482e920d6178c43889f513e624ec6348931216637b442990e507221d6c6da812d205a415238cc7550fe1178e83585e31092278c620886d0f421e6c4f589c11f460d2c20984151b6a0f044bc87551f8e1c6404980910fe11c664f489e3128a27ac4e087189f8f295c454903c8e33266c0e286970cde19c47ed893b05d20c4c85989171746237c4b3901f121e02e40fb871900b60af425187f109da087a2f1c8490782214c3aa87450eb643946f68fa3082610546da902d214a425442482e920aa04dc09689790f3621b44fa89f312762694498831321ba0e542f1907492f30d2c1a18fc704dd178e10b81bb069620bc42482e90f4221b44f989f7126227041ca87ef047e15f449289790bc53f1e41d88a91f8d3e8e20984151b6a0f0442482e9212a40b47d189e913c624ec4a28c41182a0c3c1de886d1b3a06ec3d08ba3123e08fc1ca812b1fd540b646e8a929f4721241e088530e8a1d6c6f690e51b6a429484a84131f463de43d0886d13ea27cc49d89312059429646e8a14a12b237452b4fa38826105442482e91db204b449e893718ee2514620839510da1e6c3d087e3212a08fc49289211f4601d284ac1bb03360872835c3c110920ba45188aaf1d5a21c44f98c69126237b4429906920d60e426a4c3451a9141ae0968fff8a724152756c40d1a932374597495980463ab46a4906b12b23ffc31083c110920ba45b0909513c625141c8810718a942565b090ff078221246f688530bf61d543a28b6d212a2dfa835cd4912b23ffc1e082e916c241ac4f4893b061e425e05a8e0aa0d725647ff8ab3146a30ce4248c329a9335244ac8fff06962b5483589eb13821034598818f10d618845b086010cbe15e484b8b6d21471d543f35097a12a39d45bf506b878221246f688530eaa1d145bf8b61212e2db26a4c9591ffe0f0442483851a9241ac49f89ed1bda214c3a28b6116fe425e2fd840d1662188484ad0371ab243c483e818f20dd41ae7ff83c105d2400e18780b520053ffe1e0884905d20d3441889d313b227446348cb7126227046208ded10a64394859830d200e3b643a0875b0e8a06ec835838f10de1e6c7ff506b9db20ba41e090b3109221ac69c902c8e2b0e3c38a886ea09f274c6348ded10920f044298cb7069a410676c904ea007382c5b04fa3921e00d47d14ead804625641e0884905d2400c1a68a3515664304801834d06962b541e08849070a3ab449b893f188227b44368d9d1bda214c3c98b7f0bf61d043aa904116c13ab62039003069a0f0442482e9070a2d841a6834b15aa0d0c705859d0c0202d406585b5062607145b684b71d5a41ac4f98c6910a61d1453e8b7ea0d72db44368d9d0f262dfc3b99040a00741ac8014927924e27b2835c3c110920ba41c28937127e251462089ed13ba21c44368d9d1bda214c87288310f261e845bf87410eb628d453b8ab31a9219f47bc812d20d5400e1e0884905d20c3c05a8e0b200642544385003a00642564fa8ca5211b20c45b05003909221b46ce87a1182a06ec1de82e907820c3c5b0900310623b6484b5003882610544248b6114c62a7c418906713a624c47f5495992b22e127e2c18f06ca3f127fec5fb1bba37b24acc34d07820ba4466834d1271233618780b51c162d7a011c023119a2bc4801862111360e144ac8ffd15c941ee0c78660a007226c687895915be0edc206884905d221c44fc88c913ea24ec1878449016a05dc50dc89b0c2a16fc33386610ace150c41a84f70b25256644d8c2c919b008c42482e9119a23744ac8a7b156e2e1c599840d076e0d1450d4959a006226c31083851ffa343c4ac8cb712b62c9c629c40d21ed256644d8849164e43cc20690f7184a25646298b5aa007226c310838516be3ff6302866110be218c0a28fc185060fea7cfce630b76184c7cdc4f11ca7122425c4e0b8b3a18042dc4d87927a267464948cd8046361c4668b871b6a2cca519c4910ad61372466ca331b6a226c466826e9913186c43148cd946636d46448b29038a226c42483850696382c4fa899b1276324c4668e4e9c17226c4368d9d0f362cac7b288c30c2a3f0442f8e791ffa051433086670ace164a6dac3452219322644d8f950d1e32244fa893b05d220d441c8343221a09bc7cf85dd164a18547cd4c89909221c4436840d1ff220d2519c89b10920e14597840d076e0d14644887116d627d44fc893b134a23247278447042228cc55888350dc22dd46bf8e891a862df26c3c8dd004534de6588b58992707147054c0591523092515c86d1b3a1e6c5b948dd915230b2011c84905d2008c5788a8714962bbc57688dd15be3d6c20683b7194221c4803886f192a1e4c3cb879b15d62ba43418a2b15ce1dbc39c8239071e400c4184a2b876e0ba441889d3196e24c46b4838f072206fc0e3815b20e9289e2ed8ae091bb008c46e8af0942f18d43188fec941735c46708d9c91bb0e144518a0b15123ccc57240238046) (ReplayFast.packedGroup 6 0x214c2fd87410b7216d40a480d10806029c13f85d30baa3f8c3188cea94ab008c45588c301ce012c1a58ddd0782008c4248ded10a617ec3a08a549e43008c45588c30b220f044248ded10a617ec3a08667031e012c52a4dab95aa2b34639c34d1fc130ce3da86d6932728fc1e0840d1092264c87f8a931662285441889d318d232dc6f6904110a503c625a90330b7e20ac07d80f10675264e01188ab147e0f042068407132628dc6198f5f1fc23ff251bc0231156230c51f840d0826101c3f080e7009628dc639834b07822124174893d126e24fc63b894513da27746f688530a7220c451a8ab316862db402281c51aea1d84110822521c224a4495891d178604b4874839498e70d2c51d8b6d0bc22cea51bca3718e617ec4f48dec98e70d2c49d8ca5147620c45b64a378b220d2c45588c307822124639865d0cce18840c68187146e24f449b893f133a31044f689dd10da214c3c98741101e205437482db10622ddc0358dab1e3e166c2cf8f3a946f1884639834b01ce0f0442482e914760c3c05a8e0b0b7e16e425388270b2a166c2d086491e4226cc2ba856d1ce23d245b38f8d16d1264e01188ab147e101c51b8f5f1ffa20c44e98c69196e37b42fd89929ffb406c56a4f5f86860d34239818f15a9264e17483c1080e31cc4c988ab182a0c3c0dc80b51c1616e441386af1596063c23a880d0ccd31ce01680310b7d28de51f834b18e600b40188a371ffa16fa639c0231156230c073804b147e3d7c49f89ed1bda17ec42483c110a61d0452a89dd06963e8c7f5859b0b7241f46398ff98bc22d8248cc58b12313fce2ea857119d53fae2f085dd16a53e8e4188b4294ab22ac46185910dea14143338819101e29542b9818705aa0b6c00a81e29ebf008c45588c301ce012c1a58a3f0782101c1748c1521660c3c0dc80b51486382c4c98fe31f4616e42dd86170c2601ac16d84750c9e196440a8f5f1c2615cc6754fa38b363d7e1a58b390bba2d4c54d904f1061264e45588c30f12185c4c94a559fc6206440786af05aa15cc33e87de947f008c52a8a3f114a10346168b32947f28fc2068615076a22941748ff319863e8c595826f106a0d2c3798b291ebe396a7e3c49b0b693e8e45288c318d93ab64528c2c9d3312dc7034df387e6217c511c6051542288c73e404f831e0d9423b827b080605340a48667020a16440274db58b1e199a629c18f06ca0412619cb2920362b324c9c8ab0f1206344c94c2985b611d252ac40d0046295451b8ab5171631b45984a7d814e034252ac023069a103452a8fe114f929561a6840d080e0ed452a81c51062274c51f82e9196e30a41884a55876a28fc55c8b6f14aa039c0258a430bc22d1253eca7d069a0ba441889d3196e0c3c614c0b51c162d8a53ec89f0c2a3fcc4618a7c97c302d48284a7d90be31b43bc8b2894ab2ccc56b88ab2035293616d8814948716446144a3f913e35aa4c9c475100e199a4acc629132506ee44f8862834718543008b628047008c05c8aed034606ea4a4c25d071d23365f0830e8377292c5048a870782212417481bb15de23344a489f3200e21bc64a87930f2e1e6c5758ae912b227a44f1893b128a0e3c1c8815b11aa01d4477892504ba30541898343013e04ac05e8839068e22a456f425d832e097411f49598d060f0442488530e821d545728ae70b3a1b8451f48cd94122a1c1e090c28377282454383c110920ba40dd88710c4225244e988cd13c625141c8810718aa2b92466c3c11092214c3aa8ae515ce20c48788f5b069e233455f41bb87820ba485f41a3881a2b7c46e8aef037621ac310840d15be2bb41e0884903460d3c55f8ae5031e2bb4300865f0af23a6457687550e8a2b9c57590f120dd068e6ee8a09150e0f044248ded10a643943ad81a320a90ef6314902a833306640e541bb95de2bb40dd8343080e21344248385077a278c6208ae50c022932466cf1715c237042f1c5db15c50ef65778aed03760d3c55f8343080e0f044248ded10a61d543a28ae715d617ec53e8ae4837737745258a09150e0f044248ded10a64394659875b0f423de40d1c83117c23b6205cc02312b2178c46680b903760d0c1a2834b077a36d40d143bd942a25e450241a39f8e0f0442482e9129227cc803886f192a0ef40e2875510a627a44f1899b1276251434b8313071e0e440d1866f02b6027c5d243bd877a290a4a4c3c110920ba485e43bd92f23fe441d41bb92920ef40dd494985d230bc65b90a512b6314a1deca550782212455183bd154e309437088a91526314c4ae895b0cf624ec6348c1510a606e46f943bd8f3627bc69c41bb878221241748949186627a44f189ed1276251462088c9182a0ef41c78391200e21bc62981bb02b61e5c11f8925212a01d24a4c849218e325205cc40d119a178c4a4834b017236d6549821792f22a0a05cc40d06963f1c43583c110920ba410b81c50eaa214c74d89e913d6278c15e899b1276270462086971fb642cc18987e7197614bc8338bc30172407a10bc40d06960d0c4358621078221241748a431d5a27a44f5893b138235247058601016a0c4c10b8e9b0fde1d142bc8db511521972756c40d0c420f044248ded10a617ec3a28d491b6a22a483d4db5881a101c5948a7d165925262f1840d119a0f041748a55129227a449d830f016a382c6a4c8dd164d)))) (q (q (q (ReplayFast.packedGroup 6 0x7c4e58797108e1d0401989570cda3a8c6ce886f02be472441890e113a632ec4cc89ad0d2a1c6c600852f08fe0a4c81051c9801a272c423879710de101c01f803d238f0d0c19f4ea3801a010401d89f513ee266c4e086950fce126c2758ea2a38b222443151c38f261e6c52489b6a3830c8c193837703c946fe4158f3ca37b1a0c36e4d45801a35128ddc625082221ca8dcc88910bd46de0f890090d7535164518d44a36b0d8c20d8f0ca36706fc1758310a3630d8c19f4cd999b230528d7c6830f9644ea8d6c88710f946ae429881b0d2d46a60b480e4a34f1fd433151a58dd633328d1c3c7038e0c5205dc3d301760c528d0c62319c5467e272801ea33b061c23b519b8f4a38ca8ccc2b3102519be24e866f0d31465e2c5880ea32b221c43f4ea39d4627228c9c2031d1e463411651918be215d439b518f8f9a1904441415782aa055c438518d85420b8a8c5c8830ff221fa8c4c365230f036c6415185855608328c1c89b1069460616083cb1d3545fe223917d90a631a44ad4ee99dd220c28bdc1ed068145e64228852a2ef08341a0517582be254a8b9c42710f9243648681f4a2df0a5c8b75171833a0654186516f8516111a838c67d20e145b61f383269f4b0f1c7d24263878e0c341318446a2d7093c1d95169920e072a8b3c55f0d7145964ad8c691ab5458e1278433076544e61e58446a0630704818498b8f2e38ca2ffc8bf131617fa018d13910e100b6857885280231eac46d400f8ebe3f6c29a8850801b00c40168011001e00344c3860122bd438e1e890e2a2c3182c8afc59d0b790f5e1eb915d917e2532228c32508a20c9a8adc47f0a15456645f894d07a9455e32185f0a2ab10ac44b863910fd454e3f384e90d7145461ed83aaa29f17c44c3514d85460b828a5c8a31b1d04c62268131088d4526444887aa28f0e7412951458842225c8a1c62d10fd45064518862a27f07fc211833ea27b071c1e3830ca24f1034893513b849e1ce289ccc951175383e4248e0ea26f21046ad5135831e11e2899c5910a0d44c60e28d959b2a20c2897c17302da0eba896c63717c944ae3378671116144a64e087e8a24f0bec4c45125870220e2891c2c104394486420879b1d3532e64548cb8a23f0714160906b12ba111a88ec60b130d446e44889dea2331d5400f51178ada17da6c5c1c71b1544563b9877100d5444e1bc9111819a0c8a887c4930aca1382886c4c109862e92885c3f707f201aa608c86110be0fdc1fc8c109a27218442f86af029a344a884c3e907d639f4035854b10bd441e744860b10c6217c1f483eb0a9601aa877c27f21dd441608b85f6a207177456c50fd93d2214a87dc5910a0943e624484e0a1e727a44cd8694a1df04fc20250ed84ee0ec2874c3ad04ea0eca870c7e7218f30f441850c382c2197a148c291033608f2860cc9107620a9c76e50bf83be1aba85ec3cb068a07148354fc78cd2209c7e38694a17720b40558301008142ce33687970d2a42c66d190a5933226f2748c0471d22260284ac3cf02fa113a83ac53120a941be4298851079e0f342989072a0d7266c49d904f8d2e4106410830c8bcb1674705860120fa17cc2f285f69437185442f88630506286c03585470cba199c232816782ce064250dc1450292286a815c4310755406e29484a29f9b077c3b9877106420c940a4806a9ebf1a0c7e64de187a21d844294d838ce20bac49944e590821d54335879b1b06139435c8d011bc2268c4d280290a6a266463489bf181e214c69c87e7027209a402e8cbb130613ac02344e58f3621046c1886d0cd61d54272855f1ebe26fc4de899b18d21a54428847d203625bc2e384c4a03714d44b3c96709453f861b083389f4700e47d14f5f90821e6c6c1886d0abe139401c886f1ebe057c33587551a721f9c46d897f1fc21a544ce89eb10a23ff629880469fc3157c29780469b071e6c33588410eaa27d44f989f71336269463489c1181e1a5466f8ccf1b0621444298d390fd209a40ca8535051604e45e188d7125624241618f15039113963cd866b10821d547f0886d13ea27dc4cd89c109ca1a527f0c79b0cd61d547f08d39137e266c27386949fc31e6c3aa8fe109d21f9a7f0c0390f3619ac4208755137e26f44dd899b18d23104607869519be2144429886f04d2128409c8f5f1f472f0c6d54f5f8f361d5414b828d199e26864d087e89e8b22447b44f218d0a1a1c4e54dab8abe31ee0af8ba2978302dc176830e97730f2c1a3893b13360c5418680bb016e208417586970d321d7c3b0849d177129562dc85bb029a31ea521c6fd0092140a51fc673178128de4148f44932712c4866404f802a005c01e402b8056008c1c28a3f109a264c1fe88ab11860f042038a37009e36aa51bc02b070a28fc4268993146e0ff2015c023070a28fc426899307fa22ac461840714aa00ac0278ad480570d3452a8a3f132600ac78b834d070a21341fe893907820d34174830f016a382c6298aca8057008c1c2884d07fa22ac46183c105d23c844f4893b182a0c3c0dc80b50dea290c25a802b0b7e1ad430b878894ab008c51f899306960f041748a551ebe27a449d90029ebf0e1442683fd1156230c073804b14862d0c4248f5f1fd529561a580e700460e1451f884d13260ff44248a550bc2177c59b8f5f13d232947d14f5f8b360f0442683851bda) (ReplayFast.packedGroup 6 0x2a148308e1b157a2a842728ab91c5e22744fa8a95133624ec4d2834713fe33540e28e229c3722444428a9515720d1c3aa83cb0d2a267c4ce893f13d60c3c40e8bac9b6738ac552920b15622aa403188271bf616d424784b90936230c5568db30e861e5470d8abd1122221454a8ab910863cbc4ce899913d626f45d68da3151a325c5444e1ba4162ac43ca8e2b154a1d0c03188271bf616d424784b91186026c04a8aa109ca367455c89f513ee22744d289c1152a386c6d18e238976388a905c8a5118543e644d888f1572139455e4e2f9c5e36744368aad10922a44345868912f620a4413807900ee01ec43984071cce047c71885f69c57230c71588a5156138ae340867f12f6018c03d867d0a462ab44618dfb104e026c04b807900ee38ac55c88430e8a197c454888f0c422a5455e8d9d13e631a442983bb1cce2a4477ac11f0bed38ae44d88c29c03370c4374cd7891e12e2613c48f1d45290603086870cf60c140f4868300f209546fd8aa517ea19a41da8099012a018c5208ab910c621943a0878b113222844018ab5152a0d248988a89040608c2520c829076a01e403b807b07822a441d8811f1ccd022e5208aa90bb62a644618c27154a37ec0454c278dc6309a5ddc59f205d2a8604d80971de929062ed8a9914822a948788aa094832904461408b90d2170403d8077012e026c32f86490c42335c4e88c4113a631a44cc85df0bb62a1454c859d01162eec5468def819a16e25ddca9510d201ec03b80970136197c324859d13a632dc4cc8099012a0d245dd8ab91fa216d405a80c10936129c4bd89ff0372071454486f103fa08c24ffc69910420c42045c5df150a026404b808b00f201dc4ff807b1bde228c455906115722ac442087551bc221c44298e49080e0ed41e9846f20aa0dec0078a8899af026404b809500f201dc03d88310686177c2ed8a8515320414066906106920d3454a8a890de23552520d20b1bf620bc4348a41151a170404d809700ee01ec32f8cd70c91379e28290f90a0d335e2ce85b9019a379a520c9d9134e274c4cc91bb152a19ac2e0809b012a2eec55c889f1562335425d84bf1c022a6424d85050d3206fc5204bbb860a274462089d318d22a54434809b012e01dc030805f00f6213442083cb1e2a44dc6ba84050e8217ec556865f0c42192443688710f26101c2068cd7152238ac2f683ab023e2eec39b51bb914622ac55c84e5156129064e88c4113b2269c35b868f1482026c04b808b1c4a227c32f8ab10e1218843cd8ccf19aa083c43991bb0986103c906c075122207d2905c097012a01e403b807b10620d0c4618e1f156213942ef8ab9150a228c0828a95019a0d2483044ad8ee212b439b85730931482620d9207027a2ec2903c35b0645481616e881087eb0fd45da4977838a25dc5074eaf87ce3aba901c7430e35435e5ce90d6a403232422351ff867a461419d51fd84a21cf28fac325064205248fa51fb85ea0c848fcc3e307ca01aa8fbc2f70d020c9419086af0d6205242a591f5850601aa8f9c24f07560abc39c51f1876217b439e4fa9851a3ea2625c6ef189547be1bb8379009547b61608831187a1fa28f5c54d029a01aa8f4c7bf0c6215da8f3d1e50c3639f44ca83e910c14796431885f07d626528f1cbb507f2218a8f0c5910cb9477e10086d69afb1d7c6be493587820f4420b8935119d47763e9842910f9476e4378c9502ae0a3c5d151d98b2222ac33351d78052009c34d51d58dae1b5426682090081474e02e89b50ec547464188be31ae1473e06380cf0245445e2ce91171ab147365428015002e004c4e1510f8a0e443c28151bf829203428a7c7951605451e2ce8e6698230ed4227400d801a3042883c00d220d44260069108a21700348854a17801a285a027c00d009d31c60068c70a22b003488a4ee1801a3b824acc00d12b13f360068fcc9a2700346894a55801a295285dc00d2175286e0068a1a9d0f00347435023801a408a821c00d20854036006900c9fdb00347f65011801a4042799c00d1e653d460068f509a8700346a14f4b801a3d2a7aac00d1ea901fe006807e9e9300347a4407d801a01f201ec00d007929460068a5081030034040403f801a00fa79ec00d1e7901060068040949300345244789801a1e2273ec00d1cf93a560068e949dc700347714d57801a355a6a0c00d1a812656006899498db003463649e7801a279a628c00d18a134ee0068d3a8c1f00343074bf1801a2fc2603c00d180d2f2e0068bca80d700340354bc7801a2f1a5dac00d17692f260068bc8a23b05340a083ae9d47152c25c4319801a453c4d9911d063220ac4bd85b50a9612e48df8995176a451c431889b139e3a8c44489cca37f0034415911d1e7a27842dc80cb0292270c43185df1136273a8a7c00d223a0c6441580810ede1e0c291914f001a020418c876f0f06148c4bd8c71223a20ac03e8f3d0b7204f40a485f710c622243245147850620ac653878a930f00348df4319a23a0c644c351278a7a1482632c275228d115e13d82e28633003442f886508ae277c8e5801f105201f48e686212372226c4e689cf1c16470c893831918ca21ca18cc3b505ce02d418c89c706920c3a22bc00d08ae119c52851cd905617cc5f5813f0241472e30a8d78a39309cc12951c3801a470a810c141024531ee2ab8c7a9d47)) (q (ReplayFast.packedGroup 6 0x36126d3c8451b4d31ee0498c7a9b5700e46d5503f8d1647f2815c7c72379406e1b1913e88ff11fc80d501785f640aa7bfc261207d319633f8f7e984f0a9480b40778ad601da351c6a3184d06ce0d98c64a393069c8e44f218d063c82905c5030aca141a8f8c05f002a004c00b89b6a377017c00a8013002e277a696cd2d22b946a605691a8a2bb017c0098017002a292287ccaef04062dda662c05f19893fb600a8fec9fc30db47884fc987c2218a721c35b084e0ce2712c3011059387e2cd882c9c2b240c2f84dfb910a20d26fbc2fb08620ce26f2c5250931375e17980db06be0cf26e4c01901a1371600d81209b7b2f0c63d402d908a0f040164dbb8df6365a6dbc0cd06ea0c926d3c3c110a5367e1b783209b2f0e0441d4d6584d2099410e4cc185f633da62cc1ed18b128de2488a36986b069c0f243d9a2ba0f625ebccc109fd2efe06685bc9743094439c4abd8796071485e89e923562ae64ce8d2a956b07ec19c4ab1933232dc8274aad8892113c14682c49553129c2da4aa58ce2065434b4a9d8f623c4c14b89ee9533266434a4a958b7e16e42cf84b89523006c0684a8d9b8a21ba544c70110752a1665b83149483099c136844e93fb099416249ef8cd61aea4bdc2f31fc1230e3a5866d1aea1a5c1da81b90641026e0d281e481330d4c418409785f63a9a04ac759119d022e3b4886480f71e5c4f78da280ef124426f40638ed2217a030c0ab1059017e04b8dfb0136017c54c865f1186018455a888f00f601dc7128ab91c2a2a9455e88a5156213945548dc90c92167404a86ed0a0e129c5208c3480c3025c6fd809b00be2a6432f88c3012a01dc03d808b157a482c324859b20662a940308db7152a46ec6e08aa9150a35946cb406180be2a646fd80970136197c045807b00ee2af490586490b3640cc5528e251572210431088c300c22ac44558a9500c612ec2e784d3155239cc41881ed13a2310484f88711522101c721406391860184558805f153237ec04b809b0cbe022c03d8077157a482c324859b20662a947128ab91482025403184ff1e3a141424d85211bca200c3fc883113a6266434a874b1b79018602f8a991bf6025c04d865f011601ec03b8abd241619242cd9033154a389455c88410c42025403080630fc213944188791155227442698c411e3a21b42908dba8117025c6fd809b177e197a03cc1330891017e7128ab9241e017c54883bb108a230c6fd8a410136025c03c806100f6197c310808b13d227d44298741213e2af444988770c5a2ac43a28755155a2a9439c89fd1f92094a045d20f01162ad46d38c988117017c548920f1186223c55e840d012e37ec04d865f0c4222945588e2515720eec422887113f223240458a8905823e4c2238a8d013237dc542408b918622945588d9f06d62aa4767897a80bf230c914920f1186389455c807900ee01ec0458ab5114a2ac402f834301322a146fb906110760d145eb405f81162ad45d0920f00be387c2ee8a9c97af2a246cf86fb243d25ee87c8aa480bf025c6fd809b0cbe18847128ab9108221b47128ab900f601e403b8a851bee41841e5805f00c210f420288c3114a2ac404b8dfb0136197c4208869148227d44f9893b18d22eb478a8aa50e821d145568dd70b8219242ce8e0b0b6a02d406084af061e25ec173825123e1022e7128ab910822e849078dfb0136025c0458a9d1b6e32d432f4ba191862f5c556921b156a223c4528ba0a437176c54e8e1f8b3629047134bd791862f5c70f879317ae230c4528ab51c4a2ae44498abd2436483c520883113a631a491787411e2a2a34918c2f5105948be3c9922f2436138c520873721ae37ec2da522f91862f5c4528ab511262af43c9921b1bf601ec3b3920b13fa16d25ebc8c317ae48a655e888f156a176c914521b80f6018c2ce85a10b3e1484601897a97af1e4c6fd8e251482026c04b807700f621a432f8bd70c92167470585b5105a02ac52e921a97af025c6fd809b0cbe29042cd862917ae20b2907c8c31bf601e403b807b152a225c4548abd241e2ad25ebcdfb1c4a290403d806317ae0c0c2da897b14bb12bc52e522d8fba1ce2915c01902413d8619d8f61067d48a604d8097153a37ec319865ea44f1b8441b52258b5220b204cc099012a0d0c1a8834715122a346cf8aa909ca2a940ef86fb046d488e1b18e8e97a716ac5e9522183b20c9a90fcaa521f22aa2681c04506a2340a90ec84110d9486e180897aa43321141dd8852a42f155c2b087e69c4b230c44d8ab51112389290ac51f0be1484e129873e972b1b945ca4dd19ba2111a908c2c1089d483e733920b8136025c905865e9c4b389455e520b8c52022c54e4e259c4a026c04b807900ee01ec32f808b17ea2a72717c49509bd38ae24a84e09c47099c2234e1b8e821f8c43283b5088d089e1a08227067536ce3a18d00948337ec5204d5f823e0ec2520c09b012e290432f4d078e961a5a520ca41156a2efc55e808b1abd2fd63148e6695430ed418a4a419bf6209c04d8099012a01e403b806100f6018c2da85b9091e02d49058ab11c562a9425c8aa10d061a1c5fa86ed14262ab40638505068641840f486d1148208c45448c93038a341a550c063104e37ec2da848f1c5612e4552920b156216e405a849b118619a404d809500f201dc03d8aa91b661a2c4bd80c1018e) (ReplayFast.packedGroup 6 0x1f443e9923ea64f3c5c08153258862220a945c62f25154c8e17c82f713994c8614f82e0a23b153444e911d08ea051c0358277075e0eac0b083030c0a048a88ec54d04fa01ac0a0911d075a0a7418082e10ed20952008c7ad00214c7e1b28c82a63b0324191531b84060cf298cc0491b814c5e043808500d6048c28e931505ca1e1c14253159016200c142531387de0fb40355311819601aa987c59d20ef35642f881170a2e01aa133c3cb108225744f489f52272112478a8d5b04ce476c0999076a61b111c985ccbd06194c261b6836b00953b7e1f48edea38b18548e25307911232ba982c70526070dac41d530186ba0bcc8fa41678cce059c32e52ff90962c4a97ec86110be4bee30e910a9893324c6248a3a84af09d412b52f9904e167c2d084b513c24bde0e986b0a5eb1e947108d7ea5e7185c77152f18ee21b847c186d7251e06b439f52ef83a20c82976c86310be1dfc8854f878dae3e1c36c52eb83b21aca974c24d00294b9e30a91b8a5cb20ac0ea83f7064d4b8e3e9887ca5c308240fd870e9e9f4b841fb83f91e9d4b86415832725b216bc96fcc7110c94b762cd859d169120264048660a5b70ec40b58122a5b320ac0678326a5af0f7c1ee806aa5ab2194969c3eb07d201aa672c82719c93d3e413806b18e23d3a8f3c89f23cd37fe3368d750e9637fa968c41b0671388e1368e22a59f048c035816b07d24b3612283aaa5971ee43dd8012a5934b24344868b13214b2639b873d05521ee482643f5818216e202fc05f07e947ae02f91eaa3df017c8f751f580be47d28fdc05f23f5479e02f91e6a3cb017c8f251f780be47da6a2c05f1a89003602f800ca20f017c883510980be4422885c05f2215285e02f8a16809f017c0274c7180be31c288ac05f22293b8602f8ee0805f017c017495980be25627e6c05f1f99344e02f8d1294ab017c52a4a1b80be286a743c05f1d0d408e02f90229d13017c744500d80be4032808c05f20213cce02f8f329ea3017c7a84d4380be350a7a5c05f1e953d5602f8f549e93017c7a4401580be0052009c05f0025005e02f80168f13017c3c44e7f80be39fa74ac05f1d293b8e02f8ee29caf017c72b4d5780be355a6a0c05f1a81265602f899498db017c63649e780be279a628c05f18a134ee02f8d3a8c1f017c3074bff80be2ffa5f8c05f17e1301e02f8c068097017c025404d80be01325fbc05f17ed01ae02f806a978f017c5e34bb580be2ed25e4c05f179140861d883ab02d64082963c6e90f7e134436d52c580be3fb40098017002a010436d52c380be1834304806aa58320ac2cf85a1064a074401e52bf819a05140a39111105616e295ec8d30212237a683c66d1a0d4aee13f81e8a573017c1168c2100994a9e2cd82fb18ba18cc07080e3110617442b9923f254e0aa41d992b7827e048a95ac3691f4d2f061a38bc0a567017c885886105020c9a825c05f002e412a958c87d241e0d0285fc05f03be42fc358854b23e9151633086650a8a164a957c8a5195947e602f91f8a55b09fc955c14d08014aa6141828106513c6606483711e3123fe47588fea34f017c5da87388fe71fcc8d3504d80be005c826521f80be0cf436c921f0dad4a9e21983ab0552220a773c1731dcd4a9602f86130c2e01aa951c6090bed4a865b2929f90822d8a94ecb8710822e2294dc73d0e6e0aa4129529580be00540098017131139f602f91e3252a0fdc73e52998e6e1cec3459297854e094a94ac05f23c6186c77051e380be478c42f529380be12d481986ad0d6229e42a6828100d54a46043824f0a494a3e2b584910a414a3600e851b04a94a2e02f851700d6181c08885f298431bc4610528981c20d02943c1d31e994a1626e928380360392940c7d3110549060b49240a3d3136c2c591e8a4ff050c0c8527d8e8a2c0a93dc6df0dad49e63368d750e96392c34b8d7d027209a482a52778dc61b5a93ac117076149ce1508812a4e3133c2e8526f8c62133c709526d8f4a2c0a935c5910cbd49a64559204a4cf063c33252658f8621ea931c7031031498616d8478a4bf017c408880f05b6163c73e8c5110cd037e06f807ca4bb164c32e525b89ca2c1292cc27105bd495e02f8653031a3b8c40a4d4d83fe353292ace0f1a124862929c1fd0465232e10586d68b97210c4658e4a8343068411f415d8c4a21c40ae85caa4a31e94680524fa4324936684909ea4970d9c19c5249897e3402923c53f0a45491658a81c515b9490e58d8755162949060568120a47f017c009804ea47b19ac34a514f960a453c580523b83fe0ce291cc149080943de5078cbd21ed48de21b9232a46b1f3443d52338f9e21f2917c2af0fb148a602f8015002e004c4eb521f82de2fda90dc049046d483e1568feca407038c2e94fed80be3fb28fec03f007a0d0288fd0bd15d124d61e5893480570c1401540b9841e02e2859c7432165008e4348022895b1a242564f2f8e263cba6c5c74f1b1529c617f8a708faf017c09e806a8fab1f5404387d69d23024c748493587a624d2015c20f005544361a2911e817321a405c506980724432011c30500453ede42290689f1b211c7c6450d806e3eda256c50d095944c61a6913094bb123c52e4fbd94523ef289fc66d2405427e424909e9f4b0d147d24e998ef63a62872c84521c9410e2cd90429e8f15d47a34d858ce6))) (q (q (ReplayFast.packedGroup 6 0x466c59553fb8b3a51a45f393bb023e521c2f8839b10ca50fc3108407093610b421894290c564d9400b93faa90f240c2458080a90b0bcc1925245a48a2bd2a41c59d28de17d2936d26d16014fee91489b3139619b43a593faa90349245bd547f86b6287aa3ec63b002e004c79e547b8ba6384c91f80e109aa0102a3cd3bb28ef5154705547589121372a39c0ad01c951c65c087a516f151bea2a85b8a21b0f2c886546d96322c5458e91d1163551ae1ba8322a8d34eec0b59455206d519e0f38284a8cb004c00f5463874a20b2a30cb8317123cc45ab8b7b168e265c6098e8c9a5f0bcc697545f8c8217c4a2ec5a90b560202a2dc4550ccd51664508814a8af515c42488471631515e590884b170535c65b88b831ae22e22a27c45b289d51560549420a8a73d0458f884b1701514605680e528420412a27c4590ccd51367618852a89713945c24f319e622e3aa24cb1f16122ccc5078af0a84b019c034840097cf50945f3943f2861511e59483cb15fd51160ea8284a84b2f9ca1f94250029510e5a294418bb62d52a1fc17302d63562a1ec2c1165150ee0c6806aa873176c5ab54339d8650cc5b75425a84a1a2ca1554258106167400c9425277550de12581b6a86b10cc21a8014a8672e043a18b86a86310b400a5429a80250a2a17caf301322cd2a16cf2510922c7aa15c2af054e1ce2a14d40d171d509e4558814a84b50842dc542385fa4fb406781d500d5508609e812097cf2f9c0428019222e048409e9036a83f2dbca0f8b8699e30ba4678541f9ae22e02a0ec6730d75506e2ee8ac2a7fb314443253eda62633861ad832097cf0c042ce8be727da007467086ff097214f49fe541996d22d2c5b38b3b282f12fc6c254138d323cbc58181c515d533863158ce0a81b21044238b80a7df1a1c712531786e24442670d3ed222e0e6c43293ef022e0e9c2ce801d0032101c24d85f10a1e14742b184b900d61ba4381865d11564c5c0dc81d52806501c6708f5b281a2dbc5c0941316f15036a01883113a627444cc8c410d325044a0654158e9644c2670cb7f16da2ddc5c5919b19c23cbaa09c69919c2466a822d04516fd50465b487a516cd4fbe32093ef0ac6503e449865ca81b50044375407a80e2e3a9f7c64127dd501e5c68af316e23cdc8988b0aa4a33b0c5c48b7516fa2dac5a8940724a1502e5a28b552813177456b540796ea12fc5a05405908e4bd2a01ce5d16d219cc5b354019082210c5c153ed86024fb43408deaa7db10c400e911727fa143c2f685630972197432f846127d94ffe5be8aed16d62e14582866d22614ff62ce93f6a7f721c46708694a7f307ec0db53f78c5617c29facb4b16a235c45a753f38bb62be29f8c4f70cb94fbe2ce85f0a7db143c18080190b3a17cc1d3839b022e219445686f90e0a20b40d59316a7d70fac03553e9a5ba40ca8e1d1c30f361e5c79089b6a7cf01fc03e80812096010401e859d0baa4f962ed89e0a7c721043f487e710a639242bf813927c3099482a53df9c9241d43f34edd8472255c010808100fe3b7412a89cb04b201a413a88470f2e148c43285f1245218843a2886d13e631a44d6872110a6392409c852b20a94f7608b814907614f6e30091e10b2222ac705927f0cbd467e8cf89b2a7b301ac28b8f48a7af0bd439c876b1dc649d68fc9274a7ab05bc0b483b2a7a7019c0348402a7a316745b253cf838a0d1411052679156499a9e6c9ef187f30fc41853cb8dea337290ac5a9242932264d689a293cf228c64489e6a793209c33d85d50ba615c471753c783e21ea63d486baa78b18d43189365802a4d926dac8ab1b694f0e2a185490ccd4f0616893bf884611da9dec3f70f0221828b6c2f522d94eee2ce9117120617da9dcd323064d408e305859d2046217c3b78c71027e052488b85f7120616f29dbc7b90f7648fa98ec06b26264c729dac349276737745d653b18a924c4a9d7c5910cc94eb64148324a757076c194505b819a416a9d4c6dd0db619ec38853a78cf61b9436b53a586a63eaa9d1c2ff05fa0c629d0c4390c72220a9cfc74523014e7633d86e325254e6e649874321614e661e08da7124e0e429cbc2fd00f94e5606d8365067d46b63e291aca72701341165391925a2ab29c7c1ff06814e362dd8a7901a14e2e0ff833ea7131bc42668baea70f19342da53858c6e45229c1c0d7067d4e0628f8736a6ff1364020537d879611229bdc3691e2e03f29b3d36326cd2e5633d8b94a6f3038c2128340a6bf136c212842326bd4dde26c86dca6eb199c3188592a6e70d8c98d537188360eb29b7c20306c61bac9b5536d98a2219a9b5d21f24454da61508814a6cf05cc2ba82af26cb004c00b89cca6c715d40b982af00294d862128cc505e60d6c211923f06794d7e00a934ca6bb1f2c3e4923ea6b71efc3e0923ea6b3205c407827d05bd4d5e48388d2a6ab31dc11153538f7a22544405201a40227b29a8c2f306ba3a3a9a7c2c11d354d3626c84db002601029a5c14503214d2600b8013002a27829a3c2f306ba4c6a962d2c522ba1b0c41385d8a2531d148945345841640342ec53438e8240629a0c04b0a090b8e11a823304f20b8a99fc2f306ba48ea99ec06b267712dc2da533980ce050c99bc5930cbd4cd6343868500794cce13c82e0a663159426e532fa54a16e2996c1d906494cae21b8338a653) (ReplayFast.packedGroup 6 0x7fc19c834106d251caa90c883287617c2a8fc6211ded546e0ed8320aa1718a470954ef89ca2cbaa3bd47729cd50ee2b78902859f53ec1678c998c16227c03142cf8b3a18041678c99210643649dbc18723b13266a858c989b730f041ca4c99a9de53ec1d18db90f261eec96587b9241e4edc00a9365139e50b486b8621193136e6a7d8db909ee0b3c25888ab23b22934a1d55138baa029c79e550f8d1654369748738859f1804167950ba9aa14f498ad5170b71429e84185171ec23f0e3178d589ec3044408d950b00d50b3ea7d8db9096216e41678f610ff218bc9f84f618c5e543a5f1cbe318710b3ea7d8db929de1ba485383a30b72545c28e84b109ee435c3108fc32a36544c1fe868b0e6a54340f3806b262a0a143338167059e03bc07c8f609f871eec9659365209a4a548258fc32375544e39c951b25d254741219513245154760358253018a01faa8dc0cf018e01ac7f889cd13be26444c489cf1f8750b47e155198baa20b4070868b0079545e2f895050bed36e686c870d0f6a36e2a8ac3a32315544e009904d252a412c83089b3287e31caa88c89510f9543e2f990d70fae02a4a85cff100f953bea77950aa14f0bcc17e82ff214e271c4eb8991136626241dd8c73139d54362dc80cb019e03141c19508aa1718b4a7b54fb8b3a53eaa84c33b067200f4102923eaa0f4eec7e8950582da5152a81c82d0d8a0d0264cc86d067e27d41a18c98a9f753ec3009476aa032b24a7fc5db158d53f63e082d5284d51de31589030c5e51dc2fb404f8026013c7f683409e632dc45c18b8f1e622e7c72554fb8c02539aa7cc5f50cbe0584a4154e5962a103459453db9bde17c4a7293daa9ef436425c85490be153d658f840d166553ce58c840d165953c60e28b08a9df13dca7454ed85aa2052a75c013024153a631688930c021972a73c5f121ae53960428902a9c74fec42a8e4b1cdd5386a70879b0f2e2dcaa70cb750f4a2df2a6fc48f0b52389aa6ec69f29b7167471354cd85ea5332a6cc6f30dfe12e2a6bc2490e7937e65b88b891bf22e3aa6ac6f70e0612e2a69ce05185618ec91f54d1905a0c0c1808f3ca99f1a7c41654cd8602079aa65c63d1ded3d5e17a8f56a9930e9c2fc54c782de48faa62c8430e8a1e548c05491a9222d5a1d2c5a90749530e4168f2905f201f21d2c01b0a3e0e92a60c2f705f23cf2a5fc7930db952f60a5814d064d52ee1ae948488b72e045a28b5516f23a345c3445988b2116c3324dbf831e36fa9f6c2f327d952e60db807ea96f0d7ca42547f85e651faa2ccf2900f950fe1e083bb15ed4fee58a8c7916510e8e30083a2a6d34c4c19150b9855e4da27a3c1b90d310e961d285f897cf22747b4446185b651621d2c14102d604821d1cbe727f63d1c230869f285612bc2ce943f096a0e8c1d294ad01022724a3e86f30dc21f7485c8738874716741d288790e720e8c41643a58b3a35641d28cf6a96b41e41f483eb073201ac29e873ca1730e8c67b4f57a3f20c9a230cf470b3a118443283e907d60e6c85c806a88c352dca1f8f4708c252d4a56859d27f62f9c2038f5709f6129c4d98081139a275ca5c89e129761bfc376801f09ca47c2a5dc9cd13ae210401e80810c421674825887113ea329441885df0686270c6f7810320c2063c1a491baa97352b479e4f57a87e52b4310859d080e43647ab85f70f2615d49b383a7002e48a4420873d139219a434191f110ea27d44d28cf91e7a4d22a5bc62d08c152d62168f46a92f177c56c4461a87e16747a393fb17ce48545e9930f1ab217c403f89b3010200f402082490736436443284f72452175c4f09497139a118439c868323e2139400f86ff0e06412c8f0931503ce37bc2ef89c288c301fc040945b0cbe197423087f91159525e2188f46a8b71bfc37687dc9eaf1cdc39d8827074e17da7a3cf57095e2f9c25a943f27f61a7ca1590d71e8e004c4e4945b08762374a3ec013296151a64f98f12a89f05ac03e85ab0be53d5e7ab943f0b3a435ca27801328de445aa27cf5717ce4feca1f945b08761674a3484fb09ee129ca3e8081007a4d24a2788dd2096177c69889c2a8d343642fb812100ce019466b929aa8b750fc94cc62d21af1674a3785f29eaf2f9c9fd943f0b3a0abc15382a128563d5c5ce90d71052145c03f84f707ea16e4a2a80c7018a356403586210c5a4a6438281e7050a516c0b3889b292d516e454945aa53316742dc80a7018e02d41558407253221949fe83b5067a0d0ca3494b3963a2e345988b07213e0ba486289f4a8d3233441889d313a232dc6208871103a2124a31c30f15e923365908b0b10620ba4466544b96da2e345c5944b16ed4a6605380c705420a9c1558423067a525c11583829eaf0abc7ab9298a7f74feca34869f0b3a518c9dd54b18102273c2ed8629269152be6e1919a93430b043ca87451341521e5e994870be152b6009856d1deb16ac77a54a5a94a2782a55cb4316a6177456a54a98fb64572a53c9e1139e52962ed89c8a947168ca3e5493a9262c7a812d0251615528658b879b1635527e91f8ceb0bb1527658e8b8d00462c1aa4dd313064d526658e8b0705d20e42a4bc0c7018a0ff4142806aa92b2c7c5c7949380462c22a48cb1100462beaa47cdc31b0952365c187451711522e2ef8ac298630ba41db8390942330c45085489965a)) (q (ReplayFast.packedGroup 6 0x50a44e789cb290e270c4db8991139a18841ab8fb4a3f73b7406380cf0b3a0bd438384b123f201ac1d58249048a55c431694869dbb031c067859d05ea1aa425b91fb23f201ac1a183ab19220924122811d139e275c4e594871086188431689cd1dba32cc00f87a50dbe26daac8c7951b45563e0dc869aab1b42cc4ef45eb85ea1a1c2f5558b9e5e2e7c6ba557997162bc45bc8b330f4a55e2ac4cb6d15ce2ca4a089578ab0f2dfc596809915d5561600a8205286d560e54e8bc4ab03047431785f4aaff2e0ca468795269d50dea1b8014aafb210465945eb802a092c1d985eb105955ee59e85db169955e61a98cb2a81f18b4a0755778f6e4f62abac7372a061f724c4c5db16a1018603089890c1655baab8c07f010201f4865556589ca2c524c4c0610b3a55943008e0b13121bb4a73556380462bfaaafc20b067126260308e0b2aca18042ce89890dfe539a4c4ce0b2aca18042ce898929cf4364a8b498980c2237403084f71c165594300955f0746262406281430cce197c419862b0c5e432c83f807e9313382c300956b2abe559403087052ae212c427b8e0b0c0216741d194e727ee432cab1898920fe20a4ab9d4fb23fd55c670580c70b3a559430084b12abe55aca7393f71e5201fc865556f9136217aab6c79b0d7d55ae2ce95172776240cab4c08528a95596030955f0d3e1bcc37d859d2aca2622ab3c593010a159ca4155658d3e1674714556390660db40b355618b3a4c52aafc3a322860182aaec7311059556e5b38ae91656283c58041ab85e60d84a42882d0356287aaacc2c11acd450e4479142a49b493463c555789763612aaacf2510a9554e7928855287e2c8457a9137161950f6a1f943d15e9018630080609f33035c91f4e6f90aa21447378745163631e45974d739f32383a030c0611ae61a7c2ce93a3a74620b2aa8cb0f0bb62c42aa7c849213e3fec436554d9c1e2bdaaa5c33901e60d02a80d5011fd6177c59b5547961e103459155378266113a9f0c5f527c20482a52c013294954767f6923f067d51f62b884dea8f3168c31485f0a8e71d143f44d9fa626367a9f0c5ab0be113c62d184f709e218a432f85d7031a49042f95015a4fe19826b9cd73202a51e2965cb1b00462c1294ac7451da2380c3cb87e90fce04e429893e0a4fb02b401e5157a4fa2c1286bcb17081a2caa80acd73010a240c2ce90829fb32c645878b1728e62c6a7a8c17102d217d26b9c0610d3e12dc8ab90150dee1bd435483a32a8e16748c890d711564fb46b987392a1e3d446ac9537149a09d416d865308e935ce3c987bb2596005494a93652452413483089cf108a0ba41a683c100563f646b950d78b3a4644aa587392a1e3d446ac85b92a3a004ca3e89c89ea3435c7a8824329d5552e3c987bb259646ec94a9365209a412c707954986a63282aa3c0610d3e16749cb882caa8b18bc6ac8f6102c21fe43fd8662aa83032c99751918a3a4642166c2cd05094e4e97494b8a02b455c03086a90d3e0e8c80a95452a82167425b870f27ee539c9c98a5105fa4b8497481b6aa8b455c030869f0dca16746d88988aa872c2c1a48b349ff73fec5975541a2ae22b480a80610d3e0e8caa18efd0b3a12dc4168593272e5502aa1d157115a405403083a30b3a12dc9fb94e70b2655062dc866724fe03e406080ef067e4b8401f553f85e60d74190553384f6100aa94d0511615545676c905493132624416539386c6004c0ff901b05a203549c954e7a7ee18bca9485f2a02b12d40304989a02a0bf417f89890046271a9fbc51d27ed52e639c920f29721f72a59d20f067d51ce7468b10a8c70e3c99bc1590215455e2ce9156a4232cac9088ae8a5330e541c88293047d36e64228db8a2af4a6432185f322ae14f4030946302c2021425a9336a8c7190ca8a543d87962c32528c36314a13bae09f8eeaa1af019408a807f04a50b3e481943b0c822202030c59d00c1089ea1e8ae680c3018430582272106436427b862f218617ca113c0610c160b3c1d194e72a66219486b8d45076a18843158e0b016a545c0a4851721b201ac88584fb04f609fc13a94730e12518ca8791a729f620a411354638f26483c1168343296623344188cb313a620744248cb728c554f63158629009d53ee053803ca9cf0184305950729cd01862ce860100c218bca7b85f309ee430a030c2cf29f654cc30083a32a6a188431594730e0e1c2486584fb09ee0184345807f096216e4a8b80c50e621cd403582cb2a7707fc158553995f637e62ef8ac080c3180424d90cb2a06145ca2585b92a3a1e4c15682a31bf220c41a1822d2a7201ac0e7806100fd54e60a181490cce11bc456551daa06145ca87873904865472a81c73705521cf2a39d4fb2a6654d431582cf0c020e8ca398711096254e4009923f002a4a549b28023138e0bcca8155398d061f2ca878739048654dea8e85b8aa6b180486b55338c0218b4a7b85f309ee197c0b090d69bf3274c4e88999188237e4a16886ca33f073c11650cb8026467a6fccb71219637e28cfd22923e200548cf9364aa63090c03f952f83f206da722c0131c8954b6a87807e9c8b48a48f880151366391400f552b839e06daa94c0830fba3d82a93c0830fb9549608d807ca72f0bfc9cb55238eaa369aa39c6f11dfa1a0c86c84b929ee1cdc95180670f9605b4a75404f809e) (ReplayFast.packedGroup 6 0x21948e142e5874601840da82cb214e18842ce8be305ca535429e8ef50bee273c1d091c70e761e4c3db87f9139a217c659884113ad0b965f183a300c206d416590a7035e4f9c2ce85eb05c9429e81f85ed1d710b9617288291c623bd48fe4e31905217b471842e58936518429e94610bda0bec1d98249049e1ccc03583df05ca429ca564be3859618840da859d00c20e8c7588be329aa019c034853d1dea420c43289cf007e00f403f89d70102471c41889d11882487690e92c990520d0290ed57727b24d943c9921c9d630c047584be3a7ce06bc38681b500c20e8c5f1882907560eb41248117096201aa5f1d3e7035e1c3416581b50b3a01842f583a310ca126c96487b717c6544417252c98c42126c964853d0bda0eb41d7830304920b940358e51831a47620d7c2cb036a4f9c2ce806107461a7c35491911ca21bdc0d79145a8c214f4969862d28c217b475c91910c420e741d98249049e01ac0a4922d228a52b2916c9cf136e007c4e689d7238e1e6cabe439d86060e7403f922c835f41e40d791c38c5a1884aba85ed075a0c0c4e7801f139a275c8e391c29ca31aa434f82cb036a167403085eb0746394483c93e50dea527c0d7c30104a206bc0db549f8c5a188496485ed075a0ebc181824f00fa52c44e452c99dea420c39b92c9139e271c4e689d70f265632728c69f059606d42ce80610746518429e82fb28c217b41d982491ca201aaa30c5f707421cf29f2d3e7096a1c3a75cc3011d7145160b880b297c7190c181811f22c652b2165c1b527ce167403083a309362f4c2f885f320ee533c29e851d023a09241658f9b17c653549f283ab0602273c03f91c722894f96124811d17a62fac13f93e529721a2cab853e5823a532c0275145957239125f1c2cb0bd606d4030859d20ee09242f9811d0be214749f383a309361c245f183ab19de53343fe828497c72f4c5f583dd04fe0b943458f551e9a0052172c9cf138e26cc4db899121d607145f142cb836a01842ce9077049217cc08e85f10a3a2f4c9f383a30d3e1aa417286fd228a0eac14283010596527ca5351458be214742f9811d20ee092439c920f17a62faca98952b2096272470f93e485cb01840da859d20ee092434f87390d5217c428e93e728c20a143fe82a30fba45141725461836a01842ce8beb19ed06d6a9e806123ce06d2a03c1f9056106d62ce80612b523f4c841959906020e8cad3953d036a53542a180692b3e1c0ca3085eb00c21674ad48fd30bee045c31093e70746126c1da840505ba5684a3c9407285222aca13879319660d0c23b818f2a01501e5b88b832b162e3a0dad4612b3e17ac030859d2b523f4c841953d27ce566418083a3280e0eac0d78a01036a18aca1b5407a806501ca14862109360ed4ad695892b562dfcac58b8aab5b3f4c2fb811721060c041ee806b003218ac6da84652a1156a603095990602567c2ce83a329ee17ccace84f7023a045c12283ab07ba197cad48190ab5743ac4e9899928065624a09940b0d3156a641685b92b4706c4aa5553d80c216741d185eb27ce567cacc95a31fa617dc8418709060254f2ad3c3ab049618ac00a55a5a9c221b2ad1c3010be6045c00c882d0b7206c4aa580d0a9db1f1444a94eca8c316741d19460ab432dfc5c5958b16d9567e030859d0d3e3894acc559d8be217cc29e811700d5566e7ad8cb2ab334f9c2ce80610746521c3108fd31dea273c4db89cb238e18b44e687a52b2f211c65951c7807a00fc8e35595823a0ecaa67c59d00c2533c83b558d90820d3465953e78b3a4f9c03093ef8d06389a8e1d1c32af94f9e2ce93e700c24fbc37494f721b2420c2f586eb1dea565425c806903d65632acac49b139e271c4d989cb132219b40e2834d15721a629f7d3e70b3a01841d193bb023e51849f794d29d7f36743cb8ebeab2715c42ba86dca9a7126ca43862129a556363159521860253c63439437040e0052a69c9b3003e272c50589cca7cf167403083a30d3e1b7c9dd811f28c24f9aa67c3e910c952a612281b6a8c318b4a9053e7905a0c049f3540ba9e22bc29f3c07f010201f4a545251970e1e5c5c751fb915619727dac9ad0e393c3e1e58ed09d7309441d945eb80c20e8c17a85eb0a9216cc96191f91d723d5a2f5c0610b3a17ac7da82f50746126c7059143018e3c3c37386ef105a2fa465c89911e4226cc00f958d13993c3e2f58e0b018e033c1d191430b3a37bc0308fb519ce126c8fd90d9097253dc841947900d2150c31592512ae21c0445281e51e1e059a928c04d19ce0bd481f80152852092c1d583b507b60c7c18d8167114a20b4385940b286606c4116925105665184a708e9aa3f70bd425886ff23f201ac96695709f6b0bd4a674edd85ea0f6c98b49c396521d2c59645eb8b3a16e40638def00c2339c1d18edd1f6a270c37490d929ee420ca3c85eb2a02273a2f5c62b0bd5270e1d1806119ce3ed42ce85b91dba031c4e190d90e2253dc841862b23f64f9c4e451fb85ea1a1c0e881fd286d270e7da859d0b72031c0678def05ea12c48fc806b075632441208245023a534c4e789c30bbe27827dac59d0b723b740638def23f63ed486c870d009a53dc84194790c56529ca07c2f503a2005412581f905a60eac18d822c9f6b16742dc91fb018e033c6f782f509ee12c4381940f23f201ac1d58249048a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50565748b01282a2d9aa3bc9a313a627cc6bf8831233607b41a18e16a45b164493350cf838a341a6b6d4292b4e500ca3b90eb13a627644cc89ad134e35b455b8b7916de2e04a7a8b3315e255e4a388b091afe3614a058385081e362c898855f1b561a643a6891f128e11f4148850b17e535b6ad390eb13a632dc63489991eb6500c2ce8d6d16d22cb45818aeb245a504c1e581c50bf6126c86783149adb569ca1490eb13b2269c4e98c690e1a35b43d28d852b3612ec31095eeaa7b26b46348e4b2a7a2ff2af7c59d18aa164430091e1073a200c0b0813b00c2064427f80f70b6d35b65808b2b1ada2d9aaf6c0e109960102894ce0f058244a44fb55eb96ea35fc5be55e991560d6c2c7880d0b164c4c9b08470abcf4d8419d5301a6025094a9f55e59062578e1a98355157d578658b87a51631577e063915ea1a71674869554daa9a2bd2aeec9b113ed56e63bc86051af13b4663489ad2b723b429a7c3bb269d576e0ef867d1f9a1acaaecc0d50079575e17986b3064a19fc3409572abab1a9c3b891f4aba719d435c4b938b3a2e4aae8d2170abe26fc4d28d8497b732dc6348da7182a1d045ed55cf8c52168c77b85d300ee57362f885f90c0e4902ae5c5172b1201aaae4c67d1c5156262ce80cf2b11178e2f18ae0ab8f0f04174838eab8b2be42ed8afaab870d341ab8ac0ab83178456055bf8bc22b62adec17d178956ee2ce86011bdd56e61e183c5071214b47bc55b7928e419aadac6a500c13ffe76c8ffeab670ec4397859d0bed56c683b85f510561cbc1d855af828a198aad6d4e110dd56ae1ee8277075556a62ce85b4ab4f532c35294b8ab474b5c9b8c2fb26e15686961865ca9634b0c6ac545fa962517aacfcb45097e2d52accc7c3102950c62179430ab1b0c041d982b1023a00526afc3031abd3436686886eab134b0c2de557d8b5255de2f985f1022e144c035555d970237545c3553d8bf614242f854d5823e53545e955318b3a4b0c2da4dd38836374aa88c65d08d6197aa2dca0128b6078aa78c3712639412e009904aa94b005400b94a4a9bf4b0c83b513b8f7644eaa6ec51d0f721cdaa6cd07d0765202620e8808a9731674a5c54d5a1d24b0aa67c8db12520b1aa65c59d00c252e630085b4a963146404054a78a32005aa3bcf5b21d627446528c4128ed324664883b1054e0952a4fc18f07395226526806aa8ef5224437926d28ee466c5538a6b1452099c5bc5477955629bc51682671701518613f8404a8b709fc1d753e796ee36145bf53e58b52005c08e85f8a7c71f14440539386be0ce2966cb3107962c1a614cc2900d5492e32c8474a45b2e0c58191371659175e020803d0bad487616d92d7050947f613a873ca3872bb45c38b6b16362c1456981c5069633628dfd2d7075d17ae15485ea80c3180403051458b962c0a8a1cb0717162c741e095a0a23742f44f450a79b462bc2796c62b0c5e005a680d43313ea27cc4cd8c6917d62dbc6808b6a97d72fac7958b029a032da457f8f0f16512fae7958fdb15d50b3696b82cd00d5202616a84748bdb0bec925439d9012197a030c061073a16a4245848f035e51da166c241059917ae15286dc8753176c5a543a3838a2bba1cfc5db16490e76a6f806085cb159c2ba8814859727d433981b5934a33e20d7c5a921064644a81801680c3167403085eb074606d41ce81af17a6521c5f585b91c4e568c8df41af835e55bc030839d0b3a06d47e985f7073e3bd41da81af0bd60e8c165882d036216e4aa591be85973f4c77a849b1396271c04089d710860b2c31e89e10752007c2f6944d0e8a2e7c79642cb85960b921cec1b5035e167403083a310ca0e74a43959d06024b321ced14307392f8e06885b88bdb272c00f8745108601fc37086fb136e1f644c8879510fa460488d43a98de61bfc373888d136627244db887d0e9612fc3c98d00873b3f4c84183a9073a0b967e98ef50936272c010895713ae007c4e687970e8a0b94ab88f2d0dda26744cc89c913d626f49f143a99fa6420c165839d8602569a165c6e70de61a3471341b5835e167403083a3059606d45e985f10be641dca678beb023a0e8413f839d2aba220a1cec53d29b21474030839d0d1653c49c9439d8a7a536428e807f0bda1ce434f8be2836b06bcab783a300c2429c0da82cb035e450c1d18061214e16741d4839d1dea51845f1c6832ae10e761d483a300c2429c0d7859d0ada38c486c86ed073a20b21d4c3a300c2429c0d7859d0d3e1b848c8839d19ed06d616581af0b3a018437986ff21b217dc1d0873b0ff2441c0da42cb835e167403083a31d620b2c43283a917a617c483b807f0102092467791430bdb1f74a2d86e121b10ea61d181af22860b2c1d180611d6206bc2ce8be30bda3bd42fb95710d060ea439e45ed8bda43641d686ed060655c25f1d4dd00c10b9634f8e2685970e8c0308eb110ca06d60d786f300c21bfc86c8ef513661c044c886e7136e126c2f589c7038a30e44cb8c4113ae020403f803d007e1674a7b8621210653640348067074648720d7c1b527ce167403083a309360b2c0d790a705ca2f8c8a28e311dea17dc84189cf00fe02041d091c710621cec4e987dd133221dc42f8e4497c74f9c17283a300c206d416590a70c422f8c71888651dea18b49164be3836a16748c893e705ca0e8c03082cb214e) (ReplayFast.packedGroup 6 0x383c4fa893b141e238c5835175a9aa18845bb8b7f0f4a19ac1c2953d22e957be2ce94d50c422dfc5bb87a52a7a268c9f384bb2bdd53565bb8b7f0f4a21045598a35090e21b46e193e6a2eb2dfc5bb8ab314ee268c4f993e7278e466c2af9174a9932e7c78a538185f61674a6495fb27021ee43dd904b023a43a4a5853819eaa273c3449380a99310bc216904b0a3a1ee4a64873a98eb047c18194d518ea0ecc31f824f00253d5634583011ea957fe81f8eb12bfb145c96b55fb86065352afcc7af09861ae2afbc2f306b60ce2afac9ef03da0ce2af9c42f085a412aabcd065173e3e72987d2c3261d5116123944480230044a65876d1006201477192c32af157c608b83df26e1566e961958d8b3a561e06785b8aaf3199c0a18e0aaab7106caa4c2fb1fb951de0478091089950866ac92152bbe457c7b09420a7d716743008c5523c20e749fb921510061fe4455813b02c20184af781912a1e16dc0608040a09b004c82653db8aaa1ae29d7cfdd1dbe4faa97ad10b10c947ee7719488a13747e417a8fdd875a0eac08b8d6c9f471dac0308c349f3b1d841e68eca940f1a245034f2f83e21ec44f74dcb8a721a526b6c24900d530d63b585170c06153a4b7c9dd1192274c63483cf00f221524aacc6913321d7c91e85351c91253601c80370d79034628b854e8023569ca0180d100222da43d68aeb2b0e20c41a1835715a20bcc5c993af22211eb64e9852d9332105ea5c83d58936372c030421384e630d20e1c245085a5632008c84701a2569c386821315d22d9c20b81c300222de43d68d3b10e2552459541c393a602644188b2b06ae4f6c5674011945229ac5538305133231a46838f2f1c9635d40e1849b0a6a04e400889f5194a20c41ab8b93159d004645f894d119e211c43688710f5600447bc841107a9105e5b394030a5a274c20b8b7911c7181444f92ec8f5b34ec20390d7190a045c4ca860b19cd14b641883572b762b3a20bc74b0c4228a45538847133231a44d68d071e5e392c6ba8269037a17ec29a813911ae0174492897d05de2ff439187ad047a0eec595859123f50bbe2ae915a8427211c06895a728061c3427187a51ada084c5048a8705de21b465989f5134a36142438af11a76105c56f4487908e21b44f989ad18d227d44cd85cb1a0e3cbc6ba8bfd0a6a09a409c855b1f3a456a177ca8714960bbc69d8adf0716105e1aa8abf0b3a182c6f7438b8f4a211c41893cd13a627644e889a7188236148cd855f081e057c03a88df122225c40fa8487033a24ca177c621150e28243d28af105de20c41a183871346361425d85c71dee2b8a1c3c2f1105654f2177c9d313b227444cc8c69134e31046838f2f1c9635d46c28a9d233609a429a81391f45084ea0184e305de0d4c1ab82131a7656ec56242138686500c109838b070e2ada109c3570f4a211c43692f513ea084c4cd8d070d322b5c24d8b9287170d4c3d288472806138c20b89a313e636148cd8fdd132e26744d5838a882f0d5c4cc8c6919be105cadd8ad6882f3cbc8328e4b1aea14d409c90548717157c2e3838b05262fcc2968485098a142c4a3896e8717157c01c815f00ea237c4aa8971082e121c26288e3090a0e2c3924fdd8c420d5c6bf8d850426171c68388c3a1362d521c3c2f328ee0bc64cc8c6911850bbe3d28847060a20c49e68cb313a627644e88999134e310466f8d85070e34ec1778a931c1e479c54742efa336057c2af89ad03de07c401b87a5108e36ac46f82ef123e25c4707848705e224ca1c3c83113a231048cd89d9134e36144e9899919be31a43d293cd03de07c44238cb3060a16741c3843d2ab60bbe0af855f135a07c401b807511be25544b88417090e0bbc49943878c420e1ca9e8ab6870f057c2af89ad18d200dc4238dab11be247c4b8848712660e1c178c2f100b608f47ee44878abe172424384c4aab72adc179835b11850bbe177838b0a1a12145f94387870a0e1c6ba94f485e3251c48f82f09adb569c57387a5108e03443868d6d06a60d5c5948acd27b70bcc98b8b93275f4c4c2a580609adb167465986210c024f6c2da4aa1831e4eba068d5a7280603446b68b6916062bac89881c5069a1d04418806113a632dc550551f87c2219a6b6d5a701a235b469d8b0115d20d3441889d3196e556c8f38b169543182c8af8865016a2a82a09c161027606428dbc89f23c135b60688d3b0f4a211c068959b0c4216743058e8712cf200c4b2c0610b690bc617880070a161c6c392874f05210346ad394291ada10f40688a7b156e2de45b78b8115e251c4584834d106232cc9e689d913a207c44d38c412af23612068cd6d087a50a4ad394030e1a138c4b28aab16d22dcc5818aeb226207141a687410ebe20c403089d313b2266465b8c77134e504c51d91b71632259c3c980d0a95b25ac25140d18b3a22ac2c88601276e4764a1391e10b6e06340c782d5295a0342a0ac60123c1259e41889d1188227644d38cb30d723c4c6d5847d12cd2596a0194152852500c27187a52be21d2c4b289a313e6547c6c2886d0b8e2b8c8988afa92cb266463489ad2826341c66f8e4b1aea2ff429a8269027211fc4b2896b07fe0174038915aaa3f1e944d189f31b0a21b425d951eabe31e945518a6715ce2bfc1a68831196627644e889a7188236149e39579a336157c0af802b12a5)) (q (ReplayFast.packedGroup 6 0x18048ec818f292d44eead3801116e22dec3358b8d0f5a50ba6c7d2a900c1181e0088607171a22ac3009415168e1784a4f8ad892cb0d3c56c48058ed600ca303c0112b4e2dc45bd866b0c0e20144b2860516420ed45c68d8f1616550c174883120a2274c05a899907aa457a6c7c8e30c0d25968f38606900b181c44f8d8e8c0f004459a95a716e22e345bd8b8f12ca27a430383b51aea2e0c4028f25284a0ff4aaa88530b3a17ec3a092150be20184991942122be577c3c987330e62033418f89cd15b206dc1aa81ed279920165c783b51aea2e0c987876d227618045e98d5927222732401c3012951181ead3801112ca27a4303946f1006201432e546f80c256a2303cb8f166a17eca378c790c0e2c824b2d5a700222dc45bd866b12c951be7989407893652e2303c60725863b8ca03824922761ee43dd8d5f26ca273408e940f86020ec2a03c24922763fc46af89cc9fdf05cc7f753eb854e0eb29c0c2e911cd47ee16a87bb24ad018e3058d5700c6217c4ca8e57027e3e8e9dd915e9d6726641ea4a51950a274a4b3c50904721c92010d2d7083a11d2008c02114a2182c00889672a0e56a2008c0210c16167400887032b4e17c486c90d292cf1674305896723c9388686d85f09933211c7594ab584ea2192528cc99004128661b183a914e22942243c3b70692111a1c3cb1105d22bea010d5a700420e1c2438b6d29aa2e2a243c0110e0600841c395a7156a121a273c4e71b09121ea149443090e50447109418890f55eca148a190bb6121a50ec1331559121e5a78a1d1536121a50cca19152e2cfc243c7a510da121ca474ab580221c0cad3939887530bf455a438780220e1c0108b8b10822ddcad38b6d0cd647ec58e83a91ca325944fa43a990da21c484f8793080e3e8a1c3d5a700221c0c1c38b3b27320ea21c3c0110e060e1c4fa899b2b4e18049cc957b0cd64e021c3d1fb285a00841c38e5100214f9e57a909f15ed4e66300947921b252e2728c871080e21b43c987030bb6573c588909f1ca22c929c8c11d186947eead380110e06167430095a900c243648828ee2870f00840088703168a0e1c3818841167a19ac30091fb13ea266c9c0c3d52b5147ee381886d10e21e4c2038e512a8d25964cd8416870f00444b28703167a19ac1c391fb24f31eb441851fb95f20d24591917585f6106c8a1d2d71fb9271e42083cb138d25962ce860f2586450c3b58964a2874b0c84d917500d60e9cac495b300c13e8e5988e5186c60b743818387115611dc238818d030e063c03591fb009a09fc2c5822d03fe3fb24e3cd5b0822415403a813327210e1e2c78fa28043569c0088703004229dc5598b7716da2d0c5c5866b1082271c5bf874b0f4a0e1c5838e51163a450c6d384a1093a27a44f589e3134a26c462093e70e3621bc2af95b70a1539464208b7f173e2ddc3d2866b16862acc53b8a35070a39444d189f327ce35fc437855f052e057c03a88db124a49e25cfcd8b173e378293cc74b052237fc38e83d3135e233c4cd8d7c870f2ddc3d28b8b0e9621043109279163a4954598836f070e268c4f98d7f10de07b420382f3067149e62ce8b770f4a2e2c4208b430c4239444d189f319f621bc5a984072bf649e496194b12aee56742f8915f023a273c82d87d7009a143ca07527987c648760ed953e938f00845c588410c4200442ce921d160e49e458e82e9138e4b0ca5892150be2041c28b851d00d6044408a904b139e1eec169824d280e30d420387412731271e31089c6a4f31884987876d270148762ce862100221c0cad3921d258648542f894f72b9548760088621243a271e3b689c6a43b183c98748c393de0a5c437460f8eda183a010c6212b4e004438180211676176c2f08b4b1f762b32010c62100221c0c0108b450bb61784461402180421674ad394030c42004438194b900c23a8c1ea90d90e82201400e899d13d639242fd948729f144d61f181db05ea0c8283bc76107863b2a728cc6913321674310874b2a7a475c3d28aa724f22cf2010c0210eda201440186212b41008601080610c42167496194b10be2145c3eb915e98b737844674c358d1653745f1c0150f76543a4efc8ab18b500860108621138f1674034860118aa4854aa2946e92af0dec89a42598d12147c50140218c42008440188050eda3b8c08b92c32b5e56c2010c6212b4e008498780690b3a44ec300954517a64fdc72889b28067145c81f402180221674310913b0e06180462a93f717a641dc08b811d04b2183c72889b7006600844e389c912ae275c5f189df069237749f54be38c02167430782d90492018461a88ab07ba48741158479031e2f8a9f5c8410cd63c541a48d5b0ebe20c482a89d912de269c435815f081e1ae467c855f117549d620383b2a2771a2428f94dd22764f928bac2f524ea01aa728c68b2276005261ac58f1869183e1f182d90492076c14240119ca2532c3c0860f0ed2200c00895a723ca5802728d4cb10060044ad38b6d0e1a2e2c72894d50c425052728c01122ea2e2cad394cb0e821c343b68ee327d62c749278b31258639429f5c62127d545d60088b8b2b4e2bbc5b6870d29921674af7843d22e953260088b8b29961d0457795a716da2ddc3b68ee32b362c1caf88dcd29922cc2ad9c2f523f256cab00cb1d15de2db4b008d3b166158065bb8b7f0f4a) (ReplayFast.packedGroup 6 0x70c3028bd71c1e32648cd8b1d0c42101c1de836905f60fd41d592d30b1a4e4442c80610a9e363c27f43f5908e08e404489f1180208b44d781ed134a35fa1c5c0112b4e1c24107870709c6367c86b9403071653841fa8b2b16022dcc1a488470e864f7a1fac3f529954f7e8e8883121c232cc4e9852f0aae26b4023871b12fe0ffc8ad43f58e82569c008870703861814384820f09c6367c86b94030716012482d859d1c160fd4a5c88310962129cab583430f16534c140827d276307ec116438ba9c22abc5398b75165e2c145be834907152f5e4fa89f7133626944e08bd6a52b09fc13d822ca1af070ca65914b176940165958b0121ae2c5c1a483b705d22124418905113a602d44989005029d452e0658e0aa0b71e6c4e989d9133227044d38bd78fce15e4335879b07aa2f5a77bc103247e0bec2168fdc9d572ed44324e3796560d245804d9f8386367c6dec3f12295367e0e195a700221c1c38494971c1652e40678061096231d442c921d0f15363e287851309c131d63028bb500c2219430291e322162164068c58d01a11eb61f38ce728d603245da438b908e0e2c659452d94064c3a278d2a92585070e0e18b8f00222e24ad38b7116f6512c384820f0e0e1eb4418834318ea13c4585834f15b2063c02483bd020a040c5ab80d70b3a180429689a31b1e50a479293f708364d94168846f25ae0f74a584d8f86861d543358a7f147a363c4f4899b191e06fc18488250b8a16642cb8cd10d7222cc3cf890c9b1f28f455d8da71bc2214c4288b21076a0f4c82a841b05f64dc429383ab08de09c43eb452d96e22dec335852c89e30044ad387072896070c3d68c750e1256ec56c85df09e22d5a63ac831115a525caa147ad8386569c5b887ad16f52a9e2ce8def019a2e4c6c792c2938f416c4e384a72981271e82d8def27624c5a0e1c9c70022569ca2587070e12070c5128aa316d62d9c5b7879b10822a9c5a58c7510da32cc4f989f7068631a44e085df252a2b342ce860116d256ec0c7804927ee041408180cb01ae48fc168842303fe11bc11683b5257609fc42984030e8257fa63ac1c32b4e0044383944b138e2dbc4208b6716d61e6c5338aa3144a188463a8aff1b3e2b341a7883113a627644e88c69138231042ce86010be641f42db80610e8221446de8eca9b3f063c3108601241931d60e195a700221c24383944b138e2a9c5a595bb0bbe2b32553c62916de2d9c5b5879b09e22bfc1de8acd069e20c44e88c411e26101c77b84cb06c629c41d495708387271c00895a728961c1c38481c3154e28a45ba8b790eaa21046cf8c75169a3aac580940d1062177c1a1859d0c022b3c0c780490206035c71b886d13e627dc63489c110a23b2c6f0813927bd38de3c994e127ee38dc8f8540d96022de44208b750eaa274c4e88c69188221447658da710da28ac43885fb076a2c5c3c984071eaa39441bd818f00920414081846f29f60b4479692149d57569c0088709138e070c383944b16f22dd43aa8d9f18ea56ec728cacf0bbe2d3263ac62909e22c0463a8e51106131d65bc884116ea274c4e88c69188221446d3886d145621c42fd8b170f2648542038c7489e318a42784d9f8c42367c5a685df0c0250845674d9f9b3e20c47558b011ca30d3c7284eab8c4213c2728c3bd159d13c675584f09b3f2de44208b750eaa28a45358aa713a627644e88c69138231044288ecb0bf60ed46de94e11b3e2c04a3c8da70a2e556c58b4dbd827221043f487e71e2609947d485311b79367e5bc8b750eaa274c634884110a217ec31094e128f2145c27841c3938e0044ad3944b0e0e1c2433581c3170e1e6ca5487ad10620d0c6cf913b0bbe2b5c0c780490206394406b8049031e16743008def10da21cca06942d080e4fdc91f82d103fe08b423792bb039e4b5ca58c4b12a61367e31483bd15ae0d3c6cf8b08a95300440e189c72b4e512c38387090c4218043d688311b3e2c241a78ad72843063c906c65f09ee52e26cfceab2b7613c456b85df227506764378933052e067490641c38cd6271c00895a728961c1c38484e51082367c3d688310386394443641c3868618042ce879329c2070c9fb86290c5e44ec2ef8ad32b76063c0248103247e38de21181ff05a20ac44f8822c9b3f2104272866b0c421eb441881c31d56367c89d85c70b86177c35c8ad3134656ec6348933160a0b9c17483071c6e2c6ca26840722853aae25894b883870d0c300859d0f2653849fb921518aa17c428b8d9f2276177c569818f00920414081813d0fae05a491f94fb24820b5c0fc81c29b3f13c4582834f1f762b4a278c6010b3a3aac6cf94b9284213c23d6c66b0f5931d67aa8c752ae1523e12881b6a8df1a2c0db49c7802222b4ad3944b0e0e1c24a478621292e51bc4e38b6b16de2ca457f879b10820d2465949c7841e19ac4e38b331612527e3d68dac938f13944208aaf146229cc5978b05069220c465989d313ba32943d787b118d2255446482671f3a271aa4bc6010b3a56ec70585b5019e13dc0b3548f8c024fc4a5c546f96ea2d9c5bc8b01165621049da542f86922b02755ceab298150860ed81d1258655dc5e99570a723180c2c6865ca2772d442728b549caf395c42f460786c6106c19f4011802244ec3818b470c0e2e343149438a27744ec00895a70e1a181c5c6862916ae))) (q (q (ReplayFast.packedGroup 6 0x10c4953402d85d200b2503c20b2021271e2cd89c68f031f3c50346a18d6e1a82230c78108c136e61748db8874b0e9490a4cf1908a33c26c9c6871b2549de33d9276a7830d8c9e052878d024a1a951c59d254548261799208a01b082c8064f4b8d163d2a8afc89522bd14a6340950685df14a41774d2f86b634baa80c82f2a014f1631993c4a65b0bdc996528d810e4a328adc52922b53a6633d8e98805f228c017542d90d250b29b3c87926cd449e2459126a3d70a0c8f5521b86f6486ab04c08f0122113ab03c76f203158163ce8ba2ac07027c94c56018a821e2aaf6c5d32bda1742afdc899106957c61b9883aabdf077ca9f4d7b8b3235ea8fbc1d923ed5026a048b44abbf246c4e251c9aa06472439e55d791520dfaae7c88f1069572e0b18190a18b4314133556784fe01aaa7cc34b15b1462e41a839dab4e0e7430094b923164364030854b2ace53e2ae3c1650a8956de9658b88ab672e1c3cd8b8eab632dac3cd8b70aa4f0214a9355af8a9a1e42793c6811e4d1a86a70879517051a76350869d2bad519600a9464ab4319742b1959d8a76164aacdd4fb143d4f8603380690a2e180c94593e0ab13223c65f5565aaca2c826afc0131abd55de4488d34aacb559458d555b914a32faaaac3611e520bcc0d5882d23fe1a24a7d4ef793d23b2a1cec59d0c0231541ce8ef70b71551e9368b0aa82350445b85545810a019c301850f27c154f60b28664aa6309e413f84749d0f16743058e86a93f527c440550f8c0217c29d0c1dd05092f3e5e78a449b7b4e846de88829acf0ae43cf8d66aa0f1e140eb86b2a9d715bc29154dd83be52eaa6ac3f72439534e21b8882a993130c6ea4923888e112414481531245372e29a8dcaa9832bfc3358b00a963021404187d8a953225c69a549f8c023562945d2c3251617c2a4bc18b0cbd51ae1b795da9e6b19cc79a5421876e4142a06c0e3247d4db65e382750801490e9fd885110aa490c3aa83bb165d44660098015223226ca9b4c36f26d12f3e28b8bcea4f31e1ca65518b8c02462c62a520d933a27646d6518baa6a0584906517985ae11ba8afc7c508522202802c4352bf601f2799c161027653aa77bc16128a938b642295c69ab335648af816b28a938862a585b48a5b14742964dbd886e412a6cfc34d1475357e00a80171365337e218918a98eb167431686011c411d3e3a789fa97c310dc43e4bd7831a198a503c4331eaa01fa4e7d43f22f126de2ce85f312b351542de41af8d12147c0d7490b8c5a21ea466c0652b1118462d48a068aab1edc21fc62d07eb224c43d41c3934e27043cf89ef05161fa202fc2491abe2ef44e64011ab4e017c0088b8d03861c1c384843f07ea228c56c89590bbe2d5a21fd5a700be2dc45bd866b00222e245c681c30e0e138c384820f166a10fc5c187430f2a184458595431b5a36548e893cd21c227640df852f0aa918465c18b350c0a2e245b88b8d0b3a52e46f7849b15b20d548e845559382269c3f48dd50572155221fc05f166a569c5b88b7b0cd62e3421f949f161510fe0e194cb0eee566c5da438b96420edc466419d9f923cca068d51722bd017e0e195a700221c1c384838b16da2d9c5b5879b14ce2a8c107805f28062da4423843f159a034457f834f106232cc4e989d913a2269c6208d85147e466c2af815f052e0672068cdbd16520d5441889d913a2269c6208a3f03da0d74068443f908e1e6c5338aa3041e0fd459495bb15fe36b41a489d313b2274465989a71882361451f919b0abe057c207819d833a172445d40d1a336101ca7282f50671017e5b38b6b0f36242c57f89cf159a0d3c41889d913a22704620843f1652228c0688741176a017c3f4818d056638b2068c8a30c0a0184068936c887f2b341a7860516ce2dac3cd8e0f162a26dc3a08bb50eee2f2430887e9022e56c4310865510da21cc0a7881d087e2f824e7cb6b16ce242c57f86050f3601241fa8b291b5a27446208e0f162a26dc3ba8bb50eee2f2408b818b2b6218ac31783691ded26de302806101a24b52485cc7500ca566a1c5c90b0716367c0e1860520e525864b0919a8c232ed43088bc910c5242e4858b7700222e143cd8d9f0716070cad3870729961d045da8e0b2972351483e80c509f6129c5988c55139e2f5c3108e0f10e62c742038eb892170e2c6cf80112b4e532c3a0890b14d62dd45808acf069e20c44e989d913a226644d689c1188226dca0194e116e61a5487087e9108e44fc6ce8e330a5e32ec7d4915b128e31ea4dbc1c312160044a6595a70e0e367c1c58605176a2c04567834f1062274c4cc87410b3a382ca5c8d451f8e05240a180c5094e401471289b69217070c6cf838b0c0a337c83945558aaa011c4bf890b03e941ce70594b920b741f49dd4cdf8022569c38381c31b3e0e2ca658741176a049c82d84e324f2337c4188dad069e35145624cdf8f36274c4ec89991382269c66f8c0f247a34e43f38cd5038e14bc83952798cd62b4c1a79278a0b72c1456094b91a8a13ec57b905b27bf0d5441850738aaa41ca9c8caf5069e2b0a6afc2491abd0e2e0e195a700221c1c38483f507153e264248d8f1f11435e11c8c009ed7047c0404d8f90923daa1fac37b00921814451818f1a661984315862f278248fa1c5c01107162e1486b8b7f0e862cc45bb94e12b4e1c1c38480491b3e) (ReplayFast.packedGroup 6 0x220c19986d69d0f19ecb3b89030d5a5884b25443f8c5a10fc2ce860118aa17c486c8d5910fe4a0444188930fa23cccace865e98eb180463a95b52b51366e4448e868c8332dc63492cf28922dba21fc6411b361ef421f4ba78d0a2e9c00b4d9b8b3a18b46cd8e250c021674a4385b49b3718b49f2859d2972018486c8d9b0f0d517e1e99054a7cb18b4b50890b0b3a180462a85f117a604749f289c92692176c82553e5acee1a1ca2f53d796fe2db43a58b8a840308049d3518fa5ae0eaa6c3cd87141d2926ae68523248e019c92046418b3a2f343e38683210e1e041818e4d149219049f2518b84021b6a7abc2f51eae0f8c13983b097d30bf45f450f796662bc45b78b1f21ee2c227ecc345157d190e4d28fd88c83190432180169217223c4854e4d8b3a39327e3d44727ad3dae4cc8c691f8e17ec7254e4d8c821f3428e852d0bf21a247b54e158cfa4a4a5c9d633241e58b2278c59d1bde03341bc84f106f22e4c030883a921738548c587812c26242c8c78e4c9217242c3e69672a31718b48c556afa1b21cec86c86a30e7d38562ce8e150c8221ec2b7950e9c2b167430094b90c5a3852883d10721a55ab62578fb2a3bf1f2c8ef56ab84060dac90f8e8ea73f2c3458d8add16322c7c9cf8af4ad531bbc98156a78f961cfa01fc041007e01fcb3e86db0d061f6ab52c37914255a8e21992e2ad4310cc940569f810601f418196189a8f351c00a46d58ae215d436a569d8f2e3002b4dc8550eaa511ab0cd61907655a66151829f0dad5a5e3288834ad2b0a9415486d6ad27193441a4ec59d8a2dbab48cb352d1f2e246d18af2ad1b09243b68738ad173fdc5b84f0b80ce3c2ab44c51d0f92300ab43c56f0ad6364ab42c24507615a0e59a8fab15e55a06b3c8cc517ee1b5ab3fc2af0fb55776423871b2bba38cab3ec03f00821b625d3c4d7174d59ee26d85d0acf31b6490786d4acef15bc2b586d4aceb1b5c2b986d8ace710d42198e4cace31594332566fa5ae11ca546c793151959b614e83aaacd7592456b56698ce61c72b33cb8f16de2e1c5998af100f62e02858cb7916de2e1c5998b0921622bc2b32cecd0f11598e0c686669a1321044388d091d9559861278e94acbf46a41d94a8d90822a32b2ec2df04e209ec1d5565b850207a2abed2c32af959664528de8acaf1bcc60c5655962a2c5c5908b1b09ca2c7ab29c7451d7d59460c6814eac9f19f412491150e795936892870b1069592eb2186ad0a8201aa644cc890e3534364208d0ca27744ec5a65649959e2b4c2728acca9df53bc595564782ae1122b22d1eb0761590e35882810d594f5ea1993d716d5590633f8e28ac7f2e243aa8b70a4b72c045858b0924b62bfa5e2c06700ca1e42516ca2d14de2aac5e2563d944a299c5518bc490bb227442e8fc8ac4b036c1b696251f4d547621d951cac770b4c0ff8234ac730dac7674e258d0238929f5d3eb076158de40c880f05460b7ab1ac74b1605421e1809086ac673fb41714ea186d63a82923c5f9248e17ca762cb8116122ccc5c3939b15e118fe31d863f002a3b1291dc2fb085a48eaa57d4af1b0958c63a18da2ac5f09fc0f5562d854608d2b15c42d085e3fb419e562985061012694c0db1a51589e13f91f2ac4b331419e5623807a00fc19e50afa15e2152a2ec51d28ba17da2f6c41b0bd94f5e5b38b2915ce2dbc5b482c110861e5474d50a79666429c5c3480585ea1a2c128962327ae1ee400a811d076220148fc56238f76093c9eb4bef8f2256bc5f74e978ef63a5ab10c06700ca1e32b0fc67d05ea0764a47561d80ca07846034ef59dea2732b0dc6b300c21aba726cfed247e0bec7265619a1d20952b0bc2fb0671574e26095d2ac2b19a471356138c86458e21a887ea16342c46e65005886a40123c0c7810606047c8b15005823a3ae4041864327ca4012b08c7051b2d4f9628f93e48f031f3c12787810d12147c39f560f90e221b420387931ea948963449224a27744ec5a5560d908a21245c754efa9de2ca2b05d10f1059426633e9098ab930ddc7675585ab925552ab5c1ed12f54e2e1b4938a907b0df441e54e396e21dbc5c154cf93e6427aa5acdcd15d948ce21492329393004c00b80151391528e91b8ad0a77b09ec40a534f913239a290dc2d703ba486a97cc9f31c1d36f66de87cf20953be62c88ef8a2531e5c8944abd868a2af203dc74300f54bb63b794b4824b006409251ed86a647b250dc89b14351a7634f869c9d8b18fca51485d90ba3b1278cc3ef1e314a2637e92f88d431f84350520985fe4a22811c3e52411350e8118d429a97227c9de8a2325d9279e45189e71a9631428aec7c7111e21ec31686830c6e21f40b98cc50dba4574153873f285615049474ed190823b42748d1d71d2141be049906e9c8b005c72252f18d0e4bc28edc09123b501ee423807a9e8321149a74e6f9e8239ba967cf4129c504969678124805721a4015469d8cf61a72a3dc091299d3c3e4218f0e99230bd4648545182d2514299cc59b28f5432e00b90caa58b48fc962511d82964ce242ec85d2239495e32a9256a56701a49594f1980ca3c62860c2f5218102e618280b8a233005c88c51fb8caa47ea5cfc843173d541e2d9956aa89f05cca27543785fa56129e3c301286d4dee33993c69bff210c6ff52f98b364be2953d37b01fd497e455925ea023)) (q (ReplayFast.packedGroup 6 0x59f6203956aa50f012c2835209972a136410186e50cf659d479992092cfa0bf4738928728195b6632e86652daf051c0c856d5a5ba16e2b69c8a9107947f68f5814d0d12152424591fd00d55b462cf84af0b7a47ac35956cf86de44d277ac1af1de95b3654f80f315753c9e2cd8a751e4e20b49188f3d095e14fc9f256cb8a9216e277bd06b1ded44363aa910cad932cd40798b26ad8f3cdc07996c2ad8b4b1c91f4f379e6e2e3ab61cb5916c61d2c5ae56c196725afe2ee8acaa47343a491c83acad7b18541d256bb908e2d72b42c3012d095ae6a8d806a9fe7166c7f9538d86d620e27f9cff31815029e2cd85bb271a029c00d8c0b28fa17523abc6111b42096204ac75701295ade56c96b591363dc2b59c8630eee288ab58cbd900d55a860f0806aacef06947c3567384063082b25c4b5206616fc41380b50d6206e418a562d838a1d5483556138dda1be45bd8b71038a323aae6d2dd0b6956f6430885f07d2288aad4c8b10792233a862c3cb2189567625885beaa77111c22482b52b7954d611a823305ae07a2a99c67b199a2e54a96c42517ed4da69b48ea4a9ef2d8c5ad8b5909ca2d7a0c4c1891de54da61799368a9d3132427f536986f6033496085bb26d215246f7401181e60042a69d313275601aa89dd13b16ad53260e881fb0465529e41a88a917562cd2a2fc9991b1631a43368e4b1aea372ca2f549f8cf61b8c3565465837247243348698a8b3217c2a38666a87f15a42ba8664a647033c0329323287e0c9c0ec92a528b151262cf9448a8b316fc2dc84af289316844e6543f819e01949e88a54a6474c8c25788cd16c94afe0678379257e0412a1ac5dd16ad505616f829d05420eaa97ec89b25f94a269448e14a7cb20ac817516587960b048b28446a7c710f4182955327c303cc589453f8cfa445435981e103b24a6c29f806aa73347148dc814918e10676451860503394cde24d90d294c31db45308810a5ef09f41418474a58b0784357528b802e5192480c7cf29a504a60a9812912014a064de87f0a4f710c443f49cb802e004c00a89caa48f2b7c1ab8ac4a0df41bc723518b8bb62c3a8adc7d310f5430e02382c3125e260a815d43f15e940164e989d921c231a44d394c920dd3f963e28be09f83042c1ca4f618d0e287a799c203274d3bc634381fd2ce93af633d927a920b301c0ee806a839324140e44eb78dc219ecb3c440388e211dc96b9313050605142014e45876e31ca316c36d142514b6378918a8243218c296885e81e703cc090862d11265052604cc090bf136f602482309b370da4024963a9abf274c8754bb39516407454349e1868e00b2485c2d32a7504863168c55024202a470541219b7a167431686010be2145c62a9215024216e4a2c94550862426a090cdbd0c5a315407990f11b3616743008bb3242a048448594b90936278403e859d211236f24f0d061247e3fb46af904b2452005462e9119007601044f0902b23e2391433585df133a44c48e689d9132236b469991ba8243020c3e7812100fe1a2c75b478196de334c5bc412181061e040904eb780ce019452287910a3e54b2754c6fd25ed36f6079859d0c0218b462a90f11b3617c43c394b91206018404285870ad6197432f8505112e04ec0c880f71c153226371867b2c8530262b58491248d2fe61bd8ebc936f210c38d8bf928991c865c38b0507822c6a38fc71f162d10fe21f872088ff11fc604915a8aab2e043368b6e87eb133424c411b8de208ba079c0f30aaa18b4079859d07ea4f843008bb30b26315486180f30c5a16743008bb31216046c6de43f5823603cc485878119124014825411b8c5a03cc08d87b707e9046e4db80f30c5a180490a8c550b3a3aa41ce8eb72516046c3b98bd900f93ade31695351d5318b407986010b3a2ecc62a8781023a48fc62e94a4936f16740798601176618b42f885170b263154861862d0b3a180475489b701e53aa69cc80f30c0216745d9878129493a1e90a85f10be6145c0888ee31ec126de90a94f7136d39360f08fe49ab319f4b214c898f9a14746018e4c98eb35ec49945b78e821cea199d33707290b3e0a48a4881e718b4199859d0c0217c403b950b0c5a03cc63a88970b3a18042f88421059e16d2079c59d0c5a18042f8850918aa366c199890b01e62d0c5bf8b7717162d4c6448b85112653a42db8d58991319cc42187950e8a32247464d598b16240ca4f87c51e661982079c0f318eb16743008e0b2a0e16d2079c0f32b7654022dbcc55023a167430085f1112653a42c7858b0a46529c21993e281e71674485862d0c0231542f8811d05f64c94218856f2876483c19c804f06820e0c07985b697ff0b5c7784bf185b2076c11b4bd98d02075c3574a4998e201ac432827f0d5d0e861d08bf110c9256616c82370502204a38fcb0107822de231ec4732a6611da296ce8b1f810e96884886286670ccc38f852d0c7a0e943008eb70d0616745d985f31ab205acada9680874b1c7c199863d1d6e14b41d2859d29ee18046588c5502de2562296c7c70d0618f4b50852d17b24b12441cb6f161244c4578471f866618f42ce8cb118aa542c056816909b613645ff8041149250d4754443f90361c7a199c59d066618043168c551766485475b816b09ba331481543338b3a18b463a843f0cf620b419986011b363a1c2f843338f7a) (ReplayFast.packedGroup 6 0x5b6e56985df16a1081e009820725d21f2c15856b98d0a1364a55c5d10c621754b6d85d0a0bb5404a554febad722b546d885a10b3e166c03e8feb03b22d0c371905cad735ae437195012dd3166c6d8533da54a4cf2292c56d0a495ae6b5c8db0adcf1abc35681e1096e01aab6bc0cf0c2e16e2b5cc5a10b3e166c03e950103b24172b59cad90f2e2b42b3cd35d0e6e46bc2888012ac670a040f256238daa59e285fc6e5217d484e34180870f92484aaded1d7144955c620f83aaaa3b1f243e58012a97b107c00954a5819234ba9f8d37f0dba397c662539780d60b5c4ab537d8dae59d43ed53498b5616a403e52db9eb221b272fc1731cbd42fe33d90be9c230dbc17992350a9615349be8e1107e20c840e89348a5671e5c5c24e1185e648d42a5854d26fa38442a3836f25b64acc00e81fd03a21a1c0db93970f0e1ca42da859b0dae1b7437884dd2b2654429cbc6eb05ba08ba9bec0c70b4216f29a4c07d0b3e16d297dd36126a14b6e179836f06460c8406381d1256701f4179859f246a4a2e2a5854d0b6948d61b78f5326265ae28f8c82b0b6947762a585bca3ab05ac23751cd8a761cda8e0c1110bed46ee3b5858f101d451e96b841f08e93b5e76b91bca233080c3758c328f831f043df8012a21b285c2ec50fb89d61f9a865c8a318a211ca4dcc4d11e851ece4208c69174623045e189b90ebe25543d98851218314c47234c338d0630ca830c0f316bd41360798b60a097225c8ee502186be3e9a01dc04900753dce7b981669fdb5b5c32e4f6d819a175a7b4c1bf000a46cc18681351ed93cf61ae91351e43288c6734f1f90925b2275bcf332412080c5ca8bf702de0cf426c93968c8f191c322801281a34b0c0684c8790da0a6c438495186f6321a20cc951174610643ce8da29c83004c31b92349b7f56f4638861b07d6218a18ec6f91e2212d47ca91ef0a0e195c81985bf104e0c72689c5491a2534c61b58aea99231f8c2274c1f8872004a606c8630c363b8224bc73b178e205424b858b0a41020644d808097930d84191487390e61e6c5af49d78b6a16e42a587d681030f9c43189d70c1602024ebc3e710c2218c2a689b305ea00644eb8ee100d6430405492b293af01940a591c081030f9c430886305ea408413b8a2280ff3bec855821280fb020403f807d0025272617a83e725b63aba4d9c2f507ce21844318c2318e21e140a094bd03b23242446cf8709261b62286cb7b01e62d6a1ebc75307a23b2a136c311061a04d413683d68633208417582ed116e143446f87b10d75010644491b925f6218200ac0152b7900fe1a48266807716443818504802b2f24b594013a47e005c00a8fed0026007c01f928b007647347b8836d2c460cfc44688a705f610ea01dc03f2516004c00a8017003e307c9a480410076177469889c8807f007c01f8319181a22a400b80150026588c17d951c863300fc41c801e807f0c6400b8015002600fc6df89d6807f0c6400f803f1392004c00a8017183e4d242ee91cd1ed246ec1c0904d05820de483083430fc201041e58e4123e23adc4d99119038a58b477b895d137e37449b24e41803e00fc4e48013002a005c60f93490bba473441a87e10d6e5934ad38e66863300fc4e48017002a004c60f93490bba0c648e64c1f8b363cf218cc01f106642a201fc7e1003e005400b8013008200ec18c8c1f1066140c8c184b5111e00fc8654c1f8fc2007c00b801500263e547b28c1f2ae203cc7334c1f86321f8400f8015002e004c020803b247e307c4c891c51396286c969910b18a203f41fd4c1f803e441c3f08319002e00540098835247e010460f86490c2a19849f885bf01f2286a18cc7e1003e284c788831923763904865889d1b7f441c7334319802e0054009801f1e2226cc3f0923f1fda10f46df904d183a588c19f90610632101c88692289b7f005c00a801300761c14b194d318dfe43ea00fd147003d03f6065818b01f9272e8e28615050646e24c8c58d1e3d007e00a8013002e3cf482580150026005c01d923f2692177c8e68dbf003d175e30a85b8803f46ec82593490bbe473400a80170026529469885d7003e010401d899106d20d7c8269061058220c44e989d913322704b7489b3038a272c2818505093615e434c8c390fde19a48f8879323a9272e82680150026005c00f89b31926412c38489cb1e421e4c9d191ed223248a24e5d04d002a004c00b801f00823fb44d98709192646f44e54991a0964d242ef91cd002a005c00994a51a62175c00f803b247e3fb40818101067e05dc0c580cd080e418441889dd119211249be844d076a275c15982c12dd618544c885b510ca08b42588bb505021e2a698c015002e004c01d923f068634c48dd834906aa41848e68d33819a0402698c015002e004c020923f1a6226442ea8017002a004c01d923f2692177c69991cc9a630d0c00a8017002600ec91f83571a6247322ebd04b002a005c0098041247e175c60f96ee8baf5b9c2eb4bf58b2213fa2ebd04b2de2005c00a8013294a2fd42eb56f1802a005c0098041007643eab77c015002e004c020803b294a5bb62c886e90a0957362ed95ccadd701f4040807f2dd343c473356e78022399ab72c61520653c164508f04adc7165c33c8932adc3152473156df93e202241164eb58c263ad2b6ec2f3217d5b6e2e781712cf1)))) (q (q (q (ReplayFast.packedGroup 6 0x10ce689962d2cd622143ec843508664d6a21ac87f1992456c21a8012acd73ce45b147d9ac5a22646898885015b0bec218927b10fa15d4a5887d925620aa480b83b307d602b4091562dad762d92afdc89b1b7d4ade1a28bad079658b44f451ad810a061c31a85448b4f168c2d39709235a4d8c75c92b71d615566a778b32a1ef43dc5c34feda87e15a47f65417855e004a9bad5c7028d40ae582902b15b6556457f534facd62b62890c75d079a44827ecd2e9158a3f6456052e9a5d20d2c1a38adea5d32bdc1a88adaa4cb43bc1d951e595822b640118ac2828f15140a381908c8b191493251adae124ba4b8749878f9a1f3c009453fa6ea1982057d1830dc2166c67b80af219a029c53c80810a7d02be37084af1fe602bc17e89869aaf07f46104a1b9132286c41c489998da226465f91ad113247947b895fb0dfe1b9c9a7859b1072355c05351e5a82e479444c96bf9ee25afc5a45417a3ca57ec37f8b389aaf3fcc1958d57105a39e466b51e59132018a72bcd570c2a395c2eb51ad913247946ab512d810a020c3ef4fe5a25a46b47f28c1ea7f72c9c2068b1295c32bac570941715c502ce059807ca35b46b49ad9194a05340a457f52ff90fa05cc43d516d885611d206ecb2105d22c2a01ec0dd0079344e97f8b5c9393344c42f40a985ea0f9c8b683b1015204f44e4539ba7362bf4a5c849b2165258e11e892512c60bba92ed3c31f3548065948b1529ca4fec1dd9200828f1514033814724b95c7e2158012acdb063c4558478940f0bcc6eb80db1a9e281a74bc6f51d2d54267f28d34a77f09f4511530f81e62b92930caeb0e962b9a8e3c4af0d6505062a691eb02812a3656d8f5b06860d3c54688a315e222ac576889715e6008c56e9261157e0bec0c79327076a0f7496b83df1a9e4c7c19c80d503da471c091930f15d63b4c4f489e3134a31046ce86212afa01f41048a3f15d14c3e98782fb244a5422987c62b261d471e1d981ad054a0834b0c91c700261a0c9ae84d70a221614b3c85770a96167c79f532785f611bc993827107554c9e17d966d05c12a3655f818f15b62a34930847708e6498413d914d26424c9c43e8af2a64f4984011961715b94986213841b15e6008c56e4a8d957e063c9938a8d24c2288a546cabf031e4c9c546847905b64efa546caf1157e063c97e97210026162c99385fb076a47acb8f8407084e114c5798a8d284d5c7e55f818f2e3d5c8655f9327031e1094239971f88ee09ec9dfd2c315c94c9e0c792fd277e004c06b818f23b24c9a9dfc18f0b164efc331526187e649829dfc62b15c94bf616a93be9a6b34d48aa92fc9117109c445915510fa18dc1518012ab5346cc8d195a9062935de30a8d76ad070fc44518866acb71e4c5e355d7a9f22dc297ec6370025478e8f18c0d23d64bf2a7cc0f316b1538e1ce8afc9c0f03cc57e4c238cf6381a17cc2f705f201f24d9c9b307ee0fe46388c2293672224a7140c9819226ca611ca23237126ce1af8322801b26cc3b791e3184600340a6853ea9c7218443187851445030e061807ca94f1e14962535b8c6e4d6aa24c37921554e0eb50832099030d4416083bb081a32046814f978cfa1d9c7cb535b8c72004a181c30300f94cd62b8933182e2004a08dc2030dd63a3c98d816f243e4d6c99a86870db6038406a811b266201344ac81e90465046e10186eb0db64b1c00982d32c76046c27a965b10254bc61b4938299cb00743438f86939b236c20cc92915590b3e20c8b2105d21a3c389963915e60b3c3a094e3222a1dcc5c783c11b4e27a449d932f016a032ca7c830e859f58e433e83050d5a12dc4e68b8f2e3e182c7e882cf20f1273633e86af037258e457984191642339456c95d7166a0d1466c85fb0b72032c06089cc99cb2c841e0867d0d5e06e4b1c8af3106a106470a8b4705d20d2c186893d18ee1ac645288a91712340c59a4419ac722c842ce8f6705d219f41828ce5171e0f04b8f874108321ac40dc92f113d224ec685830ca5e3214c5c74419a22a049c3b38b890e820f04579859d1ece51241748abb14fe28f425a8b47106a20ec1a188a9294e2cd44f489eb13da0b048c0893b138223243f887931f4a113cb41857f25e205542048bc308322deab8fc67d0d5a1abc8e48a012e3b449c2b7873899cb19f43b796070d5a472450091270ade33929e8cb7106d60c149e8867d210e33dc7d98303095e01f23dcc7b90f76004ab8dc16502c60d02981c6f126054f6e3ce93db0fcd15663f0968f15e6156472357199166127c5e1571789fa2d12b8ac2f507611fce8f587f2ae27209c39c856f0e793c263e48f08ae170bd4b8597118d06387ab87c8270b4a168cb86c7390e7e1504290570b8b365552b84c5a70b4a01f2b83c17300255c1683e83acae070d8c6415701904e47e418d85b90a9216ea8b5c42d22d55ac6065814d0b71479696988990c3a4792699c3791a6527362da902f096e4454b5889ccadff0214043843aadfb2ebc98d56fb96822d1459d84e516793bee1c08efa82830eb4ad5814100d55be699e85b9205e0316062807c97a748545e9807cadef0bcca5b8323143e07542004c578b52315aa07c251281d5bd63d8841310dd2f5e4558bd6ade74a3c39d56f18852004a5c9c45526950b8e171808317253aa62d0859f00fa209c25a8ea8addf1334b75c4a709f9) (ReplayFast.packedGroup 6 0x5dceb1c8e88aee35b74a6e91f727c319fc03e4e89a7c23a22bb7c88f14355db62ce8e0b29721804a734e8991ba3a244528899161a5d9c58f8b15197e3dc46f4883515ea2b7437f911b0e962c642f28b129d132c5cab28b1f1d122c4ab26c88f2c995dae37d86aeaed3164c042856720292f7e4478bdea237446c5d55733831e0d9423b5457aece515c689d7331a255d9e58f960d01e629a2a2bce4116423d64a2b8b1d1d13226c74454579c824cdc590542d818e20b299bc84910d2515c7ac942d103a206c99b860b10ca0ed46a28b0d0b3a3f44a8b97690a2e0d24bb35769816a545c82885172ecf4bd457a53379a8a2c343a085ab176a2c548a58ac306aa20c44e98999266e1a52bb2c20305fe0d022b0c561051e236abb1c2f9064d5d86b848dd71f7207fc50b54178aea3fbca0b84749e9f3d3c0ec8122883304cc20c575d8f625d72ac1c9552b05413e3ac83c7038e413a741c4111d055d7e3d1975d881e21baa5fc6210b9e52fc436575b8dca54cc911573381e6515a720c8891c825ccab8cd35b10fd520e80f86970d2a06fcb8c4e2f8d0a1a1ca7d46c38d8638ba7a8ccb10c5218047a89482924f369c4938e2caeb3078425994f0aeaf175c30a80cb177631c4baad33d17b20302ba9c17126b95d462dc974f97760302ba6c3a901c15d2e2c985650c62384ab93c9bf137626946208dd52e4e3672292c4d91776319470986130a491b1636282092a77048c416545386a254ea768c7971da126de38989b6815b03cc056539fa8a64e7a9edc66b27b53bd60798ef49f8f21347e3405f81e6017aa8cc0c72a3103569a480d4a21b5c2488656f982465be2068c59d01a145961a29164ae7320bc015559b85f2566ab9bc0f32ae95bd60919738ad732124b7a4d2985fa34a2b4fc1192d3d544eb849512a90f4d24a434dfd9bfa0c0aaf6c2f72e6d032617980c8a7331694b5c51b78c2a46da9c4c615273145aeb8495eca02303cc808502185f645aa2d0c2f320410bfe9c480c68247167c17f40c785fa048a03ec0c700f9044e089807c821b043403e4119823201f2070c0e100f90306060807c817f02fc03e411f823e01f2055c0ab00f902c6058807c85ff168403e412385fe01f204ec09d00f9006e00d81228033006409140e580320392ba4c439198945264448fed229114fe0e9822d045e1bf402641438c2e398c0a1853eae8f1dbc2d58b629a6b225c91b8d349a2f032c30b8d16973701245cd573b860633daaead6391a914f469e882ce9c2b3aa470a554f95fa008c58954a190da553ca504d498ede16ac5b185ab2baa2bf43b397430ede16acb9d92a10e823522ba2ca2f15a535265af8ae516b61e6c8c08d48ae8716acb9d8b64ae3f16ac5b252338ace19828b1c64722c6004a448c891246621ec43f87cd2e3d5d0657e802d16255cfe2ee8b44ae7b17ec2df573b911e5cd6b9a8e41a46e10e472057398c2e5be2b98c5fb2e615cde0ec81b6ae6b223cb99c87f10fa1f3c9ad573194d2214253aca751e4601f2aeac2f306c2575441d56f78d622b62640cb5f15ca2d945658b13164e320459c4ba788f22e9c2395093a126422403e5679a3be34b2538ca71075201f208ac11500f95836b068f25163d54be0e9952e8b571dcc9619679003216acb7c56798ee64b0cb3c807d0b525be2b3cc59d21090b3e1678b0aa7bb3ae49b18c028e5f445408b87730b3a4b0c2fb851f0e5e0c0c1d893dd14a90c0e1808302a667063c32f4d2d80261f24696429f86720a7c69a4ba785424cca06ac0d701aa2e9a98ac6610cce18dc2c9529da0c24a72553d2bf00d528be51794b916bd28be1b6883b145e56d45af4a81819a52da517d67920c22dac5178aa72d962d4424d8b4116ea2e24540943329c24922540caa706da20ec4bc9733165e2e245c390d91502389c98a56cb81b63fca98ad6f726292a065408cd701825b2a98acb1b249a17ec98a8b5ead4b166c9c38fb8954f23749828aed2d4a3f845538b0521522dac0e28b2f068a5cc45af4df79bee10c4447887f10fa18e431b920eae632cbc1e580f329722e2403087411ded5c8e8308b88954f0de46748aa716bd5bde310839d16bd5a965c39679a2b62d7aa24c407188221ca517cf71145e226c5c34a95819616fa517cf7120c221344bc8b8910823becb528f172e622c141bc9449019a28bc69992bf118a2daca5b972305e6035cb7b865b0372444c50f85bf152a0ed400e849b1d4659e4a199048ae633bec8308b89060a5cc2b52cefb20c22e24b529731ae624b2ab99c59d16bd5cc65af859d1c165cbe06097231c4d4fc6376883ea6ff37bc32d88c4a68b099c1e58eec9a3b0db406d934510563474b84534586da3ee45cb84db26fe05cc9a288292c494dfe538937ea68b2e5c26d8fb902e658945fb82fd05fe4fc236ad6812cea1b5419b9344ae5b0fbc237537fa6fe173c738572b82e65a02382c7051712496cb098af2ae53167496185b50b724eec25887d6a0b759641bbd15b0f0e532c1bb438199325c9c6c2437790760e041bb905aae4f188471a5049a0921a6a71cc8291c725c8ab92c7c10db5416e70594b90c02416a5d3cba700f95a66b4c8230ae471a14343807cae43136478d570f829209fc18f83fa886710cc079942922b7226c88347d9965a211c59a44339a2658b4b3588850fb210d421992e326b5)) (q (ReplayFast.packedGroup 6 0x213476180c727e24f5c2c8979905a60354374833b067a5e7410486d1198a5d24b958185085e500432f80ff0bf602fca1e8ddea7e322941b693f0af475104761978f24525e4442697a4af3348a4bc8884d1d861ba4bcc84d1099a5e8cbc797a58bbe306c9eb57a381ae351caec579985a65e6406b96ed80965bb476157999d861ba46c882d30f821b6c78d820b2bb2004c02596738b121412914cec30dd2134c6c8967301c648a2b39cec30dd2134c6c897090ba90b4e761874104060bfc16997992f22038cb3984d30682209c72f57999d8621343a084f506d64f5c1b485df2f1d0b4e10192c70dd2004c3e082d30b22204a27ac203258e0bfc3748e8f263605bc00987c1054258ec29684f51025566644a9598af2f204478087deae432d9c3a58b72a32f0b6c9524e3d91561f048cb8e3cabcf1784bc7535388564d4a914c7c12e42038271ec7c100260b544084e1989b2136c0718d4701c1348e1b48d229733209c5cc97089a47036cb7e931b09b2031a687ca0716d21d845164a078ea61d2cb1e40d5a8661d041a18e3d2f2e343c1798d231a9e1f045038c5f2abe0ce400982092bb2135c78d96c300c20352503cd231c7a5e5c6878a070e8250ccbcb8d0f1a4638f491495e727ae0bcc6a787c126c23864bc49441230b176cbc84e19af2e22aca194d239a1e579c17997971c7a0d0ca1987412f4616846eb9185034a38646eb85a1230a0694bcc80db05e6348c22983209a473c041728d230e195e8e9149791068638f4bcb92291a1e579c9eb82f30bb6510488880cd2f430fb498984b12de95e7e3a587611556560c5b95791969e1d2c5a555e7af225e5a687d2292f2e50cc9309635069a4f5c4538d0ea8832cfc3a58b3aa4535e5c1a1943315e248a4584834d27ae229c41c5229af2e50cc4559433068638f4bcb94412bce035c914818f25f95e7621184250025579e17995e6af334d842d05441a88238f4bcb94332f325e742ba8aa0af3b50cc2c487412f12203cbcdc0112d85281e50396c2a8833c5c71e97971b8250cc71e97972f322d14a2093d6af33229c7b857979c7a50ccbcc8af12f2e2ccabccce3d28664984bcc979716515e669308e3d28661d2c596979786a64f5cbcac8a51ee138f671e92612f1e0d444e18e3d24c25e3c1ab9793a7ae5e467569432ac6b58d457f4e3da8662bc456b834b06a20d5c5848b331c7a4f5abc7cad10e962b32bc6c8ab262611cc238818d05b601aabc5d35b11015e263748589101d5e1ebc3816900315e1e93e81690035357644b8d5ca59f39bc75e92cea2db061c8b65785a9da4d6a8b3c54909711ebe67187af22cd5e0e90f8338aecf1bc400856ab8dca0042873c7af1875425e0c788ab12a1424e1b58eb68d8b226c73e46439836190a075c6431836190c84b86e121ce2b0c3628af511ba2c341a390932b9e460c5908b1f226e50f44f4893b01d612d4b25924599124a92075d24515ba23745868b1b0582190c84b86e12306439c56186c515ea0d1c58f943d2126573c590913713da232422789e91276245ca2b9165080e19ec58780451b5203ac2ee81ed061e2c44b3a82e727325aac1a053e39d524a4a922d6a90c85425e32196a91626425c4f6915b27c5425e58986c5248a439c56e8ac315ea23745868347127e5d9c58f943d212e0c529f1c8dd161a1b1457a909327c62c7abb3c91b21ce2b0c46e8b0d0c86226458d8d03161e1bb48c150e78d8a190c77d836d1ee2439c85588dd15ea2c5458d8add161a226c58f9767256d5bd695285beadc31abcb7381e103b25bd2889c17b08991b1632186c5222616c4bbe51138c8611ac3628c4b86c25214179832304fe284c62590ab03ca0074bc096e1097111ae1b08a1305e63bec7b88a8122263c5c13f92bf118a01ac235889b28491b161b086432f063dc40668ce90b7e1b142dd578186c20bcc1049780af07190c1b08ce9197e5ddc36285bb2efb0bcc955cbe9105a1a1403e46c585e6048c2d786c50646521473d885b03aa4aaabbbcce906c20bcc86685b52f06048a849c6430bf6424c67482f306c25ddcbbe85b50b7e048c06697838d8a5e0619c8c1d2eff05bc072577daefa190c60d8b1b212632fc44d8b1f19d21b8458a87550dda2c3c17996a915ba2374586849b097250946c0911303722b0c6818ccb0d355df6849864305e61a142cf882caeef424c65f864319d21b8458a888f16425aa456e88dd161a306c58d85fb219a126c8598b1905e65c42849c6432d522b748498af52eee4e7e44d8a1aa127237458f864318362bd45868b1b28ae17ec10792b7162a1b8433d8bbb2b9e2c84589859d21262c643cb939eaeef2374586864318362c6ca2b8efb21525ad456e86e1163e4adc58a4f299e5201f2bbac1a503c55dce17c882cad57190c06380e101c61a1c1048d472d561b5c3c9935d273d5c9e0c69240a83722a47b24c8b8c46322a744c4d32a15190e46e8e890c86575433e941b2d971be466e541b9d12190c33e95d5161e5b2c58897272836586c589541b8d5242a4a0d5727a9722c4ab65d7772e4e5a96b6596a4ae4f5c9c7448643014e166c33e84af28595c9e744977519d1190e58b8e892cae2c6cbbb888f16421e6c44d8b1f161a5dcc56e82c116324e7ca39831d137e5c9c3215777aeee3a22bbdc0e11fe55de607093c8aeef20d4bbad5a71625) (ReplayFast.packedGroup 6 0x1ffe17982f1134627cc6bf967d23351b3614989628873229441f44199d86213406a93d7114a03fa15ad07d0b7503fe42680d527ae3b0c3668cad2881035642696c7007f20bc07f884d2f361b34a208ec30b22397c4ee88c913a231044ec89a713a6210470c89c30ffe03fca018741109a00fc93080d5056a1ebc550841102ae3c4c226879323310ad607f803f109a035436694411d86164472f89dd119227644d389d318d2210470c89c30ffe500c3a083cf10aa17ec09996c30b3a113c15988130f2632cc35c8621097617c4a1d84fc807f38644e1803f06aa2fc4bc7403f841e1ffc70c89c31082397c4e88c412eba277446489d9134e03fca0182b51d861f844a687af0832104401f8d0f2f1e015c02883cf02fa273220cc7ff1c32270c4208e5f13a23104bae89dd1192345415a8ec30fc251dc4b78e231786343c4958157087100fe1b4820f007e58d4366944102023b0a01fce5f13a2310470c89c313b2269c42080ff28061ffc3d7894d2eba277446489d318d2329468a82b51d861f841e58d5b2c1200fc2088d0f11b6015c20c4bf18d9a510470c89c31d860d0c1a48bf0a453132cb7552038c6a480a72fce1913861b34a208ec3109a20c41a180d506aa0d24381978f17e358d4080c049019a2fc408092a5258237ba366c84d1cbe166cb6186291f721b32900c54919ad0a6635e82990d71461620896469cbf213472f918527ad1b36366978ea3d30d7c88846cd909a1b3472fc84d1cbe5b0a8b6c0670b1e15240b34e5f9d861d0472f4f1b86da0d840534e5fa996306270cc84d01fa5e4a4a8c0f316b9213e060810081fb3b0c3a080fd12a21644bc287411d8603fc45589510b22213432080d51062274462080fd0c4220bc79b94011c3221b2320c8ab05ba213a07ecec3115620bc07f8741109a03f4a2085911cbe0b6c3204e5f9d8603f4a2088ab13713866b6187930022203a550c0ff28061ffc4a68d15056a343cbcf937b16d126e695291e092a303f4a20484f8b22498a07ec0fd2bcd1ffe07f97208c835e6c40c40fd9d8622ac426818f01fa2a843a8907b24ce0b6c2fd86010b1659ac32087ff2f3a25423ffc0ff105e3b0c3a0884d01aa1c346ef88112f2e0ed415784748c83213476188ab01fa41ec300966b24ce162c2fd875105b6063c8af8013085645b44a883b501aa377a07ec18f1d8622ac41780ff0e8203f49ad82d50852254432040fd8e823b0c07f88ab031e1884417884d1e6e50043ff80d519661e4c07e86671003293495240fd9156163c2c8858b0e1a3c5c40882db05aa01ac009817101f91ffe3a08ec31156063c16e895105ca5e723a8d2a520f51906a7687c50b221c34408462d8b16566221cc2c508990cb60c388ab1002163c8a342d38c724d4a07fc0ff065a5e4215ac75f0ea22da20b5c5710ad617c207fc16b0c82136406380ff1d86213415a900d0682386406d86e70d9a5e3a15ac16b01c639c4b848c6282d7190426d862d1d862134203935f13861ffc0098439085e3cdca00816b0dce1bac36593d724c2035472f8831056a274c4ee8c6911924b3c427844682d7190426d87ff002605cc0b582092e12480a0b5c641109a136c3ff801302d605cc31686d7104e0b4a3ffc64126be101c3168ec3109a0a1c1058437085a3cdca0087ff1372397e761884d0dd6397c37393d69cbf213406a89c30c5a20c44e989d113ba25bc6348c4111924b3c64a884f0a72591c68749b98dae386441385d28fff190442684371e6e5004105840709b2031c76186210b9e0cf41a18c1b19464f5a320c62d1b265c2432085d50da3364c07083370d0a1b72320c62d1b265c2436885d90c821d2e318863500251b46761862d109a364c07180e10d0a420400991e90a325b0a367c6eb04061b6a366c5e127ad190610592c9210118b676187c1065a5e44071859b18c50cb67618c1b065916264268ec3114a4f5c07f8741104e20a434386850b12204c3e086cd0d9e00f41a08e5f230916264268ec3114a4f5c07f87ff230a1a143438829104e3b0c3a0884d01c21624368834124e618d40b582d28b131b6c105910c865b21349eb85db01fd0b4e60496c281ff3b0c3a0884d28821ba416992292f225e6407f8085010e1efcbc489b909a216246c98f1b10260cb49eb8e3d112650044268f370566027441480d524c218b421d874b1eee58d42ef835f2f1d18b616f827b04e20ec408f96c2865b3b0c07f94410b12134416986e90c5a4d0207fd44101fe3b0c37485912ddd03fea2080ff05a65bb476186e91b22031c169832d017e0d7c50f432d9d865e6419680c7109a0b4c06a920106760d041b2836d04164f5c0098591030a347c42686410bf6197c31796c2a4035e74ba450318f82331436d432d818e0cb4b15833a865b1ba46c880c7065a0d04105969f00250cb6196842f2e4903fe06394412f3248a4bc8884d05a603549308ec30dd21d04bd1859127e24f5c07f835f06ca58d4ba48e710682027410586d30026203c409889305660b7c79b940104e209ec3a58119075d1d2e4e183cb20621d2c6398b18a063270c1e58b6914ce28945518b1529ca48043a8826705d244e449d930d12b63b64b719030ae93213476193f127ae164416986e90e8249cc2179748a4e71f049398012ae93344c4e196350796213406a818502e6197c2fd8dde81ff))) (q (q (ReplayFast.packedGroup 6 0x15162ef8ac486530ca40f08a550b760c8c25782f886530c942a2832892a302f40029602900b167484d88050a2e1dac30485f7035e047a47ed69524b2204a3f2c3031b5d187e1798bc88b131e4c3f28f630db9151641496d105f107a651183f703d1136e34093e083d3187c5118c7103c207a41938829238e0be20f4ca2303c2187c63885b30d6614a49f0402d8b36116436184db005a193430986171816384c53e8e530b7500b63618459219a398c0f484890972019c6e494fb1fe65aa486681e90912398c22c86c30972019c6e494fb1fe6166c631934d09b6226c00c8cb1254202ac2a18ea321b222a4016832b8bd62c2a016d0cd0936226c454802d15ee2c1457f8adb1612112c85980eb235e2c0a016c8a91fb2302c2cd8c631cc602d431888a91136403419e83411066101c2168bf7054e5cac87b80eb0e76162401641e988b21b0c73190cd21b2136c44d88a90b3600642e885d5112218c431a806700ca052400987910972335c00e81e90a8a20ec195882c8ff7139495b8ae88bd72e3c59a8b7117124adc5794545816a013441985450dde48ec0ff822d24b64d3c07596df05660a8c39d94330bd62e3c4f08b348bd70ba4aac83b7081a0d1c1878cbd088d151683e80b51fb21c2c84085eb0f261f2cb3f83af1d8a50cc3fd80ea89b7166c26d85d10c6a18c4009950b0baa20d441c86c308b2006446e836b06621c2c2a285fb0c26185c30a92a1112216ec24d8cd721021f2c68094bf1e6122465488dc92a25151622c90cd1cc649fc33393c32e95136e41c8343106a1b0c2cd84590032223c05a88dd06d6480c385927f09b6136436585450026031c2e78341080e10b4075889124ba4332448c5fb0c2a43dc69b91c30eaa1fea447c59b1f3d20f65c3969d17011fee016844b16151b0e65f859b2dae116402686c30ba2175431886350c9a4e1c0098e6306c20bcc67487fb0e16082caaf8e2f1a4a1b723fdc1ff267e0a8411681db03a201ac25580e08d8733a42cd8459009a20cc36193870b7616d495292030ff65df438547fb85e6546c94a81ff03f64ce2361c59b08b23e6c24486130a860be431c86310d8620b231cc59b2dae32e460595cb0cbd18de59a8af32afe2dea252cd292ec1116685484590dde5a948924459a152116468e870a88b342a46dd8f170b363dc441980db1a36174a166d4c516c500664478f710031051e31985d12ce2151200cc1472aee006431995cf0df203cc52c8b48828f223cb9a82cd0c660064ae786f9111e595c2cd92030ba2051c2b296d8859b223c00c8c2501e62d6c0798b270032573c37d80f315ca00644479657059a2d3c5a88459298a32fc57d4459aede2d52166c0192b9e1be40798b3912a20064447965701e632bc1668435197e2c1221ac9a11d190b36a628b5e82431e7cb0240b180d64a9432e85430b69006600c8435111e02c43de87d30fa223f49ad8013010a571a058c435111e573c058887f055e04843e187fb2a7a004a090c88f1072573c00c84352c9a1c2c1be9375010a3fb2058c88f1072573c00c843526b61f141b5870a803303cc00c958915f9006631b80f3060a223c41c834317be006421a845926b61f3c21987d30f8a53e40758c2d0c2a048200ccf452ede10d422c935b0fa6223c7a2883d19721f3c15482a30f8a21e431c80f30f0e25dc00c882b060653340588067031a0082058ca91059a12942dd401987560ecc1ef801b003202c46c44459886a223c6fb8891107232b47b2887f08b2161c9174df7886a37dc4478cad1eca381cb9a888f245e52c47b891489c0f37dc218888f10720d0c5ef8f65195a53e4079973501d610cc65f8c2c9bef223c43f4d25855e531a21ac88f197e10d2657c0f32ede2d8a4e7c755243125de5ef95cf0dfe223c41c834301d653e407989cf15f910d621a888f1cc253e40799735189225dc41c4c2d939e32bc58449cf939e2b924bbc0eb185a0daca018afd164e5b0c4bb8ae49a2b21ec5f0935a995f2bdc8a7902a886b457421994f9111e345460d8c2d189210d45818b81195e2df2624d38525fe2f840094435911e30b441c8343183653e468a843501d64574a198d2515ee2cbc6248b329a4b19b421a80eb12ee381a68ad5cf0dde4c3a657d2b71659273e5b18b5f18922d7231bc88f086237dc93d887d195e0db431c935b0c6e0aa44e74d0fa5a616fc07c945897e30d447d54a5981e65b024e7c2fb2cbe4ac247ec88f25c65c6221ac88f086a5a8c9ad444b90d2496c57f8b050eaa112c4e78a5911fa22a47b28839068617ec1c290cd1cc6436405a8f512e8123f6582844b10822bfc3aa8853078a29644e7907710d2496c58388fd1d122bf247ecadb1e2e2be447e88311b82570a47ec755151628344e989d9133227044ba8afd20aa542c29a857f09761a6c3f8821909dd112e4f48ca515b621a492d844b160e20c487583432b86036c6e08f17201e3494415979d1f4d112e4f688c9070a2c14434925b15b6347446e943d15ee3f6474041a1a59603ac43494952ac61d540d088dd139d068607592cb00462bec56d8a8b149e21244f189ed18822514464900711ba2a84a1e902b081a0b0474187a1088e112c46d8ba325d204a489488fd123e0e441c9817f00ae0682550c02315ed273634182fb1c4e46bc091903f04a25a1ca18801327aa39c24e1c68501c1) (ReplayFast.packedGroup 6 0x16e43cf8b7b0e1649243c98a5d00fa319c195479f86ee09443cec12327dd156608483770d1e00b45ab90d909362d1cb57879324922dec341873d1d46167c7134393830e451a0dec49b0d1e2d1c12796af0f261f2ca404179909a1a3c1bb8b4710363c94950859d0c024fdca5c802d093643645ab86952b02265c0098c13049e5abc3c987cb1c1a2dea084ce5316f6387c703889b1152229472d837716160424950859d2aa9042670388a51712387c5b8889b171e1d544548b3515e6138c51e8109133a26644f589bd0ab241ba084ce5316f6387c70388a5113622a472d8b0b14fe28f455d8af309c62dc45c78b3517120ddc389810905ea1d543358c8f20ca1a540dc849b02f2214c1da8321106647bc90585032e1638acb05417985ea2bcc5c48b3505822e3c3aa8b7b157628f453f89eb13da27044648d0f0fe215643cf852f008e25fc4c088db178605e41e7844f06860d4419280cd15b1042616087550cd603acb0683bb24323d046b389e913d6278c3ce899b1382251464790650d2a1fc40de852f008e25fc4c0891d11b62f0c11f840b02120e4a703ce07197e2c2a7a2c2f50d165c0403e83269e630bd453a8251178e503a703ce5316f6387c41a86ff11ba381c72dcaf3166a0d145c48b71171e17ac3aa83cb103a396a70fc6f9106a229470f83769ca7394c60d83770d061bb48c18b8f1e62319c2f58f2529b64a82798c6ed1e89394e60d83770d065c7cb654e1fae8619f4b654e07a20e2d926ddc7390e7a15bc2904d879e161c12682c40d1c1e008c4fc8adb11923eaa4d0cf4d0fb91c161d5842f0d3b10b40094637810e020c32443779ca634145858b830d3a27a449d899b08660ddc5a39305171e2e2431b8b3507962bcc2f59613298a0d1425a964b248a2dea31bd6d311522bccb09883486ef237431b8b8917061a745c7874513d627044f08d0f15e60ddc5798b571b76440a31bcb8317122e3c3a28d050d3a27ac4e089e9133627842198705005a116402688dd0c6e5a4433d86e1134207f40e9969926f918de682843317061a744f4899b0e0a2c2c01688dd166a2e3c1e58b892c7218da382cb8f1b0e22a46338f651f2a1c126c3cb0b0b364c1459a8b8f17122bcc2f594c5273a2dea682c9e117061a744f589c11a0a2bcc7298b89171e1d1446e8d0f9712368c59a4d05ab920dda34ec69d1a0a1e1c6c38e1f1c0e343caf84e1f8d3a416c5b24e079a0a2e3c59a8b890d3a2e0c76983cd08662dc43a18851027219b455d8a3d13c25a3c4df899b1b9641526c3c69d1a0a1e1c5858b8f17122e0c7878b35115220d4687d4cb16c934165c18b890d3a2dc444d8d051616343c9cf80eb12f2449459a8d8715e5341644d8d05273d1a7634e8a1b91365ad450d469d97062e245c7869d16163c3c59a88a9198f20d4517d5a716c91a76ae4869d0dc233a234ec31d168e2e245bd8b8f19722cd45c18af3086a33a41b082f30d3a387c5ab49e19c0e319c00c89e11bf6331c5178e070f2610cc7988f4599d22c2a798c019109a3d149818f310bd53d1600c8b57168e42a48814f319e6249da6fdc9e11bf603cc8ad8b8e9bf727847038b651bf62d8a798d39d096a048c0d28d3c86ef0ddc5b24e8180fa0c8a718d30f15e5331e7038cc7107534c62cd8e63240216ea663ca2f1c0e1e4c41a8cc7005a19ec7c186d71a620cc46054d318c6a4032663ccc718563814717864d1cc528be51789e11d0203cc5ad8a2f13c23a040798e30945f5c8c4f0cd3113c23cc45c349e19c0e27846338ff493c33b0c43494e11c0e20ec4f090251c160c5c7a88dea93c310f46988e07107627845178ec29a6334c470390a89a631e5c703883b1a621e5c7988b8110d2381ca708c671fea3d8c8128f4508664adc8b28ff729e619ec17d8deb1d853d8e7038ce89e8b381c41d83611e893d46342868700f93d162fd90731d853cc68ad8ec29a1f226c41c86152d7a35ac6878a1a9d873cc45af4e079c0e456c5ae8ec31c0e456c7d74f318f2e2d72761c0191c0e394e8ad8b649c0f381c370927916be00645ae879716c9381ea708e071d0203cc7294e818d422dea72fc12f1f79394e5ad8e318f2a2d72703d4e12e4537de34f85ba9b13532c41d41abaefa06aa3ffc3610ffd18262ce80f32112362417d8d37179a489430592c30c12047c5c3824922ea0ec451783e324b536263008d889a6f0bec9128d369b1352e4705859d211203cc5c495610a3e436403e93052595354ead98b789a6f1674713908917a6047c81085f7222e004ca278e309a37226c00a4d018dc23df265ec7b50e712f565ea93eb0be617dc2b6801297ab04745ea41f9810e07e49e34caf908e1e5c89f4c6396a24b745e44c2daf3a004c8bc81ff25292f7e3788d529793036c52cd2031f76406c318801285c3109c1b2818f2e6611cc13d82e1229a2f82517cb2f07960c145178a59127652e43008e0b179241f457693bb260a58e42f24bc98b3a5d141a38305145e52e43008e0b016a41f418a93bb1c4e071433e8b6a94b303cc5c48b2f2e8a0d1c1828aaf146229cc517884d04ce101c17d8e0b14ab41f491c49e1a0c203ac5c4836b004526864d0859b0ba6278425a84af1fe629542dc80ab1b5d2956370969293c3166c2e985b52d261b8437c80a69343166c4d085bb14f22a44a7d49a1895e03824bbc5db1645)) (q (ReplayFast.packedGroup 6 0xf561be80f302120f543778601196e0f04174859d1acd0f56476837d01e62dc43008cb713320f041748b7b0cd616742da83d51acd385e11c81ad1c2e0e3a476ccb718d221141e082e911da20ec1a18da710aa305418787410bf606e405a86af1bef209c2dc48ed86fa1bec4764aa1904e37da476c019021110e61c7839502b23fa21bec439115223b441c837d00451ac611c86b0887323b421c8cb718d20f045978da71da61d543a08b2d165219f455083431d9e008a550c305182a06e435786fb154123b621c88dd11da595c59448ed887223744528cb72cb22b7c51d834b04dd10e61748c69226e3c54498840d11da32dc5078cf1025a14e47db80d50872282482a4d67907616e41a18ec68873596421c4c758d0632f2476cc691e2a0ba4498840d1f6e44dc29c80d519e204b465b88ed185e2a2602e898d18d244dc498840d19e204b478a85390bf923b621c8343068a23b471d8ae691db10e41a18a88887331a478a91370a7224c42068cf1025a0ba47db80d50782211465b8e2d0872009446988ed11ae2424467809f016a17ec73180bd068e30540cb80b9039606643aa8a7318ea2d4221cc30f06260d141a38027032e5d1446b8bad1acd035665b8c69108a0f0417480d515663f5c54996cd1e2a10e43a08aaf175a3c3c5518aab201e19f405a830f06260d140dc976b150d10e67eb8a9301aa2acc65b8c6907820ba478a87411fea2a1c380900f016a0c3c1a18438a01f382c54f4ff5881a01c4037806d00aa023c02880530782283c1a28aa3182a06e47cb8fe3145a25847de4fd781aa237455940d5996e0f041748ff5016a0c3c1a78a8306922a4c02a805100de01c4029806d1fae58f418981b90686367c543882f18d221146d388550e8203543aa85fb155e0b7454f81af1cb603040fd822e9fef1d046d34ff5953e31a442283c10b3a416442a4ff3816a0c4c0dc961b0d6a19f4a834fd798d221141e088550bf6369c3a08a9f0b3a20bc7eb834d069e2a1c54196ab205e452cbaa8e0a9faf2a7c6348845078221542fd859d196e3f5a7f6c5db1535066634881989f875cf46ad448381e6298a240c48109053ebe16a88ab031e59b423b91eb21713eaeb8490129f4f129c54885ba9f3f0eec6ef40218042004a7ccd1af00253e0e0848af3069a2e327bec5b306513d8e9a494871fa617da797c6df00212f4608e8bd09cb71bac0084e5385e6338270fc41d2a06145c8a14c3d987a1fc23c6c6ad2c861e32703c6e30021380633e85ab2c352efe7a781e9177d361e0678c709acf24240e54bdd90520b9c5ee4d638b6a16542ce962d11cd2af63aa8abc9a874d240a681492382147c0594d0faabe3e6419d4cc78c0204747e14c4bae12480a5edc0c10b752f2e00e868b1b75297613f814900d528be79787b1081e38024c0c67d0d5e1ab450084b3095236ea3cfc67d2c0e1dbc50086ad0d635c7439e4643885e004a31cc0b50b7d17ae181882c8ab323f439c432b83ae01aa167cef504e7535c9614179819a0ca2084c1791712229465f8109168e05e45c488a504e650d47b88ad884e72bcc5858179171230643798b71038a22645c78c1b16f62294084859b10720d0c13980a7093630e44cf893f11ba28ec8b6864319ae389a139c1792f2a2e220bcc7e106ee05e45b8832b171e15644548b350bd62c2c1e58af3068a09cc160867d0d625d0c31c81b9140206940d4879f01ba0b3c98688331c2d1e7e0d4903f0e7215bc3ee82af23e643bc75c46b196162dc437093d1215518e6139801d0fc20ddc0bc8b710cfa586c35984b70c7209446dd463982f22dc43f083770cfa1acc25b85590d5e20ccb0d8273003a22a417e8dbb049a06b419c833d02de10ea2f5c2730ab21f841bb817916e219f40848b470bd6076417b86af0d6620cc9968321029216c425b80cd0b664cf456c82472bda08142ee8b572e964f1431c42738ab21f841bb817916e219f413985eb02464c8cb70933d1066078419486b3095e01f22f5c7e106ee05e4ba18b7084e71f841bb817916e25d0c3f0837702f22dc433e82730bd61ac4b0d8b648e1703042dc46b18d5242a22f5c7e102f22dc41bb832b171e15644548b3516160f2c5798345058219f47d98bcb0d6620cc13f81b90bd603ac06e8bdb19b24c3448a85fb080e08740f6833927ca031a2f5c05f16c909ce3f0837702f22dc41958b8f0ab222a459a8b0b07962bcc1a282c10cfa04245a38ad90bd62f2c359827f04e606e4358891518ee32dc5ed895f061a03ac22382e71ac517ae3f0837702f22dc42f58123095e5cea2f5c7e106ee05e45b88a2f059d162671382fb1e46048c1288dbb2e26361a2acc179198e2dc2195c89b1a8505e63f0837702122d1c5798179171e226c68d8d4523c603ac59a8b0b038a283c49e8c771a065ada0bcc32b01d604243f08af30eaa05e4426868f06ee156424d90d911ba2cd42f583bb1e822c2c674836105e641243c9870b037211ac6258321019e5094200827523ea1cea2acd4b9065603ac08487e1168e2bcc3aa8179109a1a3c1bb88dd166a17ac90c8f41161633a41b082f3197e27a44f587930e16245c4e0868308d65bdc7238ad92eee06e41a88045254a184c19091f50b124a3c13a873a86570caca5c8b648657126c3f0837702122d1c3aa8179109a1a3c0168b570ab2092412892a50246) (ReplayFast.packedGroup 6 0x215465b83051eb622e20acc69118d221141e0837d04c221542fd8da70e82028471d8931196e0ba41c2820f02b204b476c83911b720d0c1a78349164e101c0cb8ac5165e295c72d9043164a0e8c21c94e482b331a46d388450782215429c80a104d6009c06a893105d222fc0cc88fb02b11c5605089311c5a065c039469198d20df41308da7108a0f0442a8539014209ac01380d512622cc42068cf1025a2a2231ec60120f5098633a826118d221141e088550e2e0df471d8b85126232dc42283c1109a0ba41828385024e04b476c8391068622ac0c784070c7919d61308931196e31a442283c105d20c1442a86750e2e04b476c871507222a34203909682b324cc0398005032e25441c74073814231a46d3826b108a0f0442a853901aa009c46b892511a6241c45f88fb12620ba40e58d752532028c085807302b240aa33ac2611c762d7c539837d070a305418295b718d2369c42283c110aa14e4050826b0e82009c06a8931196e0ba482a812d1b72318c0cb83a316d65aac21ccff31c150e8e1358027126231a44228d750d224a6449989250b32165c45e42619c760df41308b8508722b4a130c37d0fe62b54130837d078232dc174834b200509861be87f3074619d44268305070a2bbc455836304c11fce1d18675196e31a442283c1109a0e1442a87150fe622e676c87168fe722ac182834304c22a3238bc84501aa02840138c69078221546d385391fe91c560508c691b4e09ac42283c110aa14e401380d5196e403a1d1c0a1004e38ec06a8cb718d221141e082e90746369c42a853904d61c5c6cf9739069a3b6441891d3194a1c5238bc37d08722afc72d8aca874702841be83a28ceb02841be87170cea0e8e5b08f2f1cb60e8c5b6467586fa31a46d387f30ce910e60508c691b4e09ac42283c110aa14e401380d5196e0ba421c47f38e823cbc0088efd08311c5e2c588ab18d221141e08da710aa1d042fd880f0aea197233ac0a118d2369c13588450782215429c802701aa32dc1748acb08730d3c76d439582464cba130c2dd2f3a11dc7f481870c82004c026963a820f162c78088171e061fca050ccb705d20f0418980251c7603544988c69108a369c42a8539026e028434788b9020e22fc8e988fb12661c5c21c4107996e0ba41e08313108a24c46348da704c20e5404f8fb702b2215409b8e4f020e0d3c7c8439791565cca083ccb705d20f041898845126231a46d38261072a027c7db8855026e393c60a837d171a103408380bd11d6250c0158358820f0e5c6348da70e8202841be875316fe19f49e582e912623edc60a8b8d081a2cc42098cb707820c4c4228261072a027c0838159117202d4727834301aa039c1a5804d15de359c37b91191c2e074c356963b16ee12bc49986770cea031c5d280b30aa200f400948b9996e0ba41e0831318d2211442a85950bf63f52050ccb705d20f041898c69108a215409b8da70a720094727837d01aa22e405088e9017a0d3c5b68de120a923a66348845078221546d38539182a035449882e911d223bc47a88bf1bc209847db8b7112a30e5420a810a917332dc17483c1062631a44228855026e369c29c80251c9e0df406a893311720d3c05b8a7716da44ac62d48b9908a0ba44998c691b4e10643898cb707820c4c42a81370a720e5c0128e4f1c7630541be80d512620c144a88b6d14ce2dc48e9834d04c23edc5469119072a2d9c04f86770cea22e445e88fb124a30ba4a8cc69108a0f0442a81371b4e14e401280d512620ba46f08950872f38ec1e08cb71c9e0df45c2834f15a635a459782e9062630541c283052b6e02d41a1818f1f8a2d44779837d1c760e5a70bc8271056048c0e98e1727f138ee6348845078221546d3853921c6035465b8f7f1c76009c763900f869a5452763cf7f1c7631a46d38755108a0f0442a90e31da624c47634fc18cfa586a7bfc385060a31a41be8c150fc2369c3a08755108a0f0442a85fb196e0ba45b08b6d293a5aac7f990369d8f3b1c0968db9204a065c8b489209d8f009c6348da70eaa21141e088550a72438c76980d512620ba445f88d7033223ec48489251266072c81280a3032e518a71dcc69108a0f0442a8da70a72438c76980d5126232dc1748e4f06260d3c012813712a322fc46b88ef124a2542617c413082a3dfc7e04c1581aa24c465b8c69108a0f0417480f31c76403c6d388550a723b1c8098c2f182a0c3c76c826b117e235c47d8925164e2d7c7699025013e042c039840b205709747165025908a0f0417483911b720a4c12e501386922c9a807c0f306fa10a45b04fff912e1f1c8b944299c7603cc807842916be32dc1748c2f108a31a487180d5078221547ff8da68853225c1828343069a0d3c54694a926b610a41688477031e528a807c0f31c760f046348ed316bd38ee6348da70e82403c71d871308323b1c8098893060a0d0c1a68a8d05ba1bdc31688110f8a004c215919ca02731a46d387530782211442a853901aa32dc1748c2f2a29403e0798b2718d221141e088551b4e14e4079837d01aa32dc1748b61069235a46178ed91feb09ac82a4fe988e24f4c2014fd78d2a2d62763c37d20992e9653b8a35174938ee0798b5d11261edc8b94d678dee0b741b1823691db2ce41eac5db16910666135935703310df61ea837d00322d92377c56d0e75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17442ea863526ba20c49d489d903da4d52194c2530dc22acc3718a970d063fac2ed83a3153648c40668def0bae174454783290bf62adc310863306e22aec9268a92862f1a0c36e935d06790a1634186c90412082c05f80130a361cda129c6e3152e1b8436f86830d960a1418b825315150a1636386e3152e1b7c3708ab30d060c5c54583a7050a0be426c8fec874f2acc17b83a6862f12ec5598683069a0c5a1d3c82d0747176c96e4317955e2acc048808d012620c44ec89c118ee25d43f8900b09de1d048004285905a5c2424984dd0ad6280c9094253ac3e0bd453a42438c462d22061cfa9058502865c794710f01017e0848b8d014218040d7805f104e1a2c0618ad90bbe16e45ab94fb1961030e02f868b104e028430081af0e15017e06180a10c02017c5908109171a0e9c585800513a6090c41883430b3a4644bce83a88487017c59083a7161600144e98109171a090c30080a12692464406181af04a62d5c063979d2569094e06180a10c0206bc0848b8d0bb657647528b468487259441840c3814218040d7805f164204245c68af306ee2c2c06182530e6e1ce428b851d0486069c9f64243a6264d241214253835e19f4345807d28fd030e0848b8d00be2c845798377161618042ce80c30cfa1a2c398951728fd030e233825300be02843008109171a2c8457983771616549c38a87dd05460aa40d782f92e6e145c9898317050a3d34061431782122e3402f8b2115e6094c5c483771616119c05086012a4e1c54b9b851726261f7415182a9055e483c0088b7b035e06e438b831716e20e8c061431788ce094c02f80a10c0204245c68b2115e60ddc58595270e2a1f74151868f062e079238bd31302122e34af6944516e201ac3358755031a5cb41a18d948e2b06bc17c851d27ee18ac2fa88272a8a51548e4949a84871c549b2824301851c56a9286918c5e17ca233c109171a017c5908af306ee2c2c34183a7814218040d782f91bd5030e03580c3022a5942129caf300be2c840848b8d04a60ddc585425384a61a0c05087b50e723bf430083a71fe2090c9a480130c5e3a1a1d3c2530d061ed4300958d27b1094e57986010142017c5908109171a00441bb8b0b074e167423385172a2e094a233c1af05f204245c6806b262653c446680cf27722b643488c350bc23e040f24253835e0be48418c350f724a6c39d867d04a60a741098a1f1022119c9dc469180d64c4c0888181029d0e9e0848b8d00be2c8457983771616028430082db062d0e8e33e92c486ef00147c243178b3a01a40d79313288a09ce03e85b884d70bcc90341bd85f248d2068c1870cb21ee4a1340a18c0216ac5b8874100be2c840848b8d01423b8c0688b0b078200146d38c7313a627a45798831133644641a78b7b15b248f424d8a9481a3167405095871dc5028605080d10b3a17dc28f872b2ee503462ce805f0b5621340de87910a2e152c06841bd80be0284032828107da06f413582731b8a4ee2139c16d242a4ee2135d517062e1cac41641bd84fa0fb49549455030e4752050c109171a16ac5b8884d00be2c8458583c1000a31cc4e98af310620d0c1a78ad9031e0ef45ab85db168e1674752804927ee035ca288c2d17dd017e17d805f0142209c344868b0e561cb408f96450bed028602f85ab16e21d040de8109171a0284127841d07563a541da83db0f96214c5858b7b13d219ac6529131106209ac57940a180be02849a482730282450c5e985170bee3cb408f427381424d2420f93650a3a09cc501873f07320e9c167d2c317a909ce9a49367059e537a050c05f04a20284601827326ca15d42b4841b00be0504a8883aa84e7107caca40a18e4e1474a5e8f5480bf017c180868b2bfe40fc70f841f0a3a4d9202fc05f269209cc9618303023e0284afe8bd4859f01a48ba405f87ba017a139c6890a3e09cc0d741bd837a2bcc0848b8d109a4a84a008f250b3a180466393f700260b3c1358830859f3c9442692a128020b3c2d58b710e82206c1bb433386de23920dec1bd168e04245c6884d2542500479282cf0b562dc43a0881b22622c2c76e95be837b3c94a00884d25420b3c3a0881b02122e340de8af306662dc48988b0b1dba2b641ab883106ef274c4cc94070d290b3e16786890d16047c1bb80a125464b0c96b805e86ef1a24345811f10521cd428b92d707610b3e1bb8e1f059e145c28e92d717a2004a167d03f059d0dde18183010a3e0b3a199c67d0b56381c66e41bd909a4a84a0081bd16e21bf433e85ab19b906f642692a10b3a50047928109171a180466381bd27ee4d94135833316f61a0c37891de866720c44e98999280e48f2135c343247506f63a087550c822e220ccc2d700d5056603592a5194d0426084930516ca05645b881990b5606f20ccc1090c0206647e081bdacae0dda0ccc1d303ba5be20acd4b90b3a1804084868f20b643649fb9561210651e40098b57037a1d04050d03f1de901ce3c4877d2a81001660a8159000a32dc1e082e91f060c3c634884510aa04dc38b40058746083c050802701aa24c4634884507820ba46d3885504d614e445f819911f624cc38a8073000a065c19944398c8247ac8ec43a3982a38ec0ac8b8906fa2e344988cb718d221141e082e9060a21540968ed907220d3caa18407212e2b620acc1590d2231a442283c104c2) (q (ReplayFast.packedGroup 6 0xdcc1da8a932c12257c4e08c1b0e2e2aba396c1b3156603345418cb900fe306c5578717138a232454983510fe6582238bc7e113c234e2302c371064906ce0d9834306a60d5c5498a83064a086e233821b1536271c54b41b38366119c54d821b152e3a2454f421b8bc20e9a0d9c07f03662adc19383b507e21c5c54941b380a601c402a806f00a201b451688431062274c6348327076a35d44298ed315461d047f18aae80ff083c03f81b3043657c45598605152e3c5c2f08a830e330dc4362c18f1189181655982f304a62a6c23385df150616061b897a12221094e341939909a6166c70294c32c45086e03f86831526086c559835304a62a8c14e8aaf0ece0ca67f181b909250a760488093092620c40dc89d90d5e2704749425384362acc5498253156e0244049809913b2270414e8719155d0a760488a9304362acc1a9808d00fe0a7404c421b80fe342c0d98c1b155e2a4c1298ab70d060ca4b049477076a0eec2038a8f1d620bcc53a41b384a62adc048807100de01b402a80510126014c0d98aaf043658f43aa87f104a62adc54581b3155e014c02a806d00de01c4028821b2c7a07143aa807f0d06024404689bf137a245c85e80d5203a087c5498a8f068607b4b3a979d2c2d0a1661e88308437086c03f86830d5e16ac54f41b3843606cc7ef8aa2836706cc5458253156e01fc61981ed0d8a160454983cb050916061298ab700fe30cc0f686c5122a035454782fb18ee2764341841b26e23dd45598deb06ce229c64184459dd65e1a142cc7712be0d14b0441b3850a01fc34184452d2a06ca222c6831bd62a7a142c7b51516094c55b807f0d0601c4037806d00aa014402986c72c7a16043028445050a1b12222c3b50122023c48a8c7701aa257c5478e95178e101c1ef8a93068a11122c0c05300aa01b4037807100a201fc363963d04a62adc7af8c330b0212440f683030d8a2a3c00289148c0b014c02a806d00de01c402886c72c7a1ed45458253156e1a0c30281ed0d8a245406a8a8f07621ce47718117153d1b160e28091011a087a302c07f1865086e5458683041e01c4037806d00aa014402981b91402086cb1e81e703d658bc0d481a50502181465e8aae8c0b094c55b807f0d06024404987550c0a2acc36b96750f261f2c3f58013137e26f485e837d152655c4547421b841e28040dc8253156e2a2c03f86830122023404786c515260f2c1a28605089e2acc4ae895b122e24ec1be821b061a2a3c0f682e70dae59d436c87051cfe4992363c76718e91b161078a01151601fc36286c721322aba363ca8b041e280436281b904a62adc03f86830122024c3028ab31f6634047d881a90e821b5cb3a87930f8e1f2c08480130fda26f4634837d1d962a3c1da95708d8b1aac1298ab718ea1a0c1078a9f01e6017c5de859d0bd6008c5474605869a124e4188c372015094e1298aa30d0601fc3b78493294e3c84b0394a70ede1ab48e4853d14464bd2249c20f00fe094c55186830ede1ab4b038a8b0f3e280477e87390e7a5b343da87cb0a7a02e40098a8f0c0a18bc6fe92ed275d0ca603f8683012202344ae895f122e2704249425384a61b2c559425384a62abc347820f0122024c3628a930d8e1cb441889d913ba270463b88c90fe234e45d9874106522182396c357069a2a0c54594a507e23b82363c6c511462a4a362c253155e01fc3418091011a0d4c41889d9138231dc249cd3918b2088a129c07f041e2264559825311422a4c1a9807f01220234418829d93b231dc111828583da30ca129c6830f6a1da439c87371022203c530829d0a760b7c6288f0480ff083c249807f04a62acc6a2889b0d8a3dc47ec425380fe124c1a182530d06083c1a98357069a2a4c5418a8b07e234bc78c82f306422ed46a78213050a0c5c36391a68d97456c54f407f956e124c1a1805300aa01b4037807100a2094cb1e820f00fe2acc1a98357069a2a4c5418a8b1e320bcc6a7818f0d061b2c3a08755155e1ba445595e925fa3c5c933801318a60a14ac946cb9ffe2aec42082f31a9e0244049872d13d627043f88aaf0dd21b2c7718f17050a314a396c2f310a60ed48f4407f80a60154036806f00e20144129963d09260d0c04880930dce2abc3aa87f1137a31a441c807f11522a2c1a28a9280ff0064084884110a60ed41a1868319722a4c1a8921915060bcc5478d81019237ac03f8da48927014c02a806d00de01c402882532c7a0244049849315661b9c557872d0d8a2adc3aa801902121fc442089bf137a245c634900b10a606e43f9c3b51b011cb6107849315661b9c557805300aa01b4037807100a2094cb1e86831766245c4df872d156e1cd404880931a721fc43c987410e7255bc13a8a228e6b226c606472d8122024c38c44939062276463b84928d971ba454b85db0bc22a6c6eb8a828927094c1078091011a2ecc111900b03da06e424986cb064e0c941da8bcd0e2e2a4c1b88a830e57177c96e471790623274b0446cb90560be43658a9b0bb62a5c38ac4a70b751b2e34186ca89270244046822303da094c1078bb30d06124c41582f908ce2a6c365c4d90dba1744ba985d48927094c1078bb30d06119c54d8ea7153d119e2ef83a7819a2a0a194c08f076a0fc46488a9284a7094c37186df0dc22acc1948a8b069a2a5c559820f012202342ed83a31536) (ReplayFast.packedGroup 6 0x126c277421783ce2a2c0d98aaf00da01bc029807100a2015403f8fbd0122023410b8917043e006465c8abb152621043cd84e51a722a8c4dd8f11188211644378a83080e0d44ab58222843f079c1b08a8a842f06cc557806d00de014c038805100aa01fc7de8091012626fc3f7879b2d99079e0d98aaf03ce2a8c10b836d1076569c54f421780da01bc029807100a2015403f8fbd03662abc10b8a9703ce2a8c182820f15060d2c2ee8a9b003240b42cd80a7157653141e584af0f362aac682973b151d085e0d98aaf03ce2a8c37c82170372087c4e288c91e220d0c1b3829d95260a161e59608843f2abc04880930fe21fbc3a0901913c1085e0d98aaf03ce2a8c37c830500da01bc029807100a2015403f8fbd041e024404988e9122e26fc3f887ef0e8227843cd8abb01e626020f3c06d00de014c038805100aa01fc7de8091012607143aa87eb191d06ce0d98ead152506ce0d983512f2a2a0a0d9c1b3151601fc10781e72c1251dc1da83bb080e2a3c17a8d8112f606941068087054a1c120f3c1b312ba245c4788a8b01220234047900b044606e40f682f306c2307419280d3016a03b41d341b3841e0c141a283cb2c12257448b8bb303662aac1e583452c12257448b8f970372402a0d9c3cb068a58244ae8973122e01b4037805300e2014402a807f1f7a023404988430e5a1d0450386f3255e2a5c80581b90d5e399433f8681093613bc25f9779153501fe038806f00da0154028805300fe28b40d982e7042e087c54582851526079c5598433053a226455b83cb0e5a58241b9895d03723bb214ec1e715662abc365807f03ce2acc21982851526087c545805300e20154037805100da28b43a2872c83cf0a14549821f1516085c0d9882b1052014c038805500de0144036807f145a083c048808d0126079c55787ed21d6124c4ec89dd0372270463b88c90fe21fbc11196090e821e4c0f683b70d661b7454784890fc9079e10f8a8b050a2a4c10b805300e20154037805100da01fc51681e70dbe0ca414e8fe3156e1d0442183cb0e2d0ca610f8a8b050a2a4c10b81b305ce06e41948ab707964c2cb044329843e083c0d981a903ce1b7c4148fb30d56227c4e441e7843e2a2c0d9805300e20154037805100da01fc516820f03cd0a1610f8a8b0366014c038805500de0144036807f145a083c1dc8ab3050a2abc19481e7ac7a233455b87f30352079a194c285155e087c54583b9156606cc415882906521de455b83771c4e2a3a194c285155e0ee4559821706510a1610f8a8b07722acc10b805300e20154037805100da01fc51687ed050a279c55b43b9843e2a2c10b805300e20154037805100da01fc5168e3f155e30143f6421f85e606ca10bc1b3043e06cc3cf8ab300a601c402a806f00a201b403f8a2d068a2a4c1dc889d114e2adc5578745042d0ee60d9879f15660d0c029807100aa01bc028806d00fe28b441b9227077258f455789e10e861da23cfc34d043f0bcc54541b380a601c402a806f00a201b403f8a2d0122024c0d981b90f3e58f4336821f155e1d0c34b87eb93324a0210fc21f156e1fac55981b30372124c1a98a931a762a7a10fc05300aa01b4037807100a21e7cb1e87eb156606cc0dc807f145a024404688cd1a0e2a2c4cb899f1882246c805821f06860d4c1ab81ed15262a0c19c8dd71172101c2138a9b1576262c2ed8aaf258e2a5a3f5c07f00a60154036806f00e201443cf963d036606e445e805300e20154037805100da28b404880932016245448b8999137e341c55b8899155e27843a187ea917b014c038805500de0144036807f145a1e7cb1e81b3037202440498d0b0dce2abc4f087430fd626fc4cd8d070d951e7e0d981b900fe1e7c55986e111ca2abc4f088bd11d3342c80548e58f3e2acc3708c188f3f06cc33d81b909260d3454581d90f3e38a245ed5df1a7122e6048808d2016087c1a1835303da2a4cbce83388f3f4d2454f41b380a601c402a806f00a201b403f8a2d03662a2c3cf8ab311722adc46688bd154523361a681c5219e332c80548bd80a601c402a806f00a201b403f8a2d0f3e2acc0d98a8b069a22e455b8285155e19ec36f8c071fc634f43cf8ab303662a2c1a68d2b0e8219ec029807100aa01bc028806d00fe28b43cf8ab303662a2c1a688b9156e0a145578091011a31dc11181ed117a2a5c963883113a603545478c6900a601c402a806f00a201b451688431bb62eac42985fb15260ed454f8bd1022e4f1c7b148bd8bc22a0c1d18072850b02440498745050922e63cf8ab303662a2c1a6829d0fe62abc029807100aa01bc028806d00fe28b43f686e3152e0e8c6d7429d853a2abc3f9c34d00a601c402a806f00a201b4848963d038a124a14ec34d00a601c402a806f00a201b403f8a2d053a1fb6038806f00da015402880532c7a40746658c92853b19ec14e479f8f3e1b2e3658ab68ed3014c038805500de0144036807f145a024404986e10fd61da4b1e479f80fe10cc0d98a8b00a601c402a806f00a201b451683730e5a2a4c71f807f00a601c402a806f00a201b4516809101262abc4f087ed137e266c6498aa3153e19ec6f54769a14a324a10bc07f08661cb4549834b042d1cb61e583450e2f45f4b04437380e201bc036805500a21d04503867b21bd06ce03f81b315661cb419283270686))) (q (q (ReplayFast.packedGroup 6 0x24e3c98ec881234b4c8e2408f875a0236089806a803f024c549801f00fe2a1c0468a9b0bbe2a0c1b4808f02460ea42038c9b28ed023e0498a93037a2a2c00f8091011e03544ee88c92c12113414283b5076e101c55b8a8f0c2a219417d83ab075a03b613b89d681ab007c418408d81262a4c0de8a8b003e01fc543808d011e06cc54185e1152e166c9379203002607fc06a8a8f05f610b480883411576034c14e895d12b623c463480ed016a3dec55b91370bf6398a14eca8b2c120a141da8ab72e0a175a06ac093152606f4545801f076e5824174895d12b624ec06a830f156e02d42eb41b3877a2a7a049c1b31536024c03f8a870bbe176c5418a97049b345c75486fd24364cf20d9c06d00de014c038805100aa024c03f8a8706c63adc7de824d156e0a740d9863c853b024c0de8a8b003e01fc54384070836109cbce8a8f1e4a2aec33a8c4513e62abc8cd86f705ba22ac7808767155509364f38093812606ce0de882b018e0a7403f8a8703660cd47528a970bb62f2454d41b3837a20ac063829d05fa01fc54381b3049a2a6a14eca830bc22a5c2538a791f4d09361b180db1a4e4e5480d8a168367031c415807f150e0d8c0de8a8b0bbe176c5418a97031e425c02484a7042e3bcc5578a79254a184c0d991788127014c02a806d00de01c4028963d00fe2a1c1b1809309262abc31e8a9b0bbe176c5418a97031e01247528ef30196119c1268ab70b3e185414e463d80fe2a1c19d83390752038c2d2c1ff142e4ce2249c07f150e0d8c84b8a830bc2177c54b8a9b0e061644914974d0675024e029805500da01bc0388051037a2a2c00f84070836109cbce8a8f157621240498fbd188a2abc68f858b000a2adc249862b153d124e45586150cb9024e2138abb2f3a101c0de801f00fe2a1c04880930406124c557883113b227444e08c411a721fc44c587930e822aac3418ed689270d8c08d868526dd119e00f8091012620c43aa8c3c88a30d7437e9770837b0bcc03f8a8706ba007c046808f037a2a0c2f085df152e2a6c96e920324de004c91d933f03fe101cbce8c4d1526034ca3b895d11e203b405a96d50bae0c949568322837b0bcc03f8a8708a206f210dc31d0435114603f8a8706ba12921dcc84111560b744e989d118d23104437840719ea5e342388187076a1ee47658e19074f1bdc66d43a38d06080c36e91b524460ea451b80c6872b0bfcbad43738dfa5b7218ecdb703a2048a10dc0cd1b6e076c997401f868601fc543801f15260d541a48a8315160bcc25281bd9536119c6db81d103b60e5200fc07f150e086c54d801f152e0e8c2f08bc91505007e10d8a9b00fe2a1c00f81bd26322a0a0dec21b00fe2a1c1a78a8b037a4b74654401f84362a6c417807f150e16942659203172e17445418631069e007cbce933f1515086e1a1807f150e17042ef85db15062a5c024818f1d4a041406580d7043609342cf829d254a30b42c394e8853b01fc54380491d4a063c08280cb043616d2126c21b29f607ec126806b1d6a16344c885070de23cea126c2d7233d086e25884a700d653ec16b81fb233d085e06384a723e106ce03f8a8700e201bc036805500a2014c62892d700d6297455b8a8f05ae4a5471d82371aba2f7c0f689a30dfa2aec7de8ccf2c7901fe0d98ab300fe1e7c1a6835306ae2a2c5498a83042e2a6c2ed84670b022a5a10bc1b3156601fc1ab8a8306a62a4c1a68a8b04363f1203fc29d15260c7410b8ab72d9a01b4037805300e2014402a807f1f7a06cc559883113ba2324b0483bb151e0a14545824d011e024422684070f4a2aac4028a9e853b0a7454181b315660dcc2ef8a9a86e75b34036806f00a601c4028805500fe3ef412687a515561e4c048808d03662acc18e8217156e20c44ec8c77044607b4107837306b62a2c5d983770ece19f454782fb08363d5474a873726f20d04070824f0a36004a1b9c29d1506024404681b315660c7410b8ab71062276463b822303da276c47984930372023c1948a8f06ee2a2c1798339067a034c07680b508a10ca617d92d0853b5b340d98ab3063a085c55b883113a23104420829d10e21884047809113ba23242268a9306e62a7a14ec091011a06cc55996cd063a085c55b883113b231dc11181ed13ba23242038329053a2a4c54d85db152e2a7c2c8860111563c1a126c091011a06cc55996cd063a085c55b883113b231dc11181ed13ba23244e88c4110823c4c6598621153e0934541832915260dce455863c8653101c2068285151e2a2c17a9392849b06cc55985df04990a766eb9395053a2a2a126c1b315665b3418e8217156e2a6c4208cb30c423eec96e8a8300da01bc029807100a2015403f8fbd012202340d98ab32d9a0c7410b8ab71062276463b8223108232cc31081ed134e124c0dc85e10ba2174c54b84bb0996133c07186b91b0a031c070801f0cd22aac12681b6863b5b34036806f00a601c4028805500fe3ef40d98ab3155e1e6c8638d38842f085c54588e3153d087e17983f119c1085e1078305042e276463b8bb32b722a7a10bc1b32075079e1798e4283671b2c036806f00a601c4028805500fe3ef40d98aaf03ce2a2c10b80191576139418e8aa2842f085c54d81b3155e01fc54b806d00de014c038805100aa3ef425f808d0126006455d879b1a7226fc54f89732972) (ReplayFast.packedGroup 6 0xf635a8a5f00c629ac3788203012e29dc36c8d910db61a0c3428a6f007a5bf4360c3690bbe291a01ec09714ee018c535803d2bb21f045238a7306aa474424d94b914c51ad60318a6b0de2080c61584d3184236444e1464786c63ada130c4d30de22e645d4409780c629ac04b8a5b0dda00648c18a7f14f6210460d8c6714e6295c35a8a670c8e098452546b5812e120e52d837fa1e2298a04bc09714be1774523806314d625e452b8a6306da5ad46c490ab14ce138c0318a6b1df63c5c525848314fe1ad43f08a7b0f0e210495b8683149e13c495f8d3308d6035cbc3935d1e61025e0318a6b06fe3d9404b8cc300591ad65398063183629aa1bfc09714ce018c5358019114a226c4548a7f14e629ec52b88410c8e292c95b837f149e1bb4361464780c65aa4535437f9082025c5338261a56e33a4527409780c629ac33d86e1012e424c1b083670b36292c5278a5704c20064452889b24064e64a558a7f14e629ec36a900d018e210436b83410f264d748c0874514dd09860318c2514d5025e03190ab14d5018e0318a5f04c2025c35b803700720dfc33486730cd629bc53395d50d6a1afc3c9864714fe1e6c7348a728c8f21f443d942b0c8d0dfe1308097006e00d44a689a31352266448d86b514ce1b0437d8a4b0e5a3dbc9e7834b14ae0dfc52346fb84c20dac130809710711b061308a4f012e32fa35ac9a91236098404b8037006a20d441c86f30df60d0c5398a4b1b520d9c52b426194ee09843cf46758c623ee220bc3691a510986130806314be0ef4531426180c6297c01b8039148e09845258357082e293c2f08a5b25ba19d47398a668ceb5b5c87890f5096a40cc99e929f14f616ec2fd81e109b63b546ed4417948e0d5c0318a4725ba178452d830514be00dc01c8e731062299c4e989d92dca12d48198c69134e29ec2dd8a790bf637b44a688911522294c33490ba84c3291c0318a5f006e00e41308a4f069e39cc53385e114b61bf496e867524de5b949449293096a40cc901933d1f4e29ec53788290d0217ec00981dd0d82038435a89a320364e3c3be8c69085a39ba130c26100c6297c01b80390bc2296c228926f14ce4d84739835514ad09861ae82f300c6297c19d933f0752038c00997091d3e038204bc06314be1da453b8097149e098441b88a3112e29ec53f88410f361fcc40289a7068627dc437886d080e188420b8a4b18be4cfc1d480e32671105e1ab841690870d5c7dc8a46906f20dc130477b83be54fc1b786f703be0b7411b91f726260fbc3bd8c070d6a19fc9d684b3017e0132130ca57012e293c3b48a7700c6297c1308097149e0bcc0318a5f0ed229dc41889d9134e25343348ea714c512962f08a4684c30d0c1aa8353148e129452540978f3e1da453b806314be025c52b826106860d3c523918714a6228c53d800513461fcc41bc8ab14e51fce01b80392ad91fae26580c684c3025c52b876914ee018c52f8037007239cc4028a6714e6228453d87f313a6276413089a714a61b0417d8a6f0fd633da04bc76914ee00dc01c8349100a29cc44f809714de30fc36048058ed229dc01b80390f3641b44184097807200dc3b48a77069239cc533867d00c6297c53d87f313a60014529809714c51fce3b487ed906229da3b4c76914ce120c53f88a514e6139444d8a7a8fd7168c53147e5978e09449b647698ed21e7e2418a7e8ed31da4b1c88a9149e292c52b83450f3e595c539479f806e00d401c879b0d7e244c6d44769806e00e43b48a7b1132221444e808114e629fc52b8a530f36378c70747698ed2006453f4769ac72292c0318a5f006e00d401c8841114a22a45398a570f361afc4d489a7123627dc6d4886f06a2101c20bc5a1148d018e531876914ee1de43b48a77082e29ec0798a7f006e00e40318a730f361afc4d189a7133227644fb90f121a60674533849b14ae48f404c8dad1c1e1d045258a4f1e7a294a031c41714f6227c03144178ed229dc2ed8a5b0c0216740798a7f0fca1e9453793f70f3e29cc3b48a77082e170435b8037007243c42c88a671bce33444d389d90bbe291c6f78049149e3dd452547e58c0216743cf8a730ed229dc0798a7f108200dc01c85db14b643c42c88a6719a639cc4d389f710da177c3108a4724ce37bc52b8349149d1e7e3b48a7701e629fc2728a6721e21de62ed8a5a8ed303cc53f84170b3a180460c8a730ef2291c8ad8a7b09ca299c81987688ef3105c85447698bba296a20bc03700721da4533866b19a2268c4cc841714c51da6ad38a628e5b1cb45398a67006e00d452593cf1ede37341a58a570eaa291c5f38a7a8e5b299c01b80350e02292c9e78f6f0696295c453903c8e2f0bcc10d45158d0219fc5ed407f8dd234fc1508c6e80e30bcc101935106ba4d1c90f8e2f064501be3d294af090a5772036c25104920464087851500d50156042870480a72d7c44c8b6080a35a6c724401f80fe2a1c00f8ab306d61cb400f8ab300da01bc029807100a2015438b8fbd00fe2a1c00c889b114a2aec55b8aaf1d9e1394b1e472d803e20e4559471780fe2a1c00f96a915651b2e4e989d118d231047658d611e2519d625a8ea914f118f62c58f030cb9124e3098db4828f225c0a34467904e223214ec1e90b7a12dc257910b2ec50a16754939c837b1d0c87041b39d5240ca06ac4db0b79)) (q (ReplayFast.packedGroup 6 0x254a45fc01f006a560a45ec01f006a4d1204ac01f012922ee00f8f689173007c01a95a88f6700d400f87b28633007c01a8318916f00d400f90c4916700d400f94529163007ca2f426d803e09b2094c035003e04a2457c0351af5229e00f88d0913b007c7df45ff803e17fa448c01f22b1223601a947a90f7007c01a88ba9087007c01a8ed084cf007c01a8266906f00d48954805803e00d495e43d9803e0f623f9c01f12691fb601a91da8f3f00d463d4779806a007c5dc4769803e36aa396c01f20d11cae01a901e8e3300d400f90668e2b007c01a8f788df7007c82a400b806a002a36dc03511651b5e01a88b68dab00d445846d3806a007c5d146c3806a007c46f46c1803e00d446d46b5806a007c4604693806a007c46a4075806a007c03a4605803e22fa2c0c01f11ad017600f805c8a4b007c46944a5803e2f0a241c01f119d10e601a88ae86ff2ba457384e515d90b7e2ba8648850b205485c82de84a70cf4bbf8338844308842da4223a54a398a110d16d097108065948d071659067638184fc81fb1cfc2b6970c812f1bc434196788073063c01c91d880c74c5c01ec2f91056033438a40398b22499c7d7874a806f063c8ec4035806a0d0c01c803d14ae025c53b806314d600dc52f85df148e063c07e8a4f069a292c3788ea51de60bfc1018e2f243e552a07ec09714ee00dc52f85df148e00e401e8a5701b303341798580806f00d401c803d14ae025c53b8525149e271c52383570d6a292a01ac03906fe080452580d913b231dc01e8a57006e00d47b78a4f0442088c0dc82b301fa0a14129882b148e033430240fd94ce00e40ce8a7b007a295c04b8a7700c629ac07e875514e61ba43da8e9c850b03644ec8c770402292c7b78a4f13a631a40ce8a7b007a295c1298a471bde3b74add973084a7080452580d913b231dc01a8037044206e47b78a4f007200f452b806314d6039c02586c314be134c4c893ec840300e406c89d3033a29ec01e8a57012e29dc0318a6b0de210e4539828514ce1d541008a4f26d2291c24182530bbe297a129c039033a29ec0318a6b09a6094ca558f6b14dd0a1601c8063050a29aa21cc039007a295c0318a6b05a70b7445585911d921f040c38439029f3fbc33240d9812e1fb201cca5b0072293c1698a4b01b2053c52342d3812e29dc10085250d81080604b8a77033a29ec01e8a5700c61b54535414f812e29dc0ce8a7b007a295c1bb8a530dae4c7a01cca5b007200f452b806314d6384478b80d90e32291a06cc0970bc229da01cca5b012e29dc3608a5b0072166c36d8a7f01b2293c0a78a5b00721b6c53f82010686025c53b859b01b2293cb6b803d14ae184c2f08a47031e033446294d31e2d080604b8a77033a29ec2cd80d9149e5b5c420806314d620c44e98c69029e17ec4ea8e0314ce29bc33d8f26829f025c53b8def094903660ce8a7b1082025c53b82d30b36018c53587e101b2299c10087930a4a32cc31085d31c2613643699203029e0382292c09714ee0d343498a4a829f018c535867b029e4f1c3578a530dca008a100c0d914ce0b4c0318a6b0fc21cac314863500261bec1008525004646bc529472b8b36018c5358e1309b2480c37dc0d914ce018c535867b05a6166c3f080130402008ca688a528db70b4c3f0803d14ae018c535889718ba18cc8d693292de2220206cc09714ee067453d803d14ae018c53580d914961a4c36ac83113a600148da8a528d27166c01e8a57012e29dc1a78bc9148d00e601c8a7281b3071436d403994b6025c53b86c1007a295c36a88ab00c629ac2cd8039030e18d433084930ba6384c952861701b205bc26c82db08ea12e406f93131b9216ea01cc2d30072004a169c59b00c629ac318967a8073018c5358a5b0daa00f452b8e3d0dd6292c3e082d314fe166ca7e85790b1e00e432585b519ae3e6c84040398b36025c53b8a67033a29ec01b80350072384c4218f9b106216d44e989d90bf631a463b89751c92088434984ee85a7166c01e8a5700c629ac16986332cf6457c00946d580c629ac36f867b0d5a12bc7f18e99007a295c71e86d500d6053c09180c5265d053e0dc81d303b2292c36d8a4e821b0314086814e8db7025c53b8037006a0d3446346d5807a295c0c3808511565e74a98419d807a295c0ce8a628907025c3958a76807b1e7c04b8a77007a292c1a9848314be4b7436a8a470df6018c5358e8914c51b569018a4b00c629ac6e786750db6036c26c900d002619ec0638dd70682293c36a842d0dbe008c5294483807a120c52546db812e1b6c53b4483812e29dc2ef8a4706a6120c36dc83113b231dc7b78a632b76293a241c09714ee176c241403d80c629ac04b8a77007a1b9436d8a471a46297c2ed828514b51b6e01e809714ee177c0318a6b0cf6080c372967514be4b7475b9209065e5cac2e9403d8db600f452f950b14c500f604b8a7714ce00f43bc46db812e29dc533806314d61b6c9a38a4f069220c44e9872d148e0da498d882b05f6031c5298489000a16d453d860b14c51cb604b8a7714ce00f437dc5e114b51b6e04b8a77007a296c25286d7812e29dc06d86c18bb6297a01ec06314d6080c37882ff0d6a00f426884cd0d821b5c52383691a1e576436cc687243d1b5e52f86c3812e177c53b46c18d6a297c0318a6b05fe025c53b86c12635) (ReplayFast.packedGroup 6 0x2d7c3aa84e505822d6c3418a57056e0c8cb8a8055239d0ade1da83e52cb63a6a098c13115fa0adc65c8b26856f04c457e82f5014a2d645ae80812d862d8c08480af15ca0de45ad8c1b16be27846d189bd06c20bc2098c081014a5b0c5ae8b63021202bc5728b59219e26744f581311e2a2c9a098c0a516b202045b180af15ca04c45af90cf132e304c0848c1b16b635fc0f685ec826302945ac808116c60e142198109015e2b94510879719262e7c4cb899d133226ac4f589bd180232bc7018ed328e6428c29583d3056e154c241891d07fe08f4004850a81030424057882f00a6020468d8131164e106c42e4433821210cc9508d1b1eb10de605287ff16b107363d086d282631f840578ae5014a2d645ae89e1273504a672390a51fb502be0528b59003204249c688a511362d7c5b184e52d522d6a052c0af014a22a459340a5814a006408440a5814a2d7c37990a9039902960e6963915ca04a4052834506f22bf2094c1cd0f3629aa052c43d0fc2073441989a513922d6c7f0836d167211645a484bf0d7e07b405284072c2e4fea052ca4b16c658e457282c110d21f844e48b5b106626940e692a11fc22ce422c8b4919f2448425f86bf03e207b4410881f2ba643740738a2110de27dc4fc89c111921fbc6d19139088e113409885330afa2bf41da81290906307430f86d501a602d405249c993920732419ca4b2c722b9416081cd16c626fc4fa947316ba20cc535cb5b13931b848544833839a58e4525843d0d6e383c075837914d50736b1c8ae514962d8c43492a1015e28845658351114a2d7c16089c916b61e6c0e6975f10de21b44198c77122e257c4df90951b461fbc85a875b094a1e7a419cacb2c722b940578869009627244848b39008a22945af8b5b0f36292c95081cd10de101c70780eb06a22d8c6818da9037207b44bd961715fa20cca62918126862d72484c6f9096a140c283865721990736057843d149658e45728acb06a222945af89c916b61e6c1608b63144227d44fb89f9122e26944e088c921ba368c85a9473212a1d043ad8b5d0b0219f448481cd060a1624aa741cd815e22945af868f15fa07341b08d031e222ce24e4c6e10cf602bc4528b5f2c72292c5b18869087a29cc357905f2dc206e464089c90b121d145ae4a738e82272685586e12c722b9405788a516be2b2c1a8804b14962d8c1b08afd07963c544f489ed1276232485080eb14e6272425a964b0cae141a539c67b1c4d29be4e4942c94d719f46a485889497226c057cf9516725afc65f8afd14d62d8c44c8ea100323e547b880af13c2042446e8b27105e014c5728a6f149603aa537ca6b2bf62d8a535cea115ca006408488dd164e39a45af8a6b184a32fc5ad8afd0b365314aa78cc116b929ae7ca96bf1671299e17a915094c71b0c48781f494c319ecb3b86ae94bf51ac25b923485fb4a0c03e425385fa094a52ec123149e58e452d867f095e38a40534a5b818e03848ff4503896a140c28385651c56443c9494a5785ea0944a9d437986f205e227dc379107612c427d8aa694a70ffc2414a4f949e12bc78d4a4f8b363c6c842977a949710346b98f92948f0744a5d4a3785e647a21bac375275528b63418a2c82f303340bc932d024506ae0d59781024528b63e4873e90af215c8648bb4942f0fc48a04a07895e0c0a294c5bf0b76288c294812287eb1a141fa431d90560c724edc9470da52726091859b0412119a4e3c9bb024527163c98f329387174c88e8a7c937707f46724331818e0cc405949af9caa4e724bec6f706ba5dc24b6d6a127d924be21b8c1e91ab07ec94a48cb904e4bac091455bae1e1aca274cd210f82232c00944c58dea40e2220d3e716150b0e25b854e85171a2c39e406f95fa3abc589400384be19cc3cd806f0516367400189af135a26944de9152851727d44fb89a51382454a12fc673108e1e6cae8886d13ea27cc4d289ad0d72156c79a406f908e1e6c03782c31b3a000c4d889ad13d626f44288ffd0fcd000e145844102be1b0c48786b512fa1b4c423879b1e6a59a400189e913d6269465289c11afe20c43f4819b042a07d2001cecb10a204e412f852b094a000c28542c393e627dc63489ad1382214479a87e70a56011a037c4410516211c3cd897f130601bc360892f10da32cca028ebf082227cc10a8c69135a0b0c765825f2cd111061458673108e1e6c4378d0d295e3114aee89f513e627dc295855b134a31a44d689c11afe3b2cb3487e90fce097c220821509d2430a037c67312da1b040af8625295e01bc262428b8ce6211c3cd828b13ee262c7d4829311aa51ca145c79b1382269c3f4828b1afd26063cd89d913a2270462089739f521fa24b2caf91b4e2c3a4a9c11f1ec5238e4f088e292a319fc34080be929b4b64067829c9287021c1b1979d19e524d60e8833292372b342ef8b4a922747e49f548f38a6a23ba478c26911df04e437d463f8b3a18fc6048e1291d7106442848e9823a020c87483ad2c32350c20248e5971a2dc49e68b7a91c74acc5bf48df8b3a18ac2f885630cbd236e128946e91af4d2408f85f6912b2254213888091ab3ed44de48d395d2139457348d1a9ee0422467d2d708e1007e00f8ba4919b007c8e94035803e41d2018c035003e00c2090c035003e0482463c01f006a520a2b0c01f006a1582460c035003e)))) (q (q (q (ReplayFast.packedGroup 6 0x13c4179846b019a2a0469992bf118a4dfc50f82132f0e196c2cf83b30b7e101ca188ea32e26599a0d0c1fd00322e3c0d084f905f627343418bc52c5254ec6f582511b4907f60fe86e121520dac5aa87fd281107f600c882f0ffe595cb1c949503fa2d8a3ffc019171e1ffc41794f516f22e043fe836b2b3e0064a578b8e905f0064029881fa97218042ce84af1a6e42144a947ff8032014cad38c6686d7595c1b586e10ffa116452e859b21090dae2cd90850ffe20d41b5864d1cc62eec055953a86d71ffc41d8c0b06d60d84b5680e08fff20ec3fe867b149d1ff64d787e58df23c44984890910691eee3c485148ef353748ff4735834a08322cac4311ea913e64f08ec4891719fc24586ac85ef0bdc91044f7937e27a4a39908b1c063b4c13288ee8487247c3694231827e5e1a0fec59d2b09069e7b38f5916410626065818882d70d8c17f820326d504960d38615105e05ac092905d01963aac4ca883113a626640fe849b2972573459c41fda7ea176c59f8b3b23a22d020b5c61510c904960d391c50c2a1d046b588a3113e0494a5c91f10b6a209c2ca92dd024605ac745962d037603340fe8b7117062c2c33688312262274c5798933009203746d281fb06d25b7a0fecb59037658b42718b5f1062274c4e88999135a31040fe82431d862d7489f847f1e5507f651588710412101caa541bb8bbe2b2a0b5c5df03762ed2092c5b1094e04945da80c50d164e8a092c4a70a9616c424d8d6b113e1d040d391c51d161bcc3c58f6d018209f4140827704620494a83882f28da20c44e989991ae207f439a80c7036d04960608615105e5a1418181250e0a18ac0b588df0be203dcb4380110a0908c6253849b113e228c8e286150af213dc2c384f90ca2240c2f882312d0a0c0c0924231905e51b441889d313b226644e08d7103fa08c49ff8beb044e1fc20fec7790d2a2fac0fe8e5c8ef32bfc0fd80228e6b19a47eb46f392365b6c8e88b4f0bbe2b420d3c0b50c2a20bc0d383b502921bccb7285b5267a41741fb83e92eae56d47d6838720a22bea379cc710b3a3d3c2d8852915f9069e30a81a70de64b7443285df18e2032ca8081b3157d1bce30a882f0e69069e30a882f034e1bcc39ad6e50b6a4174bab86a510c91bce413859d25ba16c435985df18e206ee0658aca834f4e2430a882f0de620ac96e81231e9e21940dd85df034e31c4065813d15822b641d880b915851bce30a96e50b6a417435497568a5314a405a88270b5e1acc43281b9076a2944418400b90420bac1768699001652b228ac4b52796209c28a4553869a154a0c4c37b03111b561b495d90679187e09185b88bdb1604496458389a259ca2a9c1c5189d10ce1e5831520820c3405a8699103a126c7e1437981ae2e6a098c04906d204c4035920b094e0a140fd95d9109d0a161198279046904c625885830a0d04061b48ef2815f1c0c080407f8dd21ef403f9358814b398495040818032014a02ac68b0fc9014e02a80eb021202bc57280a516b220bc510808100a62d8c46e8b2727f604c457e81c505d20d1445e41318102556c5af40818fc204c465c80808263015408480af2a9d02061428acb010201540758433021202bc57280a516b22c9c9fd835100f62d7439a8130850b1f840408055021202bc57280a516b225e459393fb00f62d7439a8b6309ca553c2358b5a82632d8c1dd82b6810323741da8055015e029414283fd026202044bd827f01350a1602a810927f62c9c07580af15ca02945ac882f109a014c44c889b2d6a0b045658351088e25744af893b1382283c57e91e316ba37ecb18413180aa5bfc59383b501d602bc05283fd284a0bcc1b0808104265c3c13f8a1f0136007460e85211a4a556c0528b5916c602bc5728b5f0f221d5439d89e11e8102061b08b2702122d8c02a93fb086602bc57280a516b25214aad8b5f056e0d440668aca80ab10cc0578ae5014a2d640408b630262015457e83790bda2c9c95b8b5f114a446c3a08553085e10b43dc80130b164ef414245538bda2c9c219808116c602945ac805515fa02bc57292b716be446c3a088a505f60de478581310c3e154c36a806b049243a424b8bcb2f0e1eec8bb46d581022d8c08485ed164e04c40578ae5014a2d64219805515fa4adc5af88a522361d041bc861f0aa61d7c3b092af167207145108127027e3ae4810820d2c2e0db4565877913d21bec89b461f85f609ecb2e8405027e40822f6c379076a02bc57280a516b2015457e81c501022d8c08488a907ba17b45af87551dee0d0c1a58acb0652106c99097328bdb0de41ef92d7115204c405785ed0c3e118c36a91bb1e961b9c16a820d06511b5645487fd107d187e3b5858f1152509c3dc81871be117b696b876b083e107422987b90727509c2c5858f0726004a222c06905b609245e5946686f3111445280af15ca02945ac805515fa0714098808116c610cc5108379164e4abc1a283cb1672446c3a085ed080e10bc21687b90026162c40a82b3088e25747b88779159517b617d88a51d620eac1d68249049e50542a9820d068205a43dc8c7f0025154e37387b51021111602a8afd01022d8c21980af15ca02945ac8b5f256e2c9c454837986ce320c20d844526e10ade3aa82c122fd01561b080a5015e04c465c8b2705ea2d640408b63086604245728839114a) (ReplayFast.packedGroup 6 0x20fc9cf9141070520feb1087c701025274a4885df23c920e625a87890fea032c94348338dc619ecbc184b519121b8c69e820304125dd40918db0866f0cdc90f482f896a048c0ec8d3c8fff1cf439c95270ade483a3fec1d30dca494a0a1c06702851fee0118ada818b048c2da85b9096203140354273824609ca3f1ca0717b91d663358cd10532298a38acf290b711c065dd85b90b6a030406584b70d022922377c2f317991b9e25b8bbe8c8b191473591628dc324bc43f462d86ba083230bd5e3248d05563f18121088e055422745ff99fe1f9a052c84d25423ce444987b701490d161ab883085370f3ca9b41f78eb64302094c4d30dd236449cc970901c21752045c9d31c762bf2016c02d0c2e2dda016c20f060a10f40168cb71abd00b6016874116ce07141a285fb1062022c4e98b79133221941da9041062a1a6405a849b22c22d6a045c3451062274c65b8999038a17ec1e59041062a1a6405a849b0b7d00b601685fb16ce07141a2820f060a10f4045906b13d207dc49e8cb7133a274c8d590eb025107de0e28345061a410440e9131223604a65bb889916f1022e5b383b507962de444c8b772262022ca01402d96ce2dd4016861716ee083c1a281c50a6220c44e98cb713ba23244cc904f13b231dc89181f7157a04a20fbc43d03ed04a651481390bfd00b65ba82c116ce083c0e283450bf610f40168129127a32dc4e08c7713a61fbc723883120121d043aa85390eb22ddc5bc885f10ca386c44283b516f648443d0841102663ef2094c02d16ea0b045b381c5068a17ec14d87f1025226fc24d899b0d2e208431c8310853707141a2820f0bf610f43a087550a721d645bc829b137e245c8918865076a07de8b781f685370b040e28345041e17ec21e87ef1c8e1d0429c875905362ddc41889d918ee448c8048d9903ef28a4908831522e204bc0fb890f0a490a6e3a0843d10be219470d8885076a0a6c5bd9211062a1e842088e5e805b0d1421e895d194a20c40168b768c2f10f4016c02d00a5162603a892c892f1644a76935b1372199416d81870c5a004a0eec6f5096a1644230850703ba012a230c6f5096a164495281b3250d0e060988d9b00250df620b970884f70d6c2c7858b2f3a5e32137c4611445088616e89568317164444f866702ee062c4ca881510ce0acc608420191561bdc16e9665240906860ee903881ff068439d4045909a0064084802d008a5564b1c86e0808b0064084802d16562104b2b88a51bd24abc5948adf1646071402280ff165a08043d289971882304c43a8e0d1b0a188471a8b2481ff22947b892af2cae0c142f28080808b01142ce8080808b229441c83431bd22b7cb2b8b29038a4abc00c8109060a011413d87a51dee2cb4110943c808b22946f492af16462b7c137804510720d0cb2b8b29038a19ac3f0801902120c1407f8761044203ac1be8413082a24544d1822521ce223213dc8a51bd24abc5918adf2cae2ca43358dcd132e304c70686b9164a12eca858080805b1b9c0168b670032042442087fd260a1fec9578b74805b0e04373802d255e1c52110c2fb1e461c044528f711c4e08843098617254a335c77182490b7641f41d983b1085e09ec3dc8496805b0e0400c81090ffe008c07586e7060a213401688270b3a048c2c48251178a58a46d2402d8702006408487ff004603ac373802d105e1bbc38a482f803204243ff802301d60e0417d8f23210e20bc62a80808ddf421c17d8f23003204241e58305109a18844179021106616e42da8d37018a48e42588407085e01ac684801305be09243a086ee906717ec9528601226e43a4a2489e2905f047c040402d8032042401180eb060a00b42cd926f210e0bec901916b1e46004cb129519204241f4731888f2d251ffe98287fd87021b9c38ac0810e031804a5c8e0b0b3a34dca7343818dce21341c0965920b6006446843818e02006408486e708323c544f18c4113d226944cd830507024abc7e384e529690e0638a8dcd15d60e04570471596d20e04a0c47018032042437384191e2a27a45b3911f0dce416c04046e7ac721b9a0bdc17b08222582373d65700320424370c023105e03aa351c66f063102fe3438685017e3d8215fc2bf2241150e12792748207061406b810288b303ac011810886d728041d741fd821623dc36941ab878a1c5208ccf730a865da2029ca1b00a5029e08c83ac80c307ec46d405380a60dac56b88a5195a2d1422c8053114a37a457881fd16de018465688dd1666556ca058b0906d62de42cd80a7093645b461c8cd7133e24fc5078e27163d068628e801280c3306c029c0532d520184029836b009606847028dc70dda5a5a0d0c1fd00590186029836b15ae2d54030941b2e7d01860fe806100a60dac0d581a080c35aa4029c01900c2014a32dc04700ba260a030c019171e07f432d96fb1aa652e498286a30f0e01846c48c6706c23b12351c019171e07f432d96fb260a52e425386011c1616747948d372929196e0fe836b15ae138c01684598bba2d521b5c1fd16de0dac77d8b790cd600646cb87011aa658445a2845916aa2d8c70694b91d66268a27cc59d1b1252e4235c6a310590dae0fe801906da23741b5846b01025e546a990b10e823622278c173198911ae00c84f100a50dae46e8f7106da42a40fe80190dda1b9c68e8f170342)) (q (ReplayFast.packedGroup 6 0x114452f8b3909ee2d722c0c89722e6412c8aa87d100250a7e10f858116b2225c179835b084e0a7cb9981971595160610f85811a6a2d722c0c08116c2079c41889d318d226645108ed30cda341c725857b8272130e1348dcb0df5087e5b1821f16c6279c4518d45182e285c1408d40893f0744572427998be408cbc38bb0834b0d6c1798f5303ce02045b0885d093e444413583211596012c0d2942312da01ac091807d2c662d6413c84c31672129c2da85fb13aa2d7c13d942717ea54b4bc644c381023fe20d2c61315960d6c0408b61087206942bd8252893f0d6c0408b6107da4c4c952849f1596130c2bdc59b0b6a12c429fc5e11671130e565808109862d8228ac1330df5130e2ef8b48893f0fb49529313031e033446285bf09623c5a0f3c08116c20d0c0ad8409164e079c57283571596063c066817915020bcc462826b04fe026c78b9313254a39ec2c68f0684af033410d882b265e0fb41ba41e782b61024593834305e6086c91a8613087224d452381d103f60c840f38a5f09b614fcaf682d104ad079e0ad82f301022d842048b27246a184c21c81fb03ce2d9410d8acb093e2d7c5ac84e516b6177c2f092fb169249bc59c449f82b61024593834301022d840318acb06ae2b94205c2f3246a184c13d88ab1b6a19742058455075210e60918bb704e50c7e0e8831f0c3d102e179923505ba11c4190979d03a20b940918e2080c7063c24988c52626277c0318f16881302045b0835306aa20e457243b99e2e37021d1c79307710de633587af117d056e0ad8afc8307060c1bc415b81022d841a78acb069a2b941a48b27071e2d247d6808116c20d245938343069a2b941a78acb07460014589841b1e1a2d6c84b8b5f18d2266442e824d02b62d643aa830b8d2e0c2c42943a3871e21740c789f308120e8c31b8897278110261c78b49031e02045b0840916b6176c59c824d245a062475a8b5916be01ac27282d71aba2d92204c38f169202045b082031f5a063c02486f103123ad4142806a874718849ad8b6510da21c43c98407212e2d7c761879b07462d6a1c7c41701b65c2452c438d8102423214ac08116c20a5404c8ae4852b02045b08b490bbe0e342ed8acb0efa0a521c6c08116c22d242ed8b39254a06ca1a2d61d2c6d0a5628a8b3885132d94449864483fb02045b089d913d602644e78ae5109e2c4a0e5cdcb11dd06f61af8178832f02045b085df0bc2065c5a48b3915ca166c37e90b709b64a4a0cbc08116c2177c2f0834516922ce44e9859b096a4fa463496d7267a17ec7268e0316b9065637e8e1482b719a43358b590dfa4f8a0a9d5d308721aec0ca812f8db62432090c3ab07660facbc3410b85f60aa41569021075608c41a040b78f261f8417d86210aea21b4b1680b70fba0aa4810938f04620eaa05bc57504061f2c9988340815b22247208e61015a21fc3e9935a813f10f40408b61070a056c45a89d313b232dc00289a71ad22d8c04f840708164fec2048b651c8222249838b5d1a2a21fc5a4935b111e1f4c1608b5b1baa28fc261819514c5027e0408b61116a274c65b8d69037200145b1834905d20edc18789dd119227644d389311332056c1c282630892111c7c98ae5032e0ae440d884b1a2602dc5ac867d2c0e1dbc83886e50dfa2d6c59c809f0d620e3204fc12f02a6027c08588fb11ee1a4c0908c3a816f05dc09783b705d228840df80b704ba0e340a9809f021623e447d88f50dae181404a849f0d2902de05a8a21124a248448e8581012a1a5424f84a10dae2ce405b81011595065e1db808116c20d2445a89dd1192112417489d3196e0c3c097815b1f26111c1318d69126228841c78c31032e054c04f82891246042c47c88fb120e181434981cb0af61e640de415b876e0e140408b61069210f45af888516ca069c9fd88991c1e427c64a812b0892111c0ab828f0d26263c45a888d0c4d04ae1db82e912ba256c49d8931061e0e3c618829502b6027c09581fc91330d24650488596be0e140408b61069222143198899169122164428b5e916b02046d68b609153001468f488581022d841a4883113a600144428b62911f0e140408b610692223c5af8899911a20c2447c385087a4fec5b283b701022d841a48899106207dc4474899870a10f49fd8b65076e02045b0834915ca20c441f888f93b227745b189c1119222246e8874125cd2236446888f1131226e49482c4913302045b0834916260ba41db89d3196e0c3c4ee88c913a23104498843d16ca069c9fd8625088e1124618812f0fda027c45a488f9626274c0028b630c422212446cb1313a600145b189d11882427c5b28887910e3f92442d19517ca24ba052c0a514d121764268f391a6a4a82427c08116c220c41a4835515fa2b2c17d821a907f03cc0408b610b62274c418834906aa2bf441cc717159516c61dd80f310d231a40028ed32432273c57e8b5d0e82575c0ef867d0d6653742d88e2883ef0eec422808116c2288416083531bbe20c44e989d913ba31a44e088c921ca07dc14d86fa9067279c5b1482f8602523a2d7c6e30cf64a4c2d784b519125bd22d7cea9096a32243718d3d105e5dd493b8e85105619ec66e88390b5e032caa59115125e59fa2d7c82b0dc619ec66e8ea9096a322469e882f2eea49dc41c88330b5e28042cd859d0246372483e81490762) (ReplayFast.packedGroup 6 0x2d840d28afd0fc202345b188a302262d740cc838507c2279c8b98b5916ca58b433687431d86006c6ca91d11062565c0df81c713a627444d6845f227e1b3460041998332006e0468b631146006c0d28afd01022d841a6834f15ca2b2c20f8f068333044c5ae808d16c602045b081a515fa0664572883113a6279c4cc8c9316b106661b181a515fa2c4c1748113011a2d8c0ad81990c3208a4434822b011a20ca115cb5d01022d845ac866d23a220c424d8d6313a108a60468b6302b6228c43e8b64822702346a28b62811b056c0d28afd109a044c1148b65254209e44e9808b18d232dc5898f550456438c046422b83ce0f4c42987410eaa2d6409187e319ed08a669a8112811b044c426815b034a4a7c13c89d313b227440458c69138231045898f5505621d043aa8b590cfa1cdc39c824f085221541da806d075a0c0c245851b173a004c359818728b608ac114846e80db093c124806d00261444946808c88532884213c75b0df50ac6634884d253e2144138879b0f3a2d6a138c84d253e02045b081e7144221b47898eff12e60ac2089c08116c2079c42687e1034a2bf45108b5d2cd61d1408982791d86274c4ec89d118d226b44e08c4121c63b4c701898b1b3a0f4c13882931dfe0ac6252879f21c109c638e843f0cf214ac2ae8a530a15044e0ad8b65112e21f200dc7e10af209c45b1842716ca09e44ec89c108e606941388b63084e09e40458b130852195c32292a113a631a40ad842b10a60ed40898683056201ac00d8a030492021489391f107550ac62a391cc822715e40d2827116c6109c13c89d91382056c0458b130c8a10ac3f882b32542274c6348853076a1a0c7aa87e100ce0ac42b18565148a568c632811285631484009824f04160ac2322c08116c22d940f3857916b613943cd8b5921c21d043a28b5d0cfa1cdc39c85630a76092494892d70b0b01ac0098521821e4dc2214c271084e2d945b185790fc227644e0842908e72d747618e74885310a45ad842704e22d8c0d2808b1626274c63492a102b61a0c2158853076a11cc0c68187003616142a38f98803701ac50182490ac6148400d83ae88e709c45b184272542274c6348853076a27644e0857902b63f9a215c6830fc21d043aa873716b2158c29d9127293e164a214c42716ca09c45b181a501162c4c4ec89c10af2056c272879b16b21f9c3f787410e8a0acc5ae867d0e6e1ce429d824925ae3b34035442781022d841388b63034a2bf444b827913a610a47308b1284f3079c1c64271914615e43f0815b01022d840d28afd04f22b2c1a7842715ca31245b288312a9e274c1f082fb1332279c2158b5904e2324c23a8b5d031a3b7c035442784f22b2c0ad8363084e06664518c51219611c40c68198884f02045b0858d0a7d09e645187e102b602045b081a515fa0d940c7973308e6432c44583e10b0a16345b28b131672008c168801325e207ec62583d482b702045b081a515fa09e40ad834d069e2d8c5728acb11465e740c7841f24663c1a20fc8a30c36288c30c83f3272d09e613c841f16be162cbce441f883e109a13cc41f04f22d7c213c38d16c60694045841b162509e60408b61083e2d8c13c81a5284e1d043cc441f84f2228c20f842716be509c1378453acc62652213c41f084e2d94203845301022d8464f845f91461a4a229c8a318a2115430c8666883f109c5b28407083e5e72215c6190a8e219a210c41d2979107e451808116c2162c2c28b5f18a21ac213cc08116c2069457e845f0542114c13c841f084210ac58980130b162d7c3688b630c0b38ec68f441f96ca19144f38b6501022d8413c841f16be191415084070c0a2d8a20fc2a1034a2bf4040841f16c1191613c857908a60a8422f808116c2069457e8271083f0b742c5880d100e2b94009925f083e2d8c1bb8b1284e32d64159808116c22d7c41889d913821fc43f787410eaa1e6c7618b6316b6219c341873904e2288a13cc45308be02045b081a504f22d7c3228b590da22d8c3aa87999062274c634841b14d91b4643193bf10c11ac641889d10d2731044c58c0d16b91916419845d0542117c322935b0cc919160408b6104f22d7c42682a1080e2d94302d2a1188a2d6c33d860501022d846228f3316b518160408b61106227446208f1314ca3b0a13cc45d0542117c20382dd15ca09e4310935b16ca02045b081a515fa18145b1826f0ccd18160528c8d1ee909e622e845f0cc9069613c8b5f11560694a848b64874719b410fc08116c2079c41889d313322d646be8c6914422d744758d7511e2341a0d2c27916be22ac10f80a503ce02045b0827b1062274c4e88c691882069416e83a3284e205c30286eb0c4e277c5ad8407031a466c7718b5c834b069410f462785ba0dbc23843a386de0e8a302c3b52626214c2c78741284d13de2f08aca853f06347714279853e2c4c20d8278853f02045b0821f053e2d940f384f716b620c44e88c41109a4a843f086271e2621c43c98ec30c8a18945a486050d06108cbce935f1e12364c368910c8c8b1f8414f8b65043e02045b0884d254213dc5ad862703ce20c44e88c411e263b0c3c99007070a0bcc01885c1034a4d4497d8e11268e48d410d84250a22039403492970e75189e2038605a6a2069227bc21f053e2d940408b6103ce288441884e50f3632945ac82f3034a))) (q (q (ReplayFast.packedGroup 6 0x8041388b63253e043c047818f034a00bc5af874516ba1d545ac82b101150e8e3e4836b86ca0bec68742b180d2019c95282b10cbd0cb6100827116c64a7c087808f031e06940178b5f0eaa2d643a28b5d0cfa022c3ad875d144217ec37d865f1776049c05d8069056314ec99e903f024502ee6b68dba811f02045b081a515fa006c0178b5f03ce1d145ae875516b219f404582890eb61d745108acb0562023c1da92d7065a12dc37d86b3037224e405d432d83ce02046ef8b6085632d6433e801b034a0ac475892a502460924a6b83af0ade449c15a42b18c264b5a047c1a5003600bc5af81e70e8a2d743aa8b5901160a240408b61034a2bf449c808e851302045b08407084231143e48b5a811f19f4758812305120ac42578dbb0606092404742b18d6616f40dc80b520fa32ac18842898246019c25b85bd152241f405583ac8117079c5af808116c22c4c045883084e30804451885f1146080451183f310c1083610192f0840302045b081a515fa1d040878b63114608041c6834d069e2b94565818f083e1982100c741021e2d8c0178b5f00361e4c0d28afd087a274c4ec89d1040226644e08c41031a2ed46388b5d2d762d646498d9d1316362c3f4921702be0a342c480c284031d040878b63114600bc5af801b0f2627644e889c1188217fc451802f16be186c5118bb525ee2d74203898a821f00bc5af801b0f26069457e884103ce02045b08ddb1062274c4ec89d118d2270462090e310a60f4c138402f803622ac01787f504022d8c08785fb0cba006c310820d16ca1f149ad420d803600bc1008b63014a079c3c9808119662d82100c7f50fee22ac3bf899518a2186c0c684750cc60666157815b82e615d4009410f814a079c01787410102376c5b0402f821e17ec6368b63005e2ce432085911156069457e815b13a631a40028b13092e4a945b282db07ba392440c86f5088a10620adc08116c2069457e802f167219047ba8ae4821f02045b081a515fa00bc59c864115ca0d34418802f167222ac6368b630036069457e89d3000a2c4c087849723b247840c382de821f31b45b180a501022d840d28afd005e2ce43208ae5069a1644455801b0f260a2465a865c805f00bc0878b630c2a00bc0ad81990102138c386810f16c622ac43393fd0b1e20642348db482b702045b0815b212e13da0adc02f021e2d8c455801b2f3a15d430a886708aa056a0ccc01b0f82061c017810f16c618546da93fc82b722ac77293fc821f02045b08b5900361e4c0f380a5021e2d944188cb313b227444d38c4102b62d6c3da82b082b73c4c0af866b1c1a2a743d7887a821f006c3de87b716b6043c5ae402f805e20ca046c2dd074d00be0178b5d1156006c3c9808116c2069457e81e7014a043c5ad87bd0dbe38f45b281870119043e0f3808116c220c433980a503ce006c3c9808116c2069457e89d313b2274400289a718822c4c67d941d0d722d2425e8289196638cc0af829710f500be455801b0f2602045b081a515fa00bc3db87b916c62d94950818703ce02364188cb313a618840028b13065a199200dc1a515fa056c00d8b5f011a2d8c0cc820d0402043c5ae87670cfa09e44e9800516263ac46778737140201b41d68303173a1aca087c08d16c6043c13c41138b221bd4407410f8226043c5ad815b00362d7c0cc820d04022b940468b63014a22ac0d28afd087a274c4ec89d1000a269c6208b13053e2d94440978b29da194c404429fa6f619cc3d7919b1932057c460410f82b6006c5af8199041a0804572808d16c622ac0d28afd01022d8436f8e3d101e20442c782db00d60ddc589810f06d63f8a089c08116c202345b1815b00362d7c4558199041a1e240c68475100e1d0405281e70226376a106c01b16be02345b180a516b2083459c829f05630e8c5ae429f834a2bf40468b6302b6006c5af8b59041a09e44e980051626276463b819903ce22ac14f8cef0562093c124858b0b1e1612158ccef1d622d64040880f102a0acc16e8ae50e1a071410e868303da1cdc03683ad0606124436e429f834a2bf40ad801b16be02345b1827913a631a405281991bc226644558a210e823b8c4298851031a11d416e8ae50453003c477420d8332006c5af808d16c602940f388ab02b6069457e8a210b223b2457281c50452274c4ec899918d2001463b90cf16262d74758800f1bc20a7c1068475056608741588741156223bc42842b183da3ac467782fb26e201b439b868924fa0d02106c01b16be3b242c888ab02b606340c38ee300262054526978908da01ac10685111e9220a419c429f91560b54404829f284d08a60d28afd01023dd45b04199811a2d8c00d8b5f034a2bf40cc858f25ae2c4c00289d304f106661da801b16be22ac0cc874123d608a45ac96630f1108a600d8b5f02b602045b0822915ca425c764853f159508a600d8b5f011a2d8c05281e7034a2bf40e2906b21f906661da801b16be02345b180a503ce22ac0408b61102a11a46ef81138bf6199a046c15b00362d7c04688ab033208a40898653100e11d2114c19900362d7c455826f08a6219a0ccc01b16be22ac62886190b1e1dfc40a84690ccd0236455808d18a218642c7877f0cc611a440a408d915602340898995100e3b32089c58f1156497c9fe880d24950236455826f10ce2f5c4ca401b8102) (ReplayFast.packedGroup 6 0x2d7c017809f162602b45b18f0f18d609e204dd33f019a52dc1af91e904fe0ce40bc809a83ef02045b0806f1692177c56585db167203d45b2935b16be003400d8b27246e39043268b63042e09e44e9821f162607dc2d88ae4843f165409185b91e460302106c24f0cfa3a520d3c01b164e20fc0fb8ae482434d6c0068be081eb03d40408b61034e2d6c0378b4916be1e6c2ed8b3902422d8c0408b6100362c9c017800d0c42068c81982170b6a2d6424d84a714162d7407e8b131eb2027c05b8cb281fb3d5476f80c481eb02045b081a716b601bc5a486210bb62ce44348637005e0034413882b0246167c79d80f503da06b4a0280fd16b903d61a0833902e2039491f80f506d2159c28284ff096a1c220d3cb5f034e006c593802f041a02045b0800d0c4220c44e88c41213e36745898b5d1eaa048a0d3c01b164e00bc10681a716bd08360408b6106a60d245728201a6a22bf20d3c621071a27446208d9d16ba006c59386211882427c9f78b12824302045b081e71062210400d8b2716be00bc006862113a2310484f8d9d10da2c4c5ae879b05f63d545ad810b8d0654ea037c62100362c9c31a86330c622d940378b63253e042c5af827913a2310484f8d9d10da2c4c5ae879b05f6169c5e68b5a821f20443288812821701bc5b181e701022d843198b65253e006c59386310e9600bc3108831021e274c9fd8c6902162bf489b8bab0bf60484094824f049610645dd80e082530bec3828231076504863198b6500de4a7c0408b6116c6079c00d8b271062274c6348afd17561d04017874b0c42043c9fd82fb0c6200341a081ed04160a941028b5b0e0a5c242ea94051e165bcc5ae410b805e1d2c3198b65003601bc5b181e70c42043c9fd82fb0c62042c1a0833b054a1c141f1831b0445042e3a5863316ca006c0408b6100de4a7c5b181e70c4232cc08793fb001a173c2e6810b24621a24a8c410b96ba1e945ad9081025236c4334821f167101be037810b1a962bf2085c06f00362c9c04f91e7162501be00d8b270c662d943a5802f0c4201bc589909f013e27d457e8ca500362c9c0408b61267e1684af2406f96be006c0408b610c662d943a5802f0c420bec037833906820d0c090824f16ba3b0cacb406f870a2c9c0408b6103da082c15281ff16b63abc037879b1b5a3d6c65989d9103631f2017c02f086e042a0d2c5910dea205a085c02f010e05cc310864902162d92087c08116c24a7c651410b80362c9c0408b61055610b4589809f213e2bf44fa8dd7194a4f7c565402f82e6101c310801b164e02045b0935b1cce39dc5b2856d0ae200bc5af810f15ca0d4c0858830821f006c5938b650c42213c085c9d1188221c48f392a0805f006c5938385001a1884017801b164e02045b08349016f102457e402f8fc202045b08b65144220c44e989d913a227744cc89c118ee31044648d9d10e221cc5ae881b254221045ad91bd0d0607b4101873715ca1d045da876f1c8e4e940938b591aca1a54898852f07b100362ba81a50f26006c593808116c22884017800d16ca18cc9ad8b490f8a1f4c3e78b5f16b62d7405b8b632cd6079c3a285db200a20c205bcb5f00362c9c05b8b59021602b4589410b81022d843a191ed15ca027c99f8afc816f006c59389b31b7e022e57e809f1625003601787930c420034572808b01022d8400d8b2706a621a465981a7002a5aea045c01b164e02045b083530f26188494f8cb2801b02045b087930c4202dc96d89f5194a022c00d8b27016e2c4c04f8afd10d200bc087800d0215043e3c9862100362c9c05b92db13ea2694589809f15fa2d649a882f306ba57d45ad40b781022d843c98621040200bc00a802f10d202dc0408b610f261884acb8b5c8217352c9a887d4816f006c593808116c20d0c1a483551e1a2bf45658d4b07ce032477087d4805f006c593808116c221dc3268b65005e069c95096bb016e0d4c1a4835515ca2bf456582fb0f5902de43b802f2542227c5af8b652d76069c40e8575071a274c4e88cb718820bec08580b70fba004c572868302da05c47738c851d72516c1a083b510b22bf4364830d0d5e3d72017c87716ca1e4c310808116c221b44fa8ca5005e227c045cb6303ce20c2017c79301022d8443b8b650c4215d400d8b27005e18dc16f87dd196602045b0835306aa0832017c79301022d8443b8b650c42006c593874b055a32cc1a18355067e036c565401b81022d8400d8793011618840878b65033200bc451820196c64a7c0f38cb2834b0abcb83402f805e02045b0810f16ca006c04585750c421e4c0d28afd040218dc16f87db0fba09c443689f5194a20c40408b61069a0d3c106cae5041a2b2a138c1a7002a4a82100c20101022d840878b650116188400d87930e960a8c23b8475068632cc0d383e1254108060408b61021e2d9400d808b0c421e4c0d28afd031e193c565834f1966069c7e492a0821f022c0408b610c662d240dd801b01164d6c1518879112e5cca047c5991265022e04594a916c9022e0d2801b005e09c45b18b5f021e1d545ac874516ba022c94f81e705120804047875b065a0e9c96b83f307462d6a1f9c1e7005e2d7c0408b6100361e4c6228cb31bbe00bc0408b61034a2bf40f3883113b2269c0af818f00361e4c5108365230e4c9c3f98b49049a0a5c7c786be874f)) (q (ReplayFast.packedGroup 6 0x1743c58eb5096216d42df91ed02462b940fd971b03220da4077833c80bb02045b0801b164e0a0c13b828113962d94b16805d16264fec03fc09f016e311202ec08116c20eac054840715fa0d246224043805e2d6c0408b61007e2d7c02e874100861e143b9828304ee2d8c5ae800300df2d940d390171625010e017803f16be01743a084b516b6006c59392a5036640cc8668ae50246010c0378afd15023d3c565819716c501be0408b61013e36b458989d9138256446d18b5d0f261e6c2ca8b6480870b040408b6106a606e40ec86a715fa443c6d680431a21017625a808116c2006c593805d254a06cc81985bf15ca209c09180b506a61acc0dc81d915fa36b429489d300fe2d8a02ec4b516b6006c593808116c20174572835300de021435988290d0219fc55094fb037647fa042c01b164e02045b081b903ae07840918afd2dca42dc6d68b63016a274c03fc3cb150901be02e8ae5096a006c5938cdd2072356441381e116ba5b941668afc80bb1bf40d0403f805e2d6c01f8b590dea12d484c8b5d0ce6164427e84bb001a46dc5b181e701022d8441889d9134e1ae46c2879316ca224c0d2811304fa26e201fc00d236e2d8c05281e701022d8400d87e1005e2d6c2718b27144219ac41889d313b227444ee8c69134e3104464803d007e214c6ef87610ebe17ec37d91e112de04cc14d8893051a2d943d7841127f61034361807512d224b4556805d038a084457e89ef02f221acb07405d996e31a44cc84330d32128c003800911b2120201fc01b010200348db8b63014a2d840178b5b0cd600f40f3883113a626642718b2714420ed41dd83cf079a0f2c5898afd0396376c3a0875f090601744b5803f0d32128c003800911c2120201fc2fb23d22b2c389808116c200348db8b630036079c41889dd1192274462089d9134e27044e9866b014a16445938a2103720c84a9f832715ca012c067803f0a0e2fd466f84bb16ca334c35e82990f5e08443d98411222500fe25384b11e8a02ea01ec08116c2079c41889d318d226643478a2116ba23ac683857b1ae900be006808116c216bc7028b49007a164437496ef018e00bc2ef8acb0e2e0da408d402f807a00348db8b63014a079c37485912dde006c04085af16b22c9c5b0802f10622d944e9899918d23e7401f87b50d0630cc104812300de1d042ac406f81022d840f3883113a631a490c85eb162500fe0408b6116b228845ae803f11d635d44798f2a807b16bc5ac800d00362c9c0408b6116be00f40378615042e01fc572835310620b044e989d913a227744cc89c1188223240448085013205e4343809b16264fec707844d0f2605dc36e84f30cbd026e0bc8687003a085c5af8ce70e821fa43c98ec301fa1b74268943081332b945af8b5915fa553c6498b5d0d062f34091882f04a258bc0f580651b4902260408b6106a616bc5ac883113b231dc0f68209224605e40e28afc810b02045b0801b164e2d7c1a9883113a231044ec89c1001a02146d18fa11c1e1d043a1857916262d7432f8683235e5c6c696407f8c2a085c00d8b270de2080c03f8b13013e2bf40bc935106ba1b62042c793206a3b0a03fc2030de2185410b800d003601fc9698eb509621634b8d8ebb269501fe378807f0036003430a808501122192042c2030de2085c04285871de259d432f96ef0daa49fc6fb408984061bc410b85af001a006c382808904ee27c46de80991d6a1e2c03580971e4609440864099ae36504c9f58e6680ff0f9c038406f90d202045b0801b164e2d7c2d78b59001a38145a484e314422d8c456929f03ce1d540fe8831276627544e089d313a22bf42fd8c6918820bcc0bc86610cba273c64586870412161c589906f2e36127c9e3403d81022d8400d8b27001a28845b2803d16c6079c0d3875503fa20c458989c113a64c9421887930f8e368c5ae8ae51162080201ec88919921b82017c591112601fa006c01b164e02045b0802f00de2d2401e809b0c6e04840578b5b0dd200342ef809915962b9477c93352ec9003600d8b270c420034037803d01362d9407a8121015e2d6c2d786e90b22020431b802f13a62744620909f16260becb77818b0ae24cd40098e7106820cecbb2816d0376048c19841bb818201f41c1418b96b21ba40408b611ebe3d0c5ae803f1ed502be090803d01ea029400d8b2701362d940378637169200bc006862104f22744620909f1d0632646718b13190e2d7417d80af041e59740c58b590dea1d9c087418b8c4200f407a80a500362c9c04d8b6500de09e44e88c4119c62d247418c87015e427c589800d005e32645ae8f5510da27644e089d3196e31a44cc812103ce28847ce87b3079e21542fd817915fa0714219417982462aa413940af8d6a263403a892d02f22bf4090803d15ca02045b0806f16920d7405781ba82f32b94090803d01ea02940f3801b164e02045b0809b16ca1f840378621079605e45ac8295032a27445ae8c41193105e64188ddf13a62774634895511923e742fe82c5053504860408b6100de23b207acb6300362c9c0408b6101362d9401e806f1692003431085db0bbe2ce456591e703462c4c84f809f13f22bf446484090315026e01e8893024100f60378b49005e02045b080f516ca4d6c2ed85df16722b2c0bc8afd007a026a0bcc1f716ba03d45b2801b164e) (ReplayFast.packedGroup 6 0x56c079960d07ba4b5c28b8c0303c103fe0ad80f32c1a0c0c81081eb269207dc0598149247258a41cc842f01fd07de00c80f32c1a056c0f58b8b2bb203840facad70bbe2d520f5cc031d72079e28e943082b703ccb06830302b6147439887330e4e0ecca15864283cb03cca9480ba82b703ccb06815b0bf217d49a48251051647aca07415b81e65834181815b27ba078696188d683670d5456c415b849243a41d882af05061cf4413815b0bf106a6079960d0a3e16a462b85f7258609642ba86890492535c14183af225e0abc00b41a381e6583408b85e90346047c344812103523d245e741a981e658340d1811f0d1217a408e81a9002e0abca81854d23d655220d8c81b13a627644cc89a70d2a126c3ab41a9803203ccb0681a3023e04845c5811d0f722e1c3c98b6f0d1217a408b881b0f9215cc5bc80110c22126c2a4806b29ae09f414087410d2a265c4ce8999182627644de86bb10621fa40f68343042a08bc57841a3803217a4079960d023a045c5c7881b060209443458c0305161e4c3dc87410a9a47ac2d58b8700d63f745b7828110062fdc0f68cc52d1215a45bc8011199e268c4d28999137e1a543f3849b09d65c5a090c11d022e16a428f86890e5e593ca81806b095a004a08cc01901e6583408b811f035e3b8c2d5874117a6147c344811d2692206c5c5811916aa4a0c2ed8def27ee3cb45a28883049e5d9c0ff804906d21cfca9a82e28233147ca3c4109849e10b448540eb84060bfc33d9782817f3f4400640ab803222b408c401991ba0062037c005299d014e305800c808b20a405f401980de556c03788a5106a014c60d80450032042409080eb287a2bdc20680ab1a121884a7140ab80de229441a8741034501be03781210156325cae481b0815701bc05581b3001a3bec2ce8e0b0c02416c83e85e50d22025a055d63900df014c00c8109024203ac03781e10046079496587fb22522c0c33e800d0b3a382c3008e01177620b40d480aa83cb01bc00695a719d10786006806f0032042409080eb2b4e008c6748af683635db4006406f801a0484bb68053109a00640848121036207840378343142655640f288d306a24d3c1798a8123d20334956827f09f616fa0f2d74506a22bb2037c1b1024203ac0298845109a006408481e5142620ecaac840d00de21c4310839d29ed01be029884d003204240d881e51426556409080eb03ce21141dd89f318d25134304806e83cf0eec206884511a60adc1608b67088e56c46b941e586c207860d880530032042409080eb287a4b2c0d98a13068611644228adb15ee2bfc20682b68367014c4268019008a496a0d8c5af0fc9069e121823c834b062c05d41a3a99600320d0c60d0019065ea5c800c831703cc0064177a20a00320b0c11f001904a62ce800c8243003409086011a6d048600682fb22b604841b0836706da058452a812921d24b0c7d14129801a456c17d859d105a04a40a6812106ce0db41b0816114aa34c48d483410362047c24785ba82c304841b0800d06da331c216801302c241f470541618c02445a0a6c81f001904a6090930906da0d9c1b0800d22b60bec2ce882d2e5201947d381290d0219ec85b86f9023e2954281842d0c7d04a6006812106c20db4b94806502523724705412982420d841b6800d0b3a5ca40328fa726120bec4168cc70d1a047c37690e9085a0cbc00980b3222e16cc9054121801a456c0908f1110761bfc93c4121801a0bec27c410d829a101207ec68b105d03d6b0795a481df166c17d8f23210e038206ac39b016503260128027062903160758b1c817704245c640899446022205bc349227902be0e291310aa60c3409a8094815316f414e84b70d564bd2052c68b1741023e39682ed011d027e29b889c813707d40cd80091add026620687ed088623dc252825b20c5022e1af82f3221603249c14085904e07a425b80d481031a0433d89512bb20d7c3bc407f8cfe471a02ec2ed0dad010e14b88c0807f0f6c17a832706460dbc0f2403d86fa3ee2017c4192431006e35f867714c500360408b6100362ce4006802f15963eec1ea402f81022d8429f801b805e2d6c00d8b27007e2d7c0218b590cd60174037803d0c2a4b9c5b2807f01022d845ac8b5d0e862d9412f962d0f2a2c4c673886515fa4e6c96983491b5a08ac4c99597279a26041758b490c4a298a01ecb632cd600f2037c08116c22d645ad8b5f00362c9c006806f16c6079c3aa81fd09ca26744e089a703862d949ed81a716264c943c9898723da4f340a88aa514c501be5ad8b5f16b2017403792a5042e4b9c0448b6510ca1a2c03f8b1319ce4b4c1f58251207e12c45e387ff0ade16fc0db94310fba37240f58129271501fe0408b6100362c9c424840d00fd01be00d8b2700d201940378b6303463aac97a83e9011501be0408b61001a079c2728b65034e2c4c17d9325086209243c987cd025245ec9e6405d96b22d7c02e80850eee0a0c13b8b6309ca01ba042c05d16b22d7c00692a5042e02145b1879109ca3ad45b281a716264c9421889870e5205841d94085a54a1d040408b6100362c9c3ba8bb51c822d943cd8089010a47b4572408982462aa4062408581022d8404285bf148e126c57e920d247902163eb8149019e503c045405d8e8202045b08b5f001a006c5938b5d0f0e3a2c3ca8615042e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45608a800c89e3146400644eb8bd20032088c1110019045e08b800c823b047400644d18a26003225ec62f001912b6315800c895318a400644a38c06003224fc6010019126628e800c892f18ec00644958a1e0032247c51f0019120628b800c88e7168c006446d909a005c5d64469909a005c4ea445f909a005c6ad4001800222ea22cc01d14c1114e8eb88c6888f0d9499341ab878606aa205c36f081511162cf8fa68887005c41e443f86c630b208dc0c7023510de44f8e568857220c0fb4429908a3e7a19bc6f7120902a60f480a8866b0cd419b441f818e1b5220bc12317b50b8644b82e0881301a47ab44058e964ce2180c4231a99020617c808080c30c04030436baf3a0daa056d1e701590fce2cd89c687cb1ba42c143e387f225320b5c6f102d50dce1ae837287c31a149bb43d98b5a3df21eac2fb0e0907e604181f8879b166cb3d43bd86ba53221d8c6812a5d0e9e372953287471a0cb53419986d206621cec59b216d0e6e48d81a2873318744c9438d9ca206ba1c1c6812bd90e063438d5686fb4e44062436daaf606ba1b0d543017505960b28b92854b2a3411542358952290a0cacf5b15ee0d3c56281ff00920d0c91b89012656194478e80c680233d6c59780f306620044b6480c7094e0652008cf5b15ee0d3c56281ff00920cc41a183390542004411a4195832a47c430a955881e73d6c0ff8af7069e2b1407984bb06c22c943f582a486c30cc471b8b2d1baa269c4fb89a3050e062c1988e37165a19cc1b68af681e70cc471b8b2d0ce60a1c57b834f158a3d6c1a18367164a0d846ea89a3134e27dc079836daa861f64a578c992342057c2e18d8f11810d867ad8af7069e2b141b38b25165a0a1c1988e37142a083c1a180f32a86171c1b0940486cf105cb848b9686c313042e285c71f1a0bb4175812e81e707fc043804901e610dc83f833f06725764414882b094e26446f2433195ee0d3c5628f5b06860b7c1988b2285bf012408182de86630d0c7ad833115ed0d4e3e082b686630d3c5628199073d0b7e101804905bd066606d84172e120662142c0490de20a12196d2b509e20a9218dc5f100190b8e2fa800c8023004400642df85fe1bc498d82852c765b120ccc20326360cfc41480c709b24ddc0cc85d8859f17e4006428584060bfc5ef8285231a3a3a166c0db082e5c247dc8b970e9607fc9c582a5054e0abc41480c709221cfa09dc00d16060aac71b80f30276550c5829157000504ee57b835515823d6c1a183bd15f64fcc00880491df216446f381030c5615ac2b98959258617d432f813b07010ade37582030d9e4e9c66684951052046a155cb0903ee0d2459942a581b60da419e42a38cfe1a04070429d909221c214cc0db2715006600c9044837700640dd401f8032007a14ac019211d0a2e00c905c851300649eb4279803257ca008c019002109de00c92cc84e70064a2542718032526212dc0192939096600c92e08497006487c4243803243fa015c019005508c600c88ac84570064577421f803228d210ac0191661084600c8b7e840300645c241f780322e2a0f5c0191685079e00c8b5283cb006458341e180322b520d8c0190e1d06be00c8b768353006438341a380322db20b9c0190e21056e00c870882430064386411f824601f413991670b75046600c8b8b163e2dbc7228af0821b0becaa58a5481ff00645c58b7f16da4b34ac540fda80620c44e989ad0e3a2bac5b491311605029e00c8b8b16fe37fc5b6406d8b1a140200bc0172cd603cca14405f89362a6202ac303014d00ce39c806d0e6d005e00680f32c1a015400b8303023e094434580330e7e079c74a403381e6583402a8017023e094401985e901fa0a2a019c0f32c1a015408e87b9253a043400b8303023e210408c815b0eaa167402f8b350f2603fc345811700664fdc0098f4d055e0a0475891ed080a0c7c7184119823a045c300872f207e17bc019410d80aa068c079960d023a005c08f8303022e167401987270be24d8c758828313ad00ce3458033232201ac00996271e9903fe00c80bb10822e2a07ec0190b5603ccb068055023a1ee43c98017023e0c0c0d195af10820a0405d805f01fa018459a81ed041238c41a988e4802f043407980170176583402a812102b62e3c28f8689022e179c0d787411dc64a7402f8f2d166a093cb53873f16f61e4c8f68e31023220c407f95430506487208cc7410b52147c344881b13b206c44d3806b0d72152c84e401781e6583402a812102b616a428f8689003a047408b881b1082068c5e981af0e823b8c94e811913a627644cc89a70d2a126c24c8f3f0976005c66a824f2d4e2de208cc01901e6583402a8b8b034600745e98119023a20c407f834304b215d40cc94b282b72dbc42095d6821b147c2d4950e81ff03ccb06957d01e6583402a81170bce01ac0d7854b297101560d480f32c1a0c0c02a83b1281e09249a482ce80ab056c079960d01fe21040fb805501e658340ad81eb01e6583407f884103ee0c0c0868bd328ba4084009817302e223a2086d34901e603fc420960d02b607dc0f083b50606207408691eb03ca092405a873b016614749ea81fda042004a0fbc0f300bd078607980ff108202ec0f0805f2a850786079815b2c1a0f6c02a40ff81e607dc0ad960d01fe01561f191f907ca145c02a81e083ef) (ReplayFast.packedGroup 6 0x4be20f1c53305121d0436f867b03ba147453741ad80261f0484041118cf61b7c274410f893e043c455874120f606b41f881e308465e7422a845d0b1635dca1382890ade0b0c08841e391561d0427e83f1030e22ac08791e10e820a242b181e31c2619745dd858b09bd078e0f182110e820a241f881870ac606bc339810f115641ec0d680c503ce09ac009818b05aa02ec238826f06b60792135c1e703c608443a0828907e2061c2b181af0ce6043c455907b035a03140438331017609bc0f2835b1ca6189c135873503b20bf419f41e3821e22ac32e82110e820a241f881870ac606bc33988ab021e47842c581e31776137c70943f1821e22ac33043978c820134b1d979683c7043c4558741072e078c1f8827b26260a2430984b70cc6232c0c385bd08b3515427941e3872e03143a081e7031602ec0f281e30c2a4a94144826f04fe3f8a0f1c1e5072e03143a0810f03ce062c05d88ab23c2118c9fe828904de1b7c6118fe308b251d413f8b9503c5118e8e593d2872f043c45592d707ba184c3a881ac84df00640d7828903ee077400281eb134633e2087c8ab0e82043c1448df31156219c511864f0c9609bc16d9416821f22ac3a084fd021e1bd420b84a908460b541cb828a882f12f4256801287673c1c145410f915608443a083b3035e118cbce84650f261e9408780bb05aa105a232c7411156118cbce821103ee0ecc0d78673097a004c16a83971032164413d864b03d607940d680c5000a268c67c84a903cd118e2c58575101d0ece25e8e3c8683080c8d8411191560444bce858b0cb90446455811105c609540098523030e11d4331880d09150956455858b0ade2f5ca444111915609540c381111851095645580130b162f5c035922b1b8a293409194eb063506b6455874105f6106c27f8289035a15349b883ab022e095403582db048209141c98013024615d42b7831a84ab106c17d81ad07561534455858f0552004c256865c835b062c20d82fb11564b5c2c781ad0766047412a91a9095211cc2b2831b055a125400942558b1e22ac19d834108c6119415682550cc50236455808c855b0b5415688148acb4b5c19484651b69158e36f8e3c84ab163c66d881505ca1b7c3ef41ada5ae163c1ee841b05f622ac15482550ac606b4129834108ca03940b8866285530b5415488148ac70f7412a874b035a198c23283288ab3162c25686628a9b047425e83ad105613ca2a4c4ad0cbd151e0298ce68a7f1644704449189222e4229dc62109e514ce3a091ca8a5f17740f541bb818e06ecab945299d2e587498e451f9b9e51f47dd43af8dee147a19bc6f710325e5c40882af05520ebc1d581171052354419b4521822e01aa0f9c673108e35fcafc81f30135147e3408e6c834f0a4c0d3451d8cfe12bc356451b8cf614660948e2683d3077c7a781e92a7e4cec88540b382c202ca28bc1610019022e373808a8a271d243a384828a2336c4b208a5a8a1f0d6c7a9933b12d9141e284831a8a0301fc0b044858da6251c423866d17e635bc2428d8489ff2284a8f40e3a6a24d1c37582032dfe038c6928d4707c2038227ecdf310c113ee1a581e089f316e4262c129098913d60298129017e131626484c50b69132618d9505001913167e989032ad213ca25ac1290b71118634386850181111e17d83e723d110de0f2834304860adc1154431837a0a2a20bc8932f150e9610882010e86068a022c6870d0a0bcc1af95d9263601121cfc2110e8a08021b3c4d31b223eaa19cc67322de1ea20eec1dd1a2e1eea0eec1dd08c21df426243318f862252164c305069e0df40028ad6808b19ec02240eb8dd20bcc14c833d06724b1c197816f0cf61a1471780132b360c8c21684f501d61dfca1242998d0e0824bc141318fd214cc3f740eb86ba446407584f5255201ac3c783f900e1004657b8f5b069e2b140088b25007b12a401e40119eb60cc457b834f158a00442e085db164600ee3818049007616446f384c91e7604c424f9496812304a421b401195ee0d3c562833116563d6c0088b23012212ec25f8367164902460088b2306622cac57b834f158a3d6c048808705922c9414c82cd080e24bc59694af16690b26008897681232b14183839e80232bdc1a78ac51eb60cc41a1809100220b2459283078e9600f2164c0490206004c164849b096a2cac5978b29060e12b40794307831612643508db316590b262e0858709fe13242b58f3b01e5065624f85b481e704a424f831a81232bdc1a78ac506863d6c024810306622cbc25d8367164a0b2421889910b8a024427f8a430b0e004c0ff80f3032a5b7c59a95590c2a16d420b85bf104e54ac988409186622cac25a8b290cd6126c57b834f158a3d6c02484bb13220d9c5928b2f0b8e111c91e8997133a31044f584f9161a024400b8b3311ce0c1c42940918c2a024496983a5166a21946ce8b2d0252215a27ccf1f2701111e595866b165e2bdc3a08755055618549738865166a4b4c7fd8f891619074e0e9806088633d6c1988af7069e2b141a18049020612ec1648235003a129c78e81230b0e004c0ff932b166a311caac42c9893e085a061c0c3059100061758000866b106c2234033814a00ca054cf4f01510cbe197833480071d1400140818cfe0202056c43101590f3631883cc89ef0194b27400d8bee0032279c5f30019)) (q (ReplayFast.packedGroup 6 0x14a193c32f008101ee09484f880a7187425a404180a601ec020432395721a6a045d687145901060298041010b04a46f74041810a01040454125801a3f4c279408b8c2a022c0bc85b90b7e4b942588d4b1b1901060678085008218540bc8615073201ac19184c481173d3cb7240418082022c0924323848a5a141ea94130b0e1522042c05305e62194042859b08d64332054c4f1068902164328085051603347b683270b7d02166c380a88083010473e808507ce442c42d8129090208de26484b4810b010430a807b9d56033c25a404180a6021454080cd088e28dc0de85671cc609fc062910b03460a542df959d0a96352c0f58f17008201ea042c21503c2352c19183f707f208dc10a81e11a960c8c042829503460f9c06283f703d601341f1818b00f7079c100808304220bcc10a80bb11c61034707807b13ea08ac4cd89a506ba1a5c2b281b923250f8e04283e70b363dec2da90d90991021688583e71e9e1e0c25b80850ab616f2191c3e3052a068c8e280bb11c608040418211064603142068e0f00f627d422b822a8647068c8e280bb11c608444238201064608acb18807b137a101c4d690d71d5d0c8e179835d0a820c8a246c43900d50f8e8e280bb11c608040418f4f2bde5b9411581eb1b4626fc48b8d0303720f8c96f4457933637d4a9f432f87ce13d2193c48d1d4508de094815884673c8c794832683d30bcc0e882a0817f0bcc747931b1ea21bc4197408b811604a47b6408b846e18540458617063e07a403380690686022c30b843b02b2013411b8d4b05e6464c99e804d035202fc11981ff08ad08de30a81e901160bcc1a18a370642185c0e8843883d3022c1798343221628dc1918321019e01ac0ed8616817f01340d482368117085405f808b03c20d440f4822a817f085405f854704560d440f08a81019a28dc13f910b144656722a3c343017e535451182f30876151c06781588a8f0c8c2de84b1221510ee2cd8123063a094e0fd8252854307ec1d4833d045a05bc150843a817f08541a180bf019a07841a8856904551506067812900a60f9c89a854710c60be4035854109564e1c18d45698252014c2da90d90992003489a89d719cd159e18e8f6c8acb006470681ae8927063c2494563806e465cb99454d9e6e2eac5c7453d8412094a299c129096a41f400684f30a7a4e1a291c78b00d6288c2dc814910c90fd625383f48a3b04a4289d0db063504f602981291d5641e409e90d90b79140e24c831a845f08b4117870300990be617c92ef00f913fe414868b0d123a02275c4810e7913a608b848b1e960582245c48f0d121cda232c6871c39118e240957488bb0924a6b842109d646fa22ac49908410f7616b83dd04924e821fed503207e004c09184bd06350e9624c84f7207e0e9202ad1af0d06029439b8499091e1204210801325ae01520e6c7a303990cc634187c9066108d60c7823487e31cdcb46848100d50fae24f8660876315f43d08dd919150eae335879b1f150c2e4cc8c6906150996247800c8393099445380c31afa1284495867103921a6a11ac0491de62fe43fe94fb099a08d21d2d2a502460e8624c8345895a0c6a111d33d0196088a198c4990e6d0bf624f812920650b2e182834d05490b0e7548289893e40ca0f1cb7d0c0a2c620c8c1e7069e2b220bec6fd0b5e01242814087802e07dc1558cb281071d0404183a5073e07dc30a92e7017621940f1817d0322166c87a8f7b240642145dd84052a26021c26f4191835e279c10a88e30422211c30a81e702525b940f58cfb097e269ca5789f7081a5694062862105f64b4c1f5831b09e61254268811d074205841d8801282fb1d0404183a5073e07dc10881e30c2a21941da92e713ce085405d88e30512079c094820104560b040d7874125ce02ec4238615043e5b940f581b119f612fcbab89a9134e52bc0f088c913ee103c2088191089e322c360817d0a250a264f386150b363dec8428bbb0375078e973861510ca078c1e6859b05120b0a0f1c5af0cf61adc165822b04961b94b3a81e2859721941078129058719ec9d18db1210a3f3c03f42899e6659fc90441e38cf62e5437294750d5906461a8834b042a5a0c0f2410faabe503419d4083821e127c0f181290512020c0b1c4a91f72077473192031776174493f84df0b16197a041c1e30512020c0d281e7035e07740f58621042200641658c988107078c1088741021e127c09482891af207dc3a98017035e08540418893017600640c880c505f603140f381dd03d612fc0b182fc8323079c0d786731c1e27d44d28cf903ba07aa041c1e304221d04087849f02520a246bc81f70ea6020c19880c5034a079c10881af0ce6085443480191c1e27d44f989a5000a0794af78cf903d6164437a81130586198cb1b912d010201940c84331810635e400b8211035e062c05d801923c2079c0f584bf05f60bf633986b9295e268c20389ad0756259c18d408383ce35e40d78083031602ec00c82fd097e47840f542fd83ce005c10a8163042108f6385828a82cb05842794163818a19cc35c94af1346269c2078411135a27dc8d086d3063613cc48f8509027e1c9411e819302c21344ab3807e810735e41c283fd1c520bcc34080810cc24d2c0b2808302c65c6c3168f76858733f42c886f506890a26299828884df188418d426b800a) (ReplayFast.packedGroup 6 0x14d40eb90a3064608643c98ec109dd13b600a8b0908d204a42fd821717990af641889d918ee27044e9899904d20af434d87f1044a13b47484547802a005c41889d318d226642a38aff141a2c242b78ddb10a650f40949615098515be00a8b09160a0e1e3a084190f6a04a41c3456d8b221ba447e4547960a151c08dc11b0121151e00a8017160a2c242a38ddb0bf6159c78b813d0ad322ac1b2818f25fa15640818012898704e426186968acf1ba401b93b700961f041f28e9d0ab70b540094547802a2c144558b090e8210643da85471e2e156c2e0810a8ab72bec2a4cdc10279151e2c886e9101d150600b975f039a0de600b9184839b005c36981cd1976428a045d3ef02463ac4128808b28610d4e00b837884b300541a182cb069e46d40b582ff0406096434386852446107c2038ad715b20b2456996b328d102461b1809082370d8c08d4091812201341018353084a4bc208dc16b0d0a046a183c8ab031e370497e83071e2d14ee16e8ec911560d8c23b822f03fe07ec907874b2e1249c21e8c3d1038e3bda299c0170f62230a296cd851afe466c14b872c889b005c09383d31dc612a42398ddf01da1132000c5df000222ba291c01707a6414c6ef450589e613f608b8ee301d913e623984a90b22478432f84f31156504a27bc59123c2199c8fd874a830322ac32082dd1d921d0477187930f72060436544dd81b613d2085c331091613740638d93021513d62548c0a85bf0da416982de89d31314115447587be11d2269c015002e2ca45b784191755131645582dd06c611dc1a9409185ba1bac6aa4017802e00560488014892312445814477830e109423b4475884211d225ad79d021d117633e845d093213da253d79d1a1d12461a78ad088c311cc3a5844688af166c955444d8bf613ca223c50309e6047400943fb80ee0c6a09fc129027d0fe6395869487eb570c152423586f608d21f4cf83069e2b640c793c1060d0f8e6ce8caf0c42141a1e4c21702d64dcc7178df687330f342cd8e051385005600a88a30c2a3f246a2812909fa279c6b582832c02314426491dc87170bcc1ae90be80531ed475e40278532048a012c029004a009c4ff8a0c870f122c0638bcc868b0ba41db89491ad10cf61a180891eb64c6c06b8352865f18848f042cda82613ca153c11d097a13ca150c28101890a162698264850311cc2548e270546174a13ac089059a3d6a021c15f0085099623984a90ba1098622689fd0891096634186f104060bfcbc141b789363d1a057c215068e090c05781e0826304c40db40af80f608aa04ac83113a632dc4cc86c1015e298c552809522e103e62e480f8848f134c296874b04c108de1758a62840b20ac13280c683af15fc29c87f0839f12f400941b78cb61fba0d3c87b0062427ca2b416582be21ea0adcd9d13161e5c90b815f034d05260918164828b1b944dd405d85d6017204ac3c9012904fe24783f481f3360c04740f789020034076c4e9023a1ee2056c3690751010609285b4802b010430a8015110e471405689cb237222247208e7900d61e2c0a481451a3239e498a40158122185400a859b1ef6480c2da80f9172e19d406d84890026031c06082052a960a9c07696e504464f240eb81b681db005407c80db0c2a166c2da8b970912031c901867500263dec0608205067a0d0caa5842d1f720cb405a8041027e0e64689825b01da03da09fcceb02e61184b40413dab822be207cc01500820d12076c59b1856174c310883118865282044c01106aa50ba00ac129002901ee1b48284802b185400a82170082175c2da84a7011201ec062825b042a02ec0f282e910920edc20680ed01960304024836902b2073c15040ed83ca02d40f0907d068e0c3c49b8c410a7621c203dc041002a022430a85b5094e175c05a821701ee03b406580c102b201ec5e68eab176a1a2c123970f0ffe06da03dc0150c2a0104044807a81ef2c2c59a8361071503b699b85d7008241f405a8615088e13cc5e68621294204fc4fa8ca51062177c0088dad1581022630a85b5094e12c42eb96e525a6219404484c501825cbc1f4852301da0a0413e8587095a0c6c32f849101f203dc28293b102b502262da84a70962022483e83e8802b04a400a861505162eec2eb87010b6a031c06080cb0d4a1aa434f8259267a2ad40db4015825218542eb85b521b2132430a80150b6a0bec86c85d70a3a003425e84ad002610b407692d309560304102954a81db219407683d4802b04a400a813d08ad04fe1c38afb03222c94a108b10827b1854020813d027e39e41fd8bb504ea217c25a85bd270e0cba09fc149027e05de2de90d9001904f630a8c0d046e436409e83f8802b115c020801482eb10bc0ba4015802a18541f181771d550d261a480108733185473190cd094e0304065839900d6166c2628bb50d16091c39c84a91c0a13cca939454898b0054653885725a912d686c8cd70e7911ae254851c87d34b4c181852321da2192044d07d08d605241f48dc9011111ae755940f00ca022222bc041088f185409485b50bae41f40924177825205dc08b90d907f34e1c27943f78252052409f83e7824a16f21f1c1290c2a4b4c2998bed221243540064345825218547bd84a9065f41f427941a7834e3002193c9771649014eaf58b8880830c9c020910b0c3a0f9c09484810992))) (q (q (ReplayFast.packedGroup 6 0x12a407684f2817b1ad44da8765078e0aec52091a3017a03a4112400b802a2c245788b79281630e429b87130fc2015458f849b0e8228e421e826d0836002c2cd918924061ee40528405056a4082005c015002e208c5bc866b0f5e2bc461c8a3916aa002cacf8b4502ba1a8a005c0151156126c51c84e30ac6002c025847b17ea138479d8129093e140a02ac015147201547e5889c81f7005400b8b790cd62e3c3d78533147251c40508cb310de43740af808f10f5037e37485910ace0af4952828304fa205c3e08187029d00960c5802480ab0efc63940258116009402a8b71002e00545c7883113a60014590899908d217ec9da8b350eaa037c8da8af281bf3f6c08c9130812f127c094809680ab005c10380fb093e01540fa8129011620c44e98c69000a2c5415380df0e822eac8da8b28840f005400b80fb0d06015410781f5004a1f8404593b50eaa11a441889d313b227444cc8c6913823104ade90e310a6130c1e988ef006a149c29a90a30fe21a6c3c987a30f420acc06181b9148a24a424784990d8220dc0a8809d002654841038423287903ee02a81f5004a1f8404580fb144a5a2c00a80170fc250cc4188ddb21c2274c2988c6921c623bca2640fb802a005c3f09433276a20c44e98999000a56f445880fb1659015600a81f5025200943f0808b093e098c3418055091e02a418d800d097a547400987370e7e2f141278dc480ab005c00a86831062274c63490e30fc2008c02a8a25162a0a9c181951d01be1d045d58ddb10a62ca447785270525015600b80150d0620c44e98c6921c626643f080230eaa11a48eb821910a623bc2938531001e438456e879300aa0c0c149ca450f22126421095aa84c7005400b883113a631a487189990fc250cca2688eb2b7a0f4c47780350a6a43845f5968a83eb07d427185db002a127c0948b550952144a0b4ca332379042e198979d24460d04102810b02d25472114c01516de1f845c0941f088632bc6ce898b05261574177815f13b507d600b801503ea127c012883113a231044e989ad126232dc4cc812901162d141428b55191608a4389826316665d7c7418075124a025c00a801716662c7ca7a834484c71a0c0b54097854e025a114c01516de1f845c0941f08fe32ba0fac015093e00945b7883113a626643f0812901162bc4a498c93054e2e0406f8741002a2bc45b7842b02323f6a0e7d1b5162103ee8da8b1881331d2c7094025802a005c0128a3d16e22e245c7808b093e20c44e9899918d200144588de116422e0c0e791190e822bcc42982291bb5009604c8015002e2e1c0458025165e0f2c094849f1062274c634800510a6513458d8741054e037e1988f98813303ec012809903ea01060208129093e0a9c3e080de83eb50f488c801708323ba2095c49f02520b3432f40998116009407d820f00b604a424f82a70f82026406fc3110701026600a82df01be07d2020d1190dd61644b778129093e0a9c3e0846502c2010202dc015002e2ccc51c8b1f29ea0ba41db88991c1e427c64a812b090e0de4224828f0ac224a4162805700b6098c82b809887031bac8d286cf08ca1a14519851681f7005400b8025011603ec5b78b6b16520e046ee8baa870300545b784190e822b9c24f81cf06ee2c5207dc015004a022c07d8b8715da2cbc41881c513a626646348cb7086503ee01280fa86470a14188c4a9093e147207dc08b01f60e1c10cc0171062376c4e9899918d2475c78a8de110a608a456f40fb802a127c0458af1281603ec21583230233208424d86390aa503ee00a8b330116046424f8741039e00543a0883113a62664599811928160bec07d8218839f1ed4198848b235e02940e7814884330054a05883113a626645a2866f166632dc51c855517021a643a6849b0b7e02d418882ed117103ee00a80fb09361a6433485550f6a15b439c40fb8dd21644b7782190b7e012c07d829901810096012808b02360e0441889d3000a46d458d4381802a046c5c34247802a510a012c08b004a2dac00a801715ce2dbc094849f1156159c59d883106ee274c58a8c69048e214c1da85e1159a063c83d85591012073a123c74100aa1062012c1290116127c12388ab0ace009425485d10ba60c5632e907b0cc213642c7818d097229f42df4247802a005c24f812901162e1c51895b715da20c40e289d3133231a465b88b11bc2003c5be80550e8239240e0c1d70df5015602a91af2a3a12f42234025802e127c2b3883113a626646348cb7004a07046f082471c92214c477800f0bc5091e3a084190f6a042a0e0c015093e159ca21417f8dd61d0420c87b524d1037e37585912dde0e0406f8246817b015c0e082bb1f4a0c5422782ed02fe23fc05e42bd91561ba42b38591208e4a9210cc6e92265075e09b81390629037e61580df0f8107260c6847482e703042df408b802a005c5858aff1612151c3aa8469106217ec4e989d913a2266463489ad1382310442983b502e604a40e4943d07c6022c58141c9802a005c584875510a6005400b91b515ea401c58483c3087a083c09c8755141a130c01a86690fe205ac0e48af882e72c2c2a38017002a2c245068aff15b611a43aa883113a631a4429813913b227044cc87e1098619a481484ed15f205cc0eb805b216a1e8415e41d788d204e441889d912ea27043aa88ef006a) (ReplayFast.packedGroup 6 0xc0c8c74001802e005441889d3000a59544cc8ced116213945be8cb718d244ec00083d31bbe3b2c0eb874103725b6c2ed8061031e5bec5cd95d9091e1a2405483fc8003005c41889d312aa19ac6348de113a2261462089d9134e32dc1a984830a4a0004499815d09820172016c017002a20c44e9899919da22c4002965518d237844e88c4113b227041078b7516f62dcc9da875508d253bc42981390df6130c01a85270cd2428c3f8879301862914494848f093220dc2108f550139008600a8017001e002c0128021005a20c44e9899918d233b404a8b0b166a00142a6845f164217ec09484fd054e13cc3dc84ad0212004a04ac0171062274462089d30fc2083c094849f011e2bdc00288b1161a2cb415384fd09e6003431084ad091e21c400983030a85023e00b883113a231044ec89a70a66274c4aa866b133231a405c89dd1192023c0ab841112de17b4130408f802e19ac3d7853306a601d41e7892d143a377a016c021001e00945bd8d1f002e00945808b2b079628a463480051aea378478a9137162e2dcc3a0875f0bf604a437d82a709fa03dc09387b909e60fc403584ad10521a7487440218016009404a8021093e00b45a3808f2871008604a800b05ba22ac00780251062274c0c08129093e023c068800500425542068c8310302571205ed4270726163c12792d719dd02e600b876110a609a434b4021854e13f43dc84f3001a495c25684810041027e455809e81330bec1808098816f16447648da10339027e110849325ad025600b800f08320094a0180951bb620c44e9899918d233b46078dcb11e2214a04ac00f004a28a45808b73106222c44e9408f8b36127c25483fb04c901e605282dd06c60e3c02d822f00ee06e44f885b7181d016e709874b23f64f02007c015002e00945bc866b171e2c2451c800b041e20c44ec89d1134e310429987af001e01e4599805b170e354c6228ccf1966057c11b809480b7005459987131062274c65b8999161228e43f0809f011e2d5496e849f0952141402d408f802e19ac41889d1188227644d387af0a663a0c047409f802a19ac51c82eb037e46cc05b830d181e1a6409a809e811f005c41889d9134e274c335808f0eb101e600a8017041e2de4335883113a231045c789d9134e14cc00787af00f2170405c8b871aa631140b28cb281730c44052c8ab09ee4bcc3204079802a005c1078b790cd620c44e88c41171e27644d38533001e274c51c8b5500f22e1c6a98cd5188a32cc0af80f880f300545aa849f220200b676493b70f71003e00a801716f22e3c41889d1188227644d387af13a628e4a388b81014232cc437815f0ed2251c43d80170f5e1b0c48789ad03e6023a005c01700f2034400580251062274c4cc8c69196e33b46f0802d15e6071400780a5166a070422f40a59062274c4cc8b7b15e607146478b891b9a1d040028b210252127c07d82a70242065a016c0250016034403c883113a626646348cb719da00b405284e5029e2bb2052c0171bc22dd45748469038a003c0e0402d802e009441889d318d237844cc8ced13ba23244e88c4113b2269c63b8005017200b405e80a515ba2b7c22683cb06f20d4a052c017002a166c4aa85330fc231a46f08005196e26640e28dcd187210cc3a0849b161a11341a984a502a224ac3dc82c7014a087420281ed085a04342dd40bd802e19ac3d785330fc2053c00b8c691bc22b8c56f8e83226e22fc360889b053500b65958ae9005a44da05cc0171062274c6348de1133233b445580ed017225540f787b9017a04840cb87411dc6376c09386fa83df061c31a83ea832f22ac3dc880f1022162c2ad40b981da22ac41889d3000a2c5c05c831081db20c44e9800501da2b7457180fb144d03b641889d301da053e4cc81c51872126c0cb40ed800a2c5c07d836c80f30054068800b004a496ca608b0100f22bd40768afb023303bc27a40ed802e2bd4585883113b2269c4e88c410f5e2b6c4e9899920ca283408c8af71d0622fc09383cf12de3b8c6ef84070bf60bec09480ed01ee43a40354119a7e62bd407dc8ab0252127c15391e123b212b48fd801280f3005400b800b16160094a608b01106227644d389d118821ebc54e8adb13a6266483289dd11922704506925b01a21c4c1c2807901f62bdca1e954d081a0de44b787b281f7166c90187b9017a3c5c2a440bd915602f203cc015070a002c0128b0115b62c2c41889d3133241944ee88c912aa31a4506925b15f603ec57b9553287a103403c86fa81f720c44e893f3188203ea07ec49f065d03ee6fc88ab245a158c3108407053903a600b85970b32127c36d91e10e323182068c00b004a034420c9403106244c44e98a0911622baa068c017083200945858b0116062b6c9368831279a32cc07e89d313a207c40f7899918d226b4620923d13f63b2c5fe8e330712258a05cc4f7254a184c3b682db017203448a387b8817b13dc97980b98b22200427b4055a45a00dc2b192a52f3a1db416d82e48017005400b802516f219ac5c7940b15e22c2451c88310856274c4ec89d113ba266465b8c77134e31044c288c9187214cc3d780fb00162e1c05c8d5319a631146678cb308fa057c18c80951181002e00b80150e262de4578940b187214dc33587af0a661d0458487e100aa2c7c0058b33017a3a0c5aa92dd093e)) (q (ReplayFast.packedGroup 6 0x11c423b801f81ca4aea007c43d000202ec0f281a302ca087c00781e7003e020c10883d1116226f44f9802b0402238c6ce84550fd204a424f862504621b0449480c31926265c4d583e2805722ac00081e5043e068c0b28211116227cc4d1808307a20a5424f810b0056031408d822b038a433c77b8997133a0ed44d589eb1c9623bc29581f10472374a015c8ab03ca05941e0802b1dee18840e291e1012208aa085c211035e159464c832f03d5007e000800f0176007c139816b021505fe620898508aa131a0b5c6830252127c15383a1049e004a085c0010176003c00f827304b603a6094849f07421a0c0b5979d0216113491183412482081200fc0e9003d00ae0f281650782342401584e881d300040f281a302ca066c06283c101d23bdc0e2811b045503a63da8683034605943a0817f0e7208ac11c8a3b005624dc4a28e2c803f22ac389800103ce07940d181af003e03a4062819b893e0272074c16507a219ac10f82e9000a0f046d389a313e63bdc4f489e32bf214cc0df899b043a251407486950b2e16640f584a10dae24844028268803f00040d781e7000205940d1875f0ec219ac0f2849f013a03141748005134627ccafc8533033608ac0e28a3b0056336449b829d003e08642e486bc833700040d1816503ca127c04e80c5000a268c4f985330cd657e41e082e90ebe1d843a082dd0c8207ac70684bf0f261af424594270b1e12e400f86390621007e0b281e5018a0f04174821f0df63b640968937128a08646dc82710b2e16640cd8415003d003e21e8001017607940d18165043e003c041821107a222c44de89f3062a080413988e31b3a262c3f490a30c42155c0af828d0f3e381436081eb1252422c06184a5038a0f4c77b4315812a22ac24f84a9050a099418a84f4801f0004007832304e5003e455859b093e12a4007866109e65c9c2e943ab8f2607d21d1c9631931093e12783a3091e17aa043c2fb2e060c04a064017802e0eaa00ac015010d0c2e00b830a82b7005c0ad43b1802e0ec2164c01505910aae00a82aa8277005409d445b802a595207fc01501fd029e00a80a68157005405540f5802e03d204dc0170135115600b8c8a853f005c14f444f802e2602226c0151789112e00b8dda8187005c06140a1802a0282224c0171889110e00a878c8867005c3d7442d802e28ba215c0152559108600a844a880b00549284403802a354a200c0171d050ff600b975e87f7005ca5043f1802e4ada1f5c01722350f1e00a934e8787005ca5f43bf802a55621dbc0171bbd0eb600a92388727005489d4391802a55721c4c0150e3d0e1e00a8720870300542014345802a155218cc0150f010c4600b90ae861b005cb344303802e56b2172c015214d0b3600a925a858f0054a4942c5802e490a15ec01526d90aee00a9460856b005c4b742b3802a4c02149c0172b490a0e00a947084e700541394271802e09c213ec01508b509be00a943284db005c6594269802e4a62131c0172899098600a94f484930054a4a4237802a4f4a118c0171f51089e00b90e2844b005c5d5421d802e209210cc01711cd081e00b893283f3005c74d41f7802e21b20fac01710dd07ce00a823083e3005c39141ef802e0e420e5c0151701070600b88748303005c4384165802a07da0aec0151665055e00a8b0882a3005456b414f802a2e1a09ac01516f1049e00a8b8e823300545a2410d802a2d52084c015080103ee00a8b6e81f300543c340f7802e2142068c0170e35014600b8852806b00545784031802a2c7a016c017193250144f982911f69003e2cd802d09fa108424b800e8003062c00a801700022dbc57f802516ce00c45b5883113a6001458a8c6921c6277446489d1188232dc5128b712b62000c4368b690c4200d459480511e2a17ec3ad812901e61bec22384f3091e0a6c0eb8161044e06e434581f8806b005c00a8b6716d62dc4ad88b6f10622744620886d0c42000c5b48c45080e274c0028b150252127c0798447091e120412780348063062c00a8017004a00045b38aff16de2dc406880312822500c5b4841909a627ac4f189b118821c6c64c85090252127c13740319a3e0054389800100622d2c0688b2916de2dc43f0802516ce2bfc02b883081db03046fb4057802e31a422f8f150a72274462091a11d065d74369894b129e1d8c02b85fc8063005400b800116de0344a238b2916e200945b38aff0b8200c4a08940316d2106426989eb13c627b44d88c4111921c6cbae8c9906f2157443d4031802a005c0008b6f01a2511c5948b71004a2d9c076895b13e65d741bc80170b36170424f84a9006213cc27e94e481db00540008aff16de001408c8b14817b22ac05e40d18002009457f8095002a005c24f88ab16de2dc441889d313b200144d38b15013a5044a0c832f1965027609484fd005a11540064095893e22ac13284a90cc2197483d91e1031a162c67584df152216fa016c02109fa4b5c8df83ad04920c0c035848f03420032010c4a30ed603da007c499059d00060c580008017005c4f24001802a0094005820f001e008492d883113a62664676802d012a2e24047800129dd025600b866b1062274c6348de113321d5423481cb10a5000600a802d1062274c4cc8ced11620014b2a84e516fa04a424f800109520176230831b049e10742478481006b) (ReplayFast.packedGroup 6 0x1cc1a188ab05ba11dc0f381e502ca1ee40158005018a106c03c876b017900ae25f88ab13463344094849f03da0e84015403d83ca01cc0f08347042a22ac1a5822b05ba3b24381803d093e18f201ec073068622ac16e8477008100ee01b81e500e600f4121822b007604a424f810a807700dc0f28073007a090c115803903ce02ec10f8165034600ec0f580550422159445889a280ab00dc0d7803903ce01cc0f2803d048608ac01d81eb097e068c0b282150176046c002806f134618843128623093e03cc3ac90d9091e064c0b9403d80e60d0c02a803d00b63c5c455818f25fa124c08181050026032c2c5943f0f12522202dc1dd00ab063c01e88ab007200dc0f380bb03ca05940398343034602640628005134627cc02a81eb1e2e04842b28103020a065c0658ee280ab22ac2b1922d00aa101c3108019038100de01b803900b654e201bc073006e3d6c02d803915f600ec9f9403780b600e457d803703ba4fca01bc8ab006e188424f907a806f016c57f8b0b02ae00e457d85db15f200dc02a85fb2a8e451202ac8ab00a9016e01c8073069e0b2c1a4803d159e2b64039834f05960d2401e8ac911560b741a1805b0166023424887a500f20b244d189f319f6466c56384070702190203cc41b119d016e039834f05960d2401e88ab159a19ac03c805b01fa540203cc34f140a05441a188ab05960b7423b82c911620c2c20d8ad10e821ee405e405b93e6540404981f6807b22ac16e90970442063cbce858b287e199c8f59426807301cc01c81e5012a090c10a822b068e00f40f0403980e60d0c09d803907ea016c18a80790279016e0398343027622ac01c83f505ba11dc02d86f7011a01e4026963b17fe1d2c009806b0b1606845eb40798b22190404f853b0d56067202dc073027622ac1f4834300720d3c0a88acf07ea2b34043866b06fa0b241e089a3014a2b1c02d849109ce562a02dc073068604ec01c804d07ea021c16489a306fa0d3c5678acd02a222ac16e84770f72016c25d807719a207b403c822d133a27c44f58ff70e75029616e88ab014a3b24320926f016e1f7c157854b070104ee13a8349027500e601c830682eb0b2c1c783488223027c709874b0602031c10b81a10889027e26584cf2f3a2862039c18b00e502762ef815080e7044404e809f00e60a2c2d7809e80e73a64094849f00e616e47f1975101960caa088c09d013e11cc901811081ef176c08c40d198d226b407b80d10bf6141a09bc3cb13a627644e88c69196e269c620822508be0f5c20085390df604dc18782eb05da14b206bd021002612f40c280d702e9015e02b89d2816722ac37b82dd08ee02ca0adc8ab0dea16443b380b30a7e061c25e82db254a198a060c9d313b2274400289a718822c5c56e829f1631027604f81dd013a03040b280bb035e07ac13b819b01ca056c0f38211010600643398051036a27a20cdc165042a079410f849f02520314174840d1faa22da060c09f03ba03045a380e52871030604f80c103ba039424f81290516058e712975082b7127c09482a70cfa1d9c3dc848b0bd5030604e809f03ba1a3c3f080c110625714123815b0e26274c0028b0d162e015c588410b80e60ebcba840c1813a127c04f812902c5027624f809f03ba04a404a88ab013a042c062816503ca02ec0d781eb03ce001425f89a31b0a08443b383a101820774145410b813e02540ee810b048d05b62ed810c813b127c04e816d0389042e04a809f03ba042c0e295c503ba20c44e980051642066c0ad41c583ba3c5c45581c5093e04a4153801305aa07242b4841b05f622ac3c481f10b1e12dc15494d90b7907c696b806b04820f520e2c49f0252162c2568bd706361e2424a8254833722ac24f81dd02521d9c1d0828b018341ec5dd85b9097a2f8c060410b812a127c04f8129021505b616e808d11564b5c19b8789031a156423a410b8dee0774145810b17764cf40398bd90479056e4e989d9000a269c58b8b0f1622578467d8b18821722ac14596b1044102ce3b38196814f0bec2cd8e271c4a19fc15181bb0165010e8cd8c99008635fa04fc18b001d025e24f83c88083483c015400f800202ec007804104e607cc24f800102ca079410a820103461d541e882771dee06fc23689e3188227b446489eb1382150448f809f018a26c40ad821103720fc4115806109ca092c4f4893b1336087c05381e117821b6c1fc849d012e07aa053c2fb00f60da420f810b2476004c26b8316813f0ff42068927131608fa020c001043e05940d181e50176003c10a82770fc2027c062804104560fac07f808280830004007821f02ca068c0f280bb042a09dc3f0809f018a010400080bb001e087c0b281a303ca085413b87e1013e029c08dc0ff018903b634480ec82170bec21780d7030a4a9c330816d075903fe094849f0215029e00081af02ca09dc10a81e50346087c0418211003203fc1e88ef711622fec05381bf12b6268c4f983390745042e15384fd074207f2072c59b093e12a41328fb9063613e403b409f85d20014206895b13e60a7489c81f5117a0de42b0828f038a071c44d40998836063c24983652cdd021e04c841b010e135450c401f813e127c09482a705ba0c5420d836308e20244303801f045d024617d82a703fe07ec009961901520582015c2dd06c65e74b99822f067e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c093801102ae00240a8834f1062100c136801f0002049c4e88c41080607d4203815f13b2269c09a804f002e00f200fc007003e00440c58248807b049c1c289d1188227644d3814f026a10f401e401f8316001c0ab800902a20d3c008883113a23104201812704da007c021c5df0219007e0fa84070c42286400e9709003e178408c401f813e1742004c18b003e0e140088007029e055c00482cb1062274462089d9134e000409a843d0806049c13681f502be46240868455007b010c01e401f8022001c00482e104910026003838f021a007c004403d807a072a00bc55f072100260038011029e055c0008175021a005c0c58403024e002407d837b026a011c4d189f30632171c0fb40478cd600444cc820706121a5c046826e802f001c0188017071e043400fc24d01ed005e003838f021a0dec0c78017112e35749e082d7003d005e09a80fb0cd6055c1748011029e100c0938009002e363c2e389a319a9002607d81350b8a170c66a8dc303ed001e02e850d00ba012458082cb069e2b3c1c7805b00ba012458082cb069e2b3c1a1800900222d9c003841b05f60e3c21e8129093e01dc094849f054e0e143aa8b4d14522dcca7088b1137a27cc3f4845500a60c0c11886251181001e004805d16ce1d540248b01069e2b3c165838f169a063c1a6843d162e0e2417480052a4626f44f989e913c6176c22a900700aa266c49d894506da1b0403a86c30da63a94080892912fe24944b880d3016a0c4c0e381bf01861fc43f480470f2e0164134825d08a6028c716800710d605fa02ec05d01222bec0c5801100ca0b32048c05d009213741fa813d013e099202ec04900ba0b2c20d83430252127c046809106510236094849f00ef48ec020405d831601241a7834d0596002403b8b2101ba28f456c8005134613745ab85db00ba575c33587551b4e27a44f5899b043a070c64785c50b2e16640df812f19a101de0c58049069a0b2c004801100061e6c03b8093012a026431286230b8e02944d189f30d7e1ae47898297011902961658005059209348c540998f3607dc4f980050586462a04ac2cb002206445888b4f031e093400289f303ee1884094849f01e6197c1d084810b25024e3cd9565072600144d189f303ee5ae402a84550b8e1afc35c808d833e298a03bc2cb0952099404f807701e500f633e89d11882101c1c2843d05f600f4460844f0e820232027c2fb009e4a94251814108b902361d295750026120408e95a280bb2d1c0be8ad8809301740248001007204a424f9033051501e62ed8b4680e70bec2cd8cf680bb01241408000809f12a4239805c80930004024804f15f60196094849f20664fca027c00100920024580818b1616000c581867d0022409c136883113b2270457a8449082610542e0847310f6154490b87412aea123ca1640498012012441889d3000a2c5c21e818b009d016e1b6824d0719013e41889d313b227446348cb7000a27044d38c41044e28445888b2108aa1e6c224826d0c4a230411882970d761afc41084bf0a4604c2024c43d009e20c40008011095211cc0c589d3000a2c84060867d105a0124063404f895211cc7dc804f159e17840888b3c809f12a4239818b00020024008883113a6001459080030892078c203867d14320126247831b059e4a940d08dc52a4e280a020c2a70742004a01ec385050e083446083aa807304a424f8162803f4d6c3a8400980222c1400482cb0002007c56996db0bc2166c1448b40803f0044b91801116ea2c1400482cb1062274462089d9134e00e41c28aed000210f414f8b7d031e462420d833516a20f7c96b85db222a184c1588b41177603c479d89908013062c0088b89160a01041a78ad3031e00f40ba8b510bb62d0408080b50312060c02483430012106c02786211d6a4b5c8bc801e809f010420d8011160a0d3c569803d02ea2d442ed8b41093e085c094818316d6014c02789f280a7127c094829301ea07dc1d080ed0f265984009404f802228c458288b116fa0e8402780d6801300445c48b4116ea2dac3358b0508b60e1c1748005134627ccafc8a9d00aa1b0c4b48053001206fc189893d133a1a5c856869880a7127c094820f16ea1d6453184bb00a626441d0843f00d5015631284150539010600880010082063c02d80550b360b0c0a38b8880b701045a885db02fa2d0202ac011000201041bd818f160a166c11188a900d2019416b883116364b5c23789d1080e3104181911507b9010656985e105862d0201ec24d16820e3c4c4403b8316049a01ccb1b06ee2bb2015d74f1cc5007e29095a2802301cc00f86b700560aac00881e5042a10dc12183470f261ed43de87c10456092c0f0808301764bc4217925501890046039802b0556007c1a1834900220cf47ad8089031620a417f82fb0dd6080c88c82b703320d8457a8baf2cea1e4c92a94750e82308c20c402b803e01cc26282a5005600deae184fb03c900ae039801f098a22ac1a1818f25fa037c2498f17020a040c06587c1002601ac2c582db149a199c8f5966c803f062c0398343006e079401d81e106960d1c115821505ba22ac00f80b3011a1bdc1cb88ab0f120e040c6979d020e11e200fc03703ca01cc01d81e1068e0854455834b045600e40f381af017605940d1803d03d600ac2b289a3003e00141be402b8346) (ReplayFast.packedGroup 6 0x62c58580091e661e4c28d954c8003001c1a4800b000220c44e88c410076002428d800702ba00240088031058e2714707400b8252002400383490002146c0c5801d0796004441883b713a6329465b80050016032458d8b210eb61d743a2826729e62f3437d82e70a4500760038349000200242d7883113a60014586801f064d005e28d8009831600240f28007042a00cc1a381e1048608ac05d8011040206bc3cd827302ca07cc01282c303ce07ac00b801d13ea27cc4d28c6919f6117c10885fb03a6008a019c0090176004410081af0f3609cc00381f3004a079c00b801d006627ca00ec011003a07da019c007042a07940b2801118d232dc112845f0e820e7c2fd867d0066075c09483a5008206e415394370a024082019c16500220804003821503ca31a4112875b08be0afc10f86fa804b002405d8011040206bc3cd8273000e085401289f31c1e0a82012c007042a07940b2801118d2001411280c500e60e7a00ec621093e0bf4ad080f2801300245bd800706c200445c48a3d166a2c2c09383cb076e36b44ee88c913a631a411382250eb60074a468005164227644d38cb7000201cc5ab80250a460a6c0eb82ed05820ae40a94025800e2cd45858011171236b41b08a3d024e0f2c1db89d318d2089c2138224803b32440aa813309490056219887a801300440038009055604d40a78403000220c4224801513b2098431089a705f60074094849f05fa09f418d84f30cfa5d1c1d08041091e045c01991f302920aec4d0401d80e6384c25d8390801300440038009059a007409d8f5b15f60b0c9f9401d802200241668b051602000c581800715ee11242068af500370bec0948cf68013001c1a48009003a006c1e580371062274c4ec89d113ba31a465b89a718822324113845f044a032429c80250a2a4842012c3cb06f20ff43cd80250df60b0414d4037800e0d24000868f00222dd45188b51106204dc02b401b800e00241a4800105fa006a00ec009000e0d2400082c31062274c6528c69196e006c1e5845f019217ec1338407003a0a2a012c6fb0a46208417586bb0866298a00ec0ad0045006e00383268013001c1a48001002207cc2cd92030012006c00e814310624cf44e9806918d25d2c01240098b36480c0038349000200440f982c3028620c499e89d313a201a46348c412e960024012c1672db217ec310845f1ff609b200ec00721a20e740a58a911b9206ea00dc001000e00447dd8621003a006c2018014803b3eec6e7857101b6147c9e48ceb003a009200dc0010022001c86885fb04da0edc7fd83cb204d002600880071f76373c310857107f60bec196400780121604004801b000e00e4023803d006e013c115403d808e001c01c80110012063c01e806504b500f61ca803c808f001c01c80110012006c0238037045646d407480390022001c10080090036011c01b822b236a031405d816503ca00144f9900703ce068c3aa809703d60ec402a86c112520f0421e821111c62e7c06181f8808f004400d80090686001c073818f008e017412d4047800e0594008820103461d5401c81e70176002400d81e5087a083c8da809706b203140f58941000a0ec44f9900700aa1b0201cc0070176006c004834303ca05942cd83cd24065e74087801310520bec063820b018a136419f80050ba227cc1e1400983160022015c18b04e5009600881b11f65006e0c5801a8047048cba8401b8012003c28d801a803f11cc24f801f1c4a00aa00dc011000e096c3238395009e063c01e4009800e0044139800903ce005c01c81e105fa14ba00bc0bb002208040d7879b04e607940b2825b018a083c161800503d6268c4f984bf19f20154803845500350026003801104e60a042cd8007002209cc05d8201035e1e6c0f2816504b60314161800513e607dc0fa838f06c618842038e1314e2135425789c30b75001e0c58007002200240ab8017068609641658047048d005e0088009002e0924003851b0049005e0048007004a191c1ca82468013004400380090046005c5858b5704b201e200bc0230012005c57d804927e60fd40038343093e085c2538053895a161c999404995f64fcc04b8006802f008c0048011000e096416591b5002e063c01e804900a603a42ed801104de2cec5878965167e001417489e30cda27cc10c85c31b39014e0088007236a01240e78b37169600143aa9523137a27a44cd80e9169e4fd43cb90fa80932d442ed8b408047016c004802315f601649f940238012008c5ab805900f1008e00880490046001c004806500a65542032c365031e0176641836b066a0ca496b82090946576409180a88093012402dc0090516016600380538b5e0092027c6e50cf6080c1ca83a7172a3e1c8d88467146646a494184bd059d01260048007004a08d437283f3093e0514ba8403d8dca19ec00891b504063ccc1d38b9525e23e1cb3a84892a3a004c2218237128500260088007007a0d0c02382cb07ea2c2c8c4800908422bd2023c0070c8e0e3c10183cd0b36480cbce810f002629c41d4882905a2136495c8e132576250c32a8470807b001c0128009003f12a4008849f0732398a004c64700120ee200bc34f29fe0642004c6e306cd001e0c5801f000e00440a78157001205441a7883113a231040008403024e09b40fa815f002e043422a803c802f)) (q (ReplayFast.packedGroup 6 0x1a430981590479023612b80008067000404695ef26260fbc031800706860b0c019408d8002001c031805505e60d0c21d8f53246a01a43098159035201341de843880ab1c5c00040338002537421d84db096e4a2c019404580020bcc375805504064d449a396ff243e05bc81880452509022e071800080f3000417984b4806b00d41ab815080c7018c00380790c2e022600080cd146e2a0413f8129265d01e60318007068601e424f8080810b06cc59a407b800210ec179821b00f50206000843b05e6086c145807b80e605e40ac800903f60b641174079800210ec179821b24065b5c004832102120b6411781fb0b4901de00080070c2e28dc540842b010901b6205800080c7002c003834300a25404029c001093e04a400885b50b7212c4a11405180c60002013caf306ae2b62007c473095222ac24f826523c2246467585b4800f062c003800f004e0464028805302d900f6000835d04064d1c0cc83e1009a07a407040278002003c02886e3000e00f40a7812705e601b40e5883113a231044c5802704c10146003803d001e053c41889d3135a049c4e88c4113320194114403d80a2001c08c8001000e04a424f803c80e75b5c0004053add20002014c6df00b21b1c6138028800f014c0038071800204a4145849f1bdd01be000859b0f6a1a0c1e696d724063b8c0d684d92a1a047a032c12900c9014e00785af00a501b600086e30cf60194091820903b249dc777838280cf5b6c3aa839a80bb00041ae86f1017e52ec038842b063d014e000805100a6003c094883113a631a416285fb1bde0194003805c80cb1bbc000402780020d6c0138db080a700040298051001e16bc09486ef01f101762da849b0de5016e2fd844a80a7000402d800f0b5e1064029835b000e14f422585fb0021016e000800f0d0604a409f977280a70004007837105e60114253805b00a60004371949f2eb21aba029c001001e0dc417984a70832112c2fd805280b70cc40074059800219ecb0e4057822a0492028c051001e013e02a804f00960f942c886e9093e04ac00884bd1a8d0156000820306ba03aa027c0010b5e0bcc37482df009d014600788ab05a6037a027c0cd06be0a6450f400f8316003a024c83118d6098a023c001037a077c1b994dd01561aca01ecdef0bc2054201dc4730cfa004a01cc00105e60d6c7a9896d000212dc034867d0ee200cc4658158801f001c007803780020bf4218403380025b9c35981df036100c6018800111560d6c033818d03425e342ac979c806300043bd80310096056c37a827b11561e244b6853f0226128c25982d500da153c2b587de806300041ad86f505e60204294402580020d6c00ec2f302520072011c4d105c500767a9896d0946143a009ce290001003e00780130062049c0ae883113a2310484f8e0f0c420a0c0008129093e03cc24787148027004c5b8800f1062274c4cc8b21166a10a42fd80070039007e0008def002216440ac868b288a059c6f387f9057900760008b7b0cd62d5c2ef8ad9019a16fc0db94b68027003c0098b6716522c5451294e5089220c421489d313a2277400e8c691882232490c919b1c46005e29c88cc8027003c0098a29162e2cac418842913a60074634907724321d7c37d40138002003c41889d1188219ac4ec89a708662a744e9899918d202e467689dd1192001c0098129002e01541a983c5076e17ec6f78545003b103415a4017964a0eec2068379034d004e000800f10622744620866b13b2269c4e9899918d202e4676800716222c34200835302520f3c1db85fb1bde522a007c001000e003c0868129093e37bc04e401182f20002007c001000e003c094849f1bde0e6a007c01f001e2dec0008a2906b60bcc41889d3133231a4178907716e600745ba84690eaa01441da88ef1ca614d4ac7400f802220c44e9899919da19ac00082f31062274c1ad82f11706266463480b9003a2e2423487551b96003a008c007000220c44e9899919da25544e88c41002210642728129093e37bc01196db00021064094849f07420d6c00b978d05aa120400984bd01e5008e203979d03021884281401f80020d6c179845b1062274c4cc82f116320076000827b06b60bcc7a98ee30252127c1d0979d2f1a12042a784c9093651941924017800209ec455835b08ee1d0420c87b91029004641889d3133219ac63480b90896003e4778050801722ac000859b2dae480c005979d084618c448c93390162184c0ea93ec8017000413d835b0b365b5cafb978d00d24a2c05882ad0e95002600081db03a24a9424640078b36170424f96d50952480c22c4005860a00060088007001200040b281e5042a08040058343048608ac002818b1e1a02ec2038279001e068c094846d13c6310424f81f50742238a002c001018a062c00081e502ca00144f980070016090c1158009042a0d1c0f081990d6e092c00880af017601bc70786210f26238c0b480f2801700040d2800b10d20044000800f002e096a007c001001219ec3728ccd0f26003c28d80c4801f001c000821503ca09ac0b2400b90d2003a000c0090022001c000800b1eb6022403d81992b89002e00080090316022c41889d113ba3104464800b15b6005c000818b16160044582800715ee055c220954d287a21ac9d2400b8002062c41889d11882002404580070002) (ReplayFast.packedGroup 6 0x2c29e809f00fa037c001849f0022108cbce84170f7e135c2788576802301fc0058085016e46a494181710045003e0368003003a022c0224003831600440a68001017603140078215081a000c0f38011035e005470789f513e626946348931006e0004004801307761a3c3f087130cfa1d9c9e581eb19f2208463c92191f6e07bc0968016802b000405d80030022006433e8767279601c2007c0010006079c008807f00a200c429781e08007004400780030002003c10a80c5006e00ec008c0090002004c008801503ce0e140198215035e068c33580bb0112078400f822b004255e421683510422020c00c803f0c42326401689f502f6266c2618034807f0024000849f0032020c1088129035e19ac06884f31346504c2b2926b03d500b664c802d13ea24944d287a700e9007e000801503ce004402e81af034602ec07f849f042200640008009003a01ec0f58e0d0152268a00ac009000217040088033042a06bc0d1866b017612a423980ff003e084404180190822103c06889a313e6005464c401f800200240d784a908e603fc10880830032466c06889f28023000401f80110112012c0198215018a00dc094849f00820e842c88de700e63b8c0b3880b003d010e46488b2807f022401f403d801243cc90c4011800200cc10a80c5006e00f4094849f008242240084041851600fe24f8068807b018c05f80c9013a4cbc06385bb23fa035a01bc001001202ec041801924a900d600080090176084400c85ca8067003c24f88ab01be014c1d9402784720c32009c001043d00260008164800f01dc05e87890165000600380370001001e0008281000d00162cd80730065000e06680a68003062c00980030002053c0448151001205741aa883113a231044ec89c1024e009c0e5826f080a262c00282e4804f000c009808902a2001c02e97110085004e00180010012062c044815102ba0d5441889d11882049c20181f303ee188404480070252127c15390150b710016203809880030014001808902a200040214005800604d40028345039603ec0448151000e0e140c58127050600240ae8355106209b49e689d313b227444cc89ad134e310429980a10866466c0af876900ea121448f894712220a443a7809a8013001c00480408007004c01380070832000c0448041001a185c02d40278006004c0038129003a003471380b50946025a000c007050a0002009c00702d6000a006c12900262fa406c868502c20f9a002c007001a0082000c59b00ba14640008be90d0a05840794003831600f40038385007e1064a01805f0006009c024844b106204e44e989d913a2266463489ad1382310467680b90d2a372c252800509060ffc01a94e105260c0c1778411081e2ff40e68b7c806b2bcc5bd8b892b222e0a013c089006a009a02fc129007e500c20c803d0112019c30b805f093e0e6c034c4f908d5019e09480070112003c24f88ab00e60a2c8f081590022105c122841d01a500fe0448067078e00fc033806903e611cc0448007093e12a47318661054e49fa034c007007a0102033c007007a008602e8129004213f404b80b1042603b2020c0551ba6084c060403d831600f40448041007a001c00e80a5254a0202020c3c7007f177c1c94009800e017402080910012030a01ec18b0b3600fc04480e5007a500c033806900be000e5b58b6716e2000c5b44067810e001a02fc44b106217ec4e9805f0b6900fe044803f0fc2019c20c803d807a001a01fc18b007d00f62cd805d003a00f471380ef0d1203ac19d80e101a900fe20c8741041e0224003800d16ea2dacb1f803f00d228c40478b2e807f04a402e80550082036c05780ad007e03ac25180e308c647cc22384ab1e7d0036006800681e702ac952812902ed000622b800081e30e2c00040ed84660002075c4ff000103a6af7800081cf144400040e385f20002070cf29000100fe01f800081bf09ec00040dd837a000206dc935000103667a8800081af0dd400040d394ce0002067c2f7000103364be800081970f6400040c984360002061c333000103067298000817f0c7400040bd89b6000205bd78d000101f603e8000816b38e400040b3adce0002058d715000102be91a8000815b5b3c00040ab88120002002c005112102a61788000814b44d400040a3abb6000204fd47f000102766f7800081334d440004097a3f2000204ad1f70001024e7e6800081233d4c000408d9cb20002042cc5f000101fe1ad800080ef033c0004063819a0002030c2f30001017617a800080ab0f6c000404d87da0002020c36f000100761ae8000801b000417a860f09fa00749528123001a01042408912803b000427e801c807b00040e88060803b0944a07868b23f21dac27540078316007403b8001000e007402a8343007a077ca6e84512bde0acc03f80cf009a01f446a8108807b0004003801d00aa018c0349351268e0174b7f8d25007a0a2a034c085077e0d541e340338b364cf200ec0010066001c1a1801c80670004019800700d2012c0138063068600d403c853d28fe01f4a80800102460bcc7a9801102b2184c1f693ed099a3c7432b8659174d01e61e68078806b00d4b24835706fd01a60038343006601a478b86c5000101a606c8000806700040199351084a4bec1799373000e0d0c1e6843b011a3d4c91a82532506))) (q (q (ReplayFast.packedGroup 4 0x641cf8211000a08ac1608da3086a594c4df81e70c422694aab8e12800b0004008801503d6005c06280dd03c2007405280050bba079a00cc01b0021005e0048007000206bc05d879b00220184005821507761034707803713f2232406e81e1003208ac00e8093002d0066000800717e2085200bc0030cfa018400e80470196028a00ac2fd0023000c000802a8017062c0048003000e00040088211073e002c0f581af01761e6c00a81e71d1a005c4d180c5135a01540138dd2802b000c0008273001600540d8807f012a048c0734015800600040d7800b03d6004405d8273011a031400b801503cd005e00180010012001c009839f0422097c33984bf1d1a52bc42189a2802b03a402680048023000c000803904e5002e001800105fa09ca003c00300020802001c00300163a6436f805900d6001c09481a10b7a12bc008805707ee033a008c003001603fc014400b8316002a007c07d0c3d002e0058003001b04a4032851917d2003406c8685094606840b080ab00d5002e00080bb018a002c10a800f045602240f08003009e07ac00881e700ca00040048013034610341dd821101060a540179255249e00f44f589ed0f561894250823b0085004600081a30006002c0278215018a01bc2cd8083052a00f424d81948017003c044800300fe) (ReplayFast.packedGroup 2 0x1c00980050012000c00a8011052a068c03080bb11c601fc00b81e700a607ac1d880a9093e02244de89f30a7a422c4c587190356251c4db800f08f6142a00bc00500fe01e200ac00b00020842008c00b0012000c000839e80170194002c18b000600240038001035e02ec3cd801503d6002c10a8017018a)) (q (ReplayFast.packedGroup 1 0x4062800f0006002c0028001000e002400880f1045602ec47180251e820852007c01100120004001800b018a02ec471800f24aa0852007c00b0002) (ReplayFast.packedGroup 0 0xc58005001a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h64 h91 h106 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2895,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z3901,Z931,Z931⟩,Z1531,(R u112 (R u106 Z2356 106) 112)⟩,⟨⟨(R u71 Z310 71),(R Z3261 u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z3978,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1649 1),(R u121 Z2523 121)⟩,⟨⟨(R Z577 u108 108),Z3472,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1260 121),Z4057,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1848,Z2691⟩,⟨⟨Z768,Z3690,Z768,Z768⟩,⟨Z1421,Z4160,Z1421,Z1421⟩,(R Z2033 u48 48),Z2794⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨(R Z975 u52 52),(R Z3921 u45 45),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1564,Z2382⟩,⟨⟨(R u1 Z377 1),Z3305,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),(R Z3998 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1705,Z2571⟩,⟨⟨(R Z627 u69 69),Z3521,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1317 u122 122),Z4089,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1900 u69 69),Z2724⟩,⟨⟨(R u1 Z809 1),Z3784,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1462,(R u121 (R u106 Z2100 106) 121),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z3940,Z1032,Z1032⟩,Z1598,Z2422⟩,⟨⟨(R u106 Z451 106),Z3328,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1181,Z4016,Z1181,Z1181⟩,Z1760,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3581,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4109,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨Z856,Z3829,Z856,Z856⟩,Z1488,Z2170,Z2839⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3206 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1067 6),Z3960,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u91 Z516 91),Z3386,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1212,Z4036,Z1212,Z1212⟩,Z1798,Z2675⟩,⟨⟨(R u71 Z714 71),Z3619,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1405 91),(R Z4137 u45 45),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u7 Z1978 7),Z2771⟩,⟨⟨Z889,Z3868,Z889,Z889⟩,Z1511,(R u44 Z2243 44),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2902,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z939 91),Z3905,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1536,(R u106 Z2360 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u112 Z3293 112),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z3982,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨Z583,Z3495,Z583,Z583⟩,⟨Z1271,Z4061,Z1271,Z1271⟩,Z1852,Z2695⟩,⟨⟨Z777,Z3743,Z777,Z777⟩,⟨Z1430,Z4164,Z1430,Z1430⟩,Z2043,Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z990,Z3927,Z990,Z990⟩,Z1569,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z399 65),(R u112 Z3309 112),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4004,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1722,Z2583⟩,⟨⟨(R u6 Z635 6),Z3545,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),Z2730⟩,⟨⟨(R u65 Z826 65),Z3792,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1471,(R u121 Z2107 121),Z2819⟩⟩,⟨⟨⟨Z187,(R u57 Z3118 57),Z187,Z187⟩,⟨Z1039,Z3944,Z1039,Z1039⟩,(R Z1610 u64 64),Z2434⟩,⟨⟨Z459,Z3339,Z459,Z459⟩,⟨Z1189,Z4022,Z1189,Z1189⟩,Z1773,Z2627⟩,⟨⟨(R u70 Z676 70),Z3593,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,(R Z4123 u45 45),Z1388,Z1388⟩,(R u70 Z1949 70),Z2757⟩,⟨⟨Z866,Z3835,Z866,Z866⟩,Z1493,Z2181,Z2844⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),Z3966,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1627,Z2488⟩,⟨⟨Z538,Z3412,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4042,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1804 44),Z2679⟩,⟨⟨(R u71 Z723 71),Z3635,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1409 91),Z4148,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u71 Z1994 71),Z2781⟩,⟨⟨Z896,Z3876,Z896,Z896⟩,Z1516,Z2311,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z3911,Z952,Z952⟩,Z1544,Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3297,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨Z610,Z3505,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4080,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1881,Z2699⟩,⟨⟨Z786,Z3756,Z786,Z786⟩,Z1451,(R u112 Z2054 112),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z3931,Z1000,Z1000⟩,(R u91 Z1573 91),(R u112 Z2413 112)⟩,⟨⟨(R u65 Z412 65),Z3318,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1158,Z4008,Z1158,Z1158⟩,(R u106 Z1730 106),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3553,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1356 91),Z4099,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u6 Z1920 6),Z2738⟩,⟨⟨(R u65 Z834 65),Z3806,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),(R u106 Z2152 106),Z2824⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3179 u58 58) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1048,Z3948,Z1048,Z1048⟩,Z1614,(R u112 Z2469 112)⟩,⟨⟨Z468,Z3373,Z468,Z468⟩,⟨Z1194,Z4027,Z1194,Z1194⟩,Z1778,Z2636⟩,⟨⟨Z686,Z3608,Z686,Z686⟩,⟨Z1392,Z4128,Z1392,Z1392⟩,Z1958,Z2761⟩,⟨⟨Z873,Z3858,Z873,Z873⟩,Z1499,(R (R Z2217 u108 108) u123 123),Z2849⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3234 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z3970,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,(R u57 Z2497 57)⟩,⟨⟨Z555,Z3434,Z555,Z555⟩,⟨(R Z1237 u27 27),Z4046,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1828,Z2683⟩,⟨⟨(R u71 Z730 71),Z3645,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1413,Z4152,Z1413,Z1413⟩,(R u71 Z2002 71),Z2785⟩,⟨⟨Z905,Z3881,Z905,Z905⟩,Z1520,(R Z2323 u125 125),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z3915,Z963,Z963⟩,(R Z1559 u27 27),(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3301,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),Z3992,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1687,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z618,Z3512,Z618,Z618⟩,⟨Z1301,Z4085,Z1301,Z1301⟩,Z1889,Z2713⟩,⟨⟨(R u1 Z802 1),Z3776,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,(R u57 Z2080 57),Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z3935,Z1004,Z1004⟩,(R u91 Z1579 91),(R u112 Z2418 112)⟩,⟨⟨Z427,Z3323,Z427,Z427⟩,⟨Z1172,Z4012,Z1172,Z1172⟩,Z1742,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3564,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4104 u45 45),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u6 Z1925 6),(R Z2748 u125 125)⟩,⟨⟨Z845,Z3825,Z845,Z845⟩,Z1483,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2835⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3199,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z3954,Z1057,Z1057⟩,Z1619,(R u112 Z2476 112)⟩,⟨⟨Z507,Z3380,Z507,Z507⟩,⟨Z1202,Z4031,Z1202,Z1202⟩,Z1786,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3614,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1400 u27 27),(R Z4133 u45 45),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u7 Z1968 7),Z2766⟩,⟨⟨Z880,Z3862,Z880,Z880⟩,Z1506,(R Z2222 u123 123),Z2855⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3257,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z3974,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,(R u57 Z2505 57)⟩,⟨⟨Z565,Z3445,Z565,Z565⟩,⟨(R u121 Z1252 121),Z4051,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1838,Z2687⟩,⟨⟨Z742,Z3663,Z742,Z742⟩,⟨Z1417,Z4156,Z1417,Z1417⟩,Z2011,Z2790⟩,⟨⟨Z925,Z3886,Z925,Z925⟩,Z1526,(R Z2328 u125 125),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2896,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z933 91),Z3902,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1532,(R u112 Z2357 112)⟩,⟨⟨(R u71 Z311 71),(R (R Z3263 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z3979,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1650 1),(R u121 Z2525 121)⟩,⟨⟨(R Z578 u108 108),Z3488,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1261 121),Z4058,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1849 u108 108),Z2692⟩,⟨⟨Z771,Z3696,Z771,Z771⟩,⟨Z1427,Z4161,Z1427,Z1427⟩,Z2038,Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z976 u52 52),(R Z3922 u45 45),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u91 Z1565 91),Z2399⟩,⟨⟨(R u1 Z386 1),(R u112 Z3306 112),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4001,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1715 u42 42),Z2573⟩,⟨⟨(R Z628 u69 69),Z3522,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1318 u122 122),Z4090,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1901 u69 69),Z2725⟩,⟨⟨(R u1 Z811 1),Z3786,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1465,(R u121 Z2102 121),Z2815⟩⟩,⟨⟨⟨Z141,(R u57 Z3110 57),Z141,Z141⟩,⟨Z1034,Z3941,Z1034,Z1034⟩,Z1601,Z2424⟩,⟨⟨Z453,Z3331,Z453,Z453⟩,⟨Z1184,Z4018,Z1184,Z1184⟩,Z1763,Z2623⟩,⟨⟨(R u70 Z670 70),Z3582,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4110,Z1375,Z1375⟩,(R u70 Z1944 70),Z2754⟩,⟨⟨Z858,Z3830,Z858,Z858⟩,Z1490,(R u44 Z2171 44),Z2840⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3207 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),(R Z3961 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1624,(R u112 Z2485 112)⟩,⟨⟨(R u91 Z519 91),Z3388,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1213,Z4038,Z1213,Z1213⟩,Z1799,Z2676⟩,⟨⟨(R u71 Z717 71),Z3620,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1406 91),(R Z4138 u45 45),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u71 Z1988 71),Z2776⟩,⟨⟨Z892,Z3873,Z892,Z892⟩,Z1512,(R (R u44 (R Z2249 u42 42) 44) u48 48),Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z942 91),Z3906,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1537,(R u106 Z2361 106)⟩,⟨⟨Z315,Z3294,Z315,Z315⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3498,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1280,Z4062,Z1280,Z1280⟩,(R (R Z1874 u5 5) u45 45),Z2696⟩,⟨⟨(R u112 Z778 112),Z3746,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1439,Z4165,Z1439,Z1439⟩,(R u112 Z2045 112),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,Z3928,Z992,Z992⟩,Z1570,(R u112 Z2410 112)⟩,⟨⟨(R u65 Z402 65),(R u112 Z3310 112),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z4005,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u106 Z1724 106),Z2586⟩,⟨⟨(R u6 Z638 6),Z3546,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1351 91),Z4096,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u6 Z1914 6),Z2732⟩,⟨⟨(R u65 Z828 65),Z3801,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),(R u121 Z2109 121),Z2820⟩⟩,⟨⟨⟨Z188,(R u57 Z3123 57),Z188,Z188⟩,⟨Z1041,Z3945,Z1041,Z1041⟩,(R Z1611 u64 64),(R u112 Z2463 112)⟩,⟨⟨(R u106 Z460 106),Z3341,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1190,(R Z4023 u45 45),Z1190,Z1190⟩,Z1774,Z2630⟩,⟨⟨(R u70 Z677 70),Z3596,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z4125,Z1389,Z1389⟩,(R u70 Z1950 70),Z2758⟩,⟨⟨Z868,Z3837,Z868,Z868⟩,Z1494,(R Z2196 u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1076 6),Z3967,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,(R u57 Z2490 57)⟩,⟨⟨(R u44 Z540 44),Z3413,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1225 57),Z4043,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u44 Z1810 44),Z2680⟩,⟨⟨(R u71 Z726 71),Z3641,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1410 91),Z4149,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u71 Z1997 71),Z2782⟩,⟨⟨Z897,Z3877,Z897,Z897⟩,Z1517,Z2315,(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,Z3912,Z953,Z953⟩,Z1549,(R u112 (R u106 Z2366 106) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u112 Z3298 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),Z3989,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1681 65),Z2560⟩,⟨⟨Z612,Z3508,Z612,Z612⟩,⟨(R Z1294 u58 58),(R Z4081 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1883,Z2700⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,Z1452,Z2060,Z2806⟩⟩,⟨⟨⟨Z88,Z3096,Z88,Z88⟩,⟨Z1001,Z3932,Z1001,Z1001⟩,Z1575,(R u112 Z2414 112)⟩,⟨⟨Z417,Z3319,Z417,Z417⟩,⟨Z1163,Z4009,Z1163,Z1163⟩,Z1731,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3555,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1359 91),Z4100,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u6 Z1921 6),Z2742⟩,⟨⟨(R u65 Z835 65),Z3811,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),(R u106 Z2161 106),Z2829⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3180 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1051 u69 69),Z3951,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1615,(R u112 Z2470 112)⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,Z1780,Z2639⟩,⟨⟨(R u7 Z688 7),Z3610,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,Z4129,Z1393,Z1393⟩,(R u7 Z1962 7),Z2762⟩,⟨⟨Z875,Z3859,Z875,Z875⟩,Z1500,(R (R Z2219 u108 108) u123 123),Z2850⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3236 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z3971,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,(R u57 Z2499 57)⟩,⟨⟨Z556,Z3437,Z556,Z556⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4047,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1831,Z2684⟩,⟨⟨(R u71 Z732 71),Z3654,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1414,Z4153,Z1414,Z1414⟩,(R u71 Z2003 71),Z2786⟩,⟨⟨Z911,Z3882,Z911,Z911⟩,Z1522,(R Z2325 u125 125),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2923 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z3916,Z972,Z972⟩,(R u91 Z1561 91),(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z3302 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z3995,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z619,Z3515,Z619,Z619⟩,⟨Z1307,Z4086,Z1307,Z1307⟩,Z1890,Z2721⟩,⟨⟨(R u1 Z804 1),Z3778,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,(R u121 (R u106 Z2093 106) 121),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z3936,Z1013,Z1013⟩,Z1584,Z2419⟩,⟨⟨Z433,Z3324,Z433,Z433⟩,⟨Z1174,Z4013,Z1174,Z1174⟩,Z1746,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3566,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4106,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z847,Z3826,Z847,Z847⟩,Z1485,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3200,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),Z3955,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1620,(R u112 Z2477 112)⟩,⟨⟨(R u91 Z510 91),Z3382,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1204,Z4032,Z1204,Z1204⟩,Z1789,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3615,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1402 91),(R Z4134 u45 45),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u7 Z1971 7),Z2767⟩,⟨⟨Z882,Z3863,Z882,Z882⟩,Z1508,(R u44 Z2231 44),Z2856⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3258 u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z3975,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,(R u121 Z2516 121)⟩,⟨⟨Z567,Z3446,Z567,Z567⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4053,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1841,Z2688⟩,⟨⟨Z745,Z3668,Z745,Z745⟩,⟨Z1418,Z4157,Z1418,Z1418⟩,Z2014,Z2791⟩,⟨⟨(R u91 Z926 91),Z3896,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1528,Z2329,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2897,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z935 91),Z3903,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1533,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z312 71),Z3291,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z3980,Z1105,Z1105⟩,(R u1 Z1653 1),(R u121 Z2528 121)⟩,⟨⟨(R Z579 u108 108),Z3489,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1269,Z4059,Z1269,Z1269⟩,(R Z1850 u108 108),Z2693⟩,⟨⟨(R u112 Z772 112),Z3716,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1428,Z4162,Z1428,Z1428⟩,(R u112 Z2039 112),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z977 u52 52),Z3925,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u91 Z1566 91),Z2401⟩,⟨⟨Z391,(R u112 Z3307 112),Z391,Z391⟩,⟨(R u71 Z1148 71),Z4002,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1720,Z2579⟩,⟨⟨(R Z631 u69 69),Z3524,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1319 u122 122),Z4092,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1902 u69 69),Z2726⟩,⟨⟨(R u65 Z821 65),Z3787,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1466,(R u121 Z2104 121),Z2817⟩⟩,⟨⟨⟨Z161,(R u57 Z3112 57),Z161,Z161⟩,⟨Z1035,Z3942,Z1035,Z1035⟩,Z1608,Z2425⟩,⟨⟨(R u106 Z454 106),Z3333,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1186,Z4019,Z1186,Z1186⟩,Z1768,Z2624⟩,⟨⟨(R u70 Z673 70),Z3589,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4111,Z1386,Z1386⟩,(R u70 Z1946 70),Z2755⟩,⟨⟨Z860,Z3832,Z860,Z860⟩,Z1491,(R u44 Z2172 44),Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3209 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),(R Z3962 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1625,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z522,Z3390,Z522,Z522⟩,⟨Z1214,(R Z4039 u45 45),Z1214,Z1214⟩,Z1800,Z2677⟩,⟨⟨(R u71 Z720 71),Z3632,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1407 91),(R Z4139 u45 45),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u71 Z1991 71),Z2777⟩,⟨⟨Z894,Z3874,Z894,Z894⟩,Z1513,Z2304,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z3907,Z947,Z947⟩,Z1538,(R u106 Z2362 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3295,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1675 65),Z2537⟩,⟨⟨Z607,Z3500,Z607,Z607⟩,⟨(R Z1291 u58 58),Z4077,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1879,Z2697⟩,⟨⟨(R u112 Z781 112),Z3749,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1449,Z4166,Z1449,Z1449⟩,(R u112 Z2048 112),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z3929,Z998,Z998⟩,(R u91 Z1571 91),(R u112 Z2411 112)⟩,⟨⟨(R u65 Z405 65),Z3312,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4006,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1725,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3550,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1353 91),Z4097,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u6 Z1915 6),Z2733⟩,⟨⟨(R u65 Z830 65),Z3803,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),(R u106 Z2148 106),Z2821⟩⟩,⟨⟨⟨Z189,Z3158,Z189,Z189⟩,⟨Z1043,Z3946,Z1043,Z1043⟩,(R Z1612 u64 64),(R u112 Z2464 112)⟩,⟨⟨(R u106 Z463 106),Z3353,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1191,Z4025,Z1191,Z1191⟩,Z1775,Z2632⟩,⟨⟨(R u70 Z679 70),Z3602,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z4126,Z1390,Z1390⟩,(R u70 Z1951 70),Z2759⟩,⟨⟨Z870,Z3839,Z870,Z870⟩,Z1496,Z2209,Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3232 u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1077 6),Z3968,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1630,(R u57 Z2493 57)⟩,⟨⟨Z548,Z3415,Z548,Z548⟩,⟨(R u57 Z1226 57),Z4044,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1812,Z2681⟩,⟨⟨(R u71 Z727 71),Z3642,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1411 91),Z4150,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u71 Z1999 71),Z2783⟩,⟨⟨Z898,Z3879,Z898,Z898⟩,Z1518,Z2317,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z3913,Z956,Z956⟩,Z1550,(R u112 (R u106 Z2367 106) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3299,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1126 7),Z3990,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1682 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z613,Z3509,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4083,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,Z2704⟩,⟨⟨(R u1 Z795 1),Z3763,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1453,Z2064,Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z3933,Z1002,Z1002⟩,Z1576,(R u112 Z2415 112)⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨Z1168,Z4010,Z1168,Z1168⟩,(R u106 Z1733 106),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3560,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1360 91),Z4101,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u6 Z1923 6),Z2745⟩,⟨⟨(R u65 Z837 65),Z3817,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,(R (R (R u106 Z2164 106) u108 108) u122 122),Z2833⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3181 u58 58) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1053 u69 69),Z3952,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,(R u112 Z2471 112)⟩,⟨⟨(R u91 Z503 91),Z3376,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1198,Z4029,Z1198,Z1198⟩,Z1783,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3611,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1394,Z4130,Z1394,Z1394⟩,(R u7 Z1965 7),Z2764⟩,⟨⟨Z876,Z3860,Z876,Z876⟩,Z1502,(R (R Z2220 u108 108) u123 123),Z2853⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3237 u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z3972,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,(R u57 Z2502 57)⟩,⟨⟨Z561,Z3441,Z561,Z561⟩,⟨(R u121 Z1249 121),Z4049,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1832,Z2685⟩,⟨⟨Z735,Z3656,Z735,Z735⟩,⟨Z1415,Z4154,Z1415,Z1415⟩,(R u71 Z2004 71),Z2787⟩,⟨⟨(R Z919 u27 27),Z3883,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1523,(R Z2326 u125 125),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2925 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u52 52),Z3919,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1562,(R u106 Z2372 106)⟩,⟨⟨Z368,Z3303,Z368,Z368⟩,⟨(R u71 Z1139 71),Z3996,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1696,Z2568⟩,⟨⟨Z622,Z3517,Z622,Z622⟩,⟨Z1309,Z4087,Z1309,Z1309⟩,Z1892,Z2722⟩,⟨⟨(R u1 Z806 1),Z3780,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1459,(R u121 (R u106 Z2096 106) 121),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3103 u108 108) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z3937,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,Z2420⟩,⟨⟨(R Z443 u42 42),Z3325,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1176,Z4014,Z1176,Z1176⟩,Z1752,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3568,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4107,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨Z849,Z3827,Z849,Z849⟩,Z1486,(R (R u106 Z2168 106) u122 122),Z2837⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3204,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z3956,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1621,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u91 Z512 91),Z3384,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1207,Z4034,Z1207,Z1207⟩,Z1794,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3616,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1403 91),(R Z4135 u45 45),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u7 Z1973 7),Z2768⟩,⟨⟨Z884,Z3864,Z884,Z884⟩,Z1509,(R u44 Z2232 44),Z2857⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3259 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z3976,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),(R u121 Z2519 121)⟩,⟨⟨(R Z575 u108 108),Z3469,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4054 u45 45),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1846 u108 108),Z2689⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,⟨Z1419,Z4158,Z1419,Z1419⟩,Z2017,Z2792⟩,⟨⟨Z928,Z3897,Z928,Z928⟩,Z1529,(R (R (R Z2351 u42 42) u45 45) u48 48),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2901,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z3904,Z937,Z937⟩,Z1534,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z313 71),Z3292,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z3981,Z1110,Z1110⟩,(R u1 Z1655 1),(R u121 Z2529 121)⟩,⟨⟨Z580,Z3491,Z580,Z580⟩,⟨Z1270,Z4060,Z1270,Z1270⟩,(R Z1851 u108 108),Z2694⟩,⟨⟨(R u112 Z775 112),Z3730,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1429,Z4163,Z1429,Z1429⟩,(R u112 Z2042 112),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z986,Z3926,Z986,Z986⟩,(R u91 Z1567 91),(R (R Z2404 u45 45) u48 48)⟩,⟨⟨(R u65 Z396 65),Z3308,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4003,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u106 Z1721 106),Z2580⟩,⟨⟨Z633,Z3531,Z633,Z633⟩,⟨(R Z1320 u122 122),(R Z4093 u45 45),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1905,Z2729⟩,⟨⟨(R u65 Z824 65),Z3789,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,(R u121 Z2106 121),Z2818⟩⟩,⟨⟨⟨Z163,(R u57 Z3116 57),Z163,Z163⟩,⟨Z1037,Z3943,Z1037,Z1037⟩,(R Z1609 u64 64),Z2427⟩,⟨⟨(R u106 Z457 106),Z3335,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1187,Z4020,Z1187,Z1187⟩,Z1769,Z2626⟩,⟨⟨(R u70 Z674 70),Z3591,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,Z4112,Z1387,Z1387⟩,(R u70 Z1947 70),Z2756⟩,⟨⟨Z863,Z3833,Z863,Z863⟩,Z1492,(R u44 Z2175 44),Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3210 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),Z3965,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1626,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z527,Z3405,Z527,Z527⟩,⟨Z1216,Z4041,Z1216,Z1216⟩,(R u44 Z1801 44),Z2678⟩,⟨⟨(R u71 Z721 71),Z3633,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1408 91),Z4147,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u71 Z1993 71),Z2780⟩,⟨⟨Z895,Z3875,Z895,Z895⟩,Z1514,Z2306,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z3908,Z951,Z951⟩,Z1543,Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u112 Z3296 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),Z2541⟩,⟨⟨Z609,Z3501,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4078,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,Z2698⟩,⟨⟨(R u112 Z784 112),Z3754,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1450,Z4167,Z1450,Z1450⟩,(R u112 Z2051 112),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z3930,Z999,Z999⟩,(R u91 Z1572 91),(R u112 Z2412 112)⟩,⟨⟨(R u65 Z408 65),Z3317,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1156 71),Z4007,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u106 Z1727 106),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3551,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1354 91),Z4098,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u6 Z1918 6),Z2736⟩,⟨⟨(R u65 Z832 65),Z3805,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),(R u106 Z2150 106),Z2823⟩⟩,⟨⟨⟨Z190,Z3178,Z190,Z190⟩,⟨Z1045,Z3947,Z1045,Z1045⟩,(R Z1613 u64 64),(R u112 Z2465 112)⟩,⟨⟨(R u106 Z466 106),Z3372,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1193,Z4026,Z1193,Z1193⟩,Z1777,Z2633⟩,⟨⟨Z682,Z3606,Z682,Z682⟩,⟨Z1391,Z4127,Z1391,Z1391⟩,Z1952,Z2760⟩,⟨⟨Z872,Z3854,Z872,Z872⟩,Z1497,Z2214,Z2847⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3233 u59 59) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1079,Z3969,Z1079,Z1079⟩,Z1634,(R u57 Z2496 57)⟩,⟨⟨Z554,Z3417,Z554,Z554⟩,⟨(R u57 Z1235 57),Z4045,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1822 u52 52),Z2682⟩,⟨⟨(R u71 Z729 71),Z3644,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1412,Z4151,Z1412,Z1412⟩,(R u71 Z2000 71),Z2784⟩,⟨⟨Z902,Z3880,Z902,Z902⟩,Z1519,Z2320,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z3914,Z962,Z962⟩,(R Z1555 u27 27),(R u112 (R u106 Z2368 106) 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z3300 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z3991,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1685 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z616,Z3510,Z616,Z616⟩,⟨Z1298,Z4084,Z1298,Z1298⟩,Z1886,Z2707⟩,⟨⟨(R u1 Z798 1),Z3775,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1454,(R u57 Z2078 57),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z3934,Z1003,Z1003⟩,(R u91 Z1578 91),(R u112 Z2416 112)⟩,⟨⟨Z424,Z3321,Z424,Z424⟩,⟨Z1170,Z4011,Z1170,Z1170⟩,(R u106 Z1736 106),Z2594⟩,⟨⟨(R u6 Z651 6),Z3563,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1365 91),Z4103,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u6 Z1924 6),(R Z2747 u125 125)⟩,⟨⟨Z840,Z3823,Z840,Z840⟩,Z1482,(R (R u106 Z2165 106) u108 108),Z2834⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1054 u69 69),Z3953,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1617,(R u112 Z2475 112)⟩,⟨⟨(R u91 Z506 91),Z3378,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1200,Z4030,Z1200,Z1200⟩,Z1784,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3613,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4131,Z1395,Z1395⟩,(R u7 Z1967 7),Z2765⟩,⟨⟨Z878,Z3861,Z878,Z878⟩,Z1505,(R (R Z2221 u108 108) u123 123),Z2854⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3245,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z3973,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,(R u57 Z2503 57)⟩,⟨⟨Z564,Z3443,Z564,Z564⟩,⟨(R u121 Z1251 121),Z4050,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1837,Z2686⟩,⟨⟨Z739,Z3661,Z739,Z739⟩,⟨Z1416,Z4155,Z1416,Z1416⟩,Z2005,Z2788⟩,⟨⟨(R Z924 u27 27),Z3884,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1525,(R Z2327 u125 125),Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z974 u52 52),Z3920,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1563,(R u106 Z2374 106)⟩,⟨⟨(R u1 Z373 1),(R u112 Z3304 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),(R Z3997 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1699,Z2570⟩,⟨⟨Z625,Z3519,Z625,Z625⟩,⟨Z1312,Z4088,Z1312,Z1312⟩,Z1895,Z2723⟩,⟨⟨(R u1 Z808 1),Z3783,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1460,(R u121 (R u106 Z2098 106) 121),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z3938,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,Z2421⟩,⟨⟨Z450,Z3327,Z450,Z450⟩,⟨Z1178,Z4015,Z1178,Z1178⟩,Z1754,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3570,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4108,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨Z854,Z3828,Z854,Z854⟩,Z1487,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2838⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3205 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1065 6),Z3959,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1622,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z513,Z3385,Z513,Z513⟩,⟨Z1210,Z4035,Z1210,Z1210⟩,Z1795,Z2674⟩,⟨⟨(R u7 Z706 7),Z3617,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1404 91),(R Z4136 u45 45),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u7 Z1976 7),Z2770⟩,⟨⟨Z886,Z3866,Z886,Z886⟩,Z1510,(R u44 Z2233 44),Z2858⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3260 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z3977,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),(R u121 Z2522 121)⟩,⟨⟨(R Z576 u108 108),Z3470,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4056,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R Z1847 u108 108),Z2690⟩,⟨⟨(R Z761 u48 48),Z3689,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1420,Z4159,Z1420,Z1420⟩,Z2023,Z2793⟩,⟨⟨(R u91 Z929 91),Z3900,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1530,(R (R Z2353 u45 45) u48 48),Z2894⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
