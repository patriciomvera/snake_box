import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449541) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 14966972615) (lf 1957999)) (node (node (lf 663569) (lf 15704662122) (lf 663569) (lf 663569)) (lf 828761849185206420) (lf 136903762026649) (lf 1153058410315186392)) (node (node (lf 120407194837147) (lf 16644571256) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 123710025195735) (lf 3162371)) (node (lf 29140078338083) (lf 125907840311491) (lf 1603338648727093284) (lf 3408215))) (node (node (node (lf 1122437) (lf 1572999) (lf 1122437) (lf 1122437)) (lf 7449485359) (lf 14430134467) (lf 140203773485263)) (node (node (lf 46732801122323) (lf 128653061865496) (lf 46732801122323) (lf 46732801122323)) (lf 66524279119913) (lf 122610245066955) (lf 1024061)) (node (node (lf 14832345243) (lf 125358553464916) (lf 14832345243) (lf 14832345243)) (lf 11732696719070832476190) (lf 9371954918371161194702) (lf 3326221)) (node (lf 8412526037914533249156) (lf 127007486173379) (lf 128108608643239) (lf 3359079))) (node (node (node (lf 237585) (lf 15704580202) (lf 237585) (lf 237585)) (lf 1369121227842879504) (lf 121510330671253) (lf 1153052362061512880)) (node (node (lf 7822230220957885309060) (lf 102266661453876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1116994424494424216) (lf 105181121531399715726917660) (lf 141304358887647)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (lf 141300197744829) (lf 141302345490653) (lf 3408169)) (node (lf 1384489) (lf 120410416455883) (lf 66527500755017) (lf 3539321))) (node (node (node (lf 647185) (lf 1573009) (lf 647185) (lf 647185)) (lf 837768498751226002) (lf 122609976533143) (lf 2039929)) (node (node (lf 10330428900450345598984) (lf 119859250413626) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846779546229620890) (lf 139103053717661) (lf 141304358969569)) (node (node (lf 7084274890716363292816) (lf 136354877866086) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4765294659) (lf 9445746397716005126304) (lf 3178813)) (node (lf 6789194545579406164104) (lf 14027432139) (lf 16712016041) (lf 12482723845)))) (node (node (node (node (lf 1204359) (lf 1187847) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 1712209) (lf 16040943847)) (node (node (lf 1712273) (lf 16912621692) (lf 1712273) (lf 1712273)) (lf 170428463513622) (lf 9150593986187843240088) (lf 1153058409375531192)) (node (node (lf 102815008776339) (lf 14362001480) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 123710025162959) (lf 3326211)) (node (lf 95119098552483) (lf 1026932878448541828) (lf 127558718603428) (lf 3539287))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (lf 11879702699) (lf 8043744303020015894674) (lf 9372022478413690945710)) (node (node (lf 83417800140907063963435012) (lf 98967321215016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115288703129) (lf 999920078253867210) (lf 17181941948)) (node (node (lf 12684861589) (lf 138552693194836) (lf 12684861589) (lf 12684861589)) (lf 140200686117039) (lf 9371954918370892693662) (lf 3293455)) (node (lf 56628003282983) (lf 1035941177349128326) (lf 131407143526599) (lf 3539303))) (node (node (node (lf 1286289) (lf 16912539772) (lf 1286289) (lf 1286289)) (lf 106114751783081) (lf 972894631594852500) (lf 2023603)) (node (node (lf 5838725143) (lf 119858847760436) (lf 5838725143) (lf 5838725143)) (lf 105016045559979) (lf 123709890977949) (lf 140204310257855)) (node (node (lf 8191210140627843104918) (lf 139652607492186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557171361) (lf 123710025179297) (lf 3522857)) (node (lf 89464347826474012186542088) (lf 129207314784459) (lf 66527500738601) (lf 3359103))) (node (node (node (lf 1695889) (lf 14228267092) (lf 1695889) (lf 1695889)) (lf 1387139475112755220) (lf 9076798002144061571222) (lf 206716307046456)) (node (node (lf 119309428007063) (lf 128655343566906) (lf 119309428007063) (lf 119309428007063)) (lf 33539064504349) (lf 9298167940976811278492) (lf 141304358772929)) (node (node (lf 1306066984232058915) (lf 138554169589866) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 13624729795) (lf 15772459235) (lf 3342661)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 131407411765419) (lf 14228168788)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 15101206735) (lf 17114718439)) (node (node (lf 14161191059) (lf 102264782405656) (lf 14161191059) (lf 14161191059)) (lf 1515577) (lf 1794139) (lf 1024059)) (node (node (lf 837756402579759250) (lf 15435874376) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084401006900703232156) (lf 140202833862815) (lf 3514795)) (node (lf 125905692565667) (lf 1630279) (lf 1892455) (lf 3375457))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 186923151433748) (lf 16040730801)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 136901614280857) (lf 999919527894007962) (lf 140754468700348)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 864796144299262110) (lf 53332689952801) (lf 3424537)) (node (lf 96218610196643) (lf 44535120453641) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 1417349) (lf 10201735192) (lf 1417349) (lf 1417349)) (lf 12953460909) (lf 188022797295686) (lf 135255098540210)) (node (node (lf 118208171532435) (lf 128654940913716) (lf 118208171532435) (lf 118208171532435)) (lf 103916399583387) (lf 139103053766861) (lf 1153061708849987774)) (node (node (lf 106113677910173) (lf 138553498501216) (lf 106113677910173) (lf 106113677910173)) (lf 141300197695665) (lf 141302345474265) (lf 3473717)) (node (lf 101716705222823) (lf 129207314768067) (lf 136904835916005) (lf 1089543))) (node (node (node (lf 1433759) (lf 14630920282) (lf 1433759) (lf 1433759)) (lf 101716973740181) (lf 123709622509781) (lf 141303956299961)) (node (node (lf 6789122479188201341064) (lf 1572936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187765) (lf 53332690034775) (lf 17249050849)) (node (node (lf 15235063971) (lf 139654889193596) (lf 15235063971) (lf 15235063971)) (lf 15235375299) (lf 15504007363) (lf 3490121)) (node (lf 129204361732267) (lf 7449862223) (lf 130857655943338) (lf 15033475168)))) (node (node (node (node (lf 73733) (lf 12080701492) (lf 73733) (lf 73733)) (lf 12684992677) (lf 14698586323) (lf 17114718383)) (node (node (lf 12013756563) (lf 119856968712216) (lf 12013756563) (lf 12013756563)) (lf 3825541145) (lf 122610379350171) (lf 876635)) (node (node (lf 6241361941) (lf 17046683720) (lf 6241361941) (lf 6241361941)) (lf 9298010295745849426076) (lf 140202699612367) (lf 3178765)) (node (lf 125906229469349) (lf 56630687899719) (lf 1612345848116068390) (lf 3375461))) (node (node (node (lf 40134926082057) (lf 15301927012) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 121510330785989) (lf 140753462165712)) (node (node (lf 117110136348821) (lf 128654135607336) (lf 117110136348821) (lf 117110136348821)) (lf 136901614182553) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 1144019321196232862) (lf 1585320401457250336) (lf 3277089)) (node (lf 783718705347707014) (lf 12101532526851584983048) (lf 1908841) (lf 3424633))) (node (node (node (lf 1679533) (lf 12080783412) (lf 1679533) (lf 1679533)) (lf 12148170915) (lf 1540282755446259734) (lf 17114783975)) (node (node (lf 963857191810515078) (lf 12886425658) (lf 963857191810515078) (lf 963857191810515078)) (lf 102816351084699) (lf 123709890928797) (lf 17249067261)) (node (node (lf 123708011454623) (lf 136354743648356) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595480224) (lf 141302345441441) (lf 3408183)) (node (lf 128104984289445) (lf 6241787981) (lf 136904835915945) (lf 1187973))) (node (node (node (lf 1187857) (lf 15302008932) (lf 1187857) (lf 1187857)) (lf 103916265447573) (lf 123709622509721) (lf 141303956185305)) (node (node (lf 7969822190145161560200) (lf 15033958496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665325) (lf 53332690001951) (lf 17249018049)) (node (lf 12013887651) (lf 55531042054213) (lf 8634112179769926238370) (lf 3473749)) (node (lf 102816082649251) (lf 16040730831) (lf 8389484589) (lf 15436128358))))) (node (node (node (node (node (lf 1204357) (lf 16912523388) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 16040714439) (lf 69826438324327)) (node (node (lf 1187977) (lf 16643981329) (lf 1187977) (lf 1187977)) (lf 846776247694688404) (lf 136904298930329) (lf 1153058410315186360)) (node (node (lf 102814874558611) (lf 16913006716) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138605) (lf 123710025195727) (lf 3187075)) (node (lf 55528894275619) (lf 125908377182403) (lf 128108474425541) (lf 3424599))) (node (node (node (lf 1220741) (lf 589831) (lf 1220741) (lf 1220741)) (lf 4228243495) (lf 14430134419) (lf 140203773485231)) (node (node (lf 29139004497941) (lf 136349643374616) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 122610245066907) (lf 8389369917)) (node (node (lf 10805813397) (lf 126458065109076) (lf 10805813397) (lf 10805813397)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3162383)) (node (lf 8412526040113556504708) (lf 127008023044291) (lf 135805726957799) (lf 3408231))) (node (node (node (lf 368657) (lf 16643981319) (lf 368657) (lf 368657)) (lf 97318524526761) (lf 990910679573217476) (lf 140753059315888)) (node (node (lf 1237015) (lf 12886376500) (lf 1237015) (lf 1237015)) (lf 1116998273120665752) (lf 123709890978005) (lf 141304358756543)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (lf 106115691389105) (lf 123710025212065) (lf 3424553)) (node (lf 89462576903014139050622984) (lf 129206509478091) (lf 66527500754985) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 589841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482805) (lf 135804653068439) (lf 25233924200)) (node (node (lf 10330428900450345582600) (lf 123157785346106) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855786745484361882) (lf 9298167940976811344076) (lf 141304358969537)) (node (node (lf 8264866511433774596240) (lf 138553901154406) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13356277955) (lf 9445746397715736690848) (lf 3277119)) (node (lf 8560118009301034123428) (lf 13758980293) (lf 1117020816129425576) (lf 12483338298)))) (node (node (node (node (lf 1335431) (lf 1105937) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 53331750412361) (lf 17114718443)) (node (node (lf 1543675923) (lf 17046683665) (lf 1543675923) (lf 1543675923)) (lf 170428060712982) (lf 1117012018962530456) (lf 1040509)) (node (node (lf 120407194820755) (lf 14630469704) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472861) (lf 140202833862871) (lf 3416479)) (node (lf 99517145063587) (lf 1026937276495052932) (lf 1044961022799544484) (lf 3359067))) (node (node (node (lf 188423) (lf 14362001415) (lf 188423) (lf 188423)) (lf 11879702695) (lf 1744981) (lf 17248936169)) (node (node (lf 99516071190675) (lf 102265856147496) (lf 99516071190675) (lf 99516071190675)) (lf 136902151184565) (lf 999920078253867162) (lf 140754468700348)) (node (node (lf 14832345237) (lf 139652204838996) (lf 14832345237) (lf 14832345237)) (lf 140200686117023) (lf 9371950412022486253726) (lf 3178773)) (node (lf 6912548903) (lf 1035945575395639430) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 1417361) (lf 17046683655) (lf 1417361) (lf 1417361)) (lf 11879702697) (lf 990909030104334484) (lf 1859795)) (node (node (lf 87421443301523) (lf 123157382692916) (lf 87421443301523) (lf 87421443301523)) (lf 105016045559963) (lf 121510733455565) (lf 140203773386943)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 141300197728441) (lf 141302345490641) (lf 3211569)) (node (lf 89464347826477860678582280) (lf 120410416439491) (lf 57731139051561) (lf 3383707))) (node (node (node (lf 1302663) (lf 14362001425) (lf 1302663) (lf 1302663)) (lf 11363464596172608667668) (lf 9076770979996205891734) (lf 206716307046456)) (node (node (lf 119307817394325) (lf 136351925076026) (lf 119307817394325) (lf 119307817394325)) (lf 68723570860085) (lf 9298154428528259072156) (lf 17249050873)) (node (node (lf 11208532131) (lf 139653681234026) (lf 11208532131) (lf 11208532131)) (lf 14161600707) (lf 15369789635) (lf 3375433)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 129207851638955) (lf 14362386518)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 15101206733) (lf 16040911055)) (node (node (lf 10403111059) (lf 12886147096) (lf 10403111059) (lf 10403111059)) (lf 3825639465) (lf 12765570287955624935450) (lf 1040491)) (node (node (lf 981871590655615122) (lf 15704342600) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401697964) (lf 122610245099727) (lf 3547567)) (node (lf 125906229436579) (lf 47833655337027) (lf 61029808136231) (lf 3440993))) (node (node (node (lf 1237127) (lf 15033171975) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 186922681532436) (lf 17248886993)) (node (node (lf 117110136283283) (lf 119858042454056) (lf 117110136283283) (lf 117110136283283)) (lf 106115288604825) (lf 1810525) (lf 2089087)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 1144019871287689390) (lf 53332555735073) (lf 3490073)) (node (lf 127004935774371) (lf 12101532530700077023300) (lf 9076843046387410583718) (lf 3482023))) (node (node (node (lf 1679493) (lf 11274616849) (lf 1679493) (lf 1679493)) (lf 12953460905) (lf 188022797295638) (lf 17114800375)) (node (node (lf 711652314142883974) (lf 136351522422836) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015911276715) (lf 139103053766813) (lf 1153061708313116862)) (node (node (lf 123705863954589) (lf 139653010145376) (lf 123705863954589) (lf 123705863954589)) (lf 7121298999747529801888) (lf 123709890896033) (lf 3506485)) (node (lf 128105521160359) (lf 981897982156300482) (lf 128108608659625) (lf 1106053))) (node (node (node (lf 1695903) (lf 15033171985) (lf 1695903) (lf 1695903)) (lf 103915996995749) (lf 136903762043093) (lf 136905775456473)) (node (node (lf 7969714099905612644488) (lf 14228652116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187757) (lf 69825498701915) (lf 17249050817)) (node (lf 11476983971) (lf 8338874188302428700867) (lf 15504007331) (lf 3539273)) (node (lf 102815948431523) (lf 14027448523) (lf 129207784521898) (lf 15301640197)))) (node (node (node (node (lf 172037) (lf 12482723847) (lf 172037) (lf 172037)) (lf 846773498580123812) (lf 14295916739) (lf 140203773485287)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 8120639529) (lf 121510733439179) (lf 876603)) (node (node (lf 10805813403) (lf 117661971955796) (lf 10805813403) (lf 10805813403)) (lf 9298023808193998979228) (lf 140202699612319) (lf 3195149)) (node (lf 125906229502117) (lf 56630687883331) (lf 13208364209916567142438) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 15435874311) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 121510599237829) (lf 140753462165680)) (node (node (lf 6641530511650192507012) (lf 136350717116456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864792845361676440) (lf 53332555767885) (lf 141304358953199)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 106115691421881) (lf 1585320401323032608) (lf 3391779)) (node (lf 1035920284480454790) (lf 12101532530700077023240) (lf 66527500755045) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 12482723857) (lf 918828892453732484) (lf 918828892453732484)) (lf 12148170899) (lf 122610110881991) (lf 17114783959)) (node (node (lf 1253401) (lf 12482838586) (lf 1253401) (lf 1253401)) (lf 855787295844221098) (lf 139103322218701) (lf 141304359002337)) (node (node (lf 123705863938201) (lf 138553766936676) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933327044768) (lf 9445746397716005191888) (lf 3473719)) (node (lf 128105521160357) (lf 663629) (lf 16712016101) (lf 10201636888))) (node (node (node (lf 139273) (lf 15435874321) (lf 139273) (lf 139273)) (lf 103915996881045) (lf 136903762043033) (lf 141303956185273)) (node (node (lf 1269787) (lf 15302393956) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 69825498701903) (lf 141303956119745)) (node (lf 15235113123) (lf 55531042086981) (lf 1876069) (lf 3490133)) (node (lf 129204361715875) (lf 13893198023) (lf 8389435469) (lf 15704342533))))) (node (node (node (node (node (lf 1335429) (lf 17046683653) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 16040845519) (lf 61030076833871)) (node (node (lf 1319057) (lf 16644186232) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 1117015867454570708) (lf 1153058410315055288)) (node (node (lf 120407060603027) (lf 17047224446) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138589) (lf 140202833862875) (lf 3195139)) (node (lf 55528894308389) (lf 125908377247941) (lf 128108474179749) (lf 3473751))) (node (node (node (lf 1351813) (lf 1105992) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 14698569923) (lf 140203773452495)) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (lf 66524279021593) (lf 122610245001371) (lf 141304224522429)) (node (node (lf 12684894365) (lf 128657088397396) (lf 12684894365) (lf 12684894365)) (lf 106115691405471) (lf 9371954918371161194654) (lf 3211535)) (node (lf 8412526040113757855876) (lf 127008023109831) (lf 135805324288167) (lf 3457383))) (node (node (node (lf 630801) (lf 16644104312) (lf 630801) (lf 630801)) (lf 106114751783085) (lf 8117540287063797563540) (lf 2023651)) (node (node (lf 5838675991) (lf 116560312827956) (lf 5838675991) (lf 5838675991)) (lf 1531963) (lf 123709890977997) (lf 140204310388959)) (node (node (lf 14966579351) (lf 136354072559706) (lf 14966579351) (lf 14966579351)) (lf 106115691323553) (lf 123710025179345) (lf 3457321)) (node (lf 89464347826477860678582308) (lf 120410282221763) (lf 57731273269289) (lf 3219847))) (node (node (node (lf 1302673) (lf 1187912) (lf 1302673) (lf 1302673)) (lf 1387141674337476644) (lf 9076798002144061571270) (lf 206716307046456)) (node (node (lf 101715094462613) (lf 125356808634426) (lf 101715094462613) (lf 101715094462613)) (lf 1548349) (lf 8265136760400524181660) (lf 17249067233)) (node (node (lf 8265006124671624773776) (lf 139653412798566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13624713411) (lf 9445746396616225063072) (lf 3350935)) (node (lf 8560081976655523119240) (lf 14832738507) (lf 1925227) (lf 1572997)))) (node (node (node (node (lf 1597575) (lf 1187975) (lf 1597575) (lf 1597575)) (lf 368677) (lf 53331750395977) (lf 16040943823)) (node (node (lf 10134659219) (lf 17046839422) (lf 10134659219) (lf 10134659219)) (lf 1396149973103722518) (lf 1117015867454570648) (lf 1024107)) (node (node (lf 120409073901723) (lf 15033172040) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 123710025162911) (lf 3449251)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 125909249589412) (lf 3342685))) (node (node (node (lf 319495) (lf 14362402902) (lf 319495) (lf 319495)) (lf 12819243183) (lf 51132995510293) (lf 16040927441)) (node (node (lf 117108257235091) (lf 12886278184) (lf 117108257235091) (lf 117108257235091)) (lf 101716973658265) (lf 999920078253801626) (lf 140754468700348)) (node (node (lf 14832607389) (lf 119861129461846) (lf 14832607389) (lf 14832607389)) (lf 140200551866543) (lf 1843297) (lf 3375385)) (node (lf 6912532515) (lf 1035945575865442438) (lf 9076870068535266394310) (lf 3342701))) (node (node (node (lf 1679505) (lf 17046757502) (lf 1679505) (lf 1679505)) (lf 12953460911) (lf 990910679573102740) (lf 1859763)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648939) (lf 139103053766869) (lf 1153061708850118878)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 141300197728433) (lf 123710025113761) (lf 3375413)) (node (lf 89464347826477860678565896) (lf 129206509461699) (lf 66527500509225) (lf 3441023))) (node (node (node (lf 1433735) (lf 14362484822) (lf 1433735) (lf 1433735)) (lf 103916265447603) (lf 9076798002144061472918) (lf 141303956300009)) (node (node (lf 119307280490633) (lf 138550948364346) (lf 119307280490633) (lf 119307280490633)) (lf 68723570810909) (lf 9298167940976408625308) (lf 141304224751841)) (node (node (lf 11476967587) (lf 138555109113976) (lf 11476967587) (lf 11476967587)) (lf 15235342531) (lf 15369789603) (lf 3408201)) (node (lf 1400875) (lf 990906280989769924) (lf 130857656139978) (lf 14630469637)))) (node (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 1008921229322190992) (lf 16040911023)) (node (node (lf 12013723795) (lf 116558433779736) (lf 12013723795) (lf 12013723795)) (lf 3825639449) (lf 122610379350227) (lf 1040475)) (node (node (lf 2214830101) (lf 16643981384) (lf 2214830101) (lf 2214830101)) (lf 9298023808194401697948) (lf 140202699612375) (lf 3383707)) (node (lf 99517413531813) (lf 56629748359235) (lf 1612349146718330950) (lf 3490145))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 1531274456545656852) (lf 17248886961)) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184553) (lf 53332555817045) (lf 8523735135)) (node (node (lf 10805829787) (lf 128657222615126) (lf 10805829787) (lf 10805829787)) (lf 1144019871287689374) (lf 1585320401457348688) (lf 3522841)) (node (lf 127005338443943) (lf 12101424440460528091144) (lf 9076870068535266164902) (lf 3375481))) (node (node (node (lf 1417373) (lf 11275477032) (lf 1417373) (lf 1417373)) (lf 7084346957107568115856) (lf 188022327394326) (lf 16712130791)) (node (node (lf 963853893275631750) (lf 138550545711156) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015911276699) (lf 123709890928845) (lf 1148553160883421374)) (node (node (lf 106113677910169) (lf 126459138850916) (lf 106113677910169) (lf 106113677910169)) (lf 9445602264933595545776) (lf 141302345474209) (lf 3522869)) (node (lf 128104447402121) (lf 1053955576194228418) (lf 16712016103) (lf 1187845))) (node (node (node (lf 1695919) (lf 15033573472) (lf 1695919) (lf 1695919)) (lf 103915996995733) (lf 119311441764505) (lf 136905775456441)) (node (node (lf 7969822186296669536392) (lf 14362869846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557187741) (lf 53332690001999) (lf 141304224555201)) (node (lf 12013854883) (lf 1613893) (lf 15772442819) (lf 3375445)) (node (lf 129204227498147) (lf 14027448519) (lf 1071985919098699946) (lf 15301910628)))) (node (node (node (node (lf 303109) (lf 12483354682) (lf 303109) (lf 303109)) (lf 1433647) (lf 14295916691) (lf 131407411994831)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120639513) (lf 121510733439131) (lf 745531)) (node (node (lf 10537361557) (lf 119860995244116) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 140202699579599) (lf 3260685)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 131407277777123) (lf 3457381))) (node (node (node (lf 684626317392527492) (lf 15436144742) (lf 684626317392527492) (lf 684626317392527492)) (lf 8781505959783715651750) (lf 121510599237781) (lf 130857454665904)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1116998273120764072) (lf 68725987057749) (lf 141304358953183)) (node (node (lf 10671579287) (lf 123159932829786) (lf 10671579287) (lf 10671579287)) (lf 106115691421873) (lf 123710025212121) (lf 3457315)) (node (lf 1035923583082487942) (lf 12101532530700077006856) (lf 57731273498697) (lf 3473785))) (node (node (node (lf 253969) (lf 12483436602) (lf 253969) (lf 253969)) (lf 12550824099) (lf 135804653084887) (lf 16577781975)) (node (node (lf 10330428900450345598996) (lf 116560715481146) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855787295844221082) (lf 139103322218653) (lf 141304359002305)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 9445602263833815416992) (lf 8302034753247350751392) (lf 3506487)) (node (lf 128104447385737) (lf 6241755205) (lf 15638241449) (lf 11275378728))) (node (node (node (lf 270353) (lf 15436226662) (lf 270353) (lf 270353)) (lf 846777897163571364) (lf 136904298930389) (lf 141303956054201)) (node (node (lf 87421711769747) (lf 15436611686) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 69825498701855) (lf 17248821441)) (node (lf 8338730055520019054755) (lf 97926681079912863791333380) (lf 7047258149) (lf 3539285)) (node (lf 129205167055019) (lf 14966972619) (lf 8389435437) (lf 15704563818))))) (node (node (node (node (node (lf 1597573) (lf 17046741118) (lf 1597573) (lf 1597573)) (lf 1053944578930204834) (lf 8781650092566125297862) (lf 13503584176538449985582)) (node (node (lf 1450129) (lf 16912449553) (lf 1450129) (lf 1450129)) (lf 170428463513638) (lf 1008925627905638552) (lf 1121531562716496056)) (node (node (lf 120409073885339) (lf 14227767368) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 123710025195679) (lf 3219847)) (node (lf 55528894341157) (lf 954875284410613892) (lf 127558718603460) (lf 3490135))) (node (node (node (lf 1613957) (lf 14227767303) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 14698569875) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (lf 106115288703145) (lf 120410684874907) (lf 17181941980)) (node (node (lf 14832378013) (lf 136353669906516) (lf 14832378013) (lf 14832378013)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3260687)) (node (lf 1368103) (lf 963883583311200390) (lf 128108608413863) (lf 3506535))) (node (node (node (lf 9887797121271134814212) (lf 16912449543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702701) (lf 990910679573217428) (lf 2023635)) (node (node (lf 5838659603) (lf 117659824472116) (lf 5838659603) (lf 5838659603)) (lf 105016045559987) (lf 139103322218715) (lf 140204310388927)) (node (node (lf 14966841503) (lf 138553095848026) (lf 14966841503) (lf 14966841503)) (lf 106115557171377) (lf 141302345490649) (lf 3506473)) (node (lf 89464347790445215167578120) (lf 129206375243971) (lf 66527500738633) (lf 3416479))) (node (node (node (lf 1433745) (lf 14227767313) (lf 1433745) (lf 1433745)) (lf 1387141674337476628) (lf 8191327264458147414166) (lf 25233924152)) (node (node (lf 101715631349911) (lf 126456320278586) (lf 101715631349911) (lf 101715631349911)) (lf 33539064504365) (lf 9298167940976811344028) (lf 17249067201)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (lf 15235326147) (lf 15504023779) (lf 3547567)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 131407411962027) (lf 1089608)))) (node (node (node (node (lf 1335443) (lf 10200743943) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 14027448525) (lf 16040943791)) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 170428463366166) (lf 1117015867454554264) (lf 1024091)) (node (node (lf 120409073868947) (lf 15301640264) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 140202833862863) (lf 3482023)) (node (lf 99517413499043) (lf 1026937276964839556) (lf 127558718357668) (lf 3318163))) (node (node (node (lf 581639) (lf 14630469639) (lf 581639) (lf 581639)) (lf 16040468655) (lf 186923151433796) (lf 16040927409)) (node (node (lf 99516339626131) (lf 11274879016) (lf 99516339626131) (lf 99516339626131)) (lf 136901614280873) (lf 990912328639266970) (lf 16980345020)) (node (node (lf 8117414157133615939732) (lf 123159664394326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866527) (lf 53332690051153) (lf 3408153)) (node (lf 6912598055) (lf 40136939708425) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 1286277) (lf 10200743953) (lf 1286277) (lf 1286277)) (lf 11879686313) (lf 1761367) (lf 1728691)) (node (node (lf 118208171548823) (lf 126455917625396) (lf 118208171548823) (lf 118208171548823)) (lf 103916399648923) (lf 121510733455517) (lf 1153061708850118846)) (node (node (lf 10625473221738958618640) (lf 128657893703776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115288670369) (lf 123709890961617) (lf 3391797)) (node (lf 128104447402149) (lf 129207314800843) (lf 15638257893) (lf 1105925))) (node (node (node (lf 1695879) (lf 14630469649) (lf 1695879) (lf 1695879)) (lf 101716973740197) (lf 9076798001593970114710) (lf 141303956299993)) (node (node (lf 119309428007061) (lf 139650460008506) (lf 119309428007061) (lf 119309428007061)) (lf 11658900734477227884572) (lf 1826911) (lf 141304224751809)) (node (node (lf 12013838499) (lf 139654620758136) (lf 12013838499) (lf 12013838499)) (lf 14161633475) (lf 15772475619) (lf 3457353)) (node (lf 102816082665643) (lf 7449731143) (lf 130857656139946) (lf 14630821978)))) (node (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 14430150867) (lf 17114718415)) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (lf 8120639541) (lf 122610379350219) (lf 1040443)) (node (node (lf 4093878293) (lf 16912449608) (lf 4093878293) (lf 4093878293)) (lf 9298023808194401632412) (lf 122610245099679) (lf 3211529)) (node (lf 125905692598437) (lf 47834058006599) (lf 1612349146718330918) (lf 3514795))) (node (node (node (lf 1630343) (lf 15301640199) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 121510599237843) (lf 15638077617)) (node (node (lf 117110136316053) (lf 126455112319016) (lf 117110136316053) (lf 117110136316053)) (lf 136902151184537) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 10805829783) (lf 136353804124246) (lf 10805829783) (lf 10805829783)) (lf 1144019871287591070) (lf 1585320401457348640) (lf 3178785)) (node (lf 127005338427555) (lf 99135754491495030974873608) (lf 9076870067985174806694) (lf 3408249))) (node (node (node (lf 1679517) (lf 12080021521) (lf 1679517) (lf 1679517)) (lf 12550840499) (lf 1540282755446259734) (lf 16712130775)) (node (node (lf 963857191877664902) (lf 139650057355316) (lf 963857191877664902) (lf 963857191877664902)) (lf 105015911211163) (lf 139103322218709) (lf 141304359002361)) (node (node (lf 123705863954585) (lf 128658162139236) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933595545760) (lf 123709622460577) (lf 3359031)) (node (lf 101716705222821) (lf 5436448837) (lf 15638257833) (lf 1089553))) (node (node (node (lf 927837191354318982) (lf 15301640209) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916265447589) (lf 136904298930391) (lf 136905775325369)) (node (node (lf 7969822190145161576584) (lf 14631305306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139101174472891) (lf 69825498701911) (lf 17249018081)) (node (lf 15235080355) (lf 55531042021443) (lf 15772442787) (lf 3391829)) (node (lf 129205167038635) (lf 14966989007) (lf 8389484645) (lf 15435874309)))) (node (node (node (node (lf 565253) (lf 1572871) (lf 565253) (lf 565253)) (lf 3288719399) (lf 14698602707) (lf 131407411994799)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 31339638497305) (lf 121510733373595) (lf 2072701)) (node (node (lf 12684861595) (lf 123159530176596) (lf 12684861595) (lf 12684861595)) (lf 8523341883) (lf 140202699579551) (lf 3293453)) (node (lf 8412490009117514285188) (lf 118211393151171) (lf 128108608643271) (lf 3539301))) (node (node (node (lf 756683911430455428) (lf 15704342535) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 119311307415701) (lf 140753461969072)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1116998273120764056) (lf 53332555767837) (lf 141304358953151)) (node (node (lf 12819095707) (lf 125358956118106) (lf 12819095707) (lf 12819095707)) (lf 106115691421857) (lf 123710025212113) (lf 3375401)) (node (lf 1035923583015338118) (lf 1663051) (lf 57731273498665) (lf 3506553))) (node (node (node (lf 385041) (lf 1572881) (lf 385041) (lf 385041)) (lf 12550824083) (lf 122610110881943) (lf 1144050661371723990)) (node (node (lf 10330428896601853558792) (lf 117660227125306) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855787295844155546) (lf 139103053717709) (lf 17249067257)) (node (node (lf 123708011454617) (lf 128658296356966) (lf 123708011454617) (lf 123708011454617)) (lf 1597507) (lf 9445746397716005191840) (lf 3522871)) (node (lf 128105521160329) (lf 761933) (lf 136904835899561) (lf 12080685108))) (node (node (node (lf 401425) (lf 15704342545) (lf 401425) (lf 401425)) (lf 846777897163571348) (lf 123709622493337) (lf 136904835801273)) (node (node (lf 102815008792731) (lf 15705047146) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021037) (lf 69825364451415) (lf 9482770506747171569856)) (node (lf 1351717) (lf 117111747289283) (lf 6778560549) (lf 3359063)) (node (lf 129205167022243) (lf 16040714443) (lf 1639378441197944876) (lf 16644087928))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c51486d0950708dc03b47618baa1a02177c76105dd2a06155868494ff1f1c3a74a7d8b8219a253dc5e10d051e6e3e3879a94f30c1c358473f93161cfa53bc7bf14eb1e5c3994a738cae2752538c70d0f7129be0a3833694db147403b4a6b84ae0b72534c2fd05b9299e30b84110c7d29961c2805a94c71d440e487458e1e1d12530c6db0d4d297e308863a94bb144c1e784b094b70bdc3544a418cb6290252cc4bd0869295e2ec8a55856a1a0a529c6110d9d294626f86a6949f094c1ad4a4d8df61a02525c4730d09292632b84770dc2142c2b1846908da10841fa83a8948f0aac3414a45882e11aa4f9c2b50bc227ca521c3271309290620b84710a1611a24f7c9ef0391280e5018744947f145c2374a3d85fa1aa251dc287140328043ab4a398ace28de0cc8588946b094c1ae4a2d883228b2519ca2704c928c61e884b0945f1bbc3544a2d898612aa3aac7130ea928ae2ee858894330ad450c49e588ee2792514c51f0c3201da512ca250eed289e3a78a258e161edc3334a238612016a388c7110ef528862198a1f8f3a1ecc3bc4a1d84d21dec50dc7970ea5286612981e88edb1db450bc7c70eed27ce32b89f2942b26a43a84a1389ae110a508c2a7141f06640f14a0d8f961f22505c5951413277c3da4a078a2a11ba502c76f14071ecc3de4a018e2a1ed433349ff8dba1a9a4f7c9ef0e8927f62e8868093f70ee44fcc7110ee127de26b86a687e30e7422883f10b2927d615589f38df21a0a4f8c76f13df1c3c3de866893db1c543da866893d7184432049e98cd2267e4cf874e93cf0c1c1ae49e58dee1a024f1c6dd060e1aa24f0c293035609a42cc874d13bf1f2c3d049dd87d6016a4edc3790b01276632986e109061a124ebc3e50d4d275620b847308d1273620189cc93a707fc2fa49d18c2601da4e7c6550ca1273611d80769397194c36f86cc937b15cc00a498183f20b8a2f3c5e7129e1a344a8869312a626f44c086a69393193c16784aa938f07bc16f49c5865e0cb403b49bd8bce253c34689510d3224f426888750fe2134c02d82ff1379270e217839106ea0dca4e0c617137f1b6436649bd8d26254c4dbc6d90d51269e3cd899f8f8e1eda4cec0c9018e1f124cdc7b30f49179e2f3899f12a5266632d832f0a3e1b522f3c9b712a2179c4cc81fd03fe07dc43a88350fe21a544ce893d07a20f3c1e4899b002a01dc02d810f04be134c4dd499f936e25444cf89b712a21abc4d389990bce26dc4a881f710ea1fc41f2805b024226f42f489810d9d26de2f3899903fa07fc0fb8875106a1fc4345868f12a624f41e883cf0792266c00a807700b626dc087825f065e04b416e49bd8c921aa435f82dc93770b740a384aa936f179c4cc81fd03fe21d441a87f10d161a3c4a9893d07a226dc00a89b9821e12aa4d7c32505b926a6387879c93470314144499786f210ba4c1c45308621aee4d7877e8bcf1fc441a899903fe179c4cd893d0d1e254434a8953135226e22f3c99903fa07dc43a88350fe2268c2f389530d161a544a8893d021a043c08380771322016c2f684d1080a12a22f3c9a310ea20d43f885e712a21a3c49e810d021e265c4c885ec8bcf26644d182d91352260c2f386a90d7619424c1c99910ea1fc416b81fd106a17b432289910daa04244c18076934726a44d184b1127a1a544a9868f12a226e64c086a8934726a44cc81fd03fe07dc4d1893d0d2a1a3c4a98951137217b436086a89373193435486c305b9268e43a88350fe212bc4db89530d1625444d184d300b526a64cc81fd03fe21d441a87f105a226a44a9899f12a21a3c49e899b096226de28d851900ed26d6385874f04cd26ce32c856f0ca126c621789af8e2a1dd24d6c7150efe11424d4c99905a207fc0fb8875106a1fc4345869512a224f4180805b13471344257899b884e109400a499990ea1fc44cd89a30c96193417089a91332254c345869512a224f418082ff095e26ae268805a933326a44cd89a30c9a0b8c43a8835065e26624d4c99b1346193417082e310ea20d43f8899d12a60cbc196807707860f3c4d449a3906a21d44d189531356265c2f749ab9346254c4cd88350fe20cbc16f82e304ba097c00a85f310ea1fc41e883c7135324f4347895106020bfc02d49a3933620d43f88695127a17cc1e8899d05c2268612e825f002926763458951060226724cdc875106a1fc44d1811f1342043408789910bde265c4a9899d133526864d089a39346043c12f893d05b61a544a989a7864e23e24d1c8350fe226444d38993002a09744d149a7927a1a544a987f1106a26444d2c60b0bdd268e16d85ef027e21d441a823b00ee0ffc4cd49a1927a1a3c4a8899f85ee23e24cec8750fe21a2c34a8951127a0bfc1e4805a933721d441a87f10be617c42ba8577002a043c084893d0d2a265c4a949998be2265e311862100ed1c96392871b808e1c1e383871a932b1c0400049938aea0f442f949918aea15dc00a498f8002011c38087c30e31263614387b513171f2c3ab498985fe1aba4c3c3cf0a3212a24c2c25705e20b724c1c0750bda15dc2f886450a3224f4347895113021b3c3548213059208024c0c6dd11f11f160d681af0e0b000403187050f8a1c924bfc36706ca17b24bec421084600524bdc1b30b6525e60bf858c92ef0e0c2c64975816e11224b9c2971185) (ReplayFast.packedGroup 6 0x30404e4b6d8dba021c0428b2996520d6a5b5c87d10d221b427784b310f22da65b08864960f003c00885788b3b1b7432889b311022c1c2ce86cf16530c9c5944b678b721c3a5b2c1ab10a92d861cc83790d77114435d842e965b1b5c2dc85bf0d06215458b82b9055e2cb442880a510b126f640687d90ae226f25afc53d0a55260e58888508a830a74333452b90d221b42958885130613bc25988610a8221445abc29d16ab199c5ab87b48a83021404180f701e60acc148809f10aa10c43bb870b0f6e2d7c334452b80d2019402680490a56150429486d709d914ae5aa868500d20194329888d0a5214ac2638b5d8d1622225aac86d10d213bc2598b5516c22142553caa708612d565aa8b5c96c721645aac2ab10c11e463bf87150f2214da4c1c0c310d221b427784b3010a020c5aa885916c6221422989830efe027c052871510a21ed459d80f896c721a425984ef16aa2164061886d16c62144052898296c702140418065101a036404680f916c30adc4304b55810a020c032880d16aa2d8444280d7056203e25b0c0c310da02140418065101a114c3bf87150f6a035c07c8291055a19a442a8b5f8b9a21925aac0c310da027c4c1409180d201940268049092a13ac29584e50db602443544429954a1ed217ec5cd0cd1024624a804d0092139429e84eb00ca01a429586db085221c4327864b0c8e21a443684ef0966024417e885095f30d6c43042fd80d22be4588877f0e2a1dd417e8b0310b10bf6033804b05fa08042f980978d322202048c869010a020c032880d16aa024404b4b5590da02140418065101a025c0428083013e10c413c877501ee1c540618b54812f03cc04b80d8812301243ec8091017d2d7642c8b5b814a10c45acc77516af031438a8b558efe114a214c013001e1254026804909ca142c2144b178112021c586c60b0c7d1c3e5868b1716aa21944ed870e96ab1e6438a8ad510c92d4e3008594965b21944408b1716aa1c3e387886896230314229470f8e1e2c364408089010e01a40338b530cf21754588470f88fa21d459688810112021c32986df0d06175443e83990bee18fc4448601168e2c3426687a510e21c3c278878508a12b5636f87a115a92d4e2fb8b5296ab0de421987790e1e1e744ed85f70b722d4e44486eb161d2b1e2e38ac713b52c7e5a38b1e96a32d2c31f4b4f855e1a0a56ac089010e2b5431f85d50c022a7c43e4b4d809a012421e84e496971bcc4304b4987aa12c2503c65b140d2d1e36c86a6967b0f542574b358c06165258bc861162e221459a82b5055621540c28858966b05fc58b8885167a21540c2885915322cd437c8087010a019c032868306b6194c19c4b35910205fc58b8885167a21540c28859010e021433c8b3506b92cf604380830bc207aa58bcb170e161edc59e4b458b76198a5a1c31d063e0d6417b885c968316e43314b3f8c06165a59ec17f010e020c59c88550cc616e40f58b3b8522199a59cc5c90cc52cc65988858966f2cc41414b35860e2c6a599c1ab0b312cc61838860965f175437586828e5b1d5c3e5872c965b19f433f8b0e96571bac3534b298d362172593c4cd0d4d2c96239886506f221a2591c455075e037a392c72500c52c860628454963b03141454b1791022c5c58e8b1f8d26223258ec6d9163717dc4444b17910217dc2bf8889162e1a9a58cc7150f6a198a58bc777162e133434c8870962f12cc2178868962b02942194b138db218fa4f5c089010e1b644f547198e32011a588c6290c7d2c3e04480870c852c3604480870c8618442dc8b0b8b2a21f2584c32706b12c1e0448087160b184431e4afb95f62202581c0a508612c061518666932b1c0c4ca4aff8732114257ec7bf0e2210c257dc5f710f1297620f8a5c95f319441b78ae709361a9a18ac36507c60e32189c31500aa0c4a57bc41909552bd63798af38d5229445114af18826190a577c09501a5288e1858a2295db0f9c2c34aeb8c2a06dc2d74ae995d2136c3534ae98d4e1aa426e8a2295cf275c1e94abd874a2af2572c3eb070d2b8e32e8013074616b42d9861503712b861f5838c95bf18543204add810a0224436887508ee158a56dcadb0c2e184403b8815107a17144124adb90aa21942e28ad98c2221f256bc033006e11bc4164ad58112190a569c9190b962572568c5b9004a009c3f385c50b961fe43fa85670b152b3e35386a9061226aa566c29f0072038a565c93b08e624aa457c8af1222172c45b48af8b7a16fc45749ab89a626aa522c4751489274630a89d09593094c1aa4ac7934e198a562c22f0c712b0e0c68ac18ada1622538c7cd14e2198a55fc7b30edd2af630985ac9577159c2c34ab98326162255bca170f6d2ad610c805a95670ac43424ab185621a0a4fdc9fb0b292abe17286a8955b1c543d085989557182c4e54aa98f761e0a553c6bb08a12a963e5877e95471c9c3d78762945706645154aa1861a1aa254fc3990b292a762b48650953715a42c44a35854e28d252cc4d70d61006e00f801b14b12a6612b82f104f92a5e3d087cb0ed52a5632685ee95270d8c1d44a9185fa1aba3e0c10f05c51d263a487c0951f16e4321474983921c4e38987488e871eec3a14a8d9442276a545c05b070a163200ec01f003a16024fdc9fb0f4d2a261cc85988e831e6c3a04a878a3a2a1631286cc9453)) (q (ReplayFast.packedGroup 6 0x2d923b0c6550ec12e56044808716f12d0e0438085168510de0488437009201342748089010a2e523b7c7bd00721ecc3b783b8972f2e5c2b14b998ba216ba5cbc6fb10c12e562b186fd10c12d965b285969727198c598cab7085d2b7632d84648e57022404386eb0e55260e2e088648913105c23244378122012402684370a5a15444c1886d15ba11c444284eb0aa212cc238886908f212244284a1b8ace06642e9858a8ef71dec50d826689130a7404480870c861aa42dc848916612e4632d86cc971b2dac1444983930622140268049086e11f4275848310a221a4438855109662e3444684ff16b621645c78860971b10dc4c1888509062144026804908fa13ac4348551012212cc32986d1063a21845c78859052a2e325c7c087010a0aac4f34b8d818a02942188289169b262c3ba498390e2260c27f888d086e15445a649eb8b7227aa5a6c8650112021c5a6863e970b0e6422a4b4d8c02184443e8ad98b820e64547ca0b0cc5260e4388983170927b62e78586930710dc024804d130627b4275847f053a21424f6c551022b0a5c08a8858930710dc2a88091010a020c25986670f6e1ed43e387cb0eee1dfc2288453018627b426b88690862027c4c180f110ca0e6443e86590da21aa419d886093071ed43e5877f130527b63da87cb0efe10dc024804d09d611fc4c149eb8c82170456c443790e2024404280830092013443a84e509d22d344f6843701e211d4240829110da219444284f10d2a22344f586690f6a1f2c3bf845107321b64547887d16db1964366443790ea27b40488437110a11cc43684f116da2e123c1c7930f761e0c5884b6d88e621b443286d70ca62a3c3664b678ba22d9c43c4a8f8c020224043861110fa0e6422887850f661e945478594961702240438a8e886f1a544468851086e21d404886d916da1ef43d987a5171a21b432d886508de1b344f583910c0218445854b8d8f6a1f2c3bf8b8b89e22c425b6c66110ca12344f58b6d0cd52e26379863e93db27b45c2c695111929a6577865093db27b434e885c93d716e42e089eb10f927b60618091010e0214032880d170a2dec36886490ca6196432d888510fa21b406b80d909e203a4049845310ca0d6c534877f0b8225cc4f64b8794020a223cac7970f292e161938860970700440878b4897031b744304b7f8c9a17b25bec5d10ace1622293c6c50bd90246293809116f71b9c43040918a4e02444448b0d8112021c3468715961a2202048c715012201a403284cd09ae148a525c65714952de6300863e96ef019440680e5011a034a5bac6f910c11c5638a85278a4e2dce4448b6f8d1622325b6c08501060a4414b829d10b2214423a8b5f816e03e259dc5c710c9149e048806900ca133426b852695fb0d6443049d38aee274a57cc31d0d9d1f2604f87c89567061455782648e871d0c3c94a2581660a0a50ac2bd016e0b0a3e4c37508911e8658386508e2b14544388049009a142c27486d9012f2c5c04b40a98f6a1c543d087008123013402480910152142c28a84e4815302a443484ef111a1c342dc8089010e2d2c31f860110c228543e487150f321ed433188850bc2176c354886510aa21e4183837910b206142c04a15810e02145a186b8938711ec55947378112021c31e472b8bb6190a386c089010e2d2c321470b885e277c3ba4703814a09a2380c1ab0b2d16760c28265142a276a295ca2508611226052827595fa19a20b3c56f0bd9045604380850522279c43040a98122013402484ed0a0213aa048c06900ca02445af852881230134024809109da14142754091812221a443684ef096601a4032880d0fb22d7c43a85230a56125c24c82750c8a192432986bd0d922214244859d022a1ed43db89c30e2a1c2c3bf877708a610c4061809f015202740b38014822b021c0428b3b15f102a613180db10121f543da87b70f721c54385870d0efe1ddc3c9845308a210bc218808b06c2000438087030e5602a408a85368b3b036c44284ef096620343ec8859052e199c3da87b713861c54385877f0eee114c21880c3013e027400a81670e6d09d6032806916be148c24b886910da14ac04884ef096620343ec859d0c9a2db4442848916de2dcc12d801501b2270c3338087010a020c14880f110c209d436e835c96e72164442864d09de12cc40687d9052e199c4e189a116e5270e3da87b70e2a1c2c3bf8777138611425b9c06700962174100869b0be622025b7cb5f0a56122406d8869110a21b443a84ef0966059c12c8859052e199c39bc85910121f5403c87b50f6e1ee438a870b0e1a1dfc3bb879308a611442178431011603241b080a700021c043818737029e14da5b6c869096602140418065101a01243ec86d716da2dbc0078259017e03645b8c0f1090d2dbe36b868310da12cc2ed887916ce2dbc30d8b6910f92dbe326806700961b3c2fa82d304012db6326886910da019c406867f090e2ac415c886516da2dbc0dc8b710b1221e25b8cb6106f221f421785b30eea0e444d64b6f90ca1934436886900d220340098175074e16242d9887916c221f25b6c04b0fb205bc0ce4b6b8f0e2ca63cb875c8b3b0244328806500d22d7c29184990a56021c042880d0fb2218436e859d16d615ac2b68569002a22045b68489165203bc074809c96db019440680490fb22db415b82ab01ae) (ReplayFast.packedGroup 6 0x227c45b837900721db6217876d07712b5e32b8b1713ce1b7c2278515083e1b443668aab15ae186403b813f028612ac258846f09a22c2a594c657162e279c36f861117461d842ea86cf0a3e116c2da8a83806a2a0a185c657162e1b7c4f386a906160bdc592882113c12c9630c8b19865a1b3a58bc51d13810c2e18589b68677008c013844886170c2c30c86170c16279c36f8657089e2d1c19d8515083e13443688ad700ee04fc0a184b108de2c2e1b483d486772d1c09686df13ce0c2c30b86190c220cec02c83091042195c03b851f0da204e40a18a4913aa139219dcb47025a12cc585830b0c32185c308826313ce0c4419d851f00ee002c3e9883d104a20540ce8a2315ea17141f5882915b620e4587c18506f21c3a56dc5db0b1d0cee32b86df13ce185c30c82e50da20cec19586850d0601dc56d84730bb6209440a882910720a4c2ce4b0b8cae1b7c4f3830b0c2e098c2f086830d020ad423b8a1f0d4e190c096821706212bf6116863a86171b7c4f386570d9e2e4428e851f0616142c50f8afb86622b56116863e94d3105c2398446943f10541f486a686170ca4184830b067a01dc3e9805b0d4e0fa431f49e7889e01245a349e180ee271428f86d0937b211403b49b1973a11ba3e1c4ab095a0dbc1ea47418e820722391c7c30e4526861b283d49323008c013844a930701944428879167601944428097099a21a42598b9306f22192404cb190efd1cae3008700822b1b7408a470f885e287c2c04091886e114203cc6d71011019604b8091099a21a4032887d00921cac37588791306194c58b8079165a1c3a4c1c09701221334434872b10f20124263887500ca21f4259888d09ee2da203cc09701221334434872b10f20124259865300f216e4432837913622b52406c6530dbe1a02048c091101a176c025480d911221e4345888d1396182c5d448098ca61b323eac49b0ca11f360ff85f28f3b18242d6406580ca175404480870c1218f23b8c3d10bd9022e30d86cc80cb1754032865516ea1a0203cc6eb0d0101960248b6700972dd45874049812e0244032880d10da107c03c88850cae022c23d804b08de29a4436809100f2221404b804b01161f34048809710da107c0248079110a195c025846f0ee221f432680c30116219423d8851099a21a43ec880d096626442b4808d10f22c942de8b810f3a276c0bf87d510b2029414a8289169a10d23eacb3700911e763ce87b30ef210ba3e6c41f0cae11bc23d8065101a01a40268bb28ee301a402689bd0ade2ec2025c86d00f2221432b880d00d21dc41b6804a8ee301e4442809710da195c20f80910ca21dc42588baf05aa0b3c03c88850092021c04286eb15f91dc64368079110a195c406806906d2012e02583a88e631eec398408b8122025c4368079110a012420f865708ca0e4423484cd10d2022c430475f96521dc2045c065101a01a402686ef171e1a143408859056e0ad42dc885101a62bbc42a80a5176219442b4856f10f221f40c289e08093022c03c888510da0124026847308ee13b2045c88901161d7c3e6869110b91f3604b8079110a02444368657083e11a42328087010a1f6440689a106d20d8c2588449059e0b545bb835310c11d7e04b8079110a02444368657083e11a40458465101a01a43af80cd0ca226f41b683a88eef1be43b0475f8cae107c23480650fb22034034804d01a602342248657083e11a40088651176215a41c447378df22a022d4c5eb0961022e0488079110a02240428049009a2e5c276407990da01e404544fd87222d4a27dc62b0bd903a604480870c7e190c30485cf15f5022e4c18b7280f321b44c180e90cba21844468097098e21d426688690b52199c3dc87bb0f9a1ef43d987a50f6e1f1c3bb887d101201e43ea84b30de62d0c5878b950e6e16e435c84fd09f616542cb8431085e0d8404587c48b53021c04285a881d303a443645a985220a5c43088590de6279a074c983111a025c20f80910b52119423780c301d22d2c39bcb0f0b72198c3da87cb0eae0454144470d8ece1d7a2d4c04b0b52180439b870c951f15a42c3473790fa0e442dc8a8e8b5302240438b508097025c20f809100ce012c3ec880d00d201341d185a90ca226845d784b107aa18242f78179040116a62cf85a90e6d260e04b841f0122260c36c8b0b174621f44308b910c02196c08a86690f7a1ed43d987cb0f4a1d5c2ca8ba507222c16061846e9307260c32d8097083e0244044808500ca2034034804d0dca158c5c884790c021844305886510fa170433187bd0f661e942ca8391176611ba4c1c65b012e107c048806500922034034804d09da260c33187bd0f661e9458286010c22182c43e85950722122423784751767034c5d8c01101262d22582c09116f62e424c1c089010e16e44c18b0510f92e9e2f582e29703193404b806700961f64406831d1702223418f885d10c20bdc16e82db021e05ec4c8820297030c740488b810da103a618e8087010a0c7c42e886105ee0d4c0748ba6975f01940248bad813204425a9cb530bd92eae1598352975317dc4404ba780ca20340698aef01260b725d2c6dd0da2045418e828897471b645b6c61116d92e861cc8b9f88a2165421bc99b0f09025e43884370d2a025c4464437969610da5cec3a90022004c1b68b9b84c219425b2c5b90bc2))) (q (q (ReplayFast.packedGroup 6 0x1c7402340018e1200022cec5cb0b3927ee0068ae2933b00ac4ce47c5805a1f1204dc03713f5026604c809a95d7109c5c14a558de62b3a3a5c5690e95294e32c8a5286fb177c52a42418ae62baa0a7c07f048100ee03e814e803f007c1be4019803200ea5e1c6ef14b52efe1558a9896530a9c5944a93806e2a4a572c02715c92b860138ae095df00cc57743a7806e0e9a1d5c03707550eb601b83ac875300dc1d4438b804e0e2a01fc031007d105604484148177008c05d40bd804602f205fc023017d0956043825482c302140b0403d806200f20b1c08502c5273601b89cc81a700cc06940d78066035a06ac03301a906f601a81bc837300d40dc40d9806603621c3c027070d030601180c0834b00940d24165810a05920ddc035037506fe01a81be871b009c1c64389804e0e221c7c027071d068e01281a2833f00940cf41a1804a06820cec02503392b5e0428ad69703008c5c049a187c6268218ac02706292eee2ef8686976b062c0ca8202976304b42768baf80b20c6a5a8c6f314b52cee1e784a88eff0f3c2f9448b8ac2156c0af848a829b1dfc0a68b3a962f0f3c2f6414d829a0c9c5da4ac9880a0fdc3204aa38c760fe432149d18c0218ea3bfc14d064e2a8a30ec3cf0ade18742f6474f852a268a0a6c253120e2d44491877f029a1964495860907631a4c492414d920e2d44491877f029a16e441488690fd22ebc58b89270b8e248430989d10ace2b241d882a7118a199c3db87c70e9e2ec417282f505e6099402d817f0c860f9c2c74bb190d20d640ac864315da10521d8c77f120e2d44491861112562ebc1d84b17975e241c5a88b16975f241c5a889230efe18445514b51829a16e443487e90b8216f4493892104a60ad437c8a2906aa191417a82f300b62bb43214abd8cba2af23bfc25317761dfc0a64397872e24aa564c291052e2ec252bc1970b11278608d83568f77195452b47b98cb21b3a3d2c6530d9d1dfe2dc863a8eaf07bc11e474b8bda0f8c2c3473382820b720a6cbbb16761a2c0a6472383ee0b6a2c9c601034e165a1d8c35505ee0e5a124c72300c5088e17b89b6829b24ac5dd8baf124e241c12482b3054e22544628b010f6a1f2c3bf814d123e29b448d8b2116220e6427789230cb21b420a6cbaf124e241c49582490566225415388c516021efc3cb87330f6a1f2c3bf87570f721eec3c987bd0f661e943db87c70e9e0a445dd8593105221a43f4803d058a219c413852d04a61d2c48d80c505120a2c11181a7029a0ec4172826502fe07942eb8bbe876327841ac864902961b4407084ef0762115a124cbbb175e249c56488c5052e19943db87b50f8e1f2c3a787570492247c536891b04a62d425e0c3eb0b192d4641488690fd20d541ad82e502be099444a803d02fe03145a881e094db196c28586d084932ebc4938ac9118a0a5c33287b90f761e4c3de87b30f4a2eec483882910d2094c1ad814b0492246c53686010c222efe54f892294db1b4c31f84ef081214e2124c25306b6092432d81550da22c945364ac997760bc45644bbd8c0213bc3694bbb8dce2a8e49586f3072f1a2c4944227844e0894143414d829a13e427a8aa2829b14e422b814d072e2a8a38fc0470f1e1c7a5dcc64f05b92ede25b891c975f1be452d8929175e2ed6345892a9767155c3214bb1965223125d7c5e10df20ad45d4c6530d052e9609d835a973b031414a828b16d6115a53dc6f914f52e5e37c85e10f412c5e52b8922960b2c1414549e193c20d623a5c65b162d164e30086cf0da6196c32c84ef1236248c06286690f6a1f2c3ab877f0516164c22b4707808e1c1c3a54a95952a0b6a5cac1fd05b52e3e32285869703023c08e80be82eb05d40b982da96ef031444a4b6984220b6a5b3c6010da92d460d3828a969b17dc4924b4b835a165a551c06315460c8259dca5b1251278656b82dc8493196c36786d1080a147c28589e104920d541ad82f502c52cde0ff82da88cf191c2334b2d8cae1a1a594c19915312c5e36786d10a3a18644f04b0b8a2a1b5256bc1350236058a524c159021a0522514c5df0d051e86129863a866b08c42f7409b81361e82199c33500e20cca50fc5c10732198c214845693f70e9c1fa84030c79279e11a820289c3138426f805a89bb136c26e805a93ab16ec33289b1941216624bec28104fa04a405e430b804e162a139c273061620644db83071041227e2f08b4e84e7195c58b89e70dbe28a4139822d0c321b7c4f38b910a16195c58b8a1f0c7d09ce4f38657162e2ca436f80770a3e0cac09c81431492287c1398421075211b423d889f12fa176c47d497d8dbe0c2c4be865713ce26c24bec64b0cae178434182af0fbe23344be89c5831a162244fc657162e279c03b851f0dbe2aac4e2830b113e178434182af11a21a6c460489f8cae2c5c4f380770a3e2ca40a1827313aa04e4524832b138a23cc32b89e716522b5c58b80770a3e2aac5a3889f115e06f4327864b136e04b4272805300b225f4102817d02fe1c3c1bc89130d36236a4d8c683057626dc321830d04a9227e2598b4684e71b7c32b851f0d9a18040a189d515560cac4f38b17138a2b5c59489b108d211bc23d839115260ea41b68651136e09cc1368adb0d0616e42f088fb0d4e12cc44f89fb11661a6445c49fb912623c44798379007227ea44fc9231222) (ReplayFast.packedGroup 6 0x1aaa660c3fd095d32fe0028003060e0bdc1304cbd8c9e11cc19d4cbb93f620d418387e48ebb0314144875d0e4e2c42642c13b02c930562388c84952f02dc13f470588aa10de21b859887372a5c1dd430f87360e74382430d861a0c3c02d49dd8d521a9c186830f13b92ad635486a70b1204b455a4c1185fe30523afc9051232195c49d865512ca0e64608837505220adc15a88a7117e03140d585c500720a2c3af83b8996702943bd8432982330446594cb7818a229a4dac9b50eb132ce3238677114e32cc32b893b018a19544b28291196e1d344c5828b035622fc15a89049973192416e82e304260c6a65bc6750c8a0a44134817f0b1624144ae82b5030a22fa65ac2dd04260b8a659c09f014a11244954cb182760582657c5e711c521d643a800b00121f4a3cec56f0f392a661548a98995b04f40694cab8ae215cc3e34a65888e11240968a64995316141f64ca78b921992652c00b001a00ca651cae301e5328630485ae993f11ac2008a9293db0e144f64c9d810201ec1de88629937104c2b24c9984a218fa52cc6f114b1325e3788c82933f0294580899f04cd32562298c938852199a648c7290f11323e0af855e991b0d8c1c44c8b8832130c22349fd8caa27f2644c0a51599321e112818510ed321620b84469907131c3534c81804a009c2c64c7f805e00ac22a4c7d8caa17543434c7b86ca31e61f1838898ef31742254c738d2231ca63ac6f912092f062b48bc10ad216342c4862b12fe0e1a639c69712e230f4638c6f312090e4e1c9845098df0f8c2574c6d870e1632635caa50ed52cb623d8b2c98d313cc47b4c5f98be12a2633c58d18cb20642f94c638aee1942630c0390771317e0a084ae98bb047404780ba98b7199c3df87950ed13166379885e98af0e441dd498d8b8606ac4c6866498ab0f8420a4c5390b20024006800b0f5d31464388904976f12f45db4c4f882e1122626c5bf0b01289e51382669897002c3c34c4980161f3a623c2510c8531161e4841498870e0c2214c3d987a0b145e2498f8bf6263a620c379077130f661e8c3f8d2e25c2299c75314ea1c443a88abf014a00e41bc8997159a14cc1de4c3d8e721a5c4828697111a201c567422580f601fc0e64221844208940e24c3b814214aa61cc7eb0fb6309615b8657184930de2bb81f50bdd30d609d8358986700340048034986320642f74c2f8ace173c2c449e993d20992616c3fd134130ae2ed8586985317442c34c2786ea25e238dc4bf09761c6a612c47b0d0928760528a1d1605103625d840c984712d44cb4c21982e18e23d6c5ff008e1eb260fc4730cae1a0260ec87b10761c9260dc1850f931e6c53f85810f9209a2206c40d0a6930661ba8586982f2bb420a4c1589c21a9a609c9ad0f69304615b8904981f0c7c1434c0d814a12d42184c0b8bb61622604c2b70d11301e18f8288980b100c1d34c038ace174432a85ac9803106c1c1837297ff105432147078542199a0a7c707029d2ff62ea868290e312045fe4769810201f429c401f90e20034004800b0ec9000600f80010ed12ff615b868497f7194c36847398d2e1a744a4470989661a9a01dc03b0e121ce21bdc4bb06f610ba5fcc535081218e25fbc8ad0542230a454c29b052e22a25fac6970d2a23825f9cbf317ea24f427f892e97eb13cc27b892c97e7254c49d84f112912fc60f885f097df2f541b6846a97db1e2c2fb87c697d702e4182827e97d3031422b4be78282044a5f2c95d0b9222fa5f1c13b02c52f8611a823902f92f7e0db85b697bb17dc4b34bdb83fe17ba5ecc3fd0bd92f5e348868d11d12f5601b803308d52f4e0a280d697a31a3c3468942979f05040884bcd92d617dc4ae430b804a0c2a599c8bf166625925e5c0710a512f260128023050114962bb82590ca1148629280730a412f1e037806b0a512f16348868b11dd2e0e20d85750ca12dae2298ae996d60a2a571c14501b1020e2b885ac807f020c01f49fb80060014130484d889204ac221484984b6107432848458d1e210634888e0907b083c2f74825801e096c412483980ae044241ac02500460a12418c037006a16da416c58d103305b440c4829892e17b2412c0b310430a0413f8219033d20761e88372903308440ce48158ae227ea408c6f515d1202e0328b2a802b1fac00a48038fd220623f7c7e510291f6640188108fa71fc440547cf8ffe1f3a3e5c8070f951f1e3fe87c68f671f9c3d947af8fbe1eba3cbc7db0f2d1e3e3fc878e8f171fd43c547878fba1e1a3b3c7e30ecd1d963f7876480ef1f6403b473d8fae1cf2018c02100611cee00b873a807f008401f403d804200f200cc07b0052006203bc7d300ed003600680768017002c03b4009801201da00ac82d002920664148014902b208400a481190920052405c83500291f3e42280148f97213400a47c7908200523d9c82500291ebe40c80148f2f204400a478f907a00523c5c83900291e1e40a80148ecf207400a47659062005239ec80b002901b6036801480d701ac00a4037806e005201ac035002900c601880148e771f3c00a406f80de0052019c0330029011e3b2804680031d9400040638f1e018a38ec7af0e391c263d787088e431f1c39047358f961e2a394c7670e691c9e3cb878682d31ecc39e81688e431cec0b440638e52018a38ec72700c5011e39080468e13)) (q (ReplayFast.packedGroup 6 0x1400182610f9e199c0038005000609843e78021004a0a843ee8253168207aa5bcc14702820b7a5acc50f13811c3e011802102ae050c078433b86761c3c403483584da1f72387c2570a931a5c3f1433b8c920cec2a4851d0a3e01dc30c86cf06521f922a4c6490a910cee324833b0a931b4436686190c2e01dc19587e486771fac19d88350c92013c011802100062b8c38787e90fb603d40788549190a0cfc3678ad18c32185c03b47e9800e001400182610f9e031414e8b868e1f13bc3f58007000a000c13087cf0046008409d80f10f2e2c44062829d17190cee12b87e30c920c7418f88070d9e182c34d87fc84c31924130833b0fbe095c3f18ad1106a1fa4387831d063e201c36786d10c32185c28f80768fd3014402786eb0df20c5a387cad106761f7c1308cbd0fd21924003800500061a0c342889f0b72176c2ea847b0fce1e1c3fa878f0f2e0a643874a8188ee1bec5404ad1867633443ef47f18c9219342d687518b6618540dc470f80720de4351c1ab050e1d6c3a28abf1336072c1de8597047e10245bc453d819e059219dc003000a001c19d87d919aa14f2299c1850a6609a22cec47b05721a1229ec003000a001c19d87d90d5232fc3f2433b800e001400187b30ea21c3c19d8261197a1fa4027802300422b443fa859d0cf61bdc3f884bd0a7a02943ed80f901ea04dc37c81648b3b098465e87e915a21fd4387833b089e001c00280030b3a1fbc61c80a50d4614f22cec261197a1fa456887f50e1e167419d4ad184c232f466249a980e60ea23a8c70f0676098465e87e90c9a001c00280530006009423d84770fce1e5c3f880a5097a14f463647118d9e147c28e832900ed14f61bc84350efa1d5413481850a791c3e38782910c92001c00280030d0a1be43f7470f867609840038005000611ec3cb829f0a7b17843ee433b84c21924003800500060cec148868708f60a543cb433b8c9a0c2c3fa8261197a1fa432487e706f20cec3a8875313521c4429e870f0fba2b443438477086a12f43f84ad184c232f43f486490c9e001c0028003057210d425984b9097a1d943f88501095611dc65684688e1f193418587f504c232f43f487e706f2061456885808a7b098465e87e90c9214f219dc261197a1fa4324833b0a7b02943ed847b199e1a1a19dc64d06161fd40108007000a000c0128269030a1fbc3ee82b504db094c0f542618c92001c00280030fd6098429e833b0fd209b43d7870f0f2e029464087f50dee2d6434187e706f210cc3be87ef0eaa0ad4669826896b302940038005000617542f0878f0fce1e1c0c28b5904d132060028003000e09b43d7826106761fa43878797014a1fac29e864d004e00942c585d10bbe1f9c3c7878700720e640628b211922037a5acc399007216e405287510e9a1d4c55f8aa50e2229d41dd8aff08622b3420484ef0966052c59ec5610cf21572387cccf04c2120c0018023004203e407a815701b10cee327847d067509b60018005000e09b459e87d88a7b000c002800704da09843248051009e0a4429e87df04ae20d418b86fb1502120c3cb8299113e1f7229ec29104c2008c01082950fb6120c07c815f0fc909b613086ed0d4e001c00280030f66098426b87e90fd61bb40018007000a131c3b28c81198a1fd414884b30c920de4217877513162a941368681090614f43cb8b1109fe201c368831d134509b63f5826109ae1fa40018c81198a1fd42598023004219fc13684ef0a862d6465187da84db32042dc84b30fd6098426b87e90dda000c0038005098e1d9466287f506f2192465d87f90bb21e1c38781850d5209b43ef4cbb86f210bc3ba89df07322d842ca84ff0c021b344034c818fd6098426b87e90006001c00284c70eca12cc37686490c9a014c0128685090614f43cb87e718da2d6427f8807190232ea5acc37916b210ba66ac6ef0fc909860018007000a09843ec8007000a000c3f786ef197e1aa2669c1850f0d334615587e4999f0adc3f24c6d98da1fd2664c0750661320632486d70da20b1c354426184c21fc43f5804f00a61a7c2748c8109de13dc40386df1991332e19386e30da132063f58261009e014c34f84e90c9e13b419d800700060014240879719961f9c64087f5199e1e3c1cc85bd004200945f48785133616640d381ab0fba079c15a87e4999f1fd400380050006333c2fb86090f8d333e3f586490c9e19340278007000a000c2d785ad034e0e441d3807308020fec258811104ae2e743d74ccb8cfe19e434f8ccb199b1a2c4034ccb8c9201440278cc90a32146c03b8619164a1b3c1948317106a27ea664c6490c9e001c02989cb15561b4430c861707aa01dc663c13f096132063268c8084c309843f2459d800e001400185e10f0e16743f34cc58c9a001c029802518d9098637c8260998716343fa4261800600140038cc30fb209843ef8b3d84ae264634887e284c31fc432789910fd2000c002800719861f6466284bd0fd619241318261059e0b1c34588070da22cf427782b716b61e5a59ec64f13221fa43f5864900460084003805300061b4436784ef15c610145ad87db01e2055403b85230c462cf2662c4bd0fd619240118021000e00140018cc50f5e09843458807064e1b4436784ef15c610145ad87db056e03c41aa8155045e01da662c2ab1069330e3f286ef197e) (q (ReplayFast.packedGroup 6 0x1f8e2b7861f06151f7630d86ce8fb71b64367402186f2288401042ed873209ae278845081470bb4051826a8faf104431c47d18db21b423d8c4f108a51dee25e842e8ec712a43aec4050bd91d3631085190da91cb636a862b0da11c7637587608e2312e421846ab8dee1d82001c0030fc9181e23a8c4e8a93175c2d7453383fa17d21a5c23b066d0cfe0fe832d05c50c863768c82843b1b6c64141af826e03620d6c0a51966099c3a68753154a29d459140c9814a1dec58140778d0a1a042ef82ba80c70294299405381be1cb4145405183560e645ce4021830a172c4ed4017837216da003c5670b19001621484548007000c00b8ccc80070084003800500062d443ec40278de61aa2012c4190895008e32386848043005c2a48806802f001c002800300421f641a586e700060014003802100a2008c01287cf0d9e014c28d851900ee08740028003000e196c3f586590f1e009c3f886690f6a1ef44cd84ef0d66005c0d64053800600140038bc90fb1013e386828a804b194c37186ce8043014436e804f0fe21ffc3d28023000601440648ae3009e1fc43ff8005000e263c3d782950fb62e3436e87f50fba1eec1488021004a0ca40df834503c1013e02880230192000c5718007000a013c03187ce809f03243f586dd09de013c02986530d9e0c74194832b00ee1464287875d0fb621c45c684e5067e1aaa064c6dd0cb61c42031c0050006001c36e802300a206bc18e86cf0cb2196c013878f0fd619a43da8aa50fc5005e55287d70fa2005c22984510192031c1ce830f0e3a018c5a587630f620c8434d86068fc713bc003800500060f6657f87b2835f001400180070dba06b4367832706520cac3f180770a321a743b241ad89de1f5c3e88007000a005c00186590cb6009c3c787eb0cd21ed44c58aa5050e0a240d781ad0192031c1878450804701440118021000e001400180250dce1b4c18e832906560f643ec80790d9a2e443e786590fd603643f880270f1e06fc33487b513160a1c14481ab018a1f743ed82b303c20d1407847f98dce1b323efc6470d990f6637386d306970c9c4c842618192114a028cad100a21f7c003800500060f643e7832b0ff21fac1a587fd0da213bc1308023000e001400180250fe20a041548b550f2d1ff61308023000e001400180250cb21fc4140878f054e0aa43c387970cce06ac06287b513160a2a1a5c34b0fbd1fe63ef832b0cb6147c368834b84c2008c012828106960a0a028c007000a000c568832b00a2005432d851f16811f9e1d4846e80a3001c002800315a20f643e780710042009402885b90c221e3c0df85c30fba094c0f24027800e001400186450cb2009c3c7426d8a3612a2028c3d900e20014300805104da1fe430d87fd040627ea136c007000a000c3e782970cd21ef44cd87e6804f009c012826c97931a3c3b243d98656001c00280030ca61b8c36884ef0a3e051409d87eb171a1e5c58887850f12266c38680c50dc618040108007000a000c01283d90f5e0a5414581a717921f743dd82b503ce1e3c2dc87e78b2a0e643f34bc9835618443fc4b8d8046008415b80f087b30984011802507b12d0637386d093f70984003800500061a3434d87d90ece0c9c17b82da931f09840118025106b0c1c14147f184c20a4414b87f08feb098414882930fe32f243ef43d985560a021ebc3d707b210ba3f4c2cd04010cee28286d084c3001c002800304c20cec3ec86f30fc90cee66682610dce1f92185c1fd0bdd098613087e484db16ec661426184c2001c00280030c920cec403826d0c32185c30580770ffa0cac18586d084db1924003800500061b343678147063a09b419482a900ee1e5c28e87e90fd50cee003800500061a2c34b87d914b61d9a130c007000a000c19d88070e1e0014003800304c2200c19d8807004e008c327844b099a1a543b2433b86761fc413687e48fe3000c00380050c921b3c36886190c2e182c03b87fd0617146c34c876484db0c9c4fd42618fca0c2c4038261197e26da130c7f10c9a009c012858d0fea1f940028003000e0cec3d782610f9e1f6414b8835000e001400182610f9e1f5c3e88021002e009433487b70f7a29fc4cd826504ce06140c181870142029c3ee825304da175c0f087e70f1e069c2cc8395131d1fc618588070fca0014001800706761ebc32482e50d521f641758767064e2c9436786d106ae185c09d80768617001c002800304c21f3c19d87af052e0014001800706761ebc3f28b410f7a266c41a864d0042009418587f104a6175c0f0878f034e2cfc2cb87c70c0217bc11881be8fe31f940028003000e0cec3d78b410f6e1e1c53f8007000a000c3268027004a16343fa818504ca0b94354870f8d161f62185c0050006001c19d87af0fca2d043da898b0f7a1d143db8a7f106a1934011802106161fd41368787030a099413482e5014a1f6c5c6823f049a07143f8815f06ae03e4078870f08f203623f8c1a7000e001400187870d6610ac324864f0c9a01440278053187a1d9c0d587f90fe216bc30484030d2a080c03b83d50d521d945bc84ed09512e360038005000609b43c386b30c9219341aa835d063a055461e8767064601dc0dc828703561fe45c3c6130b5d09b6010802504d920d60038005000609843e7864d004200942dc830b0fea172441a4b41800e) (ReplayFast.packedGroup 6 0x112a68fc04909aa136402d4d1d899612ba68dcd17084e109468cc7d90d161f2a68bcd1312e2345634789489a271a2c34a89469a2317cc2f682350401343e06a81489a1b01240058009001a1d9a683c5ed1a0e17c2685c6450d8e17b2684c60b0bda17c43678d078aee341611982009a070124268830d0d513406095827e99ff01243778a2099fb06ac2e285988fcb0ad437c87e4879b004c1e6820299f701241e4805b099204042554cf984be09743d74cf78c4e1b52600c13d180133d62e785ae99e7171c1bc83b299e307dc2f748cf8b76233a677c50f19db185c3664ceb848e18fa674c32b0652314a068c0d100d5339e0a1809c99cb0fcc62a428f863e0a3a671c0cb00d5338663988c099bf18ec107825499bb11dc2324cdb87a20e9a66cc5f7119932ee1f283d4995b23940c288aa9957050c1984c1d80aa13b2600c09302212bd6024800915e92ede5db891f097224f25efc3eb09d92f66094831a979308cc2f74b738a3a2dbe31086cc963f188c36749b5936a268a568c0490016003400487d8950f08e4394c0490e5127ae2fb860b1269018e14f80628b6b19144f545b18092047402d44e78b6a16c2271c4e300ae139a031c5cb00c50c3e017830e950717045d047f78fee307252ac40517b127ae3258a54933f196c54348898c2a2f22442c57317bd1f362bb87cc8feb186c3fa475f8ca61d7a43ec56b180121e61fd8b1e8fd305e43f4480782da201a434c093195921962b78caa90c301240058009001a1e3a42ec0490016002400687ee90b30124004800d001620c242ac04915051ca60058ad08e2b12f4356cb310cd50456394877c81d30bdc356404980922192044c4bd133d021e0dc85b2810b0974328404990c2012438a88790112021c2ed86f90c85019e32d84170ca101260338859009222240748089010e1b9c31f80850c162f5a024c0e900922212074c06710b21ffc5b94067910a03a4444804911121bcc6398a5b10b901260248375022a27fc25980670cce2cc4434472b942e10ba074c8850e2a21e4044808716de1b9c4f582970c7e190c074866b0bba21f43de885513361caa436c9a10951012e40c82da8093012438a88790096161a024c71510f201242ed888480931c5443c85cf009221b443e83990b721c5443c85dd10aa0a6c33581ab13612d0e65d87b480931c5443c85db0bba221442a829b0091223600780ba80931c5443c85db110a173c43e85b90cd21ed44c585dd10aa06ac143831d0f7a266c227804910c222345b9865b0dce3364367488d93fe1bcc5a1888c99b318042cb4a638072298c3814cd785ca1ff266ac5db13e9334e052829504cd33461568280999f19643284ccd8ba219543434c198df230225bdc6530dc621c24c1c16d033d1c5638a898316f6223238acc190e29281e20f8a068e2b22244c18715111902161788084998b182c3738cbf864e1b3a60cc57b197d29e636e8a78940328041454b5d84ba0b6a4c1c69710ba2d7443082f70af6260c357473f85161cfc0e44b75890231f259ac67308852c7e1b483a8963713fc57f49eb8112021c4f54b138ba21a0a4d6c399135a1daa586c4250ca126e621389b8933f30642174881817a0a0a026c3d10951012e025804d1112260c43086f30d4d0db6151899e812f0db41d440698cc6269c2c04067899a025a025c5670ad20134444804b0112021c03380690c7a190c36c86288097012c442856710fa15a4440804d1112022404385b90cc61ef44cd8865161a01241cc8595166a1804589888c961b15a4440804d163e2222405c10f05c1030607780c080cb1a3c00f404d96de2dec586404b809621e42b485670bb60224043806700d218f432186df0c51012e025888110162c6a025c04b009a19e404480870c7e012c026867900ca182c44686a716b901365ba804c99870d9c1c64b65821e12ba5b1c1bf03c9013632286810bb621e432286810b721a14032864b0112021c02687610bc221f442a88651612110c43483790c7e18045b28581030a2d8a5b2c79913be2d9238ac089010e17dc38a4cc1813e038a584c367071102160438085161132fe4c186a68b6b19142da4cbd81ee03e404680d899772a9457f4cb38d2a007a652c0b7088d1f7632c87dc98f325fc63c4ca384ae09f4648c2f905f6016a640c32d03fa188c636c6d5189f19142f74c3d8c920b74171812d0426016a619c417186530e62138517021612aa619c4730885304612b8a9697df1a9c26e8bd585fe1aa25e4c5d7178f06d42d74b8d8a3e2d5619586d096971b743138b4186521b3a3ddc6e30f752a0632b8a8093bb10646608af690a32144005800d00121e5a1b0c36108a1000e00189dc9647000c608430d80060c3257ac00319492bce0018af2956b000c55a4a6580062992568c00318652a2e0018a8a80db000c0364acf80062f1a035c00300d500ce001803280df000c0374035800600d255bc00317a900de00180369063000c4184a5580062fba270c00309c1137600184dc92fb000c4be4a2380062bd2510c003159d27ee0018a229357000c52a4991800626aa02dc00300b5263e1f183d28fd3084c3f44811823e0442403c21104011ffe18380268ffb0a5c4f447f58ade19642db47f180062042110c1610ac106a60d482210b2d037606280dc8fd72adc2194021814a00823f2c5e10d11))))) (q (q (q (ReplayFast.packedGroup 6 0x51c09f84ac9bb7003c0058855022208cc257864f02f9375e03980750671364e34b88ed11ca17dc4744d8d823a0442102c0731b1a01d4102833893bb31cc47642059b2610646c6807500e6003c28c8987095227741e083ff022201541028013071216142b685dd0b9e367c32486cd0dce0cc26c9c0131b26375a3f5c7eb0cc52b7620f8adc9baf363403a80731bae0ce26eccaff1269375e6c680730026003c6df8dd58222015c1c34d919b2224826dfc5190959363603a825d1b1a277416b8dbf0ada16142ee85cf1b3d370e2c085f711a2061445c4dbf9b1a277416586af1b8636fc1fe87cd1ba7373c6d84dd1915219926e7c68b0d2625a26e6c2a9152d36fe6c68419002636fc2544dcb8bee23fa6e4c9671b8f25646e2c5f712d9370e0098d891b7f0f041c44da18dca156a6c6c0131b1a176c1c54d8d80ea01cc00983750b7236ec2e7838707c61f346c68da109de144c2818dbf13560cda6e0cbf70cd536fe6de8db31b3a25b448b893908da25a26dec96f12e224ac6cb89529b4336ec009838707c6173c2ee85850ada097403a8da10959365633189609b1b146430b8d951b1936ee009838a9b731a4c4b34db78d2623fa6dac0751b3d36ce34589629b632f344b84d898a3236226d7c18500d136b612a8dab8dfe18fa6d4c95b108e221c4b188bd022e23526d3c971127213dc4a84933929a13dc4994da58ae6273a6d1c603173d368616b8d9f837a05f26cec68b1b371a344b54d9992a61dec4954d97897a2e4a6cac013083e12a46c9c3c1070d16962d2817c9b2312f44a54d8f895a0b2c3574d8d8b0a15b412e8013070e0f8c1f384ad080e0b5c1d585a702f9362e3ac87b70cc6228c3a78936950b19645424d898952361e20c838a9b0b0c0402d4d8387ce0e1a6c0c65d08d535fe083812905c135f6004800d1afa1a443b34d7d8242015c024868b1a9e35ee193885c88c7041c32b841f0956145c231845d00121ccc6bd86af1aed35ee004803105ca0bbc092812918a6111c079880306da21426bcc68b1a9d35de6a78d758d162b426b9c05b1ae30f242f6413d828604f41714d69827a024c06c4a7d8b7635a42cb404d884a0132151c2a314f9353e0058d4e99371bf464d4d6f883227744d084ae944f112c04f8a269adb18fc31c8229041e177412a4d6b83ea17ca6b4ca090cd1359e30d86d49acb19341404d6386ea286a6b0c1990ba6162239ac7350f69181e05b86069abf159c2e985ae8fb718643ed4d5d8706356e2b585869ab3112442680ba969b24a45a689208a9318442a44d57874600da6a8cd4d1aa1355654385b29aa7151c2a2863e9aa3051c202823b1a9f002400687ca9a9b10140a3823b0015352e2fb88fa9a9317dc4aa4d4787a234426a2c3a3074a002401b4d43801a002400580148b3f277c42c859f0c9611ba6a0c05b070a110a69fc5730ae200ca69ec97d017a01540cf4d3b8bee244a53bc2a5007219ac53b80de9a730a9401c89ee9a6f0fd41d34d35807e121407a4559807e03d40788559090933ee2838cfa9507096c12c87ca88db180c5414005800a198a233c46708d934ce31a821a9a630c14181805a9a5b34b42554d2f88322bdc696c4a9020e0f2402d4d2b884a109c3c74d298cae11cc244472385fe1c8a658c29d112515962b28cb10ab5335e34d869911c1304635486a709be0c32579c6ef15e530162d78c050b652f9e30b800a89c3105c20c892d09c21a7446f41fb83f6002a5b3c6dd15e5231e35783410d4d225e31386ce89c3105c20c892d09c21a5449d44e1882e107420d8015083224b432784e1112e0b6c0ff86991269225e20b889689c3105c2708897864e23d2270c41709c224c446388970f7a266c20e841b083224b432786470c962d9c180868f12712d9e00a805b0322084c2c48c2f02fa0b8c2dc8933034e2f9c5b38596918f105c20e841b002a1064327864b00ae01644f68a8b126605fc0b68193182234a466b88c69a530b6c170832f0225349e17a82f300b5348e18082ff00b5138620b84e11276106434a892c93d7192c2f744e1882e27ac49c86d9168e1aa417f84e093d7348c20b89eb0c9617dc2f789349a4b17dc49c4a1584fa28541414d23882e107420d801503fe24d420c86991259328e3788bee912f225c3334c11882e17044844897882e0a5c4638291053a23d444b82f11821324616b8d04989718343078008987b30f42ba85770f0d30f62f685f3046a183413448b7916e22d42e18954916f16ec2e488b68093012461e4c498092328a5f7c04917dd000e024800296470124591430d80920c32579c04915e52ad60248ab494cb01245324a8b80922a2a005c049001500260248008801b012400644e18092138226ec04909b9288e0248a229443012451047f180921fc24fdc04913f526ae02489aa932301244c8403d809200f24e6c0491399016e024805a93bf01243948009001a002c01b84e6937b012426784cb00b51e7e05b8125024e2a5c32784468f3308640d147418ad615b43e747338092003462443ef8092146428d89bc85df0124648426980920034625424987fe082e20f84b1140e12a40908c00838b023406941a9828e1cca099c7411899045e14981ab0b7e06142c087990f3e277c4c587130eaa165c2cc8287051606a40e2826504d20fbc099820b022e09241774d218712) (ReplayFast.packedGroup 6 0xf3c1078e090c7e389e3738e52871b10941c646ad8d5a200a6ebc2130d511a9614d898c8a7f1944292825b00d50e3600883d107190cce72d8e27040a1a940a383331bae0ce4294823b045a14fc6f046a595f6392c7138147040a16142898501001a3824119822d1be2264410d86a515a93976264805a9cb7392c71381470a0a1b0c28c800d1cb3382456a4cc380da330a713c2051c9600442128e269caf2494349892a9c9b04ac09682829c9708147258e3f95ca0812510c6dd14412bee1028e4d1c7e051c24b8afb1c4625fc72ac40500191dfe0fa800b0aee1dfa729c9031ca31a4446c4e4f85d6230a5fbcbf7120139361028d511c9713346f84ad584762b52724c6f91931391e2338c010961391607982ba9c872b44720c00d001600245f64e3f9aa210641028e230022389e1b2838c9c4708141f583889bfb01cc09f8df5934212c26a8c20518f30fac1c74c6f8dde3092463c30d17350e361c684b0894324a45c9896c871b048409f8110840b0814463838d18de160c2c28bc918f212841c18df51aa237f471b8d189bfb34bc57b81f7059617bc6cbc62f0435354620c8d510d961b242f782d30ca1354620c8d2f15ee07dc16a85ef0d8e2a7263cc6af05fe0c04164805b07c617ca250cc79028e0e344638c6f0b062f242508e2f1aa131e6463838d1c5e31e2250cc6f0b060e344638d970d961b246c785ef09420b4c54e4d8b85de0a0a637c38d1b1610646fe86af05fe0c041658c6f00b537f67118d8b071a37f471388c71bea31ec6a8cd8f080a35d46a84e23871a37f446386cb1c45389e1c688c70476388e63d8d8e9bfb37f46c54d97840a231c1c689b9009a0c9c3f74d8b871a231c10283151bba2d9463c8d8b1b1e1014006838a9b1f17b42f8864b05ae12ba6c5c23b12fe01b263cc4a9095a192c16b85f2871b0e3463c8df5118e160c5e4833918f237d4463838d0b062f241028d8b14aa1b0c36585050bde3824100820f0c7d362e5e48af71676044402a8d050bde182c19c4c79918e0e342c18bc9040a31e40a38a55001a20e2661c0090e66003440185051b2e21d263cc8c7071a160c102804d10712cee2138b3b00112e2609f806b084e12aa41cce2f17120e1a1c6ccc3040a231c1c68df506720814463838d1bea330c20c8987001a37f43658c7910720e22661c8c7047631e457d4bf197e2256446985810f36362a5f8c06911f50e3618a8ddd15f60e3470584a914aa1014661883980b2341a1c6c31510720034257838d0c962e2602c8d1095f708ec5f88d06918f08145c485851c4e231c7118afb0d4e1abc17f830105ee016c1f18d8f0d860cda57dc2051712231c57d83831ade043c71ec7d91c771a343e34afb9712176c10288c70b722bec6f14e399372387c2544afb864e2bea711c075046608b46ed89a116ca12bc03682cb020e0e047114e3780120ff45b2c42716c92bee7138375065a2bec28c850507de00340048e3595a221d46cb880295f70cb471389b91c3e383442e48c795f6231c6f84a2584b628923b7c96f123222fc46b89651276229c1cc876f0545318648988b912be24d463088a09c6711bc232847b10d138c664c805a9c5f0f8c1b283869c5b34c41414afb95f60cca711c21b00b531861cc8c6095f7388c3658e270a32141470486c315f538ae21284271c531f6440187d31b2e1f3a713c07313423772712cc7311dd388e1028e23084a109c6ed806b0661388e25584a9027e33244d04de58a522b3c20283f706fe0d9c02d866d19312e265c48de5040a35bc0878e1f05961abc6fa8de3065a3834710c00d1c05387e4d0836500dd37965c484191be21abc353834118f637942544e1d995a230270dc29711ad38666a4895e9c2f0d8c1d34e15855a09fa704c3e7082937f620c8c7b09512e265c483151c12363c35386c31bfa377437983369c272a943498e11922637666ec895e9c1308146fe8e091bc5383e5f687d89c130c546ee8e0d1c0d37f65c48315040a0cb46ed84af05961abc6f14dbb92e62402336c66d0ca12e2618a8ddd040a36ec7048dfd06710cf63798b89067a1ac26fec3151bba383441c8dfd0959382618a8ddd06720c5470688391c11383628c84a91c171094213806e9c1336fc703c00d1c0b0024701cbed15a138062fb878a9073003400488390719204640886ae9bff37fc34b869311d137fe477869b12d537f636186a69b770c541028ddb1b7612ba6fcc08f1b1937c65eb88ed0d3625a26ddc0711b75364e6c98db09bcb1b0c1994ddb884a109c0364dbb87160e3c0088838840b08146dd8df5001637c46ed8dbb1ade0b2c35782051bea002c1968de29bbf062410d4ddb840a36ec6fa800b046608ec20c8ddf0ada16141c285ef134235bc2548ddb023e1abc00582330ada08ec2f78df91bc937ee22d83a69bf308b411d86c30a0a37de20a863e9beb051c09f8af69be717dc4af4dc59b8a259a6efcddf1be315dc5e44ddf80e236ec009800f1ade044402b83889b7708140098ddf1b7615b42c28df1001604340a384ad13420f241c34df184ba08dc6f7c1f902f937b6196832f001537ae34989569bc736746f14ddf840a377a6f4cbc50d2e23b25e4c23b1791379e45f896f11ae0a8445f8965131a25ba6f2cbc51bc7373c4b84de18dfa18fa6efc01307160e1c2b6858500ae0f8c6edcddb1bbb)) (q (ReplayFast.packedGroup 6 0x180c5054ed388fe3292768c60317413b3e4b4894f0ef62492766c4010751024e0498032947f107c51f4ecb8c8e317a764c5470a8a3b1e6b685ee9d8b20e47334763879e1d8a122c24504353b0e751885c8ebb0f3c3ae4ec180da217275fc3cf0a0612a2756c8f31d5a240a41ccb4710713af625584af0a32268215fc03d057e0782465c9351622228244dc91f11962c5444d483984da20e24f0c5e903ea12b4080805a84db146c03980670e5a191c13684ab07c626843058e8a9073019c41c841913c2141475584a89d6700240828e9d00b53aae28286e51d56389e30586d294170e6450549e1907210646f889871c12081c2c285830c1607ec2f789e11c4e2bdc35e863f1ada094412682009c4f182c2f781fb1d623acc54549e19be2182c0338e270d9d047e08f89e09d77198c3d98eb987323ade3de899b19f9375615e80f0975b0e6467e4839840e16142c180671d6e141441c8647084e1b4436a86e9175a375425683ff10b93ade03383750b7220e432384271be21d3471a862303f6376a71ac733001638d275ac92312362bfc4834bad8c9e2f846ed4839840e2eb44c388389d673a746f24eb180aa041403682009d5f02943f547698ed221ca756c77b11f1149e29384a89073160c30581fb1071330e28c8cc30fb12b5e1aa835905662b5a755c9a11d2e14643694bad840e160c7178387095212bc02b83e70a3237945d686190ca21af431f824d1d53240c34688fe82331fac08c8b929063216444288309d4f12f44a64ea5854e0a02751c5ed046a17ca750c92911aa2c544524e9f831205f274ec62303e217ba74dc10b00d5359e32c8d669d3314042444e9787fe268274ac2130505081e1038e73168e0e2c5118d869d271a5c46c4d8798e62362103cd87040e399a748cbc512e107ee2bb81fb0bdd35ae2bb8d6a9d1704040858e8b00b53a3e6f48904934f269c6264e8189523a042574e8d98f6178c30481669d1730dc0354e8581661fba103c067040e3a1430585b918f60e242d085ed00b213bc28a86451a121b9c4808e898cc61ed45528e870d22236c46f8aff11cd3a1e49c896315fe245a742c56f0fba31ec27d4e83967e23f2740c1411bf139fe30a824d1bc1081e1038dfe904b0c7c47641af81f220940d780f48b4331ec1c483eb0951081e03383750b72081c32384190e5a2b842828b471c86186436786e70b42240a73dc18511a939ce2668ae09cb3093431f4e438a32146c7214de5801204426a8c4c315c105ee102890282ef15e40bd800b02ee186436786350479168647f85f7066725644908d911725081e033820718f60e241c585e300ae0f9c1f58d1d1b1209b4254811100121864125863f0d7a0262163c95b122e258c4b68939073232c44ea42078cb2184463d838907161b3c36a805700b2347431a851b0a3204445d6800f0012081c11e85a10ca108166e588fa80cf019c2ed833300ce39ec2128367040a35444de8441098639546fe836306ca004c2f08e7f1cb20cdc17982c71cd60684155827e858f08146a889bd0666019c73d842506ce39546fe836506c639fc2618e59066e094421d8e23099e004c00882c71bca39ca72cc5e1045a39643368e6b058d39fe1968e6f1cee272c1fc800c9cfb140c2034e7b80ce08141f58bf09c47106469486571c4611aa735c2571cd52fc62ed838880cf019c19984251caa37f45f88585040a39ec4c882ff1cfa26ac4db83369cfb08cc116821a9ce7109425882d70596086c31b8e729cf72fc410283eb0666019c1b28363084a39546fe83831bc610941968e6f001a0fdc20884b1024213b272ac36706ca10942f98bc912fe0b5c25881471ca939e632e84649cef0cb428c800c97e3019c1b38365066608146a889bd1cea2fc2466c29711992fc61028d51099a0dd4199806706ca0d8c26184cf088210ec4de84251bfa378c2128011063a16e4196832715ba39bc006816501b218dc31983f7150a12c42f182d70596086c0bf81dd032a03cc5f84e7583ee17ca739cd3304362b543178e71880e0032737c32d065e003428c8617080d392e2ee83889c7f24d427b894e9c47144c57a4dfd828e37f24d4c65d0ca2097c12e8ab680cf081471f84cd00ce26f41998e230b0a26a41798251043637d60fb8de295df257c4c688b89353081471f84cd0666388c2c285cf0b06130c03389bd083239a437f8e5913520cdc32f8073021a051c7258df493532bbc4d483369cb301d472c4e6d8f1601a43e74e6b84ba0682725c1f70ca217bc31782c695df0cdc0a1814708cd019e71185dd00cd269628a8add139a2e42033c2051c7e0ccc7118583137a269419982051cd238fc1978e230b0600fc2618327099e059422083eb0b0a362c15e80f900ce133448085cf063a0dd42dc8dd10f7a1ed455f898b18c21a343a7c93911aa1d3c45240678832196c28a806715de11a24d2c1f713492b7628a8adc9b17095c6c54bd585ae12c257dcd7d15a10b4e5ea8990858f0b4c163821a94ab1afc3284333840a2bec2c183331792392c1c68a55028e0032734c43b15c9392e725820515ca1334733cc73178a23b2732cc731a19392e1998afb0b06081472584970d9617b2725c333040a0e347258e6389862b92730c69111d5392e1028333071a38fc2668e4b1379397e6868e5b8d222b42725c33315f6160c30585ed0bde) (q (ReplayFast.packedGroup 6 0x1064717841f090a328c03387cd05850eae37e848a8587107c20c84851d4e378a103c5cf0b0a109c20c817106ea16e41c38057017e081c16183ab0f9e00c440187af00660a5c33487b7142e2c543cb80f302be1fba1d5c099083238bc6d0838707ce016402b841f0756193c325817100ce10fc18d86fd0916140c6f7443f9b42193c32582dd02ea128c6a8855b0c5639f2161c207084e10641ba85b91c5210641038e2f01321f346f1820708320e1c1f38e2f0b0a193c323864b0132019c13689810e5a1b9c28c8dee840f026465180990d5e0bdc20c8171084e0e1c02b80bf06ea16e410387cf0062200c3d7803300d61fac052816501e61e5a103c41f0832026435782f702e2109c1c38057017e38bc2c283750b721f345a385dd007e0b0c2778c85040e03cc061843f0f6a37046ca8915126e25bc7688966887f13bc5528453126a1a4c49d42078ede24041038dc0858700fc20f8419084e02fc256810d05a2059406c80f3083e109c327864b15321dba103c7b70f7a285c55f889b08da31820bbc1ff05c505c604c806704ae081c0b883eb088226f41778b691b1505c610384190132095c161854702ee10fc33f867307120a04328805902e217840cf4177858617541038419088e02cc652856501320b0c2a3806718f60e242d08d1d02ee1e1433a8ace8f0b195c28983a910d211aa33ac2c30132081c54884190a8e019c2d08c7b02ee3b7a30ec91312be26b4630417789de106462f84470166329412b865311ce146432881770f661e3c3cb80150af20e645f48785133633f42f08c3c82ef194c3e681768acb081c161847d191602e403384191da602642a38c7b0712168462f805907ce140c30e85e10dee067c5df85648c3b095c00581f905b60bc437b85648a8f095c2c18585070a194433a8c488587026454882070832095c1ba8a77087e330c63d83890b422d9402c83e70586151c30e8e0f0832317c54882570ae611743288ccf091a168c2948075136636b40c58cd09367095c1788dcc8c3b317c30e856f13661174294454784ae16e42f185471dc605fc0c58e6c9dc7178c668848d1c7b14546f1454784ae1f343e7878b00d205fc75287ee8587081c20c8a77013210fc66185a107120f9c02c8c7b18be2a4412b83750b723b4c71e85d71d1a151c0cf882105060bc416145478a0615cc00585471cfe05fc6e4820500d2256a71ec067040e106404c8a77087e330c2388ed318f62d942d08a911d4e38f476fc7cd1bc538f62778ede998716141c28d8a94ef026454882070832111c652809f0166330c2e78c7b18be175c7468a770ae601b471e4a778bae16e44d48dc91dc622f449c891714ee2292771cee30bee227448788b514ee24c2771c913126a228453b88b89c7b1f640378e409987081c20c8447016602e465280991522019c6618ee307c6317c25484ef1c7a1f3c03687d900de1e5c6bc8e838f1e01bc03687b311ce3a0c6a14e3d8132081c20c80671522329422380b90166330c77183e3007a178c62f8e3d0f9a36246f14ee384ae0bbc02d82db03e607dc7074cc384ae160c2c2838515160bbc6614a77818a29da76fc7cf0f661e5c3c780151d07031450f4e3d84ae062c00581f90362092c16d827903c1330e16d81f703e638f2103cae50132095c033820719860e2c2c1845d1d06176c242445d883e11742544e8380ce0264103838b070e015c2c285831d063a9c5488de29dab0a0c077827c9d9f25b44b88963127225a448b8ed50cc5151e28185471bdd3b0e03a81bc9d4f1414396864709513a0e6d08b6511021f340378ec29987330c1c54e358f6e285c7674e2b8bee240a6f7c00b1aa22f84115863e86670ccc4ad4da1821a141c2564cc38bb6330a6a8cdef0015330e2c2809900ce081c5b28a9104ae0e1c02b88811302378c5b287cd0fdd2a6648088ff1532069c0be87ee9533198c3de899b1d0526061c383e7179e2602440c25705e22a64440498184da0e1c1f385850b0602645b2806706ea16e44c0865109521b1428c86bd198618fc6b6800b045605f24c0c5b90c8e38ac39685190946260471a4bcf8a0a368218ac60b1ae5081e12b83e3062a0bbc2c282db14d6362c08785b103ee07cc70f4099840e17546a882071d4e10647318edf17e231ec02b805907d63b8c2398673095212bc62f8bcf0a52003c04c80750c1a3b925e5c07517953b9610085f09dc7106474084469dc3192433a8ee1043209fa6a8c2071d4e11f46458e631aa2106463d8e809dc3192433a82809dbf019c1038ea71cc610643298bf10dbe1cb463d80571a3a1b3c28d85190c323792753c38b1cc7176c10348df9d4e258a41cc28304fa0ac405e433b8ca61b8419d42079072081c2668ae4840f081c2e78e6711be38b6730896c91bf019c41c8e69040e398c57288e7137a110426783eb0b0a160c2dc85dd0cc6394c3de899b1dba180471688df1db7258c49c8a9f122d38b612886e706b20d5410d8e2d1db605541604edd8dce326436983f71c113b6e30c860b0c2e002c1044e2d9c5a0aa43248be30e59239e32d8add1616100c1d448df8426237c30085ef17ad237e34888db11ce2a7c46f4e639cc620e276ccb9311e53b164d5890088db23d447e846d11e1117622e8650907320e476289ab1b0d3ade14d83991d6e19a2236c4f708d93b5e31b835a9dab) (ReplayFast.packedGroup 6 0x390c18046ad8b7227242e7825d0f1e1f3c55b87870f663adc00a424382ea019c04c8171092e12cc1ba85b90816090c326825f19f217cc3e7829703ee26f4356424387d61264024849505c627240fb89bd15c105d60ba842506ca090c2544c8b8bee253a636c0bd104131262898517001930f62398e22974f140c283800c96d3095c17882ab05b608a41aa4b3f9a4e091402d424384862cac59f4b538ca62d4a59fc17506ca0d9c1038b3f1be12d4e28c851b0d9e18640064b3f84862cac0ba8365084a0d9c1218c5f167e081c2ed8dd2967f146439e800c859f0b3c735821a966f3a8c6f14b238c920b6a121c17506ca109412184a8902338ac47d43e3922622e469c88a0848705d41b284250022090c1f184af18be204244bc659112d0f8e0ba824306ca0d9c1038df08487090c5a383e2951723140c288b087c705d41b2824306ce081c1f182f713ab36dc48243e38d5e090e0ba842506ca12bc0838367040e0f8c28a850518be14640068e0913aa0d8c008806706ea16e41b68619190a090c2eb86590b6e069c1188d691516333c242803f04ae02fc0798bf71202198c58e8e349517175c5298365084a12bc083836706fe016c54582cf199d2c7633187b5131601a44988b1d11392a2e39d8d328487275427783750b72090c545896d162b198c54cc7b5154a3a1a545c33317ba17dc2b2424393aa18641b3837f0bc6016c121863f039e1af4167865091971a3446549d58702016c0f785850c32091c31f821b0d7a0b3c4e4480985de0b6a39dce6b05b509160f782448acb244c4048dd8839f07bc0e7821a87ef0fdc202863e87c705d41b283671bc6081e2128c5f0ec606c6751800c82eb05d410383e302ea2cac04c8207036230b462f81750aca1cec28c873d001527262c186508e7b194c36f8b248e7706c46f1461d8c3a24d22b2cc2d16ca1f1c3ec85db1c0106c60ba820703620f8e25483e317e10c0655b8ace8363019c04c840b060205d410380990bb631ec1c584af05a217c4305862b164e06c2231c5f305b21942180c0670132226c0ba86af0362194c36f860b0d9d06c60ba85db013231ec4e4417580ce02640d883010816081c0ba84631c960f8c5b284af05a217c4305862b0f961a9c387440b8f9a12940bb43b38c9a12945d3417582ea0c0427781b10aca081c04c817100ce0dd42dc889b08c6392c1f18b6518be1abc3e787af0e761cf4036878f0f661f643c5806f052e19943de87b5157e2a9434587cb0a2a14146a187d30732287c1c989d50766102c4ce489b84ba2cda231c5650bc605d62ee85850b060c040d88565040e026403385b908c61abc44d825d03fe05d40be489b8ec6226c4e484a5134e0b724e4cb651a31226e305851b0a2a1fac0fd80150f9e1e3c3f4cebb0f0d118e2c183010362081c04c80670fd2226c1f184a51c5e05dc691889b094a269c171846303ee0514035805b025202724d3c25f1a31118e44d84a50ec62a7417181f703fa17a402d8e3705ea118c0948acf1d92111a44dc4af05a217ca3f4c2070b061d8c04c860b0a3614143f585ef03f6382403687e903ee2a746b986bd05ea3b1a0bbc25d02ed1fae28d825f021e0cfc71b4301840e12a41f18e4b060205c40d88099040e34b40fb84ab021a12a41e7856500ce0dd42dc87eb05b62a547358d968fd726e44e482f3043216042bb8bdb17c2002a2c0c7cf0f5e1e2c3c787871b8206144d3445d8c1631b2180c0990362081c69681f70b0617bc2c28d970362026410384a9079e12ac0868d2d03ee160c2f78a870b0a26e44e482f309461fba136c2550c7d06c62b287eb060209b4103809900ce16e42c084ef185a12bc62f889b08ba0e2c3578a2316460b4431586350362002c28989051202198c70987b4836306c411e49ad943e0e4c4ce489b8fd6378a21fc8fb087e37122c0c26d040e168221fcdc10f6e1e6c47d8dc3087e16023f5c30104da081c04c80671d7a043422e8c7b1b12002c30c81f90362092c11e445d84da15942f1436d8c321b9c72c4301840e026471c8c2d16ca1f1c44d8099040e09b471c8c2d16ca01b45a38e4284db1594103809902e216e42c185850fd6003c12e85dd007e09b454c89ab19461abc17282ff06022a2c4c08c851c5e02fc2578c5f05a205f40d38ec304ba14a415e845d01f226b46dc8dd10f7a266c47e8b3f11a224941b688a0935b26b44b74a998aca160c2c287eb0bba09b46f149ad91ae24ac1b688a684db0264103825d0ca209b44d685190a0a1af453bce091bdd26b612e84a9130226840f98db4930312a425583e3020e016a3f5c207013238e46168b650f8e1fac44dc6930f951fae5a3868d0fb115962b285cf0ce91e1608682e28ceb175c74645a584be19422b2c207013205c42dc85cf0bae0e2c63d83891ade2d9402c81a50cea09742b985650d5e194416885a48acb081c2e780990b42019c2b28de280d301a42fb843e8587259c4ab88d1058622e233ac37508d9159663d8b650cb2294c6c486110a2a1b6470b8e43110a01b22a3c5730109128e0f9817c840f10641c585db0832081c1c5446d8f9e1ebc3c58daf0f0d073e0e7823c887f39ec45e42c3830a1ff2103c5cf013210641038e2f083e1214213864b02e216e465182c30f9e1ebc3d987d91a56005414b83990cd21ef44cd868d16a61f1a161c099040e)))) (q (q (ReplayFast.packedGroup 6 0x19d46c94069841231ec1638419027612c4086800302ea0fac1048c8d0986019c4de844103aa12cc1ba85b90cea175c2d08013034210fc6938251048a00343098407081218cc1ac814b1b92198c3df87950a76252c034894e858f082463c81748413173c00140998c321b4a001c17507d60264001838e83a7195c237400382ea0fac04c867b000605d4259809903a628842334003813205d40e982c71cc61ab42c2801306ca264400884d3084a04ec258811100e2197c0018bc11bae264a001c5850b0608241f58d19118e34cc00146ad82ea0fac2c282c71cc60d940e9801109a6109409d84b1022226ac09a8c01098e0d8c04c846f1c8e192424786ad017e17743834757863e2412383c03f1ba91ab61868ed488cf0dd42dc86ac83a70b1c73181d3058e398c1b28425027612c400881750242044409a809907d6016c1b180130b0a160c259806706ea16e42338bc112fe264c317821306b21ab2233c4b102420444038807307d6016c2598375041218a423386ad04a2086c6988d188d5b3b64480446787d60484276805b1802119c2a8854f19323a3a2c0c2ef04ae20e2236c65719b90b1e04c813b02ea0fac03385dd058e38bc1c3872d00260d8c024858103760484086800d00b618641238756858f161404c813b02ea0fac7178387084a0d8c2588121021a016c16382ff0d5218cc315876f1a650b1e04c817507d638bc09d8387084a12c4090858300b639d46f14243835622c20b8c9671726249204cc13b00ce02640b886530e5905c60ba84cd02e2378a0eacd8b04ae084440441718132176c63d8419027612c40ba83eb16122fc426689bd00ce25fc4c98ea31cea18343178213001a04d41218e8e813311b40ba84cd02e202640e9cdf1039f182c4bf409980ce04ec236817507d60264646817106ca16044de85e3049e10ec56e872d083212c46b484c30c92191426684410b7239d40868a77001a18640f781cf047a0be40d381d303aa372407a866312e60b1c3da898b0d1a0a2c49a80c51141160630b86d30c66101a0b8c17507d60e2404cc175099a0e0c0b884c300ce11b421d88e7013216142c189bd0882133c09d83eb06ea16e439685dd0c92012401f8d69021e127c0868e750b02059407986ad03e605f40d387071ba22a264b68a098d1a259a383c7bd157e266c630868d1272245c54489628d5b1e1c00a87b30f9e1e3c3d78eb90e0d16062dc8edd138e2cfc300861703e621846a187330f662a7c5048dd088db05d426184cd137a133c21d841902760fac033846d0d5a323423286450c9216041b284b11c8e39d42f1810d02f629de1278d2715ae0b6c319862b0edf07bc73846ad88da05d426184cd137a10ec20c813b07d6019c2c185850bba0e0c04c876f0962043c08686ad0c9227240f9817d138e06f437f807514ed272601b803308cd1dbe24f887900921192236c175099a1dbc4de85b908da16044e482051d9d27261b383651cea3a3a2c0c46d02ea13343b783eb00ce0dd42dc809902e2392c21f89bd03ee27243268577196a043c2c0446d82ea13343b784c3137a106409d806708da0d941b384b10bc6378c128899309f6084c56b446d8ede05d426689bd099e0fac03383750b7202640b88e4b1a4e2b8458e82dd05b6043c0f9846c963b0b14735825d04be2cfc0378da900d63902570cd2703ee226c0d089c68edf05d426680670b060e0c04c876f1bc6272626689bd0be6127c66189a71969271e1288d2704351dbe2668df513791ab6356825f139119ee2ed838e8c3b084c2f943339a4e0b7a121c3590cf60d4a09dc24302ea125c1f580670bb62fc46468b09071e10ec26683330276145c59b8e2286671b7c5a9413b82ea090c2ed83eb071e13346e981750486176c1f5838f098613344de8b0917e2125c033897f13261d7427d862f03ee084c294813b15c1090e3b783330486333c03381750932264430e8c49119637fa49bc9ab1209232e17f89c68c3b1dbc0ba8333098e134c4c888cb199e090c24c83eb00ce18723b7c1750666131c4c882430a32146c36c8e09001a1864675461d871e004427783750b7217742e789ab090a32146ff803f05fe29ac05f82bd01f21dbc349861c86670ccc6678e3c866705d41f588cb163a13b40958ccf048612cc1ba85b91bc6146428d8e09001a0db449b84a11b960cca49bc01106ea16e42c285dd1be200fc24284ef1b162b8c15e80f51db2234c493893716b6228a68cc65f17352c7666785051bc5232e6678175099a37c40ba84cd0876090c667836311962b746f148cb80ce05d424c89bd196a095c26682430706130c22084cf0876333c00884ef06ea16e45718d190a32390c704861906da091c0f78c85047a0b7c0d382e5163a175c0e981d51b9203e433182c70f6a2a944654b1d807e0b0c0798bf7163a371a68cc175099a378c667c24306ce004c0ba849707d60dd42dc89930eba3a8c5d3800d199e34646888055042613b427d86a89a33146c25981f7132236f434584a0999f090c0ba849706ce3a8c3ae800d0a3613344c989bd041e084c0fb813b00ce13ec570c3591d1d090e0ba8499092a0fac259806706ea16e404c804904862b847398991099a2724661825f10062e4c3e74ae187d60e1c1f58499009239a424a89bd0986330c65a825f1c961ab45704cc384ba07cc1714ae180da) (ReplayFast.packedGroup 6 0x4f46f8449d8d16240a207c9bd15ed0f8e322872d0bba16e428a84ef07c506ee0dd891687c72a242b28a550cc509b62ee826d063a0c9c1f14407865e0cb400486a487c72fdc1f1890084db15b42b586450b721cb428c851b0a2a09b43738b250d9e314c1f788610012350c3008297093909b62b5864d04da043c65a82dd0636015c09682c787aa2d92136c56d0ad63b020ddc907097a2432034c26d027a019c2c68069032606ec1968327065e0b1c1c7ce3713710b1e2c1885c8377019c2c680690326066c12b826d027a0b1c17782f1071e18cc1f681bb05c6080c6ed86510d7a12aa0ddc2ef07820bc40c9810f021a0b440dd438f827a0e3c1718203080e376c1f084ae871f043c08682d10b0606ee2ee81bb10ba1864036823d078a18dc65442c784ae0e7c16d810f020e080c2c1805b1bb601b432883c506e6196c1d6406980ce16340bf826d0bba04f42dc881900d20674007825d081e1ccc3738209020e35fc17186bf0d860cbc481865115ee0af420f80d90ab20e3c34682c68e67067400788190e660cb419382cb0d4a09546df861707e618fa399c16b04ba0b8c083810d04121ccc005851906d91cce30c824d0479103e12e8067081e0b6c17086330d7e041c328805b094e0fb2034c5dd103204f410a82190322202c0dd85830d4a01a4531887d02821b04373823d10b91a9618e832d065e1a922c1c5831c191a9643087330d4a09a243ec819101616e403482db14c6050432483f70a2a2c9436788610e6609a40068d430c020a6c24ec66914161eca1f1c8fd131a22b213bc51919d909b62ee813d00ce16e42c6817f04da1b9c315887d04ae066c0c989bd093a09ec13b83e315c21afc3288425084e1fba570c25705c6126436a865b1ad215644808663058e29563468a5512c629de48b839912710b1e163895e94ab1ef44cd868d12c622f467e891687c7095c16882031bb6194435e83e2893b095c1cf810f093a127c328865b0d7e0b6c101807500da0eb41b9487d8dce1b942ee881910fa06744de825d17620b8416d849d14a921f62ee88190dca08640c8843f15c2202c20c831d0d7e1b0c196832f02ea194400682d5079612c2136c26d15111c0630b863e86db185c369426d80ce16342ee813d0b720db40cd819304da0bbc17883e907ca101c33187bd133621f4196832f04aa18fc30089cd0c2e39bc43080090e021e1a43ec2570bba16e4171810f0932043436986010c32185c134870110c109b612b839f020e126424e805b0ca20fa443e832d064e1b1c136487d85b61b4c30c820286db177409e881914ee21f40ce89bd04ba103c0968bb100b60c9c1f482e306da12640868be70da5103e12e82e105b6041c19683271bda016c12a8617081e18fa43ec5dd103204f410a8219032210fc4058ae1063a0cb41978175001a185c1e5863f07ea21f2570c81900d212645314a778bba206428288c7042a086440588a914c60c74196832f14ce09a44c6886094c70b6c324872c827b019c09e8a630ad2163453b82d315bb15a42ee862b18610b4e16986a694c7298c49b813c953b1ed470986931c7d202e12f880a94ef2a440cd899094c704f44d58db693cf26f422549a784ae043c1f189b892c3109425584a9020e0f1402d4495821e26e465a82dd096226f4463812d07ca13b209ec0670b7217746f185691012239c09e8d4f12ca25bc48c849509de145c45dc93b105b2d0c33144958ad220244738d4f021a125412b858d0336064c531841f09562a7425883c907a2016c02489610f9512562b4880911ce353c086882d02ee1252416c31d1bcd12562c68069903201a40ce413d827a378c2b485dd00ce20b412b858d0336279c28b81a905f60bbc6b983c90c5a0fb432f84950ca120b62b488e7101220b44c985f3094a35d40a38177134e0b8a09ecde30ad2239c40485dd00ce16e445d897f021a04f412b858d0336064c531841f095612c454e8cfb137a0f241e8804909da1f3c4b0c14312c104f62b4880911ce25fc2c6810d0ad205fc40c89930be629dc1e4819d00b62b7412e81771afe34bc09e832502721c1c1c74add903229dc0ce805b04ba04b41704a7784320644170825f0f9d25fe00487329177378c2b485dd00ce16e445d858d02fe066c0c9825712fe279c531ca63084a109c0354a638cbe2a724f3c56911ce20246ba497f84ae15a44738809083e34b43458963117a245c568810d035612c469c83c907a2229402d806b019e2586095809c917722ec6f14927918e34b248ac5ef0c021ef44cd868b1db5239e307830a91a72f245ca48c7898a397245dcdb30b72198c3da898b0bba019c2b488090b1a22a40bf88190d1617bc45e88d50c1e06ac3fe8ad1050e0b94086831d05bd228e43c846e8fcf003457a87e690130f3c30685ec8edf366c4b846ad8886112c05b848c8ceb095c20c800f021e26e405983e30996066c6c54585996a26f22c1c3cb00dd119e1e5800c887f016460e440793ce35b21f1c4b107ca0bbc1cfca6b05c208cc101438f92c2249c45d891511a6228c14981ab14c50b1e45c81ab07c509162b687ee8413086418d41758f1e1f3c35287868277107c258810f03e607bc01b839f029501a610c82de80cf000c2ea80030276019c03486590e59052e212800d021a12c2034c17500d213341f58209071d01a6001820900d2)) (q (ReplayFast.packedGroup 6 0xcf4349899712490cf63498912823324241ef82bf027a046419e8a6286f7264424b849909350cf64f485b90ab2019c19e8a230d5e1a9c01286330252282c02d82ff1d250cf62f2869f0b720cf434b87e110b6236c6c288dc867b16e42ac80671782198c3db87bd0f6a1efc3cd8a171336283455287950ed20cf475a841f0a2e34bc205837b0c1e312c624880288170f2427e8b6510050dee60e8be71b1e0f444018e3703fa348c405433d97822cfc2dc801d0bca1a7c1bd8b15067a1ae418e840b0e4618ac3534723983a2f9c3918057079230e46b9433d8c020cf402b8059079235cc4e98c3996ca15d43d9433d983a2f9c6c783cf082a0cf44784b15932e276c25f8b14983b19342f782cd0d5d2f063788b371a461ac22acc4b31322133424b84990cc61edc50b8bc109370bfc0fb8e750c9a0b8208cc3df057e307409e8a6313d216e435a849b0bca1a7c64b86630f6e1ed43df879b154a1e5400e87690d2e2cfc2ac88db11ba0de4563840d0231156635a86a70c5601342ac89b917b6107c1ec80148937198c3db8a170966126c5e0c6971267236c4cb88dc87bf0f7c484cec5057d0f7e09e82bf183a298c27783df0d6b019c20c84cd15ee12a4357804d0d4e00941e4862b0b623a2c17f8df887bf16e403383df0d6a325c49946b58b72198c3de899b157e1edc50b879b0bca1a7c00e8c971212364c35a8b3f153e246c1bc8ac706f6046608c8b149213242427b890c8937264424d855887bf13bc20f83df099a2bdc2548443004a0f2423a8bc118b90f7e27786630f6e285c3cd841f0bca1a7c00e85590d2e236c46e885b06f22b1c4cb811907be2c5610687ac94e3020403e853a8ab3340452a82ff049e07dc6758cc31016200a15fcde31aee0afc6f443418986106422180250172016c4ba824f1aa50afe2dc8a711b120afc2dc868b12c6198c3de87b513362a9400183531d0e0d0464c87d902ee043469743418ab21a2c15f85b90cc61ed45528c1d1b12258c00187bd13360d4c74387bf0f2a0c7435c860106822f6c3ec89b9187238dc19186ff021e26e461c8b6514ba38dc1e48ad7882a2b521a0c951096626f429a824f03ee30dc20487d90c7e36ac1a0880a86a7106427e42d18832094c1688d6d091a0acc693835301d60092168c3c91a3a0fb42f882d10c662b5a2accd89057e000c2ac85b90d162c522acc4c3083215626c9c08100f621ac1cc83ba9b1b349c5a14d899b1235da6c5cb3704a60a9c37e8d3106a92cde2098b369b13179409e85b90d162004443895b122e24a46c2c379158e198c10687b7142e265c08c83df0f591cae1bc872a857f0afc6bbc68b12d9318663084b0857f0afc6f14d6d8832110a697c577101234bc00541db825639340ed827e9a8f004c2ba8d469aa30de44794d338fde2174697c60f03f5348637e8a34857f0afc6f444fd8aea0f4427e83729a3301b42c94ceb831207d410d4b958566057c1ae49158dfa056451a470f84b62e522c9c06b00de00c401a81e1054e217215fc13d057e1a2c4ad449587921f3215fc13d183a164c48a8db309de30c417c81f700b20afc2bb818904ba30dc74f89c719d50afe2778c3105f2093c0fb805908323404387810f04be125440584b105e608641e786ff082a2b5467380ad037e0afa48ac41909de34042618a2d1d7e26e46968107021a33743f784c308320be412781f700ce2a2437e82f3138e076c1ae815f017634822c9c5b9183a13bc48a86630f6e285c3de899b0b2634646998d2c9a57200c25e87d29a3313bc6808d1903fe07f46998d2f09da0f246954d33883e1a2c6d34d2f8256041c25883cf0e1e339e12f849519ce002268cc4ef1a02346427683c90f9a17cc3258d2b8962043c3874d19820e04b4170880b0c9a097440488e700d635da680c57507a22024473814a999f340402d4593887e093c02689b90b26244449188df132d164e0fb8059199e1fbc2bb825d186e164c74f491580ce13bc60e85b91a32231c696864b083e198c68d81ff1229346654481f7049e264c667849c99d718040d3897314f933762bb88e70015333e6938cc30299126e325849b1ce9330e10d880b02fe062456387b29513104c54442f985f2093c0fb8195043532be4bf810d196a103a3e7cbdb0f9e15d43b84ca997aa17c264cc41f021e097c24a8a5d05c6145c0fe800897b715dc5ed4c7984be1252630c7cd021e1f3a618c9bd1a5d307609e85e292eb2bdc0268975004a3a2c6c64269801209a25f3cb430e4636125e0c30d0d5d2e56047828295c334c412b8ae113092d4e177825716870b74570c2db020e2b8259fc697195d2cde0338a88903b15d440e4b1d8356072a570c1f700b52a261e484c507d92a0e017802d0b31298e4d588fa913715dc12e889b1012239c170813f001529564c88d2c94170f241f649838422260a4f4c9ab11f9279e09a898d823605822acc471088504f62ac89ab027a24124bac0b3004921f603985070f8504f62ac813d13563a4a352c41912e9156609e80030b7217742ac85690d4a22fc48c887d0b1a05fc0cd81931a220f241e8805b15061f2c2138105015e194404e80c312de259432f81ab0536033439f8039114d21f64b888ef0bba15a400188d705d616344b788bf11ae0a842dc817f13d11cce20c80b913cd1a9609e8de88acb10642618ed28ab3) (q (ReplayFast.packedGroup 6 0x1934095809d018625cc14441db8bc6007430581db0dce094c1938cc50c7e1b4c32285190a0a31142f641db803a182c0ed86d9071e1b4c1bd8b46871f1b6430585b9065a0cbc69786630f6a2a941ec8647062e1b2452a41db8232007430585b903b6198c3da8aa5071e2f6c36786d30c8a146428d88e705f10e3e305832d065e34bc39983d90c8a191c3648809062a2bec69641db8c161b94399838f17b61e340ed8107068207f43d585190a361fac00687ee8f571cb43238d2c8f1b182c5ed8bb1152a07f43c685190a360be23c6c60b17b6340439687ef0c8e31e21c7c6e5065a0cbc35f86c31a5e34043c6838f0fdd1e365d887ef084e097c32885a98c96043c2d4880a8e67182c0fb85ef0be20f3c0b1872b865a1696197885c8a4f00743058327198a07c432286490bda0c541e482f516850ece4c88b4682f315dc2f785ed02f21f521a0c5ef0c9a0b8a18bc60b0c8a17bc10989b685f300342934285809a1cb43f78b89167507c600e860b186e07dc4c985ef0be20f3c0b1831d065a0cbc004817482c719141d9872c8233007408c860b0b72019c2f1866304e207c4373872302c626f40ed871e82c70a9c138805905f206541818341146a0a1405b816284e3015439941f180ce106400e81f100b20f2426581db0b4907c620c860b00b60be41a081f10d5a14544ba41f1849e06543058c370f6a262c20c81f10426264c2f785f10fde193424b849f0166027422e8cd101860c74658828883e3065461b821b03e206fc39582710506096c18b8b7e84e302dc059803d0fde07841388b828e57191432485ed05060f44742452780121fba216c64904fd0f66197819f0d9a09dc2778e77055b00246a183d910c1067e28a8b908233046400e860b033e10b437387231a5e178c129863f055a015c20a8e0b130d0ab630586e70e46149c38f8303055a058c51a471f862a1c7c02d47238656146c36946f5884a2072293c327198a2b8432286470792149a216c119003a08042dc88f30cc61edc50b870f0dea10b4756470f886210cc0dd83791b22256a37ac8f1132e23ea2c9c51b17110ab63058c37032a093c15688090bde17b474e821307a21bd42c942ad855a15d46b280ab1a311bd6213870f0012146c255431787a21fba0edc0670c160c5402d86450792282c6c786330d9d067e08c801d0402182c0ed843f0dce0c5c37a812d024e28d40cf85ef0bda125c3698d05065634ba37ac43f062a1c7c2764317864e1b4c24c898484031b6409e41db83b623ca0efc32f1bda0034004880283b7046421f801d0c1616e42f186630f6e285c18b848f03be351c37a812d0e4617bc100825903b50806096820100da096c0ed4723825a19340ed46f5887e351c2dc86630f6e285c259860b062a13b4322864b0c9a15dc1e48d070be21cb45858201093201b45e9872b0139077e12b81df025a076a0efc43f0c160c5427686450c9615dc1e485f103fa1bd419781df04ee217237ac3150aea15dc322874d0e5a13bc28d885100123a0a18bc43f055a1c8c6a38317025604b409382850316077407c80f1090a03340194317887e351c156860b062a13b418b864d0aee0f2413e8e150be21bd4403472384ae1c8c095812d1c291c8e12b82ad087e12cc305831509da1914325857707920fa42f8872319a21cae04f84308e4707640ee863f03be1cb4585851b190a121465e471f8c8a0f24684419f8c9a15dc0cf8e4c8deb02ac03646b98a3621720efc6c3192212c208cc01d0c1614143728b370da61b34322864910122f242f786b9064e34c440385e304fa077c08c46b98dca182c28286cd0c9219143ef86d31a162f242f783d10dea12ac35c88f28deb3a2c16b83308d7312cc4638213042209f41418291013e14aa358c1f70982264c3e545a59d0200922acc6f5190513060fb880a86a7043c037418989a21a9a09ecd030d4d011e023878d0981007600e89ab0b4900760c4813d003a16e44b88559000616945e2896f12ba25944b8891912a6198c3db8a170d6224ac3da8aa509de0d4c57f893a86a725c44b786630f7a266c28985171a9e0c8c5e683530c1e32645ed87ca8d6312f44cb45ff8c7e31542f84559803a24640c484ef12de25942dc8501117513f6302899c831316944d5801d12e22f1400e89710b4a04f40c48bcd137213f40268d27092a1f2a0c4c01d12e2169409e85ff125626f42658bcd05e607dc680880b138e15643e581891cd60b822ffc4b3003a04f44ae85b912de198c3db872b1231169600e8904894709742514559893e043c6b587ca89fb26e402687cb03fe226a25dcd2f1a9e1f2c0fe880a89370974170440d828e30d2205c23305b90a36386828c8233094c59b8d8b1a42245442a815d0232016a1efc3c107d90cf618486b0857f003443a420d9a4e0c8c1ac4119854e06540f040bb960e169200ec2bf1d8a04f408c82bf017637ac2dc801d144636da00ec66309de1ed419e87bf0f2a2a943db879b0d3e1a4c00e887f124a38445638501041a0f7a05dc119027a37ac08c80bb1bfd0f7e4a7840d0bfe1cac3d584bf0e3d02ee15f85b9027a046420589b907be106457b84a91946041c63d8443004a2a4405d866308ea2a721efc5b9067a328c33186930f6e1e6c00e869f10fe253c4928ac7041a0f7c25f84bb0f59102e25984cd0cc637ac1efc7b7142e) (ReplayFast.packedGroup 6 0x16e40b682ff0b4a13bc28c851b0a2a198c3da8aa507c6058c66e800d05590f8e3618069003a0bfc32283e3164a35ea361c01d05fe1b0c33ac3e300d1169608c816d003a17742dc86750b4a1c7e0348633003a19142b5856d07c62c943878d7a8c67007437380690ad615b41f1870f065a21722d2c5b9003a04642ee816d0cea09b413b864500d109b6319801d0dca01a4325856b0ada09b42d2806e8ceb15a43058c811a0217bc1d981ff0cea1c3c6a180090fd22182387c32f00d61b262138c788ceb107c32d89990fcd18ce00e82ff003a18cc03483e30cea1afe193872a8ceb0074319856b0ada09b433a806e8c6715a430586058bde07dc61843b38ad220220b6c01d0b7205b428c851b0a2a14141d986d9168e26dc4c884d1042e1054331863f0f7a266c1bd43b3803a05b428a84ef0b723a2218cc35b06ae094418c416d8232000c00e816d192e1b641c78a21168e26dc22e899109a2134c10b8219082a163431f86450c9615ac30c872d07660f54663416d803a18140b686d30c1637c218ac4ab0ac204d609a811b1bc905b60b68df082f3066c4de86ac82db0464001801d0c0a1cb4322858d0c561b9c32d86490c8e16e42f785ed15ba201c108816d07a20c540368eb1015e027433180c30f6a2a94478817911e9181608c8003003a16146f845e387ca12c2175cc5305d634322c2c60b03750a1657b8025027e37e20ddc569179217bc403858c8233007414282ff0232007414281bb07de37240b1c1fd0c320cb447381630be1128612f85848377046400e828512da2564250872d0c8e31e40dd862b0f9e2f72250c01d02320a14196832f12fe25b44ac8bdd0757202432583cf1a023182142c119003a0a1447584a10bc60fbc3ed82670755178e1c783aa8943046400e82850db223ac25083ef0d960eac2c9c2330be2125c35344a1803a0e3c47583ab8d36259a1c7c6d90c16099c3664285823238b20ddc6d30c162f720b8c65b1615046608c828502e2255c4d5859282e3181400e82850dce07c408c81710a0a26ac319832703761b9c36986010b72257c49a86630f7a266c54f89128377141437385b9094212cc1d5862d082610443ef87230da612a4194838e82e30a144d58285003a1afc30285b90dce198c3da8aa50f7a266c0f8811902e2178c69283270dce16e40a684a111be06ec57f8bbd153d05c62dc86630f6a2a943de8abf02e11afe14289ab0c6704646f84605803a0a143738b270c6618142c946b58bee2b42302c633003a0a143738b2703e216e433187bd0f6a2afc4cd8aa50a5e1ad419385f71002258c48b8939153e0e6430086050b321b4c27789ac8d6b046400e82850dce2c9c6f84633803a0a143738b27023216e40f889350cc61ef44cd895f12262a7c3008df1064e1b4c27786328a5f21ec6c9886285a3002c006878a850b0b44142801d05ff2d1c4c882ff136d05c64ab895f129e249448989351c220e641bc8cf30a5e05c2293c527121d161624c85848c671ed45528e108b4b26e421f89a68b271a344ad44a18bee24a448b83790941149e4aa8aff12610dee300861910c2002c004800d1a862a7c3d942d1803a0b441428b270b72198c3db8a1702322d1c259837a88bb01cc03a861706621b4a1ecc01100260dc45cd43b39bca00345a4438f88ce0f521bdc37b0d36255c492899712250dee49988e483e3107c28a865b033e09dc39686190fce14540a1813f03e212c2189c6d902f50b4600e86d9050b04640bd41f18cb6228a0eec00b1af9076e5ed806c8233007430580670232076c373819f03ba149c1c783270a0a07c416841dd803a182c0ed86e70e460464033831303ba0c5c282801d0dce182c2f1828504a618fa18bc419095637e422541dd803a1b9c189860b0986133c1428e3083b7046420c801d0c16077418b81db06f6081c4c3838f0a361fac699438f98621b340fb8c4e86f7182c26189bd09960a14127863e862f00740ee83170a36141428c83130c16178c20a863f0496217218bc1190d6a394a0eec01d0db2240c728801d0232182c0ee85190a361b0c0f887eb040e34ca0f8c9bd093207dc1a041dd8c1630c464081f70be211741e785a483b7046420c801d03e226f469687eb040e261c28d8d328233007430585e303b6046437382530c7e0c4c1428c8303b90a16142851908290c4e02b80590e3d0a1630586cd0da6191468588091889077630586e70e46141453386d30652397a08cc5e3003a182c08c81dd1906099c13b8b47132213441278df684cf0c5c1d941dd83b6394a08cc01d0b721b6437286630f6a2a94478811903ba13bc28a88f504372bfc47e42078aea0f4410341dd8c161cb432286470c92196c40485ed11ea0f241e8821b09563a2c75981dc84370f441e4849f09da04ac0938179018602740a481dd9a5e1fba0bccb8511f904662dc8119003a1b9433187b714fe285c0ed86d9062618cc033860b0d7e1b0c0bc8a0b009a07746978577186e3a2c09c8315025e25cc04f870f1252231446e8e4f04cd077600e86c30b7204642f181db0db21b9431a86bf02f20134319806714160c7433187b513160c4c2c982850fde01d46ed8233075212ac4b98b81020a300402d8165140e086c47a848503ba03cc4d1889282f30c7433187b51316182c21f8179071a1fbc6838d05084e0f2424f85ef00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd944c7452d808e24021f1c9730ccd0eae505895c85d31bac35384c705d1011e02386eb19060eaa1eec6eb0d520624353856b1322086410b8adb1b06190a1d5c0470dd619e459582e989a22644354821705cf190c55184148313062455a40c996ee246a023c679008e195c4f280c905d20eac15582e685d319e41d580470cae0324174867d07ba1b7c4ea43dd87c60baa174c67907560ba40238ab913aa0c1632b8b9117f609dc30c8a6285d7107c23485690ca2162404a816f1391032602386570cf21a0c37c867907560ba455c8db701922412174c3ab05cf19e4146c28d1be1055e54381e88193011c32b86790dbe1a0a023c3ab0cf2055c02382ab01921bec54a8a470c8a191c32482e71a6213142c542e784fa09fc0cd80bd0c6503ae0c98ac0819319e41d58157008e0aac53389f501d6191418284ed07d6161a023c1570cf21244064852d152a0bac4768801110e24a449c88d5114a0a54062898d12e2209460389ad0eb20b9c1748a1716063a841ee804685d719e41758bc4935b029414a89b485d72a5437d8653067619d42d2868304ee002c00482eb001a0a446748d4310a2200c4d687b2819303240ab89dd131b1be43298bfb04ee0462064c1570cf203245e2458b8f5a12a218fc9a10b0d032637c865317f61694341827706560a4415b82eb001a33a4005800910a234ac064880282af055c481428d956206b20adc48302b5055e1d5858b02ae263433c86f715ba236401e8afb120a0c7c47e88f5112623c414688ac95f706641578ac103cf07ac0f3824b037d2b7624182b10d112636329833b0dc21b3411d826f066112b62b0898d0959055e2c58157075506b62b485870b1238bc63241578cf2055c47a415b85721a220abcadd0c8a191c5708b811ad2055c46c88f3112623c44618e4f018a0a540d641578dee120c34482b9007e03cc0ad81570222161c0088e2f15ca12a2570c6470c8a1eb42584add8dee1a0c340829109062364479889311e2230c72789ac8b17162c7474ab98ad2161c2c48e2f0336064c6884ab18ad2161c2c48e2f032e063468847ad9c5e161a2c5c7ad0ca619e436f8ab10b151eb61d5858b0ca619e455589cb0dbe186430b8bfb0d060cc415c813f0f5a192c2138425182e01ac2c4819104aa190a54ecea3100e17ca4e2c7330da9162e36f8bfb0ca60eac33c86831396185c30c8aab066204fc4e2826f8dbe2fec32986790d06272c30b8aab04de192c2138425157201aa137c13f1bfa12ac25883e507aa15ac328826f0b15271615d87ad0c96109c21289c500d51eb625584b107ca0f543e787ac952b1bec2418c08952306ac382479984a607a40f5816b0f322ecc1ae4a8d84a607a40f5816b037e08e411b86410aae0d6a533c6e317510eae73386530dbe272c5fd827714ce0eac08c4a679206399c555820494c7194c20f87e7027e050c0e984b0885b086402d411d87e618e2075c6f90cf227d415586470cae1a2425584a9090e03ac69883c907c20f0431c8643045e18a205ec08f023a02f2075c42d01d637e409f8356946b28d4096812706b928d62768a0d87d2190a448cc7311222392182c305025610b24f4c9630d16259245dc5c5116919e600e890913d2106459384cd0cf222ea4f4c909141a087400e85e113d2242400e8a0d00f21b5c5fd823b0ca609cc1c789ab007e2d1c26884d3066232ac09c813f0f9e02fc51a867f1c8928d65b886848f9f004421387cf0961283600e890919fe361a505c8d7123222fc03188a6912331cc67088dd1156236c47180631121282646b8919161e22fa4f4c01d121204f6375813c935b03140d649a38cae107c25584a910f238ca0e9c87903a5165620c84c308fa110a146c39903560a321cdc39b0b2925d61bc891885a30024168404f8f520a64062804e921300746f88aab12123a420d7c0b7056212040d747c98f921e8a4b3c41910e202dc2408ca51dc226f2146cb21018a0a64146878892b31bdc2f0803f056e057c24180f70ac632f40a18ed6929f0de4351493382be120c07b8cbd02860d5a492c37904fe09f404f817f1519245627b8be8921300746f88aab1bd11a8e01c831f05321a8a46fc419098611f445dc0670885228e00880d29137257c6a4896290eb00240068bec903b085410c83588fd718840b686450d991fa664589508e3f1c7c369448b8826131424547e186520cac4bf47d5832216323e7c3ff07a91eb6009856b17351eae039801107960444258478d88060ffc1b9806e8e6701cc664471f89860a1233ac6e916a918ce46384aa8c57231c67d84a88493100c12443e3809a10fc6a341fb83f63acc03643ab84760cac156c6911a1909b608c890282db188458b41638dd2240a08cc32906562b42034c3c91d15007600e811902da0ab417f806907de0cb40b1867480d3007408c82ad05fe05b4034871f05fe15a430583aa80d304640b6801d055a09b417f82770c8a2024034426d803a0bfc315826d0c6615a41d5cc811a0217bc4bf81ff0e1d09b600e82ff075609b2156c16d003a0ab428c850507de18641f186d9168e26dc4c884d1042e37da156c16d003a0ab45108900855b05b408c8003003a25b41568733120216944bf87230c162822399c6170da6161450446c38db22c9a2d2c61906521b4a1f1c16d1c590ab600e816d0dce24020b6c119003a) (ReplayFast.packedGroup 6 0x107c0e989a299932f0c17449f3819627cc1744a7b856a29ea625c07300e20434035814b04060f941994c499932043c192832314ba1f9a0e9c4ed020e12c40e983d100650ba61748d8690eb095c41c8107081502162b680848817102c17045338aea0f44624860f0a650ba648282e91b6d16a63218639045e0952174c0cb05d2107c32b825718c22c342d485130a2e1fbc42e8c4b10e90ba648282e91b6d32ee4788893115a23ec03188c285d33024065846305d2318e162868b180f24a44ad891706f236a2174c2e912092ac620f8ab1096116a612b8b0d083e149432885a9180e01b403587e685d31784174849c98c3097463141e78346079a450c8a10bee22725e6c0a501c5234e20f846508d221e446944638cae107c2b48c651c5e239c23184b1095e31245724b2d85622cb257dc5df15f52ed610182de974b12c465d84aa974300e4585c0a500a528d652b899093d30d8c2c348d390d212c243ac1fd10160bbc1e485f0834b08640d243dd883e119443c84a883bf086446940cb8cc219f4065887503bd0e5e323868283bf032c1ee8cff12721a2c49d40cb87ba198433e80cb03be095c5df82f1072e0c9c661889b93060b6a1cbc3dd135627a41ee89ab072e077c1ee82ab0cc219f412b82f1019626ac44d8a3509762e82492cbb51305226e4ad8917097716f449241df87ba26ac37c80cb0cc219f425d8653064e077c5cd82770da2313c4308ad109de0b4415f84bd0fd32d845bb44bb81960f744d584bb113612ec1ee89ab0196198433e82c51cae1fa45858a35179a12f427b8ba489770f744d589e907ba26ac1cb86610cfa179c06583dd1356198433e82c5161612f425d8a3518c213dc45f8c918b7e2822630c4bd174b2d845d0c68b123128d6345895c897726ac37c82530bc20ad45d28683146a01343228647101234b425582f3021a1a2c25d4b0b8df2256c6d3891706f216f46d48ba104a617844e840cb87ba198433e8cff18c22efc17882ab0326066c2ed8cd50df2299c3228b0b01960e7c648810f15da161c31c838100de18a2065c19b03260ecc6328cc919ce1a2c3e580cb0975339e3ec80cb15a133761e78e0b095d31861ee8cff0cc219f42ed86f919ba194c19381df1736318453382770da2313c15b84ef15a20afc42884bd16b533761ee8cff19ba378a670c2b7090d33762ed8569076606b437c85db04a6334660b8642999f12c408384ec90eb194c43a4cc9870239545a94cc780163882661c6530dbe227a3f4c7e9129532ae12b857703fe239c2f7860d00160434170849505dd16a6087864b0b52330c25840cb821e109c12b80730196331c13d880b035232aa663c10f084e02745e98b0e819702ac065809c980330044814cc387920bba655c10f084e095c69686c909620b241e48cce8e1f146c3874ca98ad61fba64bc19b0b113246177805b020e0e7a645cb650f9532162c680670b1121d639e86df04ee313c6a143dd90ea198433e83dd12061a2c4828c838ca61cf436f82770e56320642e851b0da131e665a820298c3194c6304c658bb62a3a630c73d0dbe09dc6298c4f8a36311619786d083bf194c39e86df04ee077c5b9851b17f530fe1978c3e83b7076c12f810f067d30fe086817700e2146c3878c3987a2052a0edc62303fa076c2ba83d10be930d628c8c1d8e9a0f3c31089d31c1632a20efc32d03bd21d6330867d10ea302637582d2980f0f3c3068b0d13a601ba5ecc25f035232d45ec809c90eb240c43a8c018d162412586c575161921d6330867d0ca61cf436f82770d721b7c39e8bfb065e21d45684ba987a207fc03548758dbe1cf45fd8aab1bda0cbc43a4b838bbe28da044ca1701111f863738ba904ee0fbc3f08b8297531b9c36882770fc12ae62ed8ab8837706ec3674b698df218e25a1c22d046617fa33ec32111d62d0c19089008b27164c3ed452d82be120c65e43218a5a2da4282832111de236467f867c86432da41908ba897bb2f743404be785761a225d4c52d16d214145d44799856a1e643f24bdd8ebe1a225e0c69112052d261258b48977b0adc3414ba58df20ad41298ac90a52051c5d24a9b9536201c2f74b698a5a2ef45b44b1f86522c7a5dec9ab177a23b45e285190a362e6c6864bbd93562ea44d585190a362e6c72d4ba98d2230fa5cdc65306522e225b9c009001a2dca5c4c6df170718643674b778012003400587b296e7002c4014b6996d22362384c70916c12da6639852d1ca2194c28c851b0dbe2da442e86190fb6164c5b8c69b11fd2da656886190d9e08b411985ff1be12d2e127863a87bb176c1ee4b498bc218ea296c04711d62d0c29644bf814e12fc2184b438d2226ac4b64b3f8b9a34e22cfc65d0b3d2cee2de8a9e962b196c5b946f18c3615bc3ee899f0cb61b3428f8b1489bb1bc455084dd0d4d2c565e488588f331bf43cc4179883205e2587c10f19cd04ce2df813292b3256454a439f84ae0e7a2cfcaf50b3d117636c845c96170c8c5b449c780b2271a0eac05903a92c1e0a38b889563195c719420b8a2a082a0edc62303b519d6288867494c711c474c438d871a0132505c1471ced152632c854893db16ec33449dd883234724dac65919ed0cf6379833c8b4b1b9c2d247d58ada1f524c7c4011bf50f3603a83cc931b19645a548258ace27b233ec6b31bd118ce12b8cf88b17)) (q (ReplayFast.packedGroup 6 0xbbc03584c1118d063e065804b00ee0ba41628221031e104c208885d05de095c086838b05c21324463898303ee2bac41c418f84ae1bdc2ae818f066e17fa0c7c2570dee01cc3af8139167a158c26284c9118e120c33f8aeb0b02063c636475f84ae17fe169863e8abb32ac59b82ef16a618fc680833704aa1304035438b821a26e46d0887d09562ea44f542e98196328c025807718c624120b0c1610906156a162c5030a0e2172110c0770096032c37b82c504420cdc039810d05d218a41808cab07162c1c0358a89118e0bbc26042e984ae18e420982ef19be0b82110c0cb0dee0b1412b807719460882162c0770196328c37b82c517ce0aec34186470c920ba419b8073021a12ac25888c70a9e18e432186290bd2085c17045579252256c48b88d5117a008445244bb90a209a41688b7716e6008462942c580ee032c651804b058a1bdc24186890d02301c34581d085d31924110c22105a70954107821705b5088631d8153154621720a9c073060a18a203bc0cb0dee17840ad803d00ee140c283885d0496054c157868903d2151411c864082a7032c37b85e102b601dc281850710ba00f42ae824b0bc2328c37b81530d0206562a286428317231c4b0407780ee032c65180cb0dee2d240bec60f1bc5054e12585e10c92054c5a440498c8e0124255415380e201d411a8a8705c60b6c0f28107041101de06586f70bc2056c651804b00ee095c44f82af0c8e1a240a983370d9225f40ca818b118e25843c588030f661e3c11084ba82a7043425588c70a9e093c321407781961bdc2f0815b00ee0cdc42e84110fa501de2f080cb0dee01cc08680770272054c314817d0c72104c2a7887c82fb178437b82d31696231a0a9c0cb00ee0c7408686f70bc2056c651817d0c8e1924255862b049e07dc32182e10a9e0b94344815303a31d7c46b417d8602032c37b85e102b6012c65186810d060ba412781d703a2231c31589b91b422c1c325864f175205f2174c0cb06020e2c544831d021a1bdc31d86430a9e12ac58389e10c9e0b841728153125624ec2ff88d682a71a2c49c892911aa26b44524077821a01cc37b85e102b6328c364830501aa18a40a4815319721a042ab86388097032c37b85db05d2140c28380770f96217402587ad0ff6041c05e81d500b6104c5628af08ff7095c53582e305de08a4578404b8a0e176c37b82bb17ce1a0c2a2804b06961fce11686408f9701dc06582e90a0e140c27785db0dee120c56e8681035a1f2c02587ad86962bf2025c6490c8a328c3d681070b12082402547ad8c8e191465c84c90f5a12ba03bc0cb05d2141c28186f710ba01dc2aec34b169101de06582e90dee176c0ad803d15f6141c281885d04962bc43f9810704961bdc2ed815b0c862d242a2823500ee192417142fb8ad2239a174c5db0196328c37b82e905f601d420883370d921fec4488161098a1324463855d15460aec107821716461a0a3fdc4110bb61bdc0ad87d382c2231c1278aa282c315844f38161095604945dc42fb81960ba43e987fb1122228442e82fb098a13244638aeb0ab90bee37b89b9044221d40c9819b05f524ce4dc81f903de0bee4b0806c84430bbc17d84130441228644885db19461bdc15d885d17ce1a0c32286470c922b8408385890b0e082440c8e2f05b612a42a78ad4912300fc2ed8ca30dee120c56e86810c8a191c3248ae1020e35a45c0858901e6161c10488191c5e0b6c254834b066e08b42a986408ff7032c3e985db0dee056c01e885d04962bc43f984c9020e1f0a3f9c24b0bb6016c5a48197150e07923e9c6f718ca38bc6808ae5070e104c2ad848309590ba62ed80cb19461bdc0398071021a2b8434087d305d218a42a786388fa7319418083051c5e2b946ee47cb8f96353a1b3cadb0b120d9c1c347cb801a00240058d4316ee218413487c7073217146d14797952a0adc0af8483197a177c01f452d856e14b2351c6fb056e24ca2ffc9ad114d15760cd8580876339d446342d3821a0b4c6d0430586020434364817700d50c06038807318710ba60868da1095638bc325858685a715741f0887c82531bb416940cb819604a428a86df06090a36126863a83a71be415a87e504a6178423d863b007a055a094c1290196074c17486570df226ac53d8c25051a22444fa85b90f2e36c41d88deb1be637ac4508d3b0bee0de447486a311710a3606582e90cae26ac0e985db19aa0a32094c2e90196074c02385170a26195c20f81290df229ec6128891055614944fa85b90f5e17fc326825b060201b22ffcb0d0bfe20823d7c7af16e517fe307824d00da02bc5f185ff04660d6a3d7cd0d16ee353c134885110c2253c16847979252258c4b888ed117a256c48b894f114904a60e982e90196195c53d8ab90bb606b2060c25f021e002404e840b025203023c3c7cb0d261f1a392c5f70a671fec41f887f0e49118e3f9883710ee1c920e9ccc903a6378a019c037006611ba180c3d11d45074e66489f305d2032c20f84630df2074c29987af0f0d018e32b830108f6018a3c3c65718c2309440187870f661e2c3c7879700c606ac14c837900722efc0bf81328f5f145c2898c9906460022031c8030f0e1ecc3c587d30f2e018c3d741d38196195c20f89a318c2074a4d1c41f1891074e06581d307922ac4680803688c7118c06541d38196) (ReplayFast.packedGroup 6 0xc0e98567181215cc2b88348866f26445d8430b866e0d12169c23100a5074e00182d303a6026c283851706150c86038806b04be0d12185c6f90baa19543b0823599c21a0a0e9c0030caa026c2ea83ad05a61be411a85290482107c0e942418482002a0e9c2d30006175437c865501360eb40d682350a52116c4fe81d307460b3c4fa834b073e018a11ac3ad0716002c11a42d38136000c32a85d518120eb41698241001604340a381771bc50b4e0018655013617541d68c0905a60cec18586090f3a33c46b9810706420e5c3b8803486430b3c19089de8617000c32a85d505a60cec604809b061601c4283810d072e00d41a0836918be10fc5d8820316f10d06001809b061604340a38c090caa1754169833b072e141c1d68341095e30b4614817a861719542ea83ad059e0c2c01a8009073f04a4029430b8caa17541d68011001a0e7c30a822b06150eb620084050b590e7e2948d5703590e5e0a2814717b10d2e2948d4503590d1663c82e28643187c0fe85f500a60f4401b42358a0e2e9c0048034845708bc11585ae831715142a58680825308c411a85ae8137000c04d818b025215bc2b385730ae2192c19083010691062e04d800303160c862ea86f70c261f5a0c5c0030136062c0948de28317175432a86090f3a33c4493818b083e0e9a04dc0031812026c32585730ade0d3c08789b9060212c421f807507820c82180c10f060226e204dc09b1812378a110cbb10f86015e02b8bae8137026c001860917b5026e604809b1bc6302400185d51012000c32a82cf064a0882190c4ed040604b440543018bc62baa169c425084e00d2110c10d060201ac2138220859f06b442a89cd0b5d0886001833b0caa12ac2588bb107ca0f4427680350256097c2058b0e8137000c32a85d518121b2404d841f059e2af419082210695026e60486c90006175432a834f068a01d43098b870b5a0e841fa806f04ba06cc5b485d505a6026a1a7c5710ae6159c1a4c8651c021f621a2cc090d92000c2ea8655069e1be4110825d0482002c08682dd0d060adc1a48d0e84431be460486c90006175432a8221006a10941a2843f189600341c5c24d0c2a18ea1a7c0030baa19541a5801304ba0904005810d05c605cc1d385b28697302436480030baa19541108035084a0d141a08369029612c430a81070b5e13b411583e90c7900d601a80370b650d1625484ab021a06b41b480368683302421f80030baa19542d985ad006a185454384250406043419d8bb105bd0cee12b89ce81d31bbc074432184ba369216ac00d001600ca167c5710ae600ca010c92b1232235c45f88a700422572110c6c9060a1f8c006800b006e06f66aa8830836f16bc0db81730f0a277a0d6c5b3150e16b2023c3ff07f616b2001c0cb01ce141402381290ca61b8419d832f065a000c13b8aab1bda381a0adc2b113b1000e06580e70a0a011c19d832f0ca6332c37086cd0006120c39583ff07f212b44638077084a382c57287d480ef12c408782d500ee1942001c50506760cb43298ccb0dc21b3434085df000606f439583f90ab6231c0ad864b1c160644251415b87fe0214258810f00ee1e3209dc6f70bc2056a073c0cb0096140402386570a02107c23b846908da1bdc340868507ba21e42ed85e1118e12c409d88d301ce158c2088637012e0b3c328417d86961fcc19b40d5878a0fb205ec56b0ada01b203bc56b0ada01ba029c25f0f81012e33083210196012c0298257177e0bc4155827f01aa05f401e80bd05c2260c2f0807682fb2a5435185e1007d035637b82ab01aa0c941788bbf19aa1e5c0c9819b0c8e02f4463839f095e38bc63240d585e226141ab815f0179014e02580cb19461bdc06a83250646014c110803f071612ec1748de30c1a0eb40a9405381961bdc2ed8797007a01dc02984110a060d3c0a9405380a62dca0a9c4110a0619041288345118e1582029c8511a862ddc4308c5304d203140528295007206ac02940d58196328c06a817d02a505864578341121d054e02580d502a6032c11086f7049a37842098d27041a05742a6855300b624cc1cb4153849a032c37b85db02c22bc411a8d27041a0b6c3248bb30d0103560658ca3009603540d68221007e0e2c1748153097618346f143978e76271a1b3c931121e25545d688b4835b032c37b85db152a00f403b81ad0c521044281834f87fe2a8c37b8251118e1584254834f072d03560658ca300960584110803f06ce0e2c17486c901aa292425d83ad88221bdc7248067118e15840ae83df00b50e2e4ac85070a590d9e06581610442328c37b8a9505d21b2406a8a490fae12ea174c5030a0e12ea110c6f70bc21e640ad803c82c3032c37b85db152a00f403b86390826349c31d816104a220645ae819c82c3176c1b340778dee0ad454687e48097032c651816102fa032c37b804b00ee0ba40b08ca3044208b4119863b13aa239c6558b370aea0bbc405806c844301d41d680cb0442032c26082ef08260e2a260c25714d60b6c083810f130620e21c5c0cb0dee18e21a0c8bb12a90c2e37b863a858b191418542219bc607f459b867b0682043c5ed86f500d9063e115863a82c301dc02580cb19461bdc162822105d2095c0c7862d07160cdc3648161098a1324177889b0b010e2e033862d00e6054c1d68629027232ac59b86f5167a))) (q (q (ReplayFast.packedGroup 6 0x79e123863c82fb18641bd82d10b7621820abc963100224e448b89690732170450f8a9f072613f42cc40ed8a0a145400a84190d5a005c00e86c30a3614640128443091a02d407780ed1206079c20a805b02fa22dc12781570a8905f60f3841512e6199c3de899b06f615140be41e792e6199c3de899b00b2015c0fa81e702f907e62fb895f126a244c5d688b883eb097400581f91bda0b6a0becdcb06cd04460c88ac08217146c28c838b001615e200bc659002e14540858d6702220e340fa817d0b9e161421d82ea83eb005c08586f10dce15bc20c88090dca14541c78d6702220e3430d8659002a05f44de84cb082a17bc61b820f006618f442485d717ee38b40cfc90311861a443508cad146505f66b3856f0cb210644c384ab050a04fc03382ce8223186c2b7851501822c5c4cc859e8217005c28a86590832042c2b386110b9e05c455e82d9059d042e00b861102fa067a023c10b1749005e20c8017008e130c2828a2d130e01346b3813f074e21543fa4047802e186c2b780470cb204446b3838d10120e9c3fa85ad10aa08dc2eb813f0bde103c0fa81b88223005c30d856f008e196400a85190a36026c414823d11120b4c088832085a7186c2b782d307a20e9c19a87f485a715bc16984fb04661f7205dccb10ccd005e30880170176011c32c84190d9a1b9c16c86590daa0fe41858571059d0c2e32c86d506620fe411b83a709cd0b6632c807308bd0b0e30886d4802f173c05d80470cb2106430886c30e5a175c36686e705860cc432c8073027e2e9425880130ae20da400b41b78db62c9a05dc1b70b9e02ea088c03f083200442b8830b01063a042578363088a04446b486ad057a123408d80f0836f1b0c32c85190a3606dc1ec82c382f608f6373834482fb1b0c373817a8297196431381b50b5e0fb427340bb8cb2159c55d83830641011e32c80470ade186c0ed809b162e359c19788588137196428c851b10b1011e32c80470b9e026c3968ba3064e05ea04dc0470b9e196420c85190a3606dc04d89bd099a125c05d8e05065a128403640bb8c2215c4505838b03de091c11e80670b4e0dca04dc6590a3614640db8505008e173c5a3809b1c0a2d1c00a8419164a01b4373825f021e2d94033840b07aa1ab402b409b968e141402385d70b9e184432c801514160e2c529863500ce106435685710b72194404d84a506d216dc11882df1b920b9445482c3144e336446a409b8ae20dcc25785a705b208f2023c6590832011c0a580bb0135052e2b38383010a1304328409b8182168463d809b029502ee02386590a32146c616817d1c2e06b42b8856701762d9403689df0d821a9c72140478cb2106418980c10c221b5419789df0136151c25489b9008d151e4ef8419137a151c037810f09620fcc1fd84e703721516127863c813719642b8809a808f196402344c184be00d2023c0470ae6160a236c15517550c4e32c85190a362aec308846d0dce0c4a25dc247095b105431e44a3836a357a1ecc38b1c090c8628c851b064102ee2658b0900ce06b200ac0bb002a194c25186df0baa1844406834b0d9a1b3c28d8331046e0f6416744a38176194c36f82770baa1844627846d9632277a22fc6d5027e2e94258836901050fe631289c487db15c41d343df8ca61b7c5fe43d989ce15c44c7439f8c22272a093c12719790e2e28c851b00190d4e20c85190c420f3c58b84b10aea0d4a093c1650246049c223434f99fa06143e440bb8dbe02ea137c0ad089107c624082b10d4a019c34340bb802a320c05d8aab0a0a194c30586cf04ee00545a1838a8177194c13b834f0ca6106459381f104de120440685db073e313c05d8cc68743002c701439f83e209bc240880d164e0d3c00a86b9121107c60f88c1e84df0054641834f002a194c20c838b04de330c64083310d9604fc25883d9174909be00a834f0716194c1d085db0d060aec13786d10a360e7a137c3310d9609ba1d0c015164e05ea1cfc86110a22ddc6a1804f04d10e2e32989cb0d9e146c198434f869e194c5928619171208b41c5863b083218fc033841508960f84740439791fa224c47a88f1009e22b21c5c4cb15ad0d3e20c84c30b2a1414436434b8a322a121a2c329112d00561a28b7b0dc6194c13b8b9b14f6002c134800d00122ddc4288037187a00541a481d38baa074a1a4c861009f0e6467e81ab009d0d16371851b06562fea1a0c25b139d0cee30f8bc686430e9c0d6430b808e0da40d642e99a7a2082169c61f0be9048625884a902421eaa13cc0030caa018c13c86df189d0886086832f0a3601c4039870f068a109412b84ab044210fc5da427980c6000c32a85d50dbe1cf413b81d38c22277a0dbc01300160e9c313888482fb15cc12e800b1bda189c0db40c1865a26d204dc625074216b2031c0030136074c2b885730ade018c08681470641018e00185d503a6192c04d865502fa09e437c8a7b13ea1a0c34082b700c6121c289845f0181018e2b385730ae2192c0318ace84f305f460480030baa074c2b785730ae21934325809b0caa0d3c087830b00ea18545e5840b058e09e4273885505a509e6230845b013a09e434342c780ae2ec4163417d800617540e985670136195437b8681090605f453d89f507160ba20bec0030caa026c2ea818b0dee140c0be833b0012014c1148ade8677) (ReplayFast.packedGroup 6 0x3a5208ec179002e005400e80570c1603b40fa811d02e20e3409a83a902fa050c50341358c1610644c383cf137a082c1fa813482fb015c076860b02e2005c32d8419034a1f9a08ec0570c16005c00a801d02f207d4076841902fa01cc0cf86d50c8a01a44de84cb082a04742f74069809a01a20cfc0570c16005c00a801d02f207d40be807301da0e3c195813f036e25cc0cf41f58ad20ecc60b85890bde18f4403824b103105f60be805702f207cc404864504ee1b9c72841f382f2005c00a801d00ae03b430581ef137a132c61b81f3082a0be4373863883e7015c30580ed034a1b543228e9c83df106402685a1062d069620c838d045a168414284cb095905f602b80ed071e005c4b18917127217041cc86630f7a266c0be805701da0e3c00b8963122e170400a801d0b320694039805701da0e3c00b89630c1606dc0d588bc834b015c076838f0c1604fc0d286d2836f1064258840f18aa15120bec05701da0e3c0be8ad11012191413b81a58dce240a0bec5a5120505e600b8015003a015c076860b186205d402c8cf1082a18f4322824f080e1b520bac621079e274c1a94097812e2a4c2c34069895201a42554157987e2172077c4cd131103b60778017002a03b41f7810b803a042a076c0ef002a145400b851b0a3213bc00e810b16ee21840768d4281df005448080170a2a13bc47e80ef11e104d62f8811d841e18f2077c8f501db1704416405781da005c20c8057098612a443c80ef0cb6298a077c057023a1ba420c80ed098612a40db8a2d002e005400e85a502ae05d430b8e97026a0c5418b84130c620404195805b06b20c0c07741758dd2106426184a90e3e1b4c0a989a082c311fc64741578b4a1ba4193810f021a3aac36986d108ce05f208ec015120210640768057098612a40db801702c219e40ba85650dca0474209841113420f54138871f06e2016c3008c9701761ef44cd815702f217dc0d2895e82f3255448789310b822a7a0bac161083203b402b84c3095228b4372811d0822268438f8619026a157c23f8c7682c303b402b8a2d021a106426184a90dca0474209841107aa119c04cc32d013104763728a2d09862f3c2b0847f13cd015e00a8057023a196c3f08174823b005400b81750dce007408e89bd099607ba08ec01500ae03b400b817502f21b9c2d2801d083212a40b08e97023a26820bcc0150fc2192437385a5064e1b4c30b8cae82eb0054480805782ea196c07680170832015c2d286e70da209dc19587e680af015c2668df1002a015c0ba865b099626f40768017003a07cc1028419010a05e46ae803283e7015c266890282eb015c26681751be107be12882e683ab198c47e85c111e105d600a8057099626f4076801702ea0c9c00e86e704a21b4c30b8bfe82eb015c0ba8015099a132c4de80ed002e106400e817b070604443f78179821e0c043e784b107e618f41078217101505d600a8057099a132c4de84cf002e00740ea831d02ea05ec0bc858e82eb005c00a801d02f6161c2c7856b0412065c108880b0ada05d20eac017002a007407684190d9207d412b82ef03aa0b6c05b81ef0422083c0f9803d16c628520fac9730cce07d4322858702f507d636a860103ea161c0428ca883eb1ef44cd81571c32352c0d2c93512262cec4ab415792c624e448b81e7153d015e0768017083212a4255887902ae015a0b0c41901da12ac00a86ad01de04fc18b40ef8dce1b0c20c84ab0da6185c09a8317004a110c0808c5d01de0c6202bc0570d8637c202bc017002a00743618057083203b425584a91372043423381a502c21b9c19386d30da205f65c7817c834b106463d8e39022226020b0c41901da12a402b84ab021a119c4dc8017002a00740b082450b0d058600a86c308321ab407684a900ae12ac0868467020e26e400b817d02c20c7416582d707420f042c1805b034a093c6ef41e78b76170448741a592e6199c3de899b06ce240c2fb8aee82fb185c1d04161802a1b0c20c80ed095212ac0868467020e26e400b801d0daa191432483a107820fcc2c1805b03e6151416d81a51b3d015e07685a5002e106407684a910f212ac02b81578cb60f74237847510d1015e00b8015003a1b0c20c80ed095201d44d0807109561ab418b861900ea0cb408389330daa192416d831b00ae12ea076c017002a0074282851901da132c20a89bd02ae1b9c6234157802e005400e85050a3203b42658415137a055c30c81e682af146c28c885c81db1b0c6f886c3002a03b46e4851b002a1464076897f002e007428285150832055c0428161185a0e0c5b2806c82c310640128443091a02b43a0858682171864373828c81db005c00a801d01da042c0abc6c50d7a191428285191841042e00b8015003a03b435e86c50c761b0c28a84ef02ae092c72140ed8a2a146c28c801701da1b9c1938b250d9e21846a18b770c022b62076c41901da30b46b78b6502160e0c04287ee8217005c00a801d0d861454277841902fa095c328810b161218641f3863d0496055e0b086630f7a2afc29787b5154a266c1b381f902ad05f60838017002a007436185150a0a146c28c84ef12e6199c3de87b50f7e266c552879502fa1da40ab81f5082a016c1c481e7071507d61bf805703ea2fb2076c017002a00742828515083203b40428025088612340568ca90b0d)) (q (ReplayFast.packedGroup 6 0xcc00d865b186a00cc00d8125027f0c9c09cc61702e1049604b817a80e301c4029801500de26e421f8203134e0cdc405411d84921ccc0b840978036014c32d89c1006502561ba84348067006c32d8053083e01c40608033012a04740a18c3f071a025c1d48a06812f00cc02980710036107c32d80c1012a30fc00a8d670ade0c741c6832b028604e409f8469096212ac24783c909da04ac29f8096824706cc2a44097829a1c1c0d38548812b014c1c780338036014c038841f0cb6030400a8033147e1194067848e8067014c00d8071083e196c0608123012a1b4409286e7006619e404b817a824b006c20f805300e2196c06081250247107c0a1813f002e281a060c00905a900ce00d865b083e01c40298015060200cc36880950dce0b54086822100262e92019c65b065e37b40068032812b014c00d865b0fa1006e091801b018205cc31080950e9a05f4325816c82fb0f3c3108015130e10fc683417582320592044c0890f6d05ce060812300e2394c0b9832b055a04620b9c01b02460304729805302cb1b9c713414d92e628ea0a5c1730371048e00d80530246053432286470d8e052c1e78bd50be9053600d8053183a052e35f81238036048c322816d02460304029801b002a01c4305830515a2191c32285ef03ee34b40ee81359ae213b2091c0530036047630586d48183006c029838e812b191458b401b802a014c091801b012a04d433e40958036048c0388053064e1f8437386470da6185c0a6897e8037006c04a8df0815305ac0df401b824601c4029832700361b9c36886d30c8e185c0a68d428037005402980950246052c05483270d9201c40b28175003a1b9c36886d30c8a191c30b80c10b0e0c9c37386d30c021b44324801500360bc44c282db020e249444040c1802a268425884a9020e2f7a00dc4bd023a1edc3de87b50f7e285c4cd8aa50f2a006c3bd8e19013629c4346895711a203042dd859706ee0a5c61d87c482eb0c9c03880530dce1b4436986470c2e053415f4165864e01c402986e70da21b4c323861715a205360868049174a0f1425840a9864e248c0a688b10dce0a6c2e186d30cce1804054414b8246014c09ac6590c221fe2092c6590585048e7548095944223fc17f809481370e7404d411b805e00ac22a882a8217159c6b0409b89ea1142038c01500e2000c3138053139501c60298071013503562b38cf480e301c4029832d0c3216940b888f480e3014c038809b81361694729407180e2005404d807500a6076c1968619003a1b54322864701aa042c2c389a107d6333a085c075063e12a206ac1db00a6169447f80530b4a2042060c4f904c101c604d844f00a603046f8807505a601c204dc0530136186400e86d915fa186436c86d281372e8c029c51b0a32014c04d801503a6000a05dc5d10ace06b204dc51b0a32014c005838b00120afc28a8d43002a13bc1f7809b01762b446958861002a2dcc00580090e52217400e86e70fd20b4406a86630cce170c14b826918a6094c50840d58f7e1e5429a84091c76182c31c40bb80a602ea04dc0530a32146c005838b001200dc39487f501762b44308809b0ace390205dc51b0a32288442e405380a602ec32980d5171103b62b785d90675035600a80030ade188c28c8515046e08cc3fa8cdb0be902ee02980bb01aa188c07640d5847a02ee05d805303b6394a05dc05304ce02ea05ec3750de902ee31186d90b25014e00a80530176000c3718344817702ec0858052817708f4029c0150c32014c001865317121b7c2ea8afc812b1a6c46c40538a2a23d400a84ef0236014c33e81d50f6a2a9410d88f080a724040918257065a005410085150236007428d851909de049409a8667052203ac04a805305b60b8c05e806d05de126460b838101a902561968231045202ec5078094826b1ed45528e110d1a3a1a092c1250cc6079c48885c712a904963da8aa51c223a1c2fb8526824704946f881250236007430c86d90c76092c11687db0c8a0624091412592020f8c28c8165024a00540a584ef0a2a046c479801d0f6e1ed45528175026904963228125017905d628a84ef01123a1a0b2c17b02970cb40ba8b468237146428a851b0236173c32c856702f206b208dc11b040205ea092c011002a0cb4087825f0fb60b1c205411b802a145428d85190296046c091c01511e62dc447588e511b63874563411b8cb20cb43ed8b4d057a025447f85570bee32ec4a54095807e121465e81650236048c0928d35012a0b720a5c5d70295025604a8ae282f3385c2c34175932212644654135929a243457f892e80e301c403a86591ace15bc167412181c2213a08ec6670cc6233414b88ce802f005c25840ef8cb2020a076c6e7049a007431d405790ae321c429404d832e078a00bc3fb06d22e9200ac015002e015c076838f12da013473040698652188c369404d802e03b402b80151862076c0ba80ef187e25fa00bc0ed00ae005c00a8419023a130c5168987009a12a41e4860b0dca007403486cd0c8a18140f781fb153504760768057002e0054305801d02f2047409a81210ad20ecc5478c970e9616242f781cf081e07ec4034135883201cc03489bd099630dc20a863d041e085c10a8993144a01aa090c11d02f2015c30580ed03de26f40f98c37083201d41e7812100de17c45bf80b3100e) (q (ReplayFast.packedGroup 6 0x6ac00a801f0b722ddc1108d430732166438287a7018a1c9c42882ed0a5a0afa110c051002a007c10dc27301cf1a3c56840518e52003400580090062087413486f900a2314c1558053044216e42ed8b7701ce350c32b818b04361ebc31982e881cf21842dc81ab1a9e00340058009073216643d3872716361d940738967009e2142110c729001a002c0048031043a014462982ab00a621846a782690df227d434486470c92195c6a18b770442094411580e7137a11f45f5811d00b612a41e4878684572ddc1cc85c50356007c21b8b1a84431ca4006800b001200c410e805118a627d432b8d4305561be4344805310c2353c13485c5073208843d3872716361d94073848108fa214448a82be844306ac4e8859a843b178450c40519a9e39940288063196502ee32a85d50f39014613480510c8e195432b88611a862ddc14986f90b8a0e640278851056e1204344834f0bb60b42028c2690df200340058009043621c46a1885116ee014415f847d0ec20d22028cb770df221c442880090016003410d8d4304d200dc27b805110c202ec2ea879d0f16049451186b4843711cc20b8ab68417135c22342098bee0492102c5b50cba16ca101c19905a1080651187d883f70abc02941f988920fac53441f594f6240a054c0a903d507ce09684ea83e30f9c1f5856083df24ac25e897083cf197423081450359062e32b89c281f311cc158808b016e062c07a80f90dde14f20f1c65712b10776096857507d60d9430e805a83b71be424082b7184a2dd434487e5127624644b285b90bb622fc1cc834f12b907561038c8a839f21bc00a888a81ef051407b418b882e195c240808b03e2181c65283eb09d105ee0c585d50caa27d447c868b0baa19544fa817b09de0e7c482417b8d16175432a89f5120a05ec04380150dbe1a3c496893f0de207520bdc17b00a60ac42ea865513ea224a0bdc68b02f6021c2ea865513ea241436f861117f21e4c554869f17d22e2c1c8879d1b6200540ed40538baa195402983df039d00d63258425084e00d40d98c0482f712cc0c585d50caa27d459581dd120623e400a817a83bb175432a89f509662cac600417b896e23da09ec17b036e04f42ea865513ea067e5fa890482f717540cf865513ea05ec481818b02ae021c2ea8b2d0caa27d444988fb115a23cc0ee879d1b9507761c888f10072172c1bc876c82f7175432a89f5010e067c40a841f02f6175432a879d0ade14941a08036833f067c0db85d50caa073e4fa8c00836f1bac51e419f8baa19544fa819f0562014c747419f8316021c2ea8655090e1c740cf83910f3a378a0cfcbc5036d062e26e86550baa1bdc5a7819f002615c40c5860903b9062e32a85d50dee2d3c0cf80130ae2062c0438dd283171bdc2ea86550c2216bc0dc8237039e062c36941dd8b5e06e4115863a836f245c45288bd125224e44ad81b700722c842e58c6b0771067e32a85d50dee2d3c4f2819f03ba18443ce84dd1bc507762d684e70ae607720cfc3a71a6e067a0eec18f0371076e49f894703ab17dc4a141b7922e0de44ad4087810e064c617419f8c2618e2043c5670baa067c04389e91805021e043819e834b1d5c143419f8ace175432a8b83033e06940db8d37074e073c0dc8b86839f08ac56f41b78ace1d440a641a58dd617542b38655006a096c32886df1a3502ee32a814d0c2602ea0cfc5d50ace195401a856708460d02043c5670baa161c30a8a370caa0d8c043418982ea2a4c03981c482e705cc0e240d388e6034c046417d98d223e2069c0d302eb11cc20b8657193e29ca069c473082e034c0b9c073028a2a4c69440d3838a034c223801109be0e22046c4170cae11246ac808d002229cc766846a82e3120420e826e82db0bb44a441638856120465b8aca82af2edc4a38951096a24a209fc6550bb21a0a09cc145023b148c00a8528812f241466a8649120a0aac5f5408b81720ac4240879f01f101d603b8075045e308203bcaa319a101a61838a2e80a719545974049802a241200dc92b12ea257200ac01b0092141400a839f00050126024801b0a0a01dc3f5804900ee006c282809700a601a40ba860b02ca1c8c19382ac80a7012403b801b0a0a022c02986790c161b343ef86d30c8a02643158bc90661026641e863a80a7025c029408b8cb2022a029c1db02ad01260248bd700a5021652b88c6809301dc042801b0a0a012408e841f0cb629b404c8b90823b01dc02480850036141408e812511fe0c9c1b6411d80ee04e408e807700361414042804910ba0c9c368864500a6005409c800d003a17dc168858709160e1a08ec01b003a047209cc01b0a0a2db2092c00d0012002c3e34099818227341ff89a5140e12c423c886880a7025c6f8808500a6025c04c801b003a0124568811d8822185c31c404980361414197810d189e012432384c50955026600d85050cb20d2c13686d0810b006c2828077010a026433c861915fa1b4a04cc6590c4e1b3204bc21d0035021603b801b0a0a026203bc6e50035014e00d86db02c500ce3228c848037006c32980150006014c01986110d9900ce36f801b8066006c32d87e1120101c60868ba48067014c00d803300e209245c886e7023901c60198125076600cc00d813f0036049404b80330272196c20f805300ee02141e58070829b159c2e785ac824b) (ReplayFast.packedGroup 6 0x136c26884df07d204fc0db826d036e1bac35384d117e904fe37586530caa12cc031813f1786094c16ccbf5117e25744958c9112c904fe09685a9027e0c420e8c1d70ca61bac35386a9025a016c1868d23042e190c16c84c70a9e1a245fa81d085b31bac17341d78dd61a9c354812d0d02075c02d82170c86153c17341d78dd61a0c0968059141a136c26f83e9068e16a409f889f0621018e37585db05b2018c32286830d4e1aa40968217068e016c1f583e915b6075c2d440638bb61bac03142d98bb61bac32182d90bb61bac32186450d021a9c2a78a0d05cd0b665768ab4831f08e40c742c380ee0b0c2c442d78ca61b8c65f42d58da20cac00442d382be1bf41ae424d849a0ca41ad42d18c7a0d3431c42cb828e0472163c5df169d0b0e03a821504a9096612c825b00d502be057806a8547143c15142bf8c8a2e0a15ec6fb148d0ab62b48c0a83a70fac0e942a38a22002212fc25f00d50a160098573180909ee23e86f717b905e65c381790b6509de306860f001109c667d8c5e84df28bc67f82f704db1ce447742358ba208d44fe42698caa2ff2133c423084201aa130cd230dd6294207ac481056202dc07a4221925605f62408c18827f09e427186eb04d209e427181b704c205f4110813f096609e427181b711ea230c5ad8892827f09a413c84b309c606dc130817d0442178415c813f11ea23c447b88fd16c21a6447d806511fd0886479826711f2230c47b8221112509a613088f28437147c004417d84c223cc277827909c605f432986cd0da208ec19789c1001105f613c84e3036e2fcc0be894912a6235c13388a704363032133c6570b39086e3be87550436229a0bec27902fa098613c8bc309c5093e23e8245088e310c058c0b100d5092e2128a30849307fc24d401f86560ca400f42478dca191c67741e78ae20e8c73c85091b02079c73c42459a3e350211ec5890b0e066c1c2805a835b0eb40d64233864a0022037c427084a01aa036c8a716ae24ea035c06b00de01b4004422f845e31c411986ff0466094c30485d70c7a15bc67285ec846f18242b7863d07c217b2119c22f0dfa2412118c4130c7108be1178253120908be2eb86090c7508b6693832506b108ae15b847b0d1102a62f08481007a02a40f442098baa19545de42058c2a184c00442038ade3282100c16b037107862e38662837b00ac016828a832b0acc52741258bbe299a073c6530cea1b8458f80090a1e2dba032c56900c71a9c2c383eb156900de39986cf080a1b42018c4cd00c50036602836b0b65002e32b86e3163e2c54028832b0a3e2fea004c1251a9e002c0068009006e039c430865900ca00c4134805112fe18445bb814d0b9a1e2c33487b7142e29fc0ca87d90db206f462986a7182212cc4cb8802837b1b6455941958e5204946a7800b001a002401b80e710c21964308814d0f161fd410441259aea0024006800b10ba1acc639812481cf217400fc00b001a002407387d9003e04965a88766803f007c34b8d4e81cf35e400fc03104d201444bf85c300ca19a400f87b680cb00c41348051053625fa00fc015003e039c53f800d00160024032878b00a225fc0188269032a314c150818504ca0b9435486dd10b90196006800b001201943ec8125032b1ffc42e41258016003400481951006005400f803104d201444bf85c3037a0afc25a8b9306ea1a64092856903a616341e980590339074e2b48c66837b06f4005800d001201943ec86db17dd06f600a801f001a0024005869d0ecd06560ca8ad100cb0054032419596ce2172060c5d30ace16ca018c85d0016003400480310fb20024005800d018226ac3b24031806235e2060c0310d2a353a018c05112fe00c406088610b822dda078c4b5143900c6028897f0cc600c443080c184a61b9c2eb8a5e80632ddc3da8aa50f6e29fc50b8015003e00c415f800b001a002401b8af505da350c32d80c110a2291440184b5085e0de416882530bba08aa060c7b5154a005400f8031057e0bb46a1865b0f6e285c028800d0016002406d80c11006123c25a8c0d156e10c42178c530c9e027c1bc82031d49030600a801f001a002c004868f040100c601880f11a9d00c6005800d001200c46a18195139211c44018b7700a225fc06088610b82094c33187b714fe08ac00e8cb2832b00c46a185011965030637e82530062350c005800d001200dc57a87290bae197410281bd0c96065406040f1802a007c006800b00121a3c0e94031845a353c57a87290dd201444bf800d001600240188253045e175c2ee8b7710c21e2c1cc823118a60a9c0f080f110a20a74590842913d903c6153815f172a09ec0784231845e175c430800d00160024028897f16ee0e642dc8253045a353c00a801f0dd20a5c33487b5154a1a743478b210ece1f6442882f7172908be129822d1a9e1ca4028897f001600340048037006207a415382b318a621440628b77045e218430884e6845f2e1421482a2845b002c00680090d2a1d942ac8d7484570034005800900621ca40f481e505220a9c159817f18a61c0c42840918122166a110cc0d0efa1d5410dcaaf19a5074e3f887d880a321740288015003e074c10d8d4283a72ddc02886530442074c4308729001a002c0048031043a09a437c804f177a2142110c729001a002c0048031043a09a402881d310c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc495803712e2000c4a484b9123222fc4b285c512760d1c1cc88a715ba176c00d870b1665037e48c88bf08ee120c45380df069325942e2834681bf22fc48c8483114e00e423b893b1256175409e88d70042029414f85670b0e0dd406280de81b3229c482847d12320364438804f114d0d1e49d80c507322a4218ac5ef0be60ffc1e942e984f2345a157c6fb06f909861578bba84b70adc13040798caa0d1c36b807904b60ba44cf845b06290d1e36b8680860311cc23b8301176d0d1630485ee845f15ec3308be50b7608bc4b243418682102c25584af07fa00221a0c10d13750a06140819b14ca112413f838304b10a061a0828080d715b403543418c9a25dc12c41e38546311400441d1838a228c1c4844881cf078c138801503a21a7407388f683c7078c197832d00121b8432982a319d90cf61498299111d078e0f180308677195c23987368437147410d43379a3e058219ac411062501463298b9b01922e3402843318d2209c2194c6e506432c9415186cc85db1974176431f82b21bf4318841304590c6e102865d0106043c2b98abd04810c665e88317802a367218ac85509cd0c4e37387008617145c2898008860713c45ce430184f20a366398270835b1bf410287d7040a0a3400440cd8cba0c046c08465019e03340d643018cba192c4bd826685ff17e42fb846285f31be413442ef85461b4a100c6e70c220c9c3dc40d58cb218442e78c2f0dce03540c78200812b02542c342ed88e20e94232426d82b209b20cac15f0dfa065211ac6550df208d216dc47d14990b6637c8870859f162411e819b032602ca158c47d0d55037e219811501bd01ae2b5806a84e713c43c882ec80ab06ac02a4271806e097a130c4810d0d0916122825e8417082c0e8425f91da399c00a8844848b1fc446c420b802a37fa05ac20b09ae02d405f8245022202b212dc6d70f49075600a81d483df005435840b3816607ba01ac41f0069079e21081e6827b07ec09e404b802a012a0b3c61b02cd02fe20d8c428167106c05f406b816601aa081c10300d503f607e806a8213042403540ad815a01aa055c0ab00d5043e087806a817f1074035408f811e01aa008c011017d044e0088112801f003c089424f928e2544278893884871b8c3298b1f0d9a1b44310832b00a107be26c824e83c71b843298bfb0d9e188c15141af83de254a0b8c4bd16050416463827081d7041403540af81d602bc13f41379826199a07cc1771a9a274a07bcb310ccd03d612e825e81b3195c15b815f0a5a03dc0f1408b816e0ac4240803f01162d7c07a813702e203e406c81af04b60e1454b842d050103e620b80f9031505c607a82b109022d7c09b81710c0e03620dbce751379069614985bf1835068e1938356833f195458940cd819a34fa07cc2b108f6329407c855516bd056e0a382ce827f068c02c82e6808f106402384b11c3e3562078c00301d3195453d4047884e0044039804681070e8c041403181e200546f18dff006203a44ea40f181e201a208bc7830a7101a65e8806912d103c60e88bc311fe07445e1869911ed03964a9892b129203c445340d3806e345a064c51d0c2e2e42034c699128d018e4a4869912d501561cc843715fd00de064803700d223d406482ef11ee032401b813f0bc2018c01f805500d206bc17c86eb09e227dc47c4037819200dc47940c98192015401b82ef027e17846378a23120e2474458891b073233f43d3872705da1fc448f40c9806e04fc2ea892314460bfa034c055082e039202ac05500d21bac608406980aa06dc01b82ef01a5015601b82ef027e17542f085b900c601540348261120e24744588923112a23145458243053e00e439f80c904e61a540104069806e0bbc03480d3923a1a7446e4069827e175403180d30bc2288c1cb4055806e04fc2ea85e100c622d4487895512422274069804f126100de0348055027e175401b842b05de178403186eb17861a9c25982d880d301a401b4055806e2f0c17786530dd62e6c08b80090c2e1b3c2158b5900aa27041fe830a822f00dc5e1865305de1bac0cf403785de1bac08b865304e6056c01b830109ba06920adc15b022e09cc329842b027e17843758ca3036e121c15d868482b7045c1398653027e056c65181b705f213bc39689c1065e0b6a0adc11702b60c0617782f909de2aac0e8415b822e09cc32982ef0dd6056c01b81a585b6067e18182e8822f23c408b81b705de067a08bc13f0baa23f409f85e10b72018c34f88fb103e217c45688c306f206ac1498301034a045a02ac05900aa139419e40e58902018c375865703161a1417c84ef14e6122407284470892137c646430b9a0e0742181c60b03a10be603188fb027e175447e813f0bc20be413988f10d3e0c0c461881f10be22b40d58293034a236408b82611aa10c0e461813f0b72178447883018eb6266c3a287590f3622b40d58cfd030a0a4c0e483af18990be647888f5027e175447e813f0bc20bbc17c826106020e6467e88b30d3a22aa180c7a70e4e2bfa17fc13f0baa23f217cc13f0baa018c37588f311e223ec47e870911e90bbe09f85d50dd60bae593800284c31bac13086a8813b027403542e98d9e051c36642db8012047430c89ca84db0cac1ac41d792a60eac49541d199ae23a434e8942827f075c32986eb0d4e1aa40e88059141a) (ReplayFast.packedGroup 6 0x42e2e880f38536220a074c07b010203964f883ba81b33a6c28384aa816705642a982771bc102a615482d280930c943c2401b879e02cc473800880031a7c5e28d9d1a2e0004072801b01ea03643e680490152231a072cd170992041c17a82491a360392054c2f303dd006e2ba83d10762081a000c0a912561a7c68b8d9d178a00844b781af00022574117801a81b30f240598d2700b603640a4877f03dd000600083b305f6081c0248d4f01ea0f241928d8c8037006c5c940a98d3e345c6ce8bc5015215d42bb810f016601244ee89bd1a4e07ba059c5750aee043c32685eb0792349c17040a98152036405983c9079e349c0a4800881671f3409e40a981ea09741e8813c80d7161c2c48385031a065c059805a80931f340ea40218042012448280e900d6120401e8021120a0ad4129821d172e08e405440f1856a1be412985e1043a227c0f5816b027d0396257834107a203d2035c90501d201aa044c5c5011102ee2b48c8481371b9430c82a30176185c00485890136163205dc6450da1026e372815903e20054317862d04da15842b1843b03e502562b78344811b1a5c44540898732180c1cd4085940a14ba036c7bd157e3272031c015105d01263f289048077043c1704001802a021401d800102da25c201dc015003a05c40104001802a00042b48d9c800300540428965011a00ec4b7800111ae325c46389bd12a624ac5158587117e0dd42e1871480030054042803b000225ba01dc01500420224001400180920054000892b01e23892000c0150092018c4a9869f010a2594046857b096620144258491039e10ac3488667187623bc3db87bd0f6a1efc50b80bb154a1e5418b82fb076600240988325060a13bc24b830b0a6a14dc03685f3127636641eb80db03da026c57f8361000200ec3e2818102d1018e00a88c7098a1bf4128863b0c862a8c2a98063063e08340044085802a241400a808502da02540858020812b00544b780950ace02344b885cf192e26f433387b7142e161c1ba8d98812b159c463819b190902164d585cf01e6005407488d70b9e02144538567011a12cc072892b014a0252074c0e9004102564b786670f6e285c04a40e58b9e159c4de8589032e0392079c015118e1bf4128863b0c12378a042c015010a00842b3814f01ca231c26184c90dfa057c2c382510b12207432181ad0286153c01f8ae5002203ca072c015135600840a78567011a3894078843f185e0054010896f0cce1edc53f8e2511ae05fc0ce826504ba0b94072816281e326f42c382f30b120e0c0888211021e032e07a82e0810b159c2e980850113295c4de408581e200542e98567146a25c44b7892b011a02144a980890ccd023600a808d11ae032c70d829512de229c48285df044210ac07841718bbe0072065c021117e0a844b7408d8522005404681710332008445f829b12dd02361488015011a25bc01085df057e1a0c1308551087a042c065408d8256005433081890326066c0cc805b117e0fac152814f114e02342c341898522062413e864d190906263308015190a159c00e858f07d634c448241719aca32120b6c015126d058e00a8de2829f173c00e4149821a26ba072c3b305f6002419281a9060903661918ea30792363205dca17097d014e2b480531909028e0d48148812f317c08e84a8811b15ac055408b815a1122031c69111dd014e0c6819700b603ac20740239a2e09e4733402181b222fc48c80630046229c01088d7120a0234569808b0556014a046c2ab114e24641a485670ba2333424380970479008601188a701b2018c13180a300422414495893b1232254c137897102e21dd455282350119028e05180370edd028e0518569117e008c453826300c6246415688190bde18241a440a3917e008c453829f123200e4445880512ba2b4c0c2816d12e202ec3a38753039a0724051821f0bf617f40a740bb9232018c49d88bf01b2008c4538ad30176039414f803912a629d44fc872707760624298816301c1062648c8063127602ec0118be9114d02ee1c88399017625920b6caf31209039648288bf1232018c01188a715a61ddc045c34712c9008e45f80e50116235c149890509020adc0ed86f9004504f60db81d481cb241437c820900d5037e1748bc4811b2594001816c80d700dc4b880031a29018e48280630df23092031c03700d6023413180d903ae229c45f82991cce09e4072817f055a018a046c06b11ae345c09e800280d7105c23980df038a0624224808d00d630aa0e2c0df08e6333404387770575062606f8385070611cc32b8bf118ea1a0206fc41708e6195c06f81891a5211ac0a281c503f1062606f8189120a06962398777067602320c4c47307d629a40c487771209037e06f8133882e11cc32b8d2908d605140e840df872222fc569895d082e11cc09988d701be0aec3bb8965166606943d140df88e631f4646808c81b322fc48c80df056225942e280d90116229c1a381338676241206cc919117e037c15889650dee00fc099893b01b20ac41a44133917e235c06f827b0bb625740c282b112ca11f437b89190cae1a14148834b114e023401c8375035604ca1a5c0df0cae1bdc62840df8dee037c3b080df125600dc4b886f712ca000c4a484b90696235c1a6895d0bb62f721a6c919117e1714504892a86970d2c54089048697)) (q (ReplayFast.packedGroup 6 0x218c06e886b0cb6023206ec05d00be010c0308041008a03743fb40898036022442d410b8066213a044c6590119006e00d886310be0c9c4458323064a0024330802710a6042c32f869510de26ac08a8887011221ca08ac5d7040a1bf40a9410b90be1914043802710a6018402f805d008a0104021865d0fee170433587bf04a61e54349887f04ee33c408584111bc1042e32388730ed2022434a84ef110e295443740b39946221a054cb51110d022607480b710d6196c044401b803629d4054401b803602a63df80a8812b040c02d401b80c2017c02e80450082010c4fc801b1116196c32c87f710c617042974033810e01ec03e810a80371e54330807d0102217c04a88730a7229c427780b709e612cc435886f0cba007432384a909560434322802710a6006c43b80330b0e065c4c0401b80c2017c02e80450082010c4d5801b0e4a221a04ac85f13f2021c030805f00ba011402080430cce1edc53f80b305ca0bc442b826502fe0254231857d0afe327204ac645012902ce42f86fd0c920b7442f80b3010e009c429807b00fa094c0ca8355109e0a9c07080e310ae317406280a510d6305443340b390be1fc4443802710a6094c1ac80b3063103ce05b80e9810e316a06ec0870b820e6407440b789e213dc0e740a9810e199a04cc4630b8e19a2043c85f010e0a5c42b4087810e21cc04c86b3039e218c4f18887015212dc02b86628133026414e884e8133222c04c869710b502a601388530b72171c2e08877147221ea04cc02710a6218c030805f00ba01140208043165226cc231806d10cd021e148802710a60a5c14e8857109e217c0af8253032a02a46988307110e021c044c68b1115021e20986fd049a0cac1898008810b009c42985b90ba60214331407190ce218c036c5c70cc60de403640578f7e1e54538402780e2220c02e805f008601840208045004e1fdc2e1866300e2220c14d87bd0e8a017402f804300c2010402280270fee01c444185c300ad01fe061812080e3052442f86f900ba017c02180610082011401387f700fa01c442b88630b8a01fc64e852f06ea30940d2884f10ce000c052886f159a0454388407f80ba017c02180610082011401387f700e2215c43185c50ee61c4c02e805f008601840208045004e1fdc03f807b05262c72038c05d00be010c0308041008a009c3fb885f10c606ac038805d00be010c0308041008a009c3fb85c500fe01ec0408cd50ca6195c445886b1b2602243b9887f0e260ab40bf81c680e3017402f804300c2010402280270fee118c2df81ab10be218c038833b00061a3c437407190d6364c1cc8aad0ed5015e03f807b1639009e043885700ae0704013888300e2052c0b781a080e3009c4418129004e220c0388c2f02fe0262013c027006e02da043c02700ae095c10540718536220c42f86f90536220c148826880af021c06e888300ae05fc021804500ba017c030804108c6172403840dd804e010c022805d00be0184020808708c6010c030804500be010402e85330bee0522043c14f110600dc043888710ae05a406e80f310bd03760a7888302d2015c0bf80dd02da04f20b4c291033e1be442f413d81ba021c42b8037110e174432a88630ace01fc03d807d0386069c0bc8169027a11cc23d879310ce213c3988c8882db00dc44387470f2a04f40b4c77710bd037601b88870caa159c03f807b00fa020435980e70c220f7c0e7887317320a4425b81a701ba14ea0a7c8630b9a015c0bf807081bb1d0c0e140718cc61ef43a2829b0449005e03880170482043a02bc05710ae0374441814b8542010c030804500be010402e8c2f08c606142e4809881bb03740a4c037110d03760218061008a017c020805d004e037429940f38baa01ec03e8a950562213c43380a501c61cbc50b86910e22216c13c886e81bb018402f805d008a01045be82fe80af015c441803702f6221a02bc02700ae02de18c888680af03cc02b809f00860184022805f0082017403d807d016e118c59c87bf14ea038c42780dd04fa0aa442f40f38522037413e40b78ace199c3de8abf012b16342c483750b72327202bc057110e20d442f4057804e010c030804500be010402e85330bee0252013c07f00f602dc013888700ae03cc0bd8883053619943de8745157e18240e581a709ce0e4403d80810776218a09fc29b039504f6439888b0ed229c427b830110d503ce09480f3110504a62e688628217031407040f3804e221c0bd805781e6015c04acc2f10ed015e04a8857038215ec094865511061724150810b1406015a094c0b70ade070410181290295042e1508ca681e7070440c8094813319945018224804f02dc0e08c590ade18242f785ed0c7618e404c822907c209544fd8026816f02dc2ea80f2816f02dc2ea8882816f042c3de8745016d042e021804500ba017c03080410216329c23140b7816e16e403f807b0396069c33487bd157e16e42b7807b010218242db8c5710c502de08585b90ade191c32486550b461974441886b016e218a06ec30710bd02de14d8043008a017402f80610082118c0e0807b010219a43de87bf0e8a2afc53a8057044a0ef40bf837506f2219c05b8283089639342f685ef07ca084c02d40b780fa027c05b80dd109d042e2e888630b72042c441856f00f6020433487bd0e8a2afc1128c270779) (q (ReplayFast.packedGroup 6 0xe4407388f911ea0c0c0fd88c280371eec44940178ade195430d85ad00f235144cc8bc104e100360068033110e1a2c0e7400d802e00d4435807d0102013400b80db0066221c02e805f008601840208045003a1fdc01a886b001a220c013885301ce222c27f801b08fa219c431803d09720e645b08aa710ee029457d8856802f0034441802710a6213c00b813b10e5005e01a886b001a220c00e884f002e000c43788670066221c25c805d00be010c0308041008a1fdc03e827310c5005e00688830902005a026c873016e045a01ac85f001a220c0138853006a11dc3f24035804e214c00688830cae178437c822b06fa00f40784033801a00dc441401d804e214c00688830caa29ec42f401b801a220c00bc02710a61f9442f400d8086011402e805f00c2010400b8463001a171c431400d801a217c10580a90086011402e805f00c2010400b84630e4a00360438043008a017402f80610082005c23186650f6a262c00681a700361fdc53e860110be007442d8c0f050e222c18e86e7011a1b3a00ec85f0086011402e805f00c2010400b8463010e00340d3801b0fee29f43008bdb037e0b14662888b16a200d200dc0870cca1efc53a87b51316006c42f800d034e021c00e885b181e0a1c445831d0dce294a00ec02710a6175c12982370f3a18242b7800d036606d46788d2700b6007443980f310d6020c6a280f502060c940a880d10145007637e815d0c8208b4019401b8c12009c42985d7001a069c04386590cba222c4358c0f01e6217c42d887304a61bf41188d27172a042a00bc85f0036219c00b802710a6177400682530dfa2bc400e804d11160cd43d0818f150e184419581bf02d6026a026c0170036219c01388530bba1bf41298af1003a00d63458886803b27ec52c401b810e199c00b802710a6177400681a7010e01ec03e87b50f7e262c53a885f04a61bf4578801b181e216c5948d2710ae2e545e6884e8037005c42f81cf0fe21a3c443401790be21cc00b86e70de6222c443801b10ce218c079886b004e214c2ee800d034e021c030805f00ba011403e80410102010c33380e90f7a1ed43df84ef09e6266c4c5879510de14ec2598c0f10b62bdc086831b050e1fdc35b85c10b2d006e04384bd00ae199a00bc873004e214c12980170bba0b9a00bc0f310d6009c42985dd001a069c043863b031e190c1f3858f031a199c0748267037e1ed427785ab0cba262c582400d804e214c00e85d7001a01b4270886b002e21cc038884f08f200740f3801b10ee159c01a88870d2226a442d401b809a1ef455f801d001a21ac00b887300e2213c23c802710a603341c881e700da1384431801b00f602042e383b706ea02142d7807f1426221a042c573011501fe00e806100be0174022804100861824392404d90c6021c030805f00ba0114020804301320074006886b002e21cc038884f08f2009c42980cd074a01b442f82b30036159c0ca82530dfa056c026833680db0074431801b004e214c030805f00ba0114020804310ce01b443b85d3016901c600e88630036021c013885300f601f4040807110ce01fc333407190c60074006886b002e21cc00d808700f601f42708471010a1efc53a80e1018601c2042c087004e214c580866b10ae16e42e38a3910ed01fe03687bd0f7e21dc55f8a750182038c1c880a5076a358c42b4071948211a4038888a80671044004401f89aa326a00ec86300ba017c0218061008201143fb85c1003a007c18e803310bd007e00d801710e601fc445800d10d6142c43185c1010201ec043866b0f7a2afc1dd83910f6a262c144885f018600cc2378247003d01fe00b88730d161a5c059824480e3140434a886e8067021c33587bd157e32741ba8863010201ec1dd83910f7e29d4006886b002e21cc00d802710a601f40ca82530dfa213c01e80e303ca07a404f817f054e215c3fe80a505ca219c1ac84710912150c226401d80ba017c0218061008201143fb88630b82021c33587bd157e1efc53a800d10d6005c4398661004e214c00e886f0bba118c03f850b0d2a222a006c863010e018402f805d008a0104021844f001a1fdc2e089f11b2500360198863089e006c043807b010201c400685b901c90036325800c80e300cc325801b004e214c1c885d70b6500ce431844f002e21cc00d8087004e214c03d806100be017402280410102010c04284630b8e01c433387bd0f7e2afc53a8c9d0a5e0eec01983750722213c23f85d7050a16cc2b8808a810b218c227801b010e009c429807b00c2017c02e8045008202040218667010a1ef455f80930776170443d80b58ace080c2a485330d26222a049c02710a60e441cc80c110f500d623f80b4802f03cc43588630036021c013885300f6020433380e90f7a1efc2778abf14ea01fc43b809307220eec2dc85c110f60e942b383a304061524445869709e6216c4378035002d024e43180e909de021c33387bd157e1efc53a807f10ee020403e87950a7612cc435801b0cc2009c429806100be01740228041008603043fb85c1193a0dd406e8867096a21bc00e841f095611bc5618d5b01250376435808700f601f424484e108ea112c660884e80ff21ac431801b010e01ec03e80810b8e01b41dd886707221224270847500fe11ba044c6e506522c9430b81e28037006c42d8089011b) (ReplayFast.packedGroup 6 0xf43228c850322194c087828c807700f400d8645190a064410a80250cae195402586470076019c6b78383011e111c3378076807b009400d86570caa012c32986470c8a26f4642803b00ce35bc1c2838300b616c407581070202111c0c6866f0cee01d41618339023d00ee3238645166a161a012c01b0cae195402586490c8e191405d8025137a081c3b180970792016c01d80b9032601040758139081d00ee32b86550096006c3238645004a26f43b180970792081c05d803d00b6194c0ce828d1862041c1658176804b006c05d86530c9208440c88219132600ec146401b8ca61914022801b004a39d41464025808a013413b80370ca6008432485e9004a012424e40258ca60a3200dc045009a09dc32b86550096194c0108649137a3b2c1e485e9004a016c6bf801a809b011432285ed0c8a01140268d730cae1954025864719ca31ec426866f0ce618e2026c6490c8e19142f685ef19ca083c31f866d0c79011601b80438ca6373c010402598f6009201ec6490c8e014c0cb818d0272129402d80b1013900be32b86550c8e191418a85ef005a09dc06c8111020900b6261804a805700f412f40298dce032402e401f8dce0d52007c6e7002a0aa4178825714860c9c00f811f02aa044c00780ab04fd007e17881a2800f09d449440059046017c0228843106e171c015802f000e00144154007903e208c02f804d10661bf400380431076197420b847100520564286855f003e11a42448d1f09b2033c0a183a304a20d641c480d11a62223422440299046017c0268833005a00a4004402d800e105c021883b0a120bb2014c0431076208c02f804d1066207c0d685d7102639fc2048045108620dc2e3802d005200bc14d8ca70f7a1d1455f81c90afe0eda02ec5a50011013641b80451086001c0f087b5154a017441585c7005200bc3de8abf077610241dc83750e8a00b4030806300f2204c2bf8b3f009a203c303881680c301844238043107618242fb883e80c7207c0228843005a00a431e823f04a604fc409405f9046010c41d8029005e159c2e78c2f0b0e0dd402f883300c6081403d80650812305c1da8abd0ed620ac552805c80cb001c021883b0ace173c2c38383185e209440f80650c7218f4036825306a2016c0ce8259015d018e411805f00c6001c021883b0ace173c2c38383185e209440f8073182e019403d807d102e01c411e407d82fe207c003807b009a204c0cb805b00e305440384065808620ec2e78007104a207c69382d110361844639405f808620ec2e78063000e159c2c38383185e20944118061108e207c0d6815900ca016c03d80711a4e017a03dc17f031a064c409804d102d01c605880fd025d0136022804d1085019640f81590dfa010c41d85cf000e159c02282510432325c0cb835d081a05841604063800e010c41d85670b9e161c21c844108760194003804510860a4414088170542018c4094065808a0194421406d808a210c0bf80431076173c2b38c97032e205c409804d85420132030c81f1446001a026c045108600b401485cd0e920bf2003c04d103e209c3de8abf0f6a208c03088371316001a030c045108600a40178060800f001c0de404d809a204c02288431046199c33185c7106e018e021883b0ace175c0228843052e28dc40b4007809a204c003884b008a210c016802b051e0a5c40d8b29102d0136026804510861734411404d808a210c14d8045009a210a003c827008a210c021883b005a00a4031881300e20a6c41182fd0b9a1edc4f78a1702fe10bc1ba8379000e20da031c82300da018c41580431076196402288430c22171c41b856709460534091821b1a8a26fc4cc805f108d01b6022884300da205c14b804c80f3010c2eb883a80db209c0388043107601144218029005e208c036842f0ef22afc1dc85b90b8e28e441b4071802a20bc25984b5097220cc530884680c700544178827008a210c227811b0f02285c03182970536207c40b8813104601b421784b3097229e4423406d808620ec1ba8379143620da031c44f008a210c649811a80c3171c620405d805600bc22b87b109ee0172022c043107600dc42380451096207c100805f8d22206a02ec0631095010e0368061008620ac02e805f00da16e460f88270cae00b4014802b0d061a04411829108f617144078813058e2c2c40b406d950601c441b87a90e1a1e9c4fc806d1046010c415805d00be00a40178a4b1882209a038c7a90e1a00b40158071102e0a2c02f8043105601740c5880f0cae0b1c14c881280e31ea438680431056017432b805f037a0a441498a2910250196016802b1401017e40f86f3108e1b9c345884a809b19943da898b0379010e032884b00ba010c371881e80870134417802b005e017402f84590f121c34032884b0ca6010c341806d852206f2032c04d0d2a20ba030c8370b7a208a02fc4ff09e200840738832809b013402ec843104600b401785c11362198a02bc6ed05d5013600a884b008b00dc3458846808700b401785b90b321e9c3938c7e808301bc075809c807b211434e8946806b07fc0fb810901fe0f1c02d40338d4e1aa403289fb0bba0f940e940278de61aa401b82f711d626ac34e801d806e251200dc69704e1005e00b82b907bd005e3dd801511ee006c2ec856f0c36195407687bb0b5e06cc00b81a70b5a)))) (q (q (ReplayFast.packedGroup 6 0x5140d84011802a399c01480190022007a00cc9bd0032132c02140118966004200fc06f002a399c00f8029096624a400a8e670aea0f44125802f1d460c2c01b8938805f005473380310072092c01782e303fa0c2a01bc00312da095c07a88d504960a5c277813701ee0e4405e402f800600a40378939002a399c4b6809d0aea0f4412584ef006200e416e898503ba0dcc1c8802f026d00c612585750eb9004600a8e670256008c2ba824b0022261401c80470a0604d2011c003125225b404f8431142e1edc295802f0156008a017c00312da0a5c46a402980de005473384af07920f4407a83411a4e240a00fc0f5013900764b88dcf1cce345c00f806f079e12c428183b312b600a42b7896314ee0072014c9711b9e202468b401f94ba20242ba810e803b000c4b689391b4e11442148b4480370054002401787a6162c1f2844a800700dc00b80028033106401c8cdd079e132c4de84b11a4e07dc02382e10c9a2c5a005c00b0d9d003e30586d9136e00743678d23001719144eb85ec800b23dc0058947000a250400c800f129100660058d12801f1a4410088e0801700144a08019001624b400f898d0435002e00d8019089e148436e80051282002c18e8a528017002c4a2800f1192006c00289410032113c29082970cce1ed44c58287034e00a4193832b023a10043fa820a8053006c00289410032113c29086dd14a5006600289410032007e4a4869716a2238200cc6dd131a196454282d4800b007c4a38b51003e251c026800b128a00a449f85bb0cc600a449f890b06f2006c49e800b128a16ec00788c90fda1edc3cd89db030e001438b803b172500162dd87b70f36276c0c28379000a3abc00c40058b761edc3cd89db0306061c3de8abf142e0de41de83b907b60e5400284328053007c4a380490dba27fc66b89430d5227ec4eb83eb0089007e420869f1a2e002c4a2801f0052199c3da8aa5125a0c9c2c8868d12860594277802e801f01543ff89470016251400f86670f6a2a94025894300a200a4193892d02ca003c277803080ab1ffc01540538aea17b2028c7ff1a2d013e01a85ec80971ffc02540298cb61b9c014821b0c322d02014c6e70cb62d54014404d94462472025c9470bca0c62024cbf51291006e00d88f6808f08ec01ec147080a002201ac1fd03ee00d400483c3079a025201cc323046500c658888988037006c018401f8016251400f829b1165007e47b803905221a7c12988451a2e0bc4193801e8073002c4a282971191006e00d884480631fc44a3402392da1504452402187ee117200ec32f065a002430b802113820ff400e85f0804319142f7801d85921aa200dc69f1a2e2f44372860b00a5005e00b868b0041005e00a868f0015000e00180170045000e00189170062007400d804b120601240d240318036258c00e88a51272013402788bc8037000c4ad804d117a006c2e589168037175400d890313ea2354001895b030a007445282990baa006c37c8c1f122e24e401c80c50e7e069c1018030803b006c16c89028007240c028801b0006258c2ed8a7b0df20162001c0511272245c00d85d10ace007445e800305b60af454a892911aa05e419e805d1149000e00e88bd0ace174400b800300ae014449c801b12a227d411a817d02f20cf445281a7008d000e01e89630ace000c00d80550bb6096c45280511272005c6d382f902f20a4406281a716d500f6001801b0bb6096c0288a7b0079015600d88df05b5000e0288939122e006c49480030ba2159c02a82af0df60af454a88bd0d0623540bc88a5052201760d380c51741015602882350005014600b85db12061be460f8022809b006c0fa401781ce245c0288939002a093c36f801b00aa01740268cc312b6005c4b18e8714ee16f43418789173e0ae4386860115f21d3a00bc05d002e00c202ec0550dbe240c02e839f14a60f7c08c83431591017602886df0036258c02cc683056e00f202ac0e7122e014449c8015049e16e42f085d5117a01544b1405192061b7c028404d809a240a002c0a1014e0012029cd1700d20c8402982c505dd002e47b8037128e015c00d800b12863314198400b801624fc01b85f7128d015e02b891d1a2e2bcc47b4057806e10ac06f8946809730cc0258a68803b006c53d400b80161be447b400b91ee002c02b801b06fa0352005c01d1216015c073801b06fa22cc4a081ab0b8a0164121800b09de24b4027839911322dec48e81570d7602441ba860105ae06ea02cc069003b198400e40578cc2251463982711a2e2f0c4a240538d3e345c422868f064e23da026c2b50249012e0b9817480930fac6468132808f03145748b8a808b15a454e858c808707dc1994041802a300201fc06f021e12ba017c94115fe242a002c005005d00f601e88bc8037194c00d80d2807b24e448b804f11490036006830e8077003438d4005800a2652017c00d0e3100b6006899c8037195400d802d00ae010a016c01b0cae1954025847d0b2a00b4322803b11be02fc1c282ad00d60b3c40c802e8077195c32a804b0b2a00b43228c7b1d96009613b85ec8037006c3228c2b007600f400d8645190a065c01f8191042a066c02c80250cae195402586490c8e019c1c1843b0882010404e82e70ce201145e9804701ad011632b864719c605f409340418cae1954025801b0706) (ReplayFast.packedGroup 5 0x143478009001a258c2d680170fe900660d482f51205005e2eb81b8801b000c00980011a2e00ac00385750bde07f410d82a309de0014347896d12721ed455284530bce09ac4c587bd13361edc2f683fd023a04c41b781ed06be00444ad880107e2031c01685970ca2095c46a8297044e00340c18720800f000c00b801309de0004002868f0022256c004896d0056345c07a833f0546086c00c81670bda258c32585bb168a1ed45528003000a1a3c49c896d005603d42298b110186229404e809f015a02ac0ab88d5052e001a00cc0011a2e00ac009801701ea0014347833f04360a8c277801112b60ff408e832f0032004c0008d170d7a0014347802b198a240a00cc003000a1a3c4b68d170f72258c2dd8663000a1a3c54c40178006004c2778001000a1a3c008895b001225b40158d1701f6007432585750ade023c4b185bb0032147410d850b03fa17c41df801702ae198c39a8492803300040158009003a191400c401d809e17ba00cc013028200040158d170032022408e401980060004002868f002613bc008895b12da345c1fe816712c62a645a240138002004c68b80050d1e05944814013800200ac002868f1a2e0c9c4814011800200143478903000200ac2b485ef03fa345c009821b0021004e0008d1700560c9c0b2401180060004002868f127225b40158d170ad217bc00485ed006a290c46a81fd052e0c9c15183fd0bce04742c586670f6a2a945c588a500220b342c685871032076423640118ad206a41728979146500260008bdb0055000600a8e670002004408781ff0aee17bc00080151cce004408780f5021a041c00c87cd094e15dc24a876300b600240ef8be08023000400c82068003005400880010025004600a8e6701ea007c008824900de0d04000801c802300540008903003e00547338d270792274c008401f802a399c07a801f079e17a417180390081007e00a8e67003e12c43e6806e803f005473380f5003e101407c806f007e12cc46389bd008e0b8c0fe830b0272027401180018d160004482401f83ee32d411d85f30c9600f42584019802a399c24f801f021e15d42f680151cce007c0878575093e04340d880151cce007c0878575093e041c2018018803f127c00a87cd1ccd007600f80151cce0074087849f13a5007600a8e6717b6007200fc0151cce15d41e88013021a0092009c013003b004448140198dea0fac73a805a802300547338011003201bc66e84af00720f241e880f51b19006600a8e670032007c00e8038803f000c00a8e6701ea030c037896d130a0b8c6c688d503fa0f9425884ef061624e414b8c94803315d41e8824b0062)) (q (ReplayFast.packedGroup 4 0x88c003820a801b009c002400b80420012004c8e311ca237461188da800b00240038004801323fc00d8005920a1a546c389d5000a27540098d230492002c004800d14de07f40118bc8801b348c16f81f7002a1aba004c0131a46005c00481f7001e032a002c011001a00143e6800a802f005c00c8015802a016a00bc0110039001600680050027005c0098276802f00945ed80168007000c00f8027000100960078052804719342ba801705c1007e14b80030002007c46b8b510d2e230200ec00d0039008637986a90d4e00444fd401b8d32006a00fc01b000e1a644684005895e001200ec4a9000900662558004802f043c002401589a60012009c10d000900462688004801f0f44002400d87920012005c06f0009002625880048007000c6dd40078002182c00786d90d4e26dc0048309000e27ea004c6d90d4e0024007860b002a04b41888217042600842f7857515ce17c2004c6d9001e182c55086a90d4e0c34003c00b07ca341a000c00102c601a2000c0011a2e182c0018001000a1a3c4b68d170022256c00385750bda0da400485b90b7603bc4b1400980060004002868f12da198c0008d170056004c00385750bde07f410d82a30bda0ff408e80050d1e07dc1e3805b0012192400c40098002345c01580070aea17bc0fe85ed06d2) (q (ReplayFast.packedGroup 1 0x143ff800d0006004400286f3001e082a001c0051446002c0028007000a1bcc0018c730cce1edc50b8a5b0011004600286f30065003e52d8004800f) (ReplayFast.packedGroup 0 0x80050fe2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  intro h27 h32 h44 h54 h58 h59 h61 h64 h91 h100 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1051 u69 69),(R u71 Z2002 71),Z2806⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4006,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1319 u122 122),Z2265,(R Z3099 u122 122)⟩,⟨⟨Z610,(R Z4099 u32 32),Z610,Z610⟩,Z1517,Z2409,Z3317⟩,⟨Z850,Z1725,(R (R Z2565 u49 49) u58 58),Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3954 u32 32),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1120 7),(R u121 Z2104 121),Z2846⟩,⟨⟨Z431,Z4027,Z431,Z431⟩,Z1390,Z2313,(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨(R u70 Z668 70),Z4116,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1558 u32 32),Z2429,Z3380⟩,⟨Z895,Z1784,Z2624,Z3784⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3970,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1187 u32 32) u56 56),Z2161,(R u120 Z2910 120)⟩,⟨⟨Z473,Z4049,Z473,Z473⟩,(R Z1425 u91 91),Z2353,Z3245⟩,⟨⟨(R u71 Z727 71),Z4134,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1617,Z2464,Z3509⟩,⟨Z951,Z1880,Z2655,Z3864⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3990 u32 32),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1263 u91 91),Z2214,Z3052⟩,⟨⟨(R Z552 u44 44),Z4081,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1479 u125 125),Z2374,Z3296⟩,⟨⟨Z786,Z4155,Z786,Z786⟩,(R u1 Z1644 1),Z2485,Z3598⟩,⟨Z998,(R u70 Z1935 70),(R u120 Z2691 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1056 u69 69),Z2011,(R u120 Z2833 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4012,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2272,(R Z3104 u122 122)⟩,⟨⟨Z618,(R Z4103 u100 100),Z618,Z618⟩,Z1522,Z2413,Z3327⟩,⟨Z872,(R Z1742 u100 100),(R (R Z2589 u118 118) u122 122),Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3958,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),Z2112,Z2858⟩,⟨⟨Z442,Z4032,Z442,Z442⟩,Z1413,(R Z2323 u125 125),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4121,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1569,Z2433,Z3388⟩,⟨Z905,(R Z1795 u100 100),Z2632,Z3792⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3976,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1194,(R Z2167 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u27 Z493 27),Z4054,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1456,Z2359,Z3256⟩,⟨⟨Z735,Z4139,Z735,Z735⟩,Z1625,Z2468,Z3515⟩,⟨Z975,Z1886,Z2662,Z3880⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3994,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1293 u25 25) u58 58),Z2219,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z563,Z4085,Z563,Z563⟩,Z1487,Z2379,Z3300⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4160,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u65 Z1679 65),(R u121 Z2519 121),Z3641⟩,⟨Z1002,(R u70 Z1946 70),Z2742,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R u120 Z2045 120),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z403 65),Z4018,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1375,Z2276,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R Z627 u69 69),(R Z4107 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1528,Z2418,Z3337⟩,⟨Z878,Z1746,Z2594,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2895 120)⟩,⟨⟨Z454,Z4037,Z454,Z454⟩,Z1417,(R Z2328 u125 125),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z686,Z4125,Z686,Z686⟩,(R Z1581 u91 91),Z2444,Z3434⟩,⟨Z925,Z1806,Z2643,Z3824⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3980,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u120 Z1204 120),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z513,Z4058,Z513,Z513⟩,Z1462,Z2363,(R Z3260 u125 125)⟩,⟨⟨Z768,Z4145,Z768,Z768⟩,Z1631,Z2473,Z3568⟩,⟨Z982,Z1895,Z2675,Z3897⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3998,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1298,Z2250,Z3085⟩,⟨⟨Z574,(R (R Z4090 u32 32) u100 100),Z574,Z574⟩,Z1508,Z2383,(R u120 Z3304 120)⟩,⟨⟨(R u65 Z828 65),Z4167,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1685 65),(R u121 Z2528 121),Z3658⟩,⟨Z1034,(R u7 Z1978 7),(R (R Z2750 u118 118) u125 125),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3948,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R u121 Z2096 121),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z411 65),Z4023,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u27 Z1383 27),Z2306,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u6 Z651 6),(R Z4112 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1532,Z2422,Z3372⟩,⟨Z886,Z1754,(R (R Z2618 u49 49) u59 59),Z3775⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,(R u71 Z1155 71),Z2148,(R u120 (R Z2906 u118 118) 120)⟩,⟨⟨Z466,Z4043,Z466,Z466⟩,Z1421,Z2335,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4130,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1586 u91 91),(R (R Z2460 u44 44) u64 64),Z3472⟩,⟨(R Z945 u91 91),(R Z1823 u44 44),Z2647,Z3860⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3984,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1251 121),(R (R Z2196 u41 41) u59 59),(R u121 Z3036 121)⟩,⟨⟨(R Z526 u91 91),(R Z4077 u32 32),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1471,Z2368,(R u120 Z3292 120)⟩,⟨⟨Z775,Z4150,Z775,Z775⟩,Z1637,Z2480,Z3574⟩,⟨Z990,(R u6 Z1920 6),Z2682,Z3902⟩⟩,⟨⟨⟨Z315,Z4002,Z315,Z315⟩,Z1307,Z2256,Z3095⟩,⟨⟨Z579,(R Z4094 u32 32),Z579,Z579⟩,Z1512,Z2389,(R u120 Z3308 120)⟩,⟨(R u65 Z835 65),Z1707,Z2537,Z3712⟩,⟨Z1041,(R u71 Z1994 71),(R u54 Z2762 54),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3936,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1053 u69 69),(R u71 Z2003 71),Z2817⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4009,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1320 u122 122),Z2268,(R Z3100 u122 122)⟩,⟨⟨Z612,(R Z4100 u32 32),Z612,Z612⟩,Z1518,Z2410,Z3318⟩,⟨Z854,Z1727,Z2570,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3955 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1127 7),(R u121 Z2106 121),Z2847⟩,⟨⟨Z433,Z4029,Z433,Z433⟩,Z1391,Z2315,(R u54 Z3178 54)⟩,⟨⟨(R u70 Z670 70),Z4117,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1562,Z2430,Z3382⟩,⟨Z896,Z1786,Z2625,Z3786⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3973,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1190,(R Z2164 u122 122),(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨Z474,(R Z4050 u32 32),Z474,Z474⟩,(R Z1426 u91 91),Z2356,Z3247⟩,⟨⟨(R u71 Z729 71),Z4135,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1618,Z2465,Z3510⟩,⟨Z972,Z1881,Z2656,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3991 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1269,Z2215,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4082,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1480 u125 125),Z2376,Z3297⟩,⟨⟨Z787,Z4156,Z787,Z787⟩,(R u65 Z1670 65),Z2486,Z3610⟩,⟨Z999,(R u70 Z1938 70),(R Z2697 u100 100),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1071 6),Z2016,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z370 1),Z4013,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z2273 u100 100),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z619,(R Z4104 u100 100),Z619,Z619⟩,Z1523,Z2414,Z3331⟩,⟨Z873,(R Z1743 u100 100),(R Z2591 u122 122),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),Z2117,(R u120 Z2890 120)⟩,⟨⟨Z450,Z4034,Z450,Z450⟩,Z1414,(R Z2325 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4122,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1570,Z2434,Z3412⟩,⟨(R u27 Z907 27),(R Z1796 u100 100),Z2639,Z3816⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3977,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u120 Z1196 120),(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z501,Z4055,Z501,Z501⟩,Z1457,Z2360,Z3257⟩,⟨⟨Z739,Z4140,Z739,Z739⟩,Z1626,Z2469,Z3546⟩,⟨Z976,Z1889,Z2663,Z3881⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3995,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1295 u58 58),Z2220,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z566,Z4087,Z566,Z566⟩,Z1488,Z2380,(R u120 Z3301 120)⟩,⟨⟨(R u65 Z821 65),Z4161,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1681 65),(R u121 Z2522 121),Z3652⟩,⟨Z1003,(R u70 Z1949 70),Z2745,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3945,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R u120 Z2051 120),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z405 65),(R Z4019 u32 32),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u27 Z1377 27),(R Z2298 u41 41),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z628 u69 69),(R Z4108 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1529,Z2419,Z3339⟩,⟨Z880,Z1748,Z2613,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2902 120)⟩,⟨⟨Z457,Z4039,Z457,Z457⟩,Z1418,Z2329,Z3211⟩,⟨⟨(R u7 Z703 7),Z4126,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1582 u91 91),Z2450,Z3437⟩,⟨Z928,(R Z1820 u44 44),Z2644,Z3830⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3981,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u120 Z1207 120),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3026 121)⟩,⟨⟨(R Z521 u91 91),Z4060,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1465,Z2365,(R Z3261 u125 125)⟩,⟨⟨Z769,Z4146,Z769,Z769⟩,Z1634,Z2476,Z3569⟩,⟨Z986,(R Z1900 u69 69),Z2677,Z3898⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3999,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1300,Z2252,Z3086⟩,⟨⟨Z575,(R Z4091 u32 32),Z575,Z575⟩,Z1509,Z2385,(R u120 Z3305 120)⟩,⟨(R u65 Z830 65),Z1687,(R u121 Z2529 121),Z3660⟩,⟨Z1035,(R u71 Z1988 71),(R (R Z2751 u118 118) u125 125),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3951,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1105 u118 118),(R u121 Z2098 121),Z2843⟩,⟨⟨(R u65 Z412 65),Z4024,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u27 Z1384 27),Z2307,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u70 Z661 70),Z4113,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1533,Z2424,Z3373⟩,⟨Z889,Z1760,(R Z2619 u59 59),Z3776⟩⟩,⟨⟨⟨Z162,Z3967,Z162,Z162⟩,(R u71 Z1156 71),Z2154,(R u120 (R Z2907 u118 118) 120)⟩,⟨⟨Z468,Z4045,Z468,Z468⟩,(R Z1422 u91 91),Z2340,Z3242⟩,⟨⟨(R u71 Z721 71),Z4131,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1614,(R (R Z2461 u44 44) u64 64),Z3479⟩,⟨(R Z948 u91 91),(R Z1824 u44 44),Z2649,Z3861⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3987,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1252 121),Z2201,(R u121 Z3037 121)⟩,⟨⟨Z527,(R Z4078 u100 100),Z527,Z527⟩,(R Z1476 u125 125),Z2369,Z3293⟩,⟨⟨Z778,Z4151,Z778,Z778⟩,Z1638,Z2482,Z3577⟩,⟨Z992,(R u54 (R u6 Z1921 6) 54),(R u120 Z2684 120),Z3904⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4003,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1312,Z2259,Z3096⟩,⟨⟨Z580,(R Z4095 u32 32),Z580,Z580⟩,Z1513,Z2390,Z3309⟩,⟨(R u65 Z837 65),Z1710,Z2541,Z3713⟩,⟨Z1043,(R u71 Z1997 71),(R u54 Z2770 54),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3937,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1054 u69 69),(R u71 Z2004 71),Z2818⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4010,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1321 u122 122),(R Z2270 u100 100),(R Z3101 u122 122)⟩,⟨⟨Z613,(R Z4101 u32 32),Z613,Z613⟩,Z1519,Z2411,Z3319⟩,⟨Z860,Z1736,Z2583,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3956 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1129 7),(R u121 Z2107 121),Z2849⟩,⟨⟨Z437,Z4030,Z437,Z437⟩,Z1395,Z2317,Z3200⟩,⟨⟨(R u70 Z673 70),Z4118,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1563,Z2431,Z3384⟩,⟨Z897,Z1789,Z2629,Z3789⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3974,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1191,Z2165,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z484 27),Z4052,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1428,Z2357,Z3254⟩,⟨⟨(R u71 Z730 71),Z4137,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1621,Z2466,Z3512⟩,⟨Z973,Z1883,Z2657,Z3868⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3992 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1291 u25 25) u58 58),Z2217,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z556,Z4083,Z556,Z556⟩,Z1481,Z2377,(R u120 Z3298 120)⟩,⟨⟨Z789,Z4157,Z789,Z789⟩,(R u65 Z1673 65),Z2487,Z3613⟩,⟨Z1000,(R u70 Z1940 70),Z2700,(R Z3914 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u54 (R u6 Z1076 6) 54),Z2022,(R u120 Z2835 120)⟩,⟨⟨(R u65 Z396 65),Z4014,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u27 Z1347 27) u59 59),(R Z2274 u100 100),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z622,(R Z4105 u100 100),Z622,Z622⟩,Z1525,Z2415,Z3333⟩,⟨Z875,Z1744,(R (R Z2592 u118 118) u122 122),Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),Z2135,(R u120 Z2891 120)⟩,⟨⟨Z451,(R Z4035 u32 32),Z451,Z451⟩,Z1415,(R Z2326 u125 125),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4123,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1575,Z2435,Z3432⟩,⟨(R u27 Z913 27),(R Z1797 u100 100),Z2641,Z3817⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3978,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u120 Z1198 120),(R Z2169 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z504,Z4056,Z504,Z504⟩,Z1459,Z2361,(R Z3258 u125 125)⟩,⟨⟨Z746,Z4141,Z746,Z746⟩,Z1628,Z2470,Z3563⟩,⟨Z977,Z1890,Z2667,Z3883⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3996,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1296,Z2221,Z3083⟩,⟨⟨Z568,Z4088,Z568,Z568⟩,Z1500,Z2381,Z3302⟩,⟨⟨(R u65 Z824 65),Z4165,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1682 65),(R u121 Z2523 121),Z3653⟩,⟨Z1004,(R Z1952 u118 118),(R (R Z2747 u118 118) u125 125),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R Z2059 u100 100),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z408 65),Z4021,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u27 Z1378 27),Z2303,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u6 Z644 6),(R Z4110 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1530,Z2420,Z3341⟩,⟨Z882,Z1749,(R (R Z2615 u49 49) u59 59),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),(R (R Z2143 u44 44) u58 58),(R u120 Z2903 120)⟩,⟨⟨Z460,Z4041,Z460,Z460⟩,Z1419,Z2330,(R u61 Z3225 61)⟩,⟨⟨(R u71 Z714 71),Z4127,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1583 u91 91),(R (R Z2456 u44 44) u64 64),Z3439⟩,⟨Z931,(R Z1821 u44 44),Z2645,Z3858⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3982,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1210,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨(R Z524 u91 91),Z4061,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1466,Z2366,(R Z3263 u125 125)⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1635,Z2477,Z3570⟩,⟨Z987,(R Z1901 u69 69),(R u120 Z2678 120),Z3900⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4000,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1301,Z2253,Z3087⟩,⟨⟨Z577,(R Z4092 u32 32),Z577,Z577⟩,Z1510,Z2387,Z3306⟩,⟨(R u65 Z832 65),Z1693,(R u121 Z2531 121),Z3707⟩,⟨Z1037,(R u71 Z1991 71),(R Z2752 u125 125),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3952,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u121 Z2100 121),Z2844⟩,⟨⟨Z417,Z4025,Z417,Z417⟩,(R u27 Z1385 27),Z2309,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u70 Z664 70),Z4114,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2425,Z3376⟩,⟨Z892,Z1763,Z2621,Z3780⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3968,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1158,Z2156,(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R Z1423 u91 91),Z2341,Z3243⟩,⟨⟨(R u71 Z723 71),Z4132,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1615,Z2462,Z3483⟩,⟨(R Z949 u91 91),(R Z1825 u44 44),Z2650,Z3862⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3988,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1260 121),Z2202,(R u121 Z3039 121)⟩,⟨⟨(R Z550 u44 44),Z4079,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1477 u125 125),Z2371,Z3294⟩,⟨⟨Z781,Z4152,Z781,Z781⟩,Z1639,Z2483,Z3578⟩,⟨Z993,(R u6 Z1923 6),(R u120 Z2686 120),Z3906⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4004,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1317 u122 122),Z2261,Z3097⟩,⟨⟨Z607,(R Z4096 u32 32),Z607,Z607⟩,Z1514,Z2392,(R u120 Z3310 120)⟩,⟨Z840,Z1716,(R u54 Z2554 54),Z3715⟩,⟨Z1045,(R u71 Z1999 71),(R u54 Z2771 54),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1055 u69 69),Z2005,(R Z2830 u56 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4011,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R Z2271 u100 100),(R Z3102 u122 122)⟩,⟨⟨Z616,(R Z4102 u100 100),Z616,Z616⟩,Z1520,Z2412,Z3320⟩,⟨Z863,(R Z1741 u100 100),(R (R Z2588 u118 118) u122 122),Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3957,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1130 7),(R u121 Z2109 121),Z2850⟩,⟨⟨Z440,Z4031,Z440,Z440⟩,Z1412,Z2320,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4120,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1564,Z2432,Z3386⟩,⟨Z898,(R Z1794 u100 100),Z2630,Z3791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3975,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u120 Z1193 120),(R Z2166 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u27 Z490 27),Z4053,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1455,Z2358,Z3255⟩,⟨⟨(R u71 Z732 71),Z4138,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1624,Z2467,Z3514⟩,⟨Z974,Z1884,Z2661,Z3875⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3993,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1292 u25 25) u58 58),Z2218,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z559,Z4084,Z559,Z559⟩,Z1486,Z2378,(R u120 Z3299 120)⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,(R u65 Z1676 65),(R u121 Z2516 121),Z3620⟩,⟨Z1001,(R u70 Z1944 70),Z2739,(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u120 Z2040 120),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z399 65),Z4016,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R Z2275 u100 100),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z625,(R Z4106 u100 100),Z625,Z625⟩,Z1526,Z2416,Z3335⟩,⟨Z876,(R Z1745 u100 100),(R (R Z2593 u118 118) u122 122),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2892 120)⟩,⟨⟨Z453,(R Z4036 u100 100),Z453,Z453⟩,Z1416,(R Z2327 u125 125),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z682,Z4124,Z682,Z682⟩,Z1576,Z2437,Z3433⟩,⟨(R u27 Z916 27),Z1803,Z2642,Z3823⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3979,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u120 Z1202 120),Z2170,(R u121 Z2944 121)⟩,⟨⟨Z507,Z4057,Z507,Z507⟩,Z1460,Z2362,(R Z3259 u125 125)⟩,⟨⟨(R Z760 u32 32),Z4142,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1630,Z2472,Z3564⟩,⟨Z981,Z1892,(R u120 Z2674 120),Z3896⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3997,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1297,Z2222,Z3084⟩,⟨⟨Z569,Z4089,Z569,Z569⟩,(R Z1505 u32 32),Z2382,Z3303⟩,⟨⟨(R u65 Z826 65),Z4166,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1684 65),(R u121 Z2525 121),Z3656⟩,⟨Z1032,(R u7 Z1977 7),(R (R Z2748 u118 118) u125 125),Z3922⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,(R u70 Z1097 70),(R u121 Z2093 121),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z409 65),Z4022,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u27 Z1379 27),Z2304,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u6 Z650 6),(R Z4111 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1531,Z2421,Z3352⟩,⟨Z884,Z1751,(R (R Z2616 u49 49) u59 59),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),Z2144,(R u120 Z2904 120)⟩,⟨⟨Z463,Z4042,Z463,Z463⟩,Z1420,Z2332,Z3231⟩,⟨⟨(R u71 Z717 71),Z4129,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1585 u91 91),(R (R Z2458 u44 44) u64 64),Z3469⟩,⟨Z937,Z1822,Z2646,Z3859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3983,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1249 121),(R (R Z2195 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨(R Z525 u91 91),Z4062,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1468,Z2367,Z3291⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1636,Z2479,Z3572⟩,⟨Z988,(R u6 Z1918 6),(R u120 Z2680 120),Z3901⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4001,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1306,Z2255,Z3088⟩,⟨⟨Z578,(R Z4093 u32 32),Z578,Z578⟩,Z1511,Z2388,(R u120 Z3307 120)⟩,⟨(R u65 Z834 65),Z1701,(R u121 Z2532 121),Z3708⟩,⟨Z1039,(R u71 Z1993 71),(R u54 Z2758 54),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3953 u32 32),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u121 Z2102 121),Z2845⟩,⟨⟨Z421,Z4026,Z421,Z421⟩,Z1389,Z2311,Z3158⟩,⟨⟨(R u70 Z667 70),Z4115,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1547 27),Z2427,Z3378⟩,⟨Z894,Z1783,Z2623,Z3783⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3969,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1163,Z2158,(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,(R Z1424 u91 91),Z2342,Z3244⟩,⟨⟨(R u71 Z726 71),Z4133,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1616,Z2463,Z3508⟩,⟨(R Z950 u91 91),Z1852,Z2651,Z3863⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3989 u32 32),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1261 121),Z2203,(R Z3050 u91 91)⟩,⟨⟨(R Z551 u44 44),Z4080,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1478 u125 125),Z2372,(R u120 Z3295 120)⟩,⟨⟨Z784,Z4153,Z784,Z784⟩,Z1640,Z2484,Z3579⟩,⟨Z997,(R u54 (R u6 Z1925 6) 54),Z2688,Z3908⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4005,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1318 u122 122),Z2262,Z3098⟩,⟨⟨Z609,(R Z4097 u32 32),Z609,Z609⟩,Z1516,Z2394,Z3313⟩,⟨Z845,Z1724,(R u54 Z2560 54),Z3716⟩,⟨Z1048,(R u71 Z2000 71),(R (R u54 Z2777 54) u56 56),Z3934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
