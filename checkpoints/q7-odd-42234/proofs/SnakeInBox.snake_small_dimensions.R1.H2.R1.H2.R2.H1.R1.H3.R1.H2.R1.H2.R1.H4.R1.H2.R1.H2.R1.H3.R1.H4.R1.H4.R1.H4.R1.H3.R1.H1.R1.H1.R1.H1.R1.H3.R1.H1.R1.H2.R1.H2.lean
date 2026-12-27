import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1720444884832075870) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 16980353181)) (node (node (lf 1302663) (lf 3162407) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 105565196386356) (lf 3020251173) (lf 3020251173)) (lf 97322144410151951708749891) (lf 1044961022799544484)) (node (node (lf 86871620378758) (lf 3277149) (lf 86871620378758) (lf 86871620378758)) (node (lf 3557187603) (lf 128657491050586) (lf 3557187603) (lf 3557187603)) (lf 761933) (lf 7449960491)) (node (node (lf 6375596059) (lf 10200743941) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 117112082825364) (lf 9372026984762097385646))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 704529) (lf 96218610196643) (lf 96218610196643)) (lf 4228341807) (lf 17114587343)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (lf 97926681079912863791333380) (lf 135805324288167)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 131957099724906) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448523) (lf 7181475917)) (node (node (lf 35736342732825) (lf 14630469637) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124557991190806554) (lf 8120868937) (lf 132506722107568))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 17046683665) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1144019871287689390) (lf 6913040483)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (lf 56630687883331) (lf 66527500755017)) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (lf 4228276263) (lf 132505178595533) (lf 62129856897103)) (node (node (lf 6644097059) (lf 1187847) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 121510733439131) (lf 16712130791))) (node (node (node (lf 1679493) (lf 3211543) (lf 1679493) (lf 1679493)) (node (lf 10994736881380318609451) (lf 139648178307096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691323553) (lf 15504007331)) (node (node (lf 117108525703317) (lf 3359055) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 14295916691) (lf 140203907735783)) (node (node (lf 29140078370853) (lf 704519) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 68725718556701) (lf 8523833435)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401632412) (lf 1826911)) (node (node (lf 1695903) (lf 3424553) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 119858847760436) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 61029942616103)) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 131407411962059)) (node (node (lf 10805829787) (lf 12080021509) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 6376054807) (lf 7584210993))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 15301640209) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216705567) (lf 1144036915530023070)) (node (node (lf 5570207763) (lf 3408183) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 131953878499386) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 8781695141208057757862)) (node (node (lf 50031738740763) (lf 3195245) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (lf 13893198023) (lf 7584129101)) (node (node (lf 10805829785) (lf 15435874309) (lf 10805829785) (lf 10805829785)) (lf 103916399648939) (lf 1794139) (lf 811091))) (node (node (node (lf 684626317392527492) (lf 3326221) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104984289445) (lf 102264782405656) (lf 128104984289445) (lf 128104984289445)) (lf 1581121) (lf 7181492323)) (node (node (lf 29139004497941) (lf 3473729) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 704584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 126457193447558) (lf 62129454227529)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820822) (lf 1728595) (lf 69826438324327)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 122610245001371) (lf 206716307046456))) (node (node (node (lf 918828892453732484) (lf 3244315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 11274879016) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 7047258211)) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 138552693194836) (lf 106114751766697) (lf 106114751766697)) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 1744981) (lf 140203907735727)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472891) (lf 14832853197) (lf 8255135803)))) (node (node (node (node (lf 1204359) (lf 140204310257855) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 4362592315) (lf 69825364451407)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 131953475846196) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 13208364209916567371846)) (node (node (lf 2214797333) (lf 3375461) (lf 2214797333) (lf 2214797333)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (lf 1695823) (lf 130857656139978)) (node (node (lf 10671579287) (lf 12885426181) (lf 10671579287) (lf 10671579287)) (lf 1116998273120764056) (lf 47834326425623) (lf 132507192074417))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 15704342545) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 14832771233)) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 12885491776) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571364) (lf 139654620758136) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714439) (lf 8389435469)) (node (node (lf 12953329817) (lf 16107044869) (lf 12953329817) (lf 12953329817)) (lf 105015911276699) (lf 104576584825608357357961290) (lf 2023651))) (node (node (node (lf 630801) (lf 3260687) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 10201251864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568160) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 15704342600) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453641) (lf 57731139051561)) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 5704933395) (lf 69826438291535)) (node (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 35738221977645) (lf 999920078253801626) (lf 16712122552))) (node (node (node (lf 253959) (lf 3244321) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 125355600674856) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305052832) (lf 6778560549)) (node (node (lf 1677910035) (lf 3424599) (lf 1677910035) (lf 1677910035)) (node (lf 7084346957107568115856) (lf 15435874390) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 981897982156300482) (lf 9150666052579048063144)) (node (node (lf 8117414157133615939732) (lf 3506559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 6241820693) (lf 140203773485263)) (node (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 139103053766869) (lf 2072796)))) (node (node (node (node (lf 1597587) (lf 140204243140798) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 589841) (lf 56628003266595) (lf 56628003266595)) (lf 4362592287) (lf 12913148743045081579550)) (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 105565599039546) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 13208364209366475784230)) (node (node (lf 828750302635278484) (lf 3539301) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 29140480991253) (lf 131956831289446) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 5839167513) (lf 132507124957360))) (node (node (node (lf 581639) (lf 3211529) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 16643981329) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117023) (lf 122060556337312)) (node (node (lf 14161191059) (lf 3178813) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 57731273498665)) (node (node (lf 120409073885339) (lf 3457393) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 62127843434569) (lf 1957999)) (node (node (lf 2885984291) (lf 16912449541) (lf 2885984291) (lf 2885984291)) (lf 855787295844221082) (lf 104576584825607806998102042) (lf 1859763))) (node (node (node (lf 1286289) (lf 3178773) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 128653061865496) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 15369789635)) (node (node (lf 99516339626131) (lf 3457353) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 17046683720) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033081278531) (lf 66527500509225)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 6107586627) (lf 132507192090855)) (node (node (lf 1351717) (lf 589831) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 68725718605909) (lf 8389615723))) (node (node (node (lf 647215) (lf 3178789) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 136350717116456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 125909316706469)) (node (node (lf 5838725143) (lf 3359067) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 16912449622) (lf 1466419) (lf 1466419)) (lf 630859) (lf 1117024664621449384)) (node (node (lf 4228128799) (lf 1106053) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 117112149942421) (lf 9372026984762366017742)) (node (node (lf 125906229436579) (lf 16643981319) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 14832804045) (lf 16980345020))))) (node (node (node (node (node (lf 286727) (lf 1720444884832075838) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 139103053717709)) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 12080185396) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 125909249589412)) (node (node (lf 86871553228934) (lf 3342685) (lf 86871553228934) (lf 86871553228934)) (node (lf 483379) (lf 131956025983066) (lf 483379) (lf 483379)) (lf 14027432139) (lf 7181459531)) (node (node (lf 4228112407) (lf 10201636888) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 990909030104334484) (lf 9372022478413690945710))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 1187926) (lf 127004935774371) (lf 127004935774371)) (lf 4228341791) (lf 17114587295)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 128108608413863)) (node (node (lf 32437673631771) (lf 3506535) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464594523139899412) (lf 136355146301546) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 8389484621)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559987) (lf 5704851481) (lf 1007715))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 17046839422) (lf 128104447402149) (lf 128104447402149)) (lf 1144019871287689374) (lf 7181475939)) (node (node (lf 29138736029715) (lf 3375425) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 138551351017536) (lf 12819226791) (lf 12819226791)) (lf 56630687948871) (lf 66527500754985)) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 16174948559) (lf 62129856897071)) (node (node (lf 6644129827) (lf 1105937) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 121510733373595) (lf 17114783975))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 98967321215016) (lf 96218878664867) (lf 96218878664867)) (lf 106115557171377) (lf 15772442819)) (node (node (lf 117110136316053) (lf 3457359) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 128657088397396) (lf 106114751783081) (lf 106114751783081)) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 14832345243) (lf 3473789) (lf 14832345243) (lf 14832345243)) (lf 8120639529) (lf 14698569923) (lf 132507192058063)) (node (node (lf 55528357437477) (lf 1106006) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 12839352759550854397980) (lf 8523833403)))) (node (node (node (node (lf 1204357) (lf 14093884496544365527102) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298010295745849426076) (lf 52232909938767)) (node (node (lf 1695919) (lf 3457321) (lf 1695919) (lf 1695919)) (node (lf 401453) (lf 125356405981236) (lf 401453) (lf 401453)) (lf 13624729795) (lf 61029808365607)) (node (node (lf 1677910037) (lf 3162467) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (lf 14832771277) (lf 131407411962027)) (node (node (lf 10805829783) (lf 12080685108) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 5839052823) (lf 7584161873))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 15302008932) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8523341871) (lf 14967087313)) (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 9076843046387410583718)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 7584129069)) (node (node (lf 12953329823) (lf 15436128358) (lf 12953329823) (lf 12953329823)) (lf 103916399648923) (lf 52233044189211) (lf 811059))) (node (node (node (lf 756683911430455428) (lf 3162383) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521160357) (lf 105563317338136) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260913) (lf 6913024067)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 14630469704) (lf 1450033) (lf 1450033)) (lf 126457663250566) (lf 62129454227497)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (lf 1396146674166186006) (lf 5839167571) (lf 61030076833839)) (node (node (lf 12013838499) (lf 11275395112) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 120410684874907) (lf 136905775456441))) (node (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 116559507521576) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 57731139264549)) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 139652204838996) (lf 132503030833321) (lf 132503030833321)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3408255) (lf 12684861589) (lf 12684861589)) (lf 66524816023605) (lf 51132995624981) (lf 140203773485287)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 16980353243) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 140203773386943) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 12483436602) (lf 3154452519) (lf 3154452519)) (lf 35738356244511) (lf 69825364451359)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 13208364209916567371814)) (node (node (lf 3825410069) (lf 3391845) (lf 3825410069) (lf 3825410069)) (node (lf 12550824083) (lf 138553766936676) (lf 12550824083) (lf 12550824083)) (lf 5436465223) (lf 130857656139946)) (node (node (lf 12819095707) (lf 12885991488) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 12617996332616565440534) (lf 132507191877809))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 15704662122) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 14899970256)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839556) (lf 62129454243941)) (node (node (lf 120407194837147) (lf 3375473) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571348) (lf 139654889193596) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040845519) (lf 8389435437)) (node (node (lf 7084274890716363292816) (lf 16107217008) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911211163) (lf 104576584825608357357961242) (lf 2023635))) (node (node (node (lf 368669) (lf 3293455) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 119856968712216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779502624) (lf 106993846205060452603936802)) (node (node (lf 86321931657363) (lf 3227973) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 16107044936) (lf 35737416605737) (lf 35737416605737)) (lf 4899512329) (lf 66528037642313)) (node (node (lf 4093911069) (lf 3473785) (lf 4093911069) (lf 4093911069)) (lf 4362543157) (lf 6107619411) (lf 69826438291503)) (node (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (lf 35738221977629) (lf 990912328639266970) (lf 136905708339384))) (node (node (node (lf 647175) (lf 3277089) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 126455112319016) (lf 129205167055019) (lf 129205167055019)) (lf 869299194036617376) (lf 13134550210374361710628)) (node (node (lf 2080579607) (lf 3473751) (lf 2080579607) (lf 2080579607)) (node (lf 8855234388183685070992) (lf 15704342614) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053955576194228418) (lf 1080992019110461608)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 51132995510293) (lf 140203773485231)) (node (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 121510733455517) (lf 2072764)))) (node (node (node (node (lf 1597603) (lf 140203706269886) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 1187912) (lf 6912532515) (lf 6912532515)) (lf 8523358271) (lf 14967070927)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 12482838586) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 135805726957799)) (node (node (lf 828746454143238280) (lf 3359079) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538661720085) (lf 136354877866086) (lf 33538661720085) (lf 33538661720085)) (lf 7449731143) (lf 7584178277)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 8120885321) (lf 1085498367650955440))) (node (node (node (lf 1122439) (lf 3227913) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 16644186232) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 14899871904)) (node (node (lf 10403111059) (lf 3195197) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 66528037642343)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (lf 3825623063) (lf 62127843418185) (lf 62129856929895)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 122610379350219) (lf 1728691))) (node (node (node (lf 1417361) (lf 3195157) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 131951596797976) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491191824) (lf 14227783764) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979639883) (lf 132506789404901)) (node (node (lf 6241624093) (lf 3375485) (lf 6241624093) (lf 6241624093)) (lf 4362543145) (lf 6107586579) (lf 140203907735787)) (node (node (lf 29139809902627) (lf 1105992) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 68725718605901) (lf 8389615707))) (node (node (node (lf 9961593105864873607174) (lf 3195173) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 138549740404776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 128108474179749)) (node (node (lf 84023517438318590189256710) (lf 3391835) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434227) (lf 17046683734) (lf 434227) (lf 434227)) (lf 5436448837) (lf 1925227)) (node (node (lf 6375612447) (lf 1187845) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 121510330671253) (lf 9372026984762366017710)) (node (node (lf 99517413531813) (lf 16644104312) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 16980353237) (lf 16980345020))))) (node (node (node (node (node (lf 286739) (lf 1720444884831944766) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697964) (lf 139103053717661)) (node (node (lf 1695879) (lf 3375401) (lf 1695879) (lf 1695879)) (node (lf 368683) (lf 116560312827956) (lf 368683) (lf 368683)) (lf 13624713411) (lf 127558718357668)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 136354072559706) (lf 417827) (lf 417827)) (lf 13758980293) (lf 7181459499)) (node (node (lf 6375596055) (lf 11274616837) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 120960574849172) (lf 1974385))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 14630469649) (lf 127005338443943) (lf 127005338443943)) (lf 8523341883) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 9076870068535266394310)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 138554169589866) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 8389484589)) (node (node (lf 10805829789) (lf 15301640197) (lf 10805829789) (lf 10805829789)) (lf 105016045559979) (lf 8120868889) (lf 1007699))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 92369177608216) (lf 128104984289447) (lf 128104984289447)) (lf 1144019871287591070) (lf 6778806339)) (node (node (lf 29139004465171) (lf 3408193) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 57731273269289)) (node (node (lf 981871590655615122) (lf 3506547) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 16174948557) (lf 69826572574799)) (node (node (lf 87650737709102135901454371) (lf 10200743943) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311931) (lf 122610245066955) (lf 139654621749478))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171361) (lf 15772442787)) (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 131955623329876) (lf 132503030849705) (lf 132503030849705)) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 14698569875) (lf 132507192058031)) (node (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 12839492372788570325020) (lf 8255266907)))) (node (node (node (node (lf 1335429) (lf 140204310388959) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 69825364451415)) (node (node (lf 927837191354318982) (lf 3522857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 368677) (lf 126455917625396) (lf 368677) (lf 368677)) (lf 14161600707) (lf 56631493189671)) (node (node (lf 2214797335) (lf 3309923) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 128658162139236) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 131407411765419)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 864792845361676440) (lf 52232641470535) (lf 13577312605488242360368))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 15435874321) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8523341855) (lf 14967087265)) (node (node (lf 5570224147) (lf 3473719) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 138550948364346) (lf 7449468971) (lf 7449468971)) (lf 1026932878448541828) (lf 9076870068535266164902)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 139654083887216) (lf 101716973625493) (lf 101716973625493)) (lf 16040714443) (lf 8389533773)) (node (node (lf 10805813401) (lf 15704342533) (lf 10805813401) (lf 10805813401)) (lf 103916399583387) (lf 51133398278171) (lf 679987))) (node (node (node (lf 237585) (lf 3211535) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 10201137176) (lf 128104984289417) (lf 128104984289417)) (lf 96716463925156082222497824) (lf 6913024035)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 15301640264) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 66527500738633)) (node (node (lf 4093878299) (lf 3408249) (lf 4093878299) (lf 4093878299)) (lf 1396149973103722518) (lf 6107603027) (lf 69826438324303)) (node (node (lf 15235063971) (lf 12080021511) (lf 15235063971) (lf 15235063971)) (lf 68723570860077) (lf 999920078253867210) (lf 16712122600))) (node (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 11274993704) (lf 129205167038635) (lf 129205167038635)) (lf 869299194305118384) (lf 6778806309)) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607917) (lf 14630469718) (lf 132504104607917) (lf 132504104607917)) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 14832345237) (lf 3441023) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 46734814781461) (lf 131407411994831)) (node (node (lf 88255274414894044026257412) (lf 15435874311) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665309) (lf 14832853149) (lf 8389369917)))) (node (node (node (node (lf 1597575) (lf 140204243271902) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 12885426193) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 69825364418639)) (node (node (lf 401425) (lf 3309867) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 13208337187768711561254)) (node (node (lf 101715631349909) (lf 3424613) (lf 101715631349909) (lf 101715631349909)) (node (lf 837768498751226002) (lf 139653278580836) (lf 837768498751226002) (lf 837768498751226002)) (lf 6376005711) (lf 130857655943338)) (node (node (lf 14966579355) (lf 589829) (lf 14966579355) (lf 14966579355)) (lf 1116998273120665752) (lf 5839167561) (lf 132506789224625))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 31339370061861) (lf 16107044881) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117051) (lf 122060556337312)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 12885606464) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 66527500755045)) (node (node (lf 102814874558611) (lf 3408241) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 13429734147099646853164)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 102816351084699) (lf 104576584825608357357895706) (lf 2023603))) (node (node (node (lf 630813) (lf 3326223) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 125354526933016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238511067168) (lf 15504023779)) (node (node (lf 99516071190675) (lf 3375433) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 16643981384) (lf 62126769446953) (lf 62126769446953)) (lf 99135754491495030974873608) (lf 66528037642281)) (node (node (lf 6241394717) (lf 3539321) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 5839151171) (lf 110620845065368920025317422)) (node (node (lf 15235113123) (lf 12885426183) (lf 15235113123) (lf 15235113123)) (lf 68723839311925) (lf 999919527894007962) (lf 16712007864))) (node (node (node (lf 385055) (lf 3293473) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 869298094524989600) (lf 128108474425541)) (node (node (lf 5838675991) (lf 3490135) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827497320592) (lf 16107044950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1053962173398212802) (lf 1117020816129425576)) (node (node (lf 2214846491) (lf 1105925) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 12544200348022960848916) (lf 140203773452495)) (node (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 139103053766861) (lf 16980345020)))) (node (node (node (node (lf 873787397950718084) (lf 1148553160883421374) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 14227767313) (lf 6912598055) (lf 6912598055)) (lf 69823350956079) (lf 17114587355)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 846773498580123812) (lf 116560715481146) (lf 846773498580123812) (lf 846773498580123812)) (lf 55531042086981) (lf 131407277777095)) (node (node (lf 828750302635278472) (lf 3408231) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608782372) (lf 138553901154406) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449862223) (lf 8389533803)) (node (node (lf 8191210140627843104918) (lf 704517) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665754) (lf 5839069209) (lf 132507124760752))) (node (node (node (lf 1237127) (lf 3293449) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 16912449553) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 14765654176)) (node (node (lf 12013756563) (lf 3277117) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 128655746220096) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 62129454243913)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (lf 4228325415) (lf 12396576851988690042896) (lf 69826572574827)) (node (node (lf 2886000675) (lf 17046683653) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 122610379350171) (lf 135255098540210))) (node (node (node (lf 1286277) (lf 3227925) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 136349643374616) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389105) (lf 15772475619)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 119860995244116) (lf 97318524526761) (lf 97318524526761)) (lf 12175328513094859710530) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3391869) (lf 10805813403) (lf 10805813403)) (lf 4362543129) (lf 14698586323) (lf 132507192090831)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 68725718605853) (lf 8389615675))) (node (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 127558718603460)) (node (node (lf 87421443301523) (lf 3440987) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (lf 663629) (lf 7449960547)) (node (node (lf 2080595991) (lf 1089553) (lf 2080595991) (lf 2080595991)) (lf 136902151184565) (lf 120960574963908) (lf 8855513644349823500462)) (node (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 14832803997) (lf 2089087))))) (node (node (node (node (node (lf 548883) (lf 14093884496544365527102) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 10201735192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697948) (lf 9298154428528259072156)) (node (node (lf 1433759) (lf 3408169) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 12080300084) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 1892455)) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 138553095848026) (lf 417811) (lf 417811)) (lf 14832738507) (lf 61030076801067)) (node (node (lf 6375858207) (lf 11275378728) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 5839151127) (lf 7584211049))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 14630920282) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3359031) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 9076870068535266394278)) (node (node (lf 50029859659795) (lf 3178861) (lf 50029859659795) (lf 50029859659795)) (node (lf 103915996995733) (lf 139653681234026) (lf 103915996995733) (lf 103915996995733)) (lf 16040730831) (lf 8389533797)) (node (node (lf 106113677910169) (lf 15301910628) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 8120770585) (lf 1007667))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 98966247473176) (lf 101716705222821) (lf 101716705222821)) (lf 1144019321196232862) (lf 6778806307)) (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 14227767368) (lf 16040583343) (lf 16040583343)) (lf 113263053914246) (lf 66528037642341)) (node (node (lf 1286173) (lf 3539315) (lf 1286173) (lf 1286173)) (lf 1396149973103820838) (lf 1080978823360118928) (lf 69826572574767)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 122610245066907) (lf 2039929))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 105564391079976) (lf 129204361732267) (lf 129204361732267)) (lf 106115557105825) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3342673) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 136353669906516) (lf 132504104607919) (lf 132504104607919)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 981901281160872082) (lf 140203907735759)) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 14832853205) (lf 8255266875)))) (node (node (node (node (lf 1597573) (lf 140204310388927) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 12080783412) (lf 2751782947) (lf 2751782947)) (lf 1564735) (lf 52232909938719)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 499757) (lf 128654940913716) (lf 499757) (lf 499757)) (lf 14161633475) (lf 61029808136231)) (node (node (lf 18143619751945) (lf 3342691) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 131956697071716) (lf 12148170899) (lf 12148170899)) (lf 990906280989769924) (lf 129207851638955)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 1116998273120764072) (lf 52232641470487) (lf 132507192074449))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 15436226662) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 96114251527134608856825886) (lf 14966988961)) (node (node (lf 5570256915) (lf 3522871) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (lf 1026937276495052932) (lf 9076870067985174806694)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 8389533741)) (node (node (lf 12953329821) (lf 15704563818) (lf 12953329821) (lf 12953329821)) (lf 105015911276715) (lf 52232909905947) (lf 1666398938913718322))) (node (node (node (lf 368657) (lf 3244303) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 116558433779736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568176) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 3457347) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 15435874376) (lf 62125695688745) (lf 62125695688745)) (lf 5436416071) (lf 66527500738601)) (node (node (lf 6241361947) (lf 3424633) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 5704933443) (lf 69826438324271)) (node (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 999920078253867162) (lf 136905708339384))) (node (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 119858042454056) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305118368) (lf 7047258149)) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 15301640278) (lf 132504104607913) (lf 132504104607913)) (lf 129207314768067) (lf 1117024664621465828)) (node (node (lf 14832607389) (lf 3473791) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 6241820741) (lf 131407411994799)) (node (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 121510733455565) (lf 1711436586065559612)))) (node (node (node (node (lf 1335443) (lf 140204243271870) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 12886089792) (lf 6912548903) (lf 6912548903)) (lf 4362592303) (lf 69825364418591)) (node (node (lf 663569) (lf 3178801) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 13208364209916567142438)) (node (node (lf 720660063086346376) (lf 3457381) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (lf 7449731147) (lf 129207784521898)) (node (node (lf 12819095703) (lf 1089608) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 8120885333) (lf 132507124957392))) (node (node (node (lf 319495) (lf 3178761) (lf 319495) (lf 319495)) (node (lf 57728185999397) (lf 16107315312) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117039) (lf 14899970208)) (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 57731273498697)) (node (node (lf 120407060603027) (lf 3441009) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 1712209) (lf 13429788193594112835628)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (lf 855787295844221098) (lf 104576584816600607743361050) (lf 1859795))) (node (node (node (lf 9887797121271134814212) (lf 3522835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 126454038577176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208974138999439392) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3424585) (lf 117108257235091) (lf 117108257235091)) (node (lf 91880723694654925561987088) (lf 16912449608) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1663051) (lf 62129453998121)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 5839151123) (lf 110621361578709332567638062)) (node (node (lf 8338730055520019054755) (lf 12886007872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311917) (lf 1810525) (lf 8523849851))) (node (node (node (lf 647199) (lf 3359011) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 128108474425509)) (node (node (lf 5838659603) (lf 3539287) (lf 5838659603) (lf 5838659603)) (node (lf 8855301943827497287824) (lf 16643981398) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1679437) (lf 1117024664621465768)) (node (node (lf 2214846487) (lf 1089543) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 121510330785989) (lf 140203773452463)) (node (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 139103053766813) (lf 16980345020)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 14228267092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956063) (lf 14967070879)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 12482953274) (lf 1433647) (lf 1433647)) (lf 97926090784102505085681668) (lf 131407277777063)) (node (node (lf 828750302635262088) (lf 3424615) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464596172608782356) (lf 139653412798566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100949364644900102929465414) (lf 8389484645)) (node (node (lf 1318945) (lf 1089622) (lf 1318945) (lf 1318945)) (lf 94905178115550791936065562) (lf 8120885273) (lf 1085498367650955440))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 16912621692) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 864796144299262110) (lf 1859683)) (node (node (lf 7748434236364146507923) (lf 3211583) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (lf 56630151012419) (lf 62129454243881)) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (lf 3825524759) (lf 14027448525) (lf 69826572574823)) (node (node (lf 3422871587) (lf 17046741118) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 121510733439179) (lf 17114800375))) (node (node (node (lf 1417349) (lf 3277077) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 15504007363)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 125358553464916) (lf 106114751783085) (lf 106114751783085)) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 8120705081) (lf 14295916739) (lf 132507192090799)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 68725718556749) (lf 8523833451))) (node (node (node (lf 1695889) (lf 3309861) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 127558718603428)) (node (node (lf 83573018345606) (lf 3490139) (lf 83573018345606) (lf 83573018345606)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 630853) (lf 7449960523)) (node (node (lf 4228112411) (lf 1187973) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 120960574963860) (lf 9372026984762365821102)) (node (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 16980353229) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2082665c0f5199310441a44cc7842e1a52662c5f10fe1208e4ac882296e32dc403d4cc385f60d22660c7df0e9230fa65fc3c308a132f61b582fd07860c7241fc83f00ad32ee304880a96d3103c1db482190422da265cc3d50fdd32de065831e996b1c7c5154cb380f61d5442989051261201e20a880691b7255c46d4407890a14142584405880e018c2024cb18aba173a600c7f318020ff2657c7d70fde256c41a896716a92f7e2a287a087fb0ff45ef4cad8a1219f2655c765044e1a9a654cca90bfe1fc2654c7f10fe618045ef4ca7975213c2652c50d0955328e36286b91599328628684b0992f325c6508a690d962b32650c6d70d9229c264bcc97161d327e358802d005e265c36286d1193b26ac4d38c9b8caa1a0264cc7f10fe60fec2fb4c9795a61b4453b4c9596f22b3c3688a7296f31adc35c8a688bef17dc5bc4c9392a61f2262cc9951062166c4ce48a5914a31643e44c9185de11b2647c2bb0f2d32360f98c8b8cb619fa644c7b70cfd236649d88d8990f08343574c85894e19f2641c29b00d130fe20d880297ef0e0c3e84bb187061f3a418c9b510620d4463f86b119021f044ce89a9067e2ec44c48355130a1bac5fb89a49763267461f8bb1130132061a887d098ff0d443ea4c7786a21f4a639cbd112b5308e4cc8c7313392fde4ca8641097a2f1c6378694922f1cfc5f04831906226d244fc3c10fe520c663b8989187e2604012802317ee308c3e089a905f60c8444f88a3105a20c444389170faa1ac45e389a50dd6265463c8984984730fc4c08c7713121f445fbc02500460e241c58991130a0bec190889f105a221c61187cd0f821efc4d489bd042e106c5fb4c7d8eb62e72611c02500421ac46114c7b8836201263cc0250042085c362823c91e325444784c77933a30fc63b898091db25a44764c7787062ec43e84c23984608f25d8cbb118eb2664639c59513292ec63da897b003e038c5d8833305360cd2638c2d5048131be48d891098db1ac437086e718d726a45e389a498d314dc31c4be383fe2f8a45dc9591175319e25e869098cb195c3894c638cae1ef2630c5eb0fed317e0ff86e918bb195c33f4bed86f22fb262dc5fb0ff531664198954920f0c2c1f1833090ab241c415c07b1056215262bc3cb073931563dc871298a71d444004c5185f60c8261fcc3f1339313e1f787f8989b05041df488d90662232444c9511111312e5a687ee989322741904c4792ce20d44888672988b01a42548682978f009c0128bc6969b2d344504c438c821a42620c6410d2930fe2ce8994987b1dd440a4c3b8586023261cc8c508a130de37387cc986b1b843e64c33985e231245cc8b907c130c61be87d0985f257c44f491392be244a616cb5d11092f565a3873f17a930ae3a486989853229c4b488c2929f20bc4a7486592ae2192613c94f12a2231a612c8050a3a200a426c07b025e2134433c95910cd308e35880250042085c12089a905aa1b844d84c2197a6201260fc7451001307617784729837150c3ce4c1992a6305e5c68692982b12a40344c13878a1fba608c8a3047a222e418888a981f1ebc44e89691279303627685d498170fa43f94c098dca301e1c387ce980b227441a89671001300e3b088169803180c3f84bff8fde2ff64a68bfb92be25725fccbd111392fde012802305f60c841a38bf596ba22725f9c82d12392f165e2888a97e30fbc3f94bef83fe19fa5f6c2ef08e92fae39c86a697d315742f385ce97cf0c845f2c83311492f8e374867e97c320d44b3880297bf0fec0344bdd929a257c44f832091d3257c4744bdb87021f4a5eccb8711452f5e3d8867e97ab200c5e9c94b17a325a44b34bcf93622f3639389a49797246c4a54bc989761a425e3c6410ce52f1649d895297870e6c458c83511612f06012802306412efe2fd87f0977b0df43e74bbb8c921eba5cacb95113d2ee62a68998976f0fe43f94bb585fa0f2c18e4bb385f60d5410b83210d2a227448dc96912352ec63da87b30afe1604199816f175f14340344bad893619ca5d5c7bf0fa12ea628387f0974f0bec4b3896d106a20bc44e88c311560c7c228810706912e7e2988b9e974b09d438c4ba384461b943554ba18f821ef25cfc2c701192e763df88148d670d4c35987a305aa085c0f286930476246c4b4888497371eec1d585ce97331d9c40a4b9792262e564af894c972703e407b8b5297230d1c3498b8f915a2e3649d89208e5720fc3954b8b8772066c2e74b898282173a5c3c831122d2e1607a83489707085c1a3472b8e56015a5c0c82d113e0c7a5bfc7c316fb19743de4825904a031c411800896f71a0c33e86eb04052de62fa806896ef12542c04b75818216025b9c20d03b2075a5b8c84d16df015c420c82510812db639d869296d720840638b69903e00225b3c66309de1c5a5b2c00900ae207c4ab883e96c7255c40f4b61868e2d7e4a58b5d92d2229a5adc3f10ff12d6627686250b992d5e18583e307712d56212880296a7086c10e8b51801201ec411895910992d3e426807a969b20bc4b04b4b8f5e2d0449e896912952d2624484850e212d1e35d87c8968b07643414b43894e1a0a5a0c6c70f912cfe06e8580967b07c419a4b3b81c6160259ccae10d762b9259bc35906be2a0259acb3516222c6c3598b28966b2cd458586bb161d2cd635a86c71631) (q (ReplayFast.packedGroup 6 0x1322265c041099512be01784ae809700ec0254547813e151a073c02b01cd03a601580e881d700ac07542f3813a0bca178c09d05e10bde04e82f68367026c0d94049807601225cfc041173d040601e810081ff00f407f422d807e08b2114c03f0451040e01e8102895700bc25540ed805603b2105c02d041508ae01f822a845f00fc11744b1805e12c2256c02f095912ce01784b2840b00b41024207805a081a101c02d040536ae0158daa9ab314146ac4407805e101a40fc6410c96193400481eb103e255c43c42f585220bd26fbc067081937d637587d49be706c431e4df18eda37ba5ddc933100524fe4af893f177537be27687109bdb1e6429387a09bd71ce43cc4de989da19743b687109bcf1b943e94de586ae2e126f1cd8b15c9378618e88a192a222826efc60d15b937760fe867e98131f046044ddb8f7e205a6ecc2650591375e38885050cf937563e087d29ba706541dc4dd18aa62b6a6e7c5450c71373613683b69097212c03d4d15897a34526e5c5050d0537261ee87ee9b8f0acc1588346819303241ee831e9b7736ec5738dc39b862b1a6e2c159063d211e02b8905108d370e2cd8ada9b831eec1dc4dbf84921a0a6dec3870fa936ee1c387d518162ba437586ed1b73360456f4db7835e11c26dac64115bd36ce38e8ae89047208c004484185ae015c420889898ab31541db48d39292234a6d8c2a505460d1a6d7c7b10cf936b6060831e91a325644684dab816a057c0754209839208226d4c1d1039e0eda6d3c0f5149d369614983b69b471ce440e4da18e3e2b8a6cfc21b0c9a1a4a6cec7491001366e13a83b69b3307fc4834d9786b22a126cac1ab027e06726c9c59b158d364637687ce9b1f1bac3e74d8d85de1e626c5c71d15c536265728d8315d1361e2a98adc926b2fec49a4d858cba1c4a6c1c72715bd36063938ae4923f254448f869288870c0c212839c8883110c04384409aff10b469dc6171009348e3d387ab1a76200a490c697123e24844a8893b12da22b469188029afb2e5418e46058c0a180c03446018bfe18040344d7b8d6a1f245e586949af30cd4198816b01d135de55383c5157935d61ad8d73860610441a34d718dda2f6a6b7c93f0f5d35b63248b909aa7085c6a98690987700fc61d4d6b8ed210ec40b4d69805600bc2c04d678dce1a126b2c4590fa1358e15c87989ac30ae43ce4d5f8f7e2bda6aec5cf0ba2123c2794d5b8c82190c58b484b92ae212a6acc48509e5355e17e831c9aab085c1aa86971aa72e3c1a34d518f7e1f326a7c5d71825353613a871691d725444754d4b89de1c426a4c76b102924564a889149a7734ec4b74d4783ca2eca6a2c41b1a7d350e38785d49a7f0bec65c83531a7d341632086b91a09235e4a888d69a8319243a48cfc9a7f25844558348915f23344574d3d8cae19f269dcb8d0d2134e632b81ff0d0534de3ef88029a6b1c3c1df4d3383fe093a698c0bd028534be39c87129a5b1e9c4014d2b881e1152694c1e50641349e5e988009a4b285c4024d07862a1ef266ec7c11869335e67a8800996b304c5b1cbfd0f9128fe39c8802945f0c2c6314a2b80b2287e04f809b0c75285e5e987c89427135c38849c192de25ee3c68939927624e24aec30f0f79229e2788716909f10544014835802e006c2b3482f8f560d1a416c84f00f5203632a807f8db619f203ec0190282337202dc4f10e2101662eb8609143e288c5b18a3f1a0e28ec03e87bf00b2285c65a8a370fa20d4402d8a0717ee0e2c5078a0b07aa0bec16a85e7144e1f6c3f7895b12ba258441a882d105e23e449e88c51142113c22b831d063e154c4e0897b011e16cc2d887af02fe11fc0dd8149014a002403f81a280b7288c2ce8a1a80b301f46838a3b0f7e2d8c51f8a230bae0164207843514261f74181805b1a421fbc50783c106fa349202dc95b106a229c3e883510712335c1a440599446341c51d8b63013a026c02d805908e611c41a8837d070e0e241e0840b141e282c50382fb01ea20344ad8961106a20bc45388a106960c7410b81d903ca28bc5158a338dba195433f480d80fa0f0450f8cb5146e2d8c51f85d70fde1f643ed87271466289c51586570b7620341d487169a4b027404d84749a431f741e587ee9a0f3484511480d8aba16ec3de880d0e21304e3ee8c12996b288c03e8b63196a348451d4cb5947e1efc683875b14661f343738cb49a471e9c1a34d218b36286a5b1c5fb143d01fe5b1886c80fb287c03f807d0bce18a2663ccf50d2d259e3208cc69267259c4b489329a3f1e043884d1d86160ee268dc0e3023d346663987ee9a2f1cec68ac6490d21344e17d831c9a2304842d94d0f881e205a5bbc0c116ed34362078739102d342e06e83369a130e3c07183949a0f027c04e879c9a0b07943394d038e160efa671c7df19c5340636e878099ff032c1904cfd842e1a4a5f9c2170f5e1a4c5f9893e99f7106c63d8cf9868e33de4b688ab92a222aa67ac96d19e7254448f4bd983ca0c745ec8bac99e319743884cef87821fba676c1e5064933ae10b8ce985aa08fa673c89f063d287e50f8a230b2a286a672cbf50691338e39e880099c315940a14cdf87821fe266ec4f30ba9232e4b98451106720cc4654cdb897a33663a4869099af03d45034cd586060d22669c4bd0d2933463a48692999f1ce43494ccd8aaa) (ReplayFast.packedGroup 6 0x22946ab4ec1863e3afe060857e909b0ab4426489f9142227c6ab4ebd8a56356275bceb707393aee3268b509d731b7433e4eb7916e25ca75ac36f078f0bf41e34eb3864215b63d4856d0ce53ac639f8b549d5f153c2a888209d5b3a0c755cab90dba2aea754c0cb14893a9e74b88fb1d4b156c4134d25882a0dd46924ea38ce62d3c27f8b6e9d431cdc02b892c9d3f1c6c53b4e9d945a27b45b84e9b83ca2dda74cc6d915992dde4898c2f0ce62ddc1904e978c9e3a562ac88fa9d2708541088b509d231b643e44d279a4e1f22747ca791ce62ca2746c2d5089d0f1e1e38e8b83c20c72653cca70c0a1fc2653c6570fe60a6c14a86830e261c5c253852d194d3a2626e88db107d3a1e11481c70cfd3a1641989729d0738442128355042e39f2740c6570cfe1fc43f9829b0c0939fe0ec867e9cfb33dc71b4e7b8dce19fa73cc6dd1cef1f043e64e75884a2e0a739c2d506ce113a738c6dd159d39be1c487d49cdb21744344e6b884a0d22734c6490e9223ec733c96b1001399629884c69437265c50d8c009cc7157c25384929cc310a42138b709cbf1b843e74e5d8606391a72dc12b16c9396642e8842944f289c00a8011002624224afc2d512bd395e17e88fa9cab1f04729c3890fa139463df88189c9f1c6c5954e419c8204b2726c7e30fd22c22725c517169d218e431882c9c933844723c8fb12d5391632088fa982f085c60b4e4395e61dac5784e4190ce2d3a71fce3f06ea0dac5314e3f94ce0dbc5404e3d86c60d6453149bb878626ea71dc7e30fc22a8271cc7e31c2538de18183469c6b099c38a4e3388220f142274e31954e2af4208839c9c5f243c38f89409c5b03941fb83329c570d941b18a449c5306540a2437786ee010c1204e27962a1b3c53e4e2585820b140eb4e23844e1aba710cb110e3e2c8a70fc2750e25387629587109c371f743ec8aa69c331f6c3ec8b0099a319246684e139c22384a70bc19502853856593871f1629384e63d8a989c033804590871f161d384621288049c1f2a9418184250735259e58a8a7d12ce2c7a706c02d00560cd2705c665061a1ef2704c7dd0fae2aba703c55f0cc61ef2702c1990205026632f86a4809702640254e0386b60d745224e018e3a1c9c5864dff936e28ec0344dfd8e4e2c426fdc0f514a535be2c0816d0af930a618785610f79280e3ed87dd154127fe17989fb85221c4a4e3c017061e271a4fbcd2113e71c9c54549ef80ca050a4f5c02d00560ce24f3c041007e1aba4f1c641042e277e47d86950b2316441a549db8d0625a60e4896893af1b543e449d38cae1c4c33f81d312d1273e0f28bb4939716ec38849c781ba0cd4199829b0409270e2ae84ef09ce16ec256857c93770bf41b381e5063925fe208835b089d25e632b855d094e25d6277849292d30a4c101495f860610441ad8217068e2566614844e80b72d2432b84a900b500764d9801c92af267c4ab4951933625424a4c9931291251e4dd8946928b26dc4a24943937e250a4a0c9af128124f64cb893c9277262c49d492f930624ba494c9ab1251243e4d3890e921b261c486490b931e242a484c9a31211011e3e08046811b25fc046490592fa241201dc029007500c64bb80309183007c4604209805a082204ec2b50139012e014804a809300a4024402181220082022c091008900860198020808b00cc022408d92f2023200ac0150119004e009808c80230044046401d93ee00724abc9e3003925464ef801c9293275c00e494793fe00724a2c9fb0039250e501801c928327cc00e493d93b6007249dc9cf003924be4e3801c925327bc00e490f93d60072486c9cb0039242e4e9801c9213279c00e490593860072041c08300390206040801c8083010400e403f807e007201dc03b003900c6018801c918325d400e4085810a007201ec03d0039015e460805680f7241403d4009920a002243ac90510e920f6482883c908b24bc4224829925e20a2413c949104d21f64a4887c90c72524431485d9292217241dc949107523fe4ac892891bb256446e489192b2224243dc95910f5216e4ac885a8ca7255c329488f92ae223a440c9571101233e4a888ce91f7257c6b748f992be23ea459c95f116521de4b48876909325a442441c592d20712466c96911f102c646680b0916f233445b48f5921223fa471c90911e9147e49d851e890324ec24047af928e1eba470c9450f5d233e4a087ae90ef24f43d7485792861eba329c90b0ca5214e487865290a32434329451f91c6147a424c8e10a3d12064678480838b21dc0e240b190ae02c203dc85300f52116428807a80af212402b48439086015a414c84500ad00264148008904f209c0044dd78d761b045694ba58cca2e925d3c357174d2f663688bd8972700d45c94b53806e2d4a03ec56500f9207e012881e9af719046bd4cab8cae375a403c7e3100d30ae3248c2a98071f0c6014c078dd6301a5d1c661195503ee01a80fa85b7025416d42d9812a0b620d1c0930345034601180d096ab1f8c5aa42d7812a0b5a0f6c02503d907a601281e883d700940f5421f806e087a250c0270941127e013849e8a7b025c29e40478cc22e8a010c021008d01160108044819f008c0674df98fae200a104c29304110bd61be8906813b027417a4d9986f23662652c02f194932860178ca0898f010426344c98082))) (q (q (ReplayFast.packedGroup 6 0x3f347dd809f14463baa7d4c5370c7528ee1e38ed31f51288e51d8a229fc300cc01b89e91fbf079411e4a2394463f6e7ed8ac89fbb025c04a878c9fb7168456d4a238ad2026c5114fd995a216845714fd78fc6109c7eac747100528ee2cd8a3a9fa33bcc0f28a28947718345658cc5143f165c563451f9b262c044d78c9889b7059431e409f813e28ea25cc5390972136c28f409f8fc60dbc4eb894d12a6252c617888b17a220144008745013e287c02c8d931fa23f4e2b4809b18013f4675a836f05fa2f0436a8adb1da63f440f287291de627847304fd18b422b326c9cca90cae3f2250fc36f13ae252c5e88ce315e5027e04f8a1b8b2e364a04fc59b1435016602c8a1e813700ac017899b0bf6161202cc09b013e016431e4fcf8b362b427a9c6450c8e3d4a7e6caf515a6166c5944fad96562b0c7d68415184e3a32775caf70c1a3bac5824fcb8bd61fc27e4c02d005e1a0a511ca231951023e0478a249f8f212c41bc83700413ec67d88af49f83090411e82a305b53ec64d98a370c1a32645814a3b947626dc6544f0f85fa0f247874f5385fa0f1c769832116d72dac41f4e8f95ca165c57a484d9f823f1c42689f914722b0420a8e8e909b1f8c4eb894d1296255461788b317a220cc7d88e8d184a200c55a89d5142a0bf43f1860d156e17ac7a98ab31da621327d8c4151f622ad27e3cfb90fc60bf459489f5136228d455f8ad3082a0f0c36c87c9129a252c61788b317a20f1c65e831f073a0e6c612880303b60604052814b055a01ec4228b4f10462254435825f1d2e04ba7e0cfb91f823a147e2cac11f872ac42cd8ab49d0b1f8c20a8e8d1d0a20127e0c7e316522afc56986d91a493efe2ae85e70b9a18d42768fbd89ce151a7ddcaf915ae166c5974fb986de0d9c5604fb1985e105417e860d0b2e3ec455b4e8f9d1e0f0c7c8c8c7118a230c45088b317a20f1c6ab839d1f220e6a746c3c31d193ede55b8fb593762bf27d9c59f15693ec67a98ab29f5f1e341e082cb08d53a3e56083c31d1d3eb65978b2b06de275a72fc7c11cbd3eae3a382cf1382200a7d4c72916dd3e9e10b8e368423193410886929f4b15f47d1c4851f4314142564ed78f623b5a7cfc5f10af93e7632788269f37028c07d4f99854a08fa7cbc55d0be215fa7afcf5f03453e5643588950cae2d9c38b84e71f1a076419180c70ad604bc46780751e4b070c7924f9391420c7a78ac1e51e2a3bf2799c847112a0f2c17e8f329f07177c2f08f829f23309440181db03020ab47a5cb4f0e7a3d2a7c7c5050ba53c5e3938a709df70bf44ad88b107360ab41ce896111423e1403d8845169e22544358f170aa23bec09781db1e1d3e362558682969b2d346904f8b86da32da7c4cb4d063d3dfe25d86969e672ed47998f7e846b08d43c64f7b8e5e1c9c7bd8b6e9f0f1c9c52a4f85804600941914f838e5e39827c0c8f10b25361612c87390e8e097c44a8847146236145164f7f873e076c12f4f7d8e4e2b327bdc9a50dba26a27bcc72716153cde0608f3693a71b744e94f77882a39ce1e18e729eeb10544024f7381ea2be27b0cf610b993dc614a87129edf1a0c7b6c9690e2d3dae4b4867e9ed3223c12f4f678aa62bda7b2c71b16453d8e33287bc9ec306542e94f5f908a21ca7aec15f016a039a7adc15f0b053d6645988c49eaf1b0c10b87c916be38da7aace7515fd3d4e2ae85f10afe337e0608cdf063d3d3e17e8f4e909b337c17e831f073a0e6c063818110993d4639c8f449e9f0f246e24f4d8a022dba7a5c89104bd3d267a2839a9e8f0e7c7a2c2590e250f361e6828507353d0e2148427169d39ae1818e6a96c31b0c10b8b610f91283e5078011002a004c49d49d393a61ef27a0c94d129622cc5e8839d0b56201279fcc7310093cf6570873f15c93cee0be80ab025d3ce66908f378bae15fa79ac6410d7219ca799c17f1e313cc617e8ec09e5f0bf41e58d210a022f0c796814f02b20e7418f88a111693cb62f1882912013cae009890c9e53004c4a24ce5906233945e04bc385fa2f0a72cce5901a13c9e3a48b1a9e4b1c1412f4f2395ce3c862ae857e9e3f355c1e38f1d83b62d9278dc4a70af93c6617e83c7063e20a4052886b025d3c5e17e896112b6228446788b1073a0e6c0e1870704be014c0f0812f1e2b031c1914f0d85fa0f2c7898c2512da25ac4508bfb11663b4c1e38d21073a177c7868865107d3c4e17e83cb108a212c4358f131a42177c2f0883f17870f1c1428bc311393c4e17e896112b622844588f0d07393c46383825e9e1f03341914f0d85fa3b4c18f8f0b818e04ba784cb8d10ad3c1e3208bd89e0b097c1cf4f038f821aba780ca910e7e2a3277fca8f0e7a2a4277ec6470c8a208a77dc54f0aa2208a77cc73f1cfb085c73e88029def073c13b4ef58a962bea779c091012a0902778c39d1ddf04842e74eed854e0ac411d408f92fa023c64c4eeb936e28ec64c4ee9929e22d2431c3491b8e218c07d4ee79dbe097a772c73f15753b8e587873d16193b8655e873d157d28ae51587f09dbf153c76ec64f119d3b6e619831e9db3199476bc26b0e253b5607a8a449da70bf41e48ed1819a0c7a767c18f08e13b3600a8011007d3b2e433889104be0e7c052812e9d9322445a74ec78cae1a0a762c6550db619fa751c1e50c821d4c7514ec387f61fca452c1e50d9e) (ReplayFast.packedGroup 6 0x2bda3ffc3cb0fc60bf47868f191d6e3f5a27dc3cb0fc60bf44588bd1073a3f5c61281811e2508d64bd8d851cfa32dc4b088a115ee18344bd8d8506da297465b895b1162258c49c8961082a2b040d887ff147227e44da860907961f8c17e8b0515ee18547698ec90a9621dc27d872d0e5e39847878237046913ee2a589f914723d0c58288eb084e10a44da87e305fa14dc31a85ed0bd237fc13e88e509f63b2c2ba8edf0ca22092472c4270852212c47285950a793b2e43382fd00aa13ec2ba80c71d9604bc0e1839e9d932b9c2f38ec89da710545608a3913f226d42eb8f831d933a34742c71d164532de51c89f9136a32da73ec97b1b0a28e44fc89b51d0a2f944b28cb79a421cbc38e8cb7160a184451d4cb79646175c20a8ac1147227e44da86091d1a39f465b4e8d95ce3c8c6588f5d03623efa742cd8507962ed40ed8e8512b63a34756c60d15ed3a3645882fd063e03041e38427085228e44fc89b50fc62c144d18ae71da6031c57b86150a963d0c43b8ecb0c9e208a742c3c7147227e44da8d211e9e1cb47308e7d8c2a2bda6c2c3cb0fc60bf41b786d513ae25344a9894b17f630bc459893917a234843978f85063a3f5c7a7872d0e3a076c73e839b10061cfc6c24e7d9e9e0bf41e58f850fc61ffc7ee883f1e66223c2d58f049bfb0e6c380880292f725ec5944d9385fa0f2c2b8831e92f70dbc4bd8e8f06de0bf41e5831f0182268c6c94a23811e3f341aa8a22996f17842ef8e609477176c2ee8e6094470f2c3f182fd14760c7c5118425100a25b44b5894f17f6275c690857115cd2f8645b896494770f2c3f182fd113a2f944588bd112ca2554402880119c6348439789d70e721d14591872d136a27e451c8dfd0cae39840a78f4694470f2c3f182fd17820c7c06089a3084a20144b6896b129e2fec45989d71a420e6c1ce89f9147237f458285d71e9e176c38e8259025616b42bf858516463c7c46787b70abe12a432587170e262c6c3b684f0941704ac09280d085a30b4457a497b97ca25543e489178db22b4a168c59b15a5023e0478a7b05a23f2c537860d14d921560d8863689730da465b42d18972299c1a98a6d14ee12e453383c3082a1f8c17e880512d622cc1ce839b12e620cc4b688a113920c7c6ab8451089e03040a580a503720a040cf817505a22154535854b0196233c0d1881f10da220410f8cfa90ab17ec2c2863d0c6e149428485468973261c5058ca8813f152c535408f813e1f8c17e84b9011e21544fe8a3d16562b0c20a83c306ce288a42ac8551f9628ec1aa8917185e231455a84151d19245e51d891712f62ad44dd8aee92f7184c30883c70c121f8c17e8e7912f62f842a68e7d082a0f0c7468d57118e231446181db119e22cc5e8839b1fae200c383873f04be27b45168ec89cfb39e43f18abb0e7e109473e4be18fc62acc57084151d1a1cfc5f088c292f739e42fd86330a6e2ad4578841505aa3a3435f873f12f6232248bc7e3156e3edc20a8e8d1cf2230c48b8afe94771f8c17e86170c2a183455b89e5144a10541e183671d1a231c46288c3114222cc5e88d57063e0f1c1ce8fd71006076c0a58b4f0e7a3b2a42acfcb1b25023e0478b2b10aa2be2515c7e3169e3d0c7d548558c1a2c1c30a861710aa2c4c4dc8a3d13fa18243f182fd084a0d5451d889d16ba2f441a48fd7145528ee36581e5137228f44fe87e305fa0c8406089a315d2032c51d8a5f169e06c47d48faa934715742f3857e90ab1f8c73c8b1d084a0d5477c408f811e3ec228fc71b15e5023e1aa808f0f8e147c02c899f1951186642a86188a3f016417e860d084a3394742896d1142147c4d181e50782355a742c4250c1a185430b87e305fa3f5c28f81e50d96268c1e08d57114622744458b5d1de63f841a48a2b969e163c07b8efd10ed268e65487f50bd6268a28fc9a71951023e1aa8e7900b20bf4515896d114222ac5e0808f084a38dc10b8af0811f22ac3f186170c2a1834047851f084a0d2471b80350b1e03dc109820f105a3e744674a2b94560164756860d1d0a2bca756c51f1d0b1cf45aa4d93960621363068af48973027c25c884d16563a14561489f891614a4263484d909a3a143f183971b262ae40f28e1312da0d5444f4d939d0a199c6c94e8586ce3a126c9c7e31d5a3a0c3e687c1157521363f18abf082a0f0c1b3880512da25cc45088ab1066355c22782331c6d12e604f884d09721f8c17e842506aa3844741896d163a22ac3e083490fa20e247b98a5e946f17e425644b98972325c600896d146e01646544a37932e269c0f2897d12ee007c450891501361ca45d683551ea512e66008fcb1cf212e43f18e8315e112e64b6896b12de39e44558a2b0f8e1f8c17e8a370e7a10941aa8e83069238dc6728acf145a27b457f80f701f212e251bc7e3146d12e6109820f1d2e12e45a84c018fc63842515ca2b1b2528de7418b1690eb2004671873f162d213659589b3146e32a204fc7e305fa027c53c8a77109a299c71f8415078621d440187390e7a1cfc53a8a730cba1c4c53482590da60e6c77487c890eb0f0c17e896d12d625cc450894f116620cc65e831f16820e6c1ce845103720a040a58175022207ac0d1887510fd213604f8a7b14f229b4426859714d521364c38a0b1801027e04f8fb91f5a3ee43f182fd1099288e7c88e8c813f)) (q (ReplayFast.packedGroup 6 0x1f0458f87b506a20e2c1c48a7d12d22b1410b83d5063a22745ae8347081e104455783bf076e0a6c7a34f918b3a29827c2c3510f822bec67384951e5e0e2c7c1ca611ea7167456c4f2f963e190433382fb1482280453e821703ca1ae479a89111232246c5ae888d12ce1a4c1a5823d097a130c6e380f901ea3f1a673c2fb0f822c7c3e587b106a2339c5998f5307160e2453e8ac5042e3cbc1ea831d1146222c5c6867d162a190435c872704761a4c5968deb859637aa7a3c1610819339e3e08afb0f961ec41a88ce71e8d3d2e48e86929e8f29f47978b1f05f61fcc33e83c1162a0c7435c88a3171a3d2c4b34ce795f61ed43d98351070e0e2c6738ac49e5f07640f28f8299cf0bec18b8a43137e298407a8f2f1f0a2abc67388a90692103c7a3859915d5339e5308f2f185e339a7c2c2fb08220f0c1a48b81970222a27c1c68116293d4e3d98a611e5e2bec07a82fb062e1f0458f835116663d4c44e859916ba2bac1a583490b0235bc10b840f1eba29f41c38f6b1ee72b142088aae9ed71ed41dc83bf052a10327a9c2fb0f961ec41a88321063e07641ea8681158a2c541c381e514f93d2e25e8ad89e8f16042be8f5d0c0a3cce1dc8295077d3cbe06080cb0b022baa78fc3c512bd3c660c486349e2f0b5436a878c9e2b0d2476e841910953c4e3d5831c9e1b15744d185e71eba173c4e185d29d13063c0d9470391f223ec2d985b708fe1c0c30884f91d113c2e32382ff11f53c1601c8b6f1dd13bee1bd89069df31dd440e4eeb8cbe19844a04ee98a323b9e0c38b4e9dbb0d24157834a9da7030c180831e982b15fc2c0816f18292db63248b6c9d9719ec2874ec98d9e1f2201ec013002a00f275bc1b1023d3ab63088c52914b0dbc4524ea78eb21a9a746c02b005e16126ffc5a71bfd3a0e36187c89cfb2b546ffc59d15ed37f62cf8ac89b273cd424a857c9b0b1e84672c2970cfd01fe254807e996f18444004c4990ee3122640c5450c792f0e2d0859715912eee57e860d15dd2e562a685b2945715143194825960e183457c4235929a1f220e1c2ed0f39023e047807314ee10943f181c3046a29e441288030e721cf439f8a7514e619743938a710e261b747b548258ad2261450483cb05fa25b44b588a117f622cc690872f07360e742ec85df0bc21c9c38e825914de20a44238a711f2a29d227dcb95063d08d611a81c39392261450483cb0fc60bf453587ff14f2070c27d896b1fae200c61287390e7a1cfc53a8a730f8220944b0895b114222c41cd839d030201ec44a89d319022ed24e9c1b90502097a412c7c10cba27244c28a09104a1c9c5378a710aba274a0e1c98514120f2c3f182fd100a25b44b588a117f622cc690872f07360e740a7872d0e4e3cb441488470b5a217c43f88cf038607ac5da83230226282a511c1bb03d525ee78b8a768fff29a42cd8a6c846f29ac11ac59714d901ce0478235046e1ffc212835500e5239678a8b4e89f70f2c3f182fd17f622cc690872f104a0e7439683c7829e3cb2039c97b11ca288c1e587e305fa01cc1e388e5144613ec44e8a2a89f734842f087e30e5e177c423889507961c742ec82fd11622f4427d839b1fae000c12f4a2b91ca364c69040738fc601dc03980790c223c32472ca2312f62392511c7c705fa33924bdc7270fc628a44bd8e79145925ee35f873f17763f72472c3cb0fc60bf4472897b078f25844ad88a1115622c45e88bb5078e0e6c1ce8fd71006076c0c0873d04be225403d8035069125ee3f18f2f0c1a278441248e58fc618446128c731e5d1ffe11b8425146a26c44fa87ff06aa0f2c3f182fd11ca25844ad88a111622f445da831f078e0e6c1ce8803184a076c0638181055a20b403d8827112a3b9a472c3cb0fc60bf469085df0bc22f0c4238b6f1256239439a89cf113a22c45e8839b073a200c612818112c70ab45a748e58fc60bf442688a11dbe0c7c0638f1e909b1f8c45a896d1bf91ffe1aa8ae5146a26c44fa83cb0fc60bf43ff896112b622844588bd1176a0c7c1e3839b073a200c61281db018202940c082ad105a01ec41389a3112a2c0c12f85af1db91ffe51a89b10fc62134797423787961f8c17e8237084a20144b6896b11422fec4598f851a421cbc1cd839d0e5a1c9c38e814f11ca0d543ff48e58fc601ac036806f14523a0c73c8e9c8fff228417e83cb176a076c0a78f851156211c44a825f055238da11bc3cb0fc60bf44fa89b1146a1094402896d12d62fec4598d21079a0e6c1ce8355029e1404423892b108622841e582fd139e2ed418f873503b6029438288271d4e3b7c7964235811e288c4bd8d85046a1ffc756897b1b0a28e44fc860907961f8c17e8b0515ee185c30a823712b622c45e8839d1006048477d8be915cd08de5828fb906da29740d88a3913f226d41e587e305fa348439785d70e5a1c7431a8b230a6e3a342f0882916de21ac5a78a2b1fae08dc4b6896b114222cc1918f0b07391ffe11a897b1b0a28e44fc89b507961f8c17e87ff0c22184c412896112b622844588bd1176a0f1c1cd8fd71006076c7a548258c2618441e587e305fa348439785ab0bb617741ce8b6f116e2d3c4b98fd68fff25ec6c28a3913f226d41e582fd160a1ffc4b0895b114213ec18f8ae70182268a3ffc97b1b0a28e44fc89b50fc63484797872d0bc213ec44e87ff0c2e) (ReplayFast.packedGroup 6 0x1c74130cec7128107160e28c91134d07163eb823106b20bec4be800f001a007c00586cd0f9225344a9894b12262fec61788d9171a2f445ae87ef0e660f74398871f107e210c5b789411076402c3ce87990a6e1b8c494864111f6071419081df0ce2098426a85a7008909864be8977003e12ec25b8821015a0d2476e9012838b19044478b5d05f625dc00f80a9063619cc24b8821043607141a382ab04c13246017802d0dd21a1245ec681001e00340058947192224bc005800d001e251c1f488bc993b15742c148bd801600340078c9d128d0f861f08829117932763fa85fb205d32461ac800f001a002c1c28c91003a384464e87c89c230e1401580291c22046a648c68107d200a4006802d05de3fcc648824f0dc610c41174e1192962d7434083e906b20bec24e800b01de0d2420783b90322040a340c6811c22003c006800b128a251c7fb809a9fc73f2c4844e11801600340078681128e026c006800b001e263c7f6892e931f0e2481a4681931e26bc819898b0d023f8c4db4681935e40cc4c589bf204a1274017802b001e0034005802d1c22252c3e486b1066a3fe41bc87b7121a1a0436789a69ff31274015800f001a002c01683351ad20dec7fc899a9c231f8c2128303001e00340058bd116ba38441a4858912ad40ce4df87e3084a0c0c4be8977003e0f2c819903b063e22744508bd116ba22c44b08df91c2230941a48dc7073a0f346908185109614040a7883ea0770f2c3f18425060625f44bb903b1a4232bc4b0895b11562f4445883491c2230941ce80a3021605f42c48862a077003c006800b0bae15c47468950a07322a461789cea06b00ac0148eb6a06700ac014835106ae3adc4c149afa06640d44d74459866a116419b49af8016003400789af1bb6251440b90098f66402281bc8af069540d621b84390c420232819c9af001a002c0079023102a1efc4a29009a012267a818c71d003940be2d2899aa053117c31b502787122eaa811c7b31029408641488bd07bd26be007800d001626bc4ab4c9d8d6200bc01686c70d76327264dcc9b13553eae007800d00161ec43e18fab1251407631385cc935f26bc007800d001640744a284390c4620643d99009805e00ac007800d0016165c8044fab805e00b47d5501f8d02269a80ec4390f7e3fd631188189fc71274015802d20413f266778336935f407c3b482c10ee61ddc7f189af0a92003c006800b20463fd24d7c9af1f921ec4813901d001e002c0068929003a00bc01686850d6240a43588649204a40b63e4902b90ee252a814c9b7180e40644864fe3a03e1dcc4d7800f001600343b48fe2a04f1274007800d00161f643f389472052242a811c00f001a002c2a589569833085c1b18c1913ad407e006808d0ece14cc3ba8771045e407c007800d0016007449489af0e72408a5c8c217204e2e42814c43507d20eda812c49d06a20d648125027893a0d441aa90259c1a262a811c649005e00a4007800d001600b434286b10e3a251c34187f30f620fa41fc8819131e24ec207845b08b2093c486821706aa1a4c5c78e36a0430df419a501d801e00340058303203a10d4485501f811a1dc44d7800f001a002c3b38fe2a03b1274007800d00160c0c17d890b1316406e1f183b6a0331cec3248bf2a02f1d1430a8808821b0434228415388aa054c2275015801e003400586430c8225043b589aaa02710b45a750118f6a10d4807c61d10313eb6017802d1f5940362158dc71005402e4be800f001a007c00587390eb2200c400892908563c1435a8c42a01316044a8500784e61c4a802c92f200703d44ab410d833e03bc0158029021a045c4c1500188360d1a7d5c6b51f55213e3f1884e893b003c006800b0f7612747fa4fff8fae32e27fec1b108e53fee0f28faa9fe700a40168ff29ff31694497449d801e0034005849d128a3fde2cb89569feb35a44a84ff385de095a7f5c597133d3f9e322864710413d4e1c587d093d71ccc322864716c91276007800d0016267c7a9899b093a1664497449d801a002c007849d12763d4c4cd8feb1fce251c3da82f9005600a40308f470712264c1ea87cd13d600747f9819f022e3814081863b0112151a4f5c6e713d6269a7f9cf47001a002c007849d12763f9c4a3838913260f541c5890d1ea63fac17c87b900c200b416a8457118e228418e8ff183ca3f3224ecfe7005600a47f88983093a0e0c75b4ff19ea63fb44cd4fef85aa25fa7f6c599133d3fae1a88f469fcf3f9c3f84fe9897a345a7f3c00f001a002c49e85fb133616544cf4fe5801e003400586dd0dc23f8e4d38fe18e3600727e6cf8d134d3f1e26386ae9f7f10d440c4fb78e4e00724f5c00f001a002c37086ed125224347838996893b017c02e830b070610244f54499893a12645b24fb185aa24327d6c7271f571a0c4d34fa990ee256a7cac52b0ba53d4e3dd8d689e8f1ed43e84f2f842e192c1a580f7104d3a06071833299cf13042618b5088030ffc2008068975f1fcc3f883ff08022eba521c7c115f61f2c1a88ce71e8e3d4c530838b14863a0456c4c838fe61fc433f816f19053a062ca8aea94872c7c53e8217092a0bec52189bf198a2c242a98f2f162a3a045938ad90c921f9425e86c511f6247434a4f539ea62bea7c2c8af0f5d3d1e57d8f830f623e1458a87cb0cfe076459982fb062e)))) (q (q (ReplayFast.packedGroup 6 0x22f44c3c029131612741a88e0c917b00a44c580b113261274015800f001a002c01688bd115a22ac4578b8d118e255418d89b7066a0cdc1c083c1121a113c16a89b30ace327c66e8929005e269c32089870d2900be017802d1acd261e007800b001a3374494899f097a24f218dc49d005600b4014898b066a003c006800b0f920c6c4c3837f130726bc49748bd801e00340058349117a231c4a789ab128a00a44c5849d0056003c006800b005a0cd45c8898306fe24343e4831b8d9e0c6c4d34b91801e0034005900293570d24014898b093a00ac007800d001600b419a83832009263e2ec87db0fdd22f61a48029131602c44c9849d005600b419b83c10219159e014898b0162264c24e802b001e0034005802d066a0cdc1c083c1121a113c10b82d5135633744d9428787a23a2a04dc3d1063a0a1c227408d90fa07aa030c5190d2100a6005800f001a00a44ab405f858e1112014c8bd13060bec007800d00c2002c016809b1fd63d2c1c5890d0ace26fc3df88e500522054046863f202a3f32014c8bd1306002c02f802b0052381408b862d0fe123960588993093a0174007800d0016103c2088819102e242c31086230c3a263a335c27308760efa046c7bf0f9a1ac4030881510321ce41638b91135633743ba808d0a8e06a431d405f9fd6159c4df87bf062e02c402f805d001e00340058947081a239433587dd0fb21f6c48589411212187440a88190ee21dcc21e808c91cb02c44c9849d00ba003c006800b081e1044485881907721874714466b8162264c1ea8feb001e003400588bd13063d2c1c5890d0136266c2a582fb06a600ac014866b08a2067c08b80ef1c0a34fc37ec5d70c6d19ae1ea800f00c200b446388a1119e0c7431f8ff08acf3184007800d001622f44c18feb1e960e2c486809b1336152c17d80b113260d4c18b805f00ba106c2b38947081a1f5c7f18803184a35fc37e866b068d1bf64be8977169e23fc3eb83d5003e22a44558bfb185e23ec46387ef063a1bf44728fed0f120a342ef87348cd7003c006800b117a260c7a5838b121a085c4d587c1041e08344be89770162264c3eb841b1fc630946bf807b12622d3c401873907aa152c17d8353005600a400f83490cd603dc08b8823033e114446388a1119e3b7c6b4863f0eaa1a9c3968f7a9fc70f5420d82fb06a625b44b98f3f914222ac419831d068e08cc7f64b7d8fae17643068f3f1ffd159e05889930836003c006800b117a260c7f58f4b0716243404d899b0a960bec1a98061005a3f2c48485670fc22df44948217068e22a447d863f0c823f325bec49d001e003400587c10f9a3f945be894098c3003c006800b117a260c7f58f4b0716243417d80b113260d4c20b82cd04260d1c45588c718c226fc7f689471fc6002c006800f0162264c1a988bd13063d2c1c5890d05f6084c7f9c7e10c1a33ea7f6c3d5089d31860588993082e0d4c17d800f001a002c45e89831fd63d2c1c5890d04260d1c45588c7059a0a7c01580290f7e318408b81031c0a065c40c4c618f7e127402f805d001e0034005819f0352113404683c107aa0f0c3108947121620546308771028a09e41de4feb8136266c007800d0016165c4a24f1d85f60d4c20c80f906913b460f08f1c9ad30f4c7684cbf86a6104465f4c4b8e7a34da335c2fb0162264c1a9849d001e003400580ef020606441a4819708220ee4485409b801e003400585690136251c74685e712121f6c2a98d69117a260c7a58e8d0bae02c44c983d505f60d4c017800f001a002c01687b70cd626dc625831d07163fec4864f4b805600a40058e118236047c64dc18b020519ae3db83d5005e00b465c89611142253c467831d0f921ac4335901e992320146128618935f167c4ab498f9c52023416083be917b267c45e8599013522f6058899300160034007894700be017418b840d133e03d424e802f005622f42eb859912a216044d187b312121f6c69f840f0822106c48589bf077238a440c48d38dda0e3245ec99f005e00ac2c2859913351a063e887cd0dd60e32058c0b1136e003c006800b131e127e497899f0b3a265a23dc2171e9509863d887cc81631a0424e802b005a02c44c583e3066d071611486ae816326bc4df8681001e003400581c5121a02c413089a686ef1d344254261805e00b413089ab0caa1a0a130c35906361f244a98b8d005e003c006800b005a085c6688260863700bc01686b10d86326a058c00f001a002c058894707d2002c006800f0fe6251a058c1e50d9e0d6417d8397089225f400f87d70f9225344a9894b12aa244c617888b17a22d743998321063a0f743988b6f107e210c44c886511a61c0c18d80cb018604b405887a90ce61c9c23d849f06ee36c416d4703885a0d240c2880486370d640f282fb0d9e1f244a68c2f063a0f74190839710ca0c6c381883b814a04b2381c7d706b21f244a68733003e0bec617831d07ba25f4398884310ba0c847f5897d005e00ac007800d003e002c4a880d101521c0c48485e719390c6e1ac81e505f61b3c3e4894d185e1fb418e40b185f625dc00f88fb1e16191441080f1018602c20e2c1c5001e0034005831b125e175c746902e8ce310b4079834886370e1481a41c5917a1a041cb89af137e003c006800b06360bbc0e2893c863700bc007800d001600b400e8727134e) (q (ReplayFast.packedGroup 6 0x110e3f184429a9b19946a64c9f8ed6327a521c7bf14853c961428f249cc719647314ef7857a3bda69fc1c91a7d3bae32e8eeaa18f2c5c862c71d1631430e3938b18a18301640098011002a24a285fc9f3152142f63938a76a17701640098011002a252285cce4f164942de02c8011002a004c4f34c3b80b230ea766c0131d9942d600d82028fef0fa43fb50b3884a38da6bcc01703f235e2858c3d51a270d4c68950af8836085c7a550ad86221ef2855c0c3064133fe4b483b6891f123c2784c118086304467f50a98dce2ef2853c0cb06ae0c7a852c3c51fdd428e07190a186fe0cd284fc7c30f79427620d8f4aa13707441144beb841a2faa81bd0371249426636e8dd4a12f07241024cd588223352152c45108ae0a9416c509585f60d2a849c84b21231d4c6fc82af210130b61a58c2d0479379617d8de4a11f394c61880e6a11b12b4845c01901cd422668c8802a10f0a2c1478456a10b2dbc841c839004142063208692a0ff0dd47644d2d86b6106c32086b9042e1a4c4928b8d115e25bc6969000a0fb085c48f507b82aa114283cc3d505f60c7a83bc1591e5941d62ee85db16dd41ce3c08712a0e30f64837c5e10fdd41b64198456a0d73f8c63d506986be0d32509ca130b61419e22281cf077d41961ae80cb07aa0bec5c09054a0c71d1c2158df8971315945c4506183f20cda82fc7531bf131c636b804306e631c282ec96d1001416e3eb8800a0b303a419b505787ae113a82ac41b1709414e27785cca0a32f4c69b504f8516113a826c14107791bfe4a6894b11f22f442d886ff100102c60588450a097122425850498282174a823ccf51005411624484aca08723ec820c8a9170940fe2a98e47068140f62ae87bc8167047c08e80b302051ab63d886aca077038c2bf50358ce61eac1905033894a1c442988492930f1f0c4c345918f5a16427d0cb491f4140be5578d41154d3d664b98833089d25fe208830312fe3d641cd502586160cc480fc3eb07da01a280ac43b04e61dcc40e90138f621c4a805c273076e0b1c3895009877a172438b50058dca2f6a801c7ef0e5a0f3c41f4ffb8f6a0ee41df816f052a01a24b8c8f512e13fe632d86829d4b15647524ff186163a027f5c7f10c023f961f887f29c8316e42d8817f029e39027e6c43910313f2617787a09f5b200c612810d054e2d3a7d5c057125a1cd27d3c66d1e25321e2128b55068e1ce46434f9581ba03940a24f7b8aba3e546584a07940e004c00a8011125d3d2e17d8353068d3b9e5d783470692085c07a8a56975f2bc47d38a9e8017002c5d744018016100201ec00b0079320e0058c82982b002c60a4ecd80163b32622c00b1889329e0058ca68107002c041408180160202042c00b010900fe005803e8083002c02049e78016279a302c00b0c09180600586009af3002c6bc43fd80160ff264cc00b193117de00585f696f7002c5bd4069801601a276fc16f02c60eea746c7e10c1a2002745c50509e138360b081429afb19244674d3f852609da630c00b18c134ce0b28470999f058c0a24ca986b20bec6be87c899470de469945158a2a3b9a64fc65d0f861aba630c7390e7e279c4944b9186660cdc1c0820496cb002c6544b4d837a087a4dfc1b30c7126de32e87590d51078e10a8eed0d2507760f181dd16c926ce0ef82ff064126be37687d49307260c4a249a78b2a255a4cfc59912ad266e2cd8956932f1bb43e64993969a2ed24c5c65d0ede401a4c3c76b102d25f63f4860d1a4925de1e881e706492426309880491cb185462948bd835611ca2b3c7491a6d127e24b86450ce512762a1879687df107c5b843418fc20c6e3068804837f1734299871082f71dc4312881c821b05e40bd880481632fec462405d8fb21fba017c701073500b62cd893c805706ac31a401f855e007a014c1bf036e0c7200fc2a3089d003e183855111f500360518b648017002c006800f0052262c45e830312160fbc4a389af0052262c24e802b005a0cdc1e083350162264c02e89bf0836002c006800f117a0c0c48583ef128e0c1418387ab0f4e261c4be8977003e04343f7896112b62594679894f17a220cc18d8c2510062014228844f136e0a9c0bd838119ba00bc2b38b4f121a24a44118ca30d2a12dc4cb410d8052262c24e802b005a0cdc1e08335021a26dc1c1800f0016003424f410d801600340078029131622f4181890b07de251c2eb8e8d1336177c2f080b1132601744df841b0f4e261c4be8977003e0c6c4a5895517a220cc4018c25100a114422782a702f60a2c5b8405d801600340078029131622f4181890b07de251c3d589870162017408685d71d1a266c2ec89090c3a2e441e08c61128a0c6c4a98955171a20cc4cf840f0682269c4d98c0311ca206c4948fab199d269e45e800b001a003c014898b0606242c1f789a7128d31863df8bf7103218dc21e81b2933f18744cf4b918052262c24e802b005a0cda4cfc9870162264c228819f0c6d0fbe24e802b005a0fbc19b410d917a1e9c014898b093a00ac0168fc9130e00a44c580b113261274015802d12c22594455894f10660c6c4db899f066e159c1e0810d069926be00e89a7801e0034005871d0e4e3eb44a08657134d22f6007800d001622f44cf89450162264c20d89bf201223924d5c7d9127d267e0588993083626fc3df88e4917b) (ReplayFast.packedGroup 6 0x15743dd87b30f6e368c0b7816102ce0efc0e4867f102e1e3c31e4da392ae01a48be81f7052a2bcc33f8ec503ae0efc3588af1041a38a43248da30d25424e2b0855f12ae15743dd87b700ca019c03f8c4515e207640e481f922c6424c8bc8a86a2ff0cdc7a58a86a2ef018c1349093876e0ef421e81449fe31eec2ae85610abe255c7f89161129a2fec617895311162554419905515de2bd48498bbf15f245dc3db8683095245f438e8af2a2fb09d43898d4d0ee213c28bdc3e707ca01a28bbcaed144226740ec81c903e607e45368a870daa45dc55a8435076e45e61e08ca8a2ef1f6c39782d507aa32e43968241089e115c19285dd105205e40878873034545d63fc916b87e60fc4034509395ea45844a58bd115f6424c579873d22d634da8b9c6d3159145ae38e8af916ca459e20d8ab4a1272bec2ae8aed0fc24154577916112962f442b0855f12ae1eec3db82752126103c6978802a127255c13a83b7077e0f040b081450112353474586830cfa07640fc86b119522a1a82ad16112962f442ae8aed22ce415457d87e121262bd48b5871b15e645c439c880308362ad41f4916d8e4e2be28b5caf50aba2bb457d87e10f761edc1db840f10061ce439e916aa127415457d855d15da1f848b3916112962f444a98b8d129a2fec3dd87b71fd62be484983c1076e103c401873922d945c63db8712a1271f8451089e1133a1c7c3f78af30e661cc42ee8713107e1ce43ac880310022bc40c386110d6a424a82ad05515f245be3f887f307e2181282ad16720aa45b63db871f22d71c4c5794d098662342419b51698e3e2bca8b3c5610abe255c13a8af30e3e3fac57c51618abe1ecc3db91610d62458c57891671cc94596358916315e21edc3d991670d56157c8b25167a2c62bc42b0855f12ae088c53686d9159139963538e650d55459673286a6a2c71b0456451619fe21f228afc7b30f6e1dd440e852f0d5d3be63d986211df13fc61ac8a8706a20d7c1b28ab514a20f8c7f8515d897a18345654cb390063094659504f851e413a8adc35b060a083c800515984d20eda8abc75d0ebe00428aad1550cc6199448651558e221c5c160875d1ba5454e8a98a710d862c2a8a9c6b50d9e29ca7fdcb130d9e29ea02cc0591ff5409602c90249fd701647f5400b80b2002a200c0590801320e02c8c82982b016460a4c4580b23112653c059194d004e02c801280230164008401580b20052302c0590c09180602c86009fa701647e94b6580b22d921fec05907f917de02c85f6809301640244b9f80b22e7a034c05900d145461479020999f005c0e483bd0326333a8a7c0591d9a004400a801300821aa28a6c0590be617bc034514b81c6059c0b48e810f7615fa8a4c36b168d40ae8158b468247210c091882ca28f0da47694f2980b2005479451458b2e2bea8a1cb2d08362afa41dc35f1075450631b863b0a16151a41dc83b0f91345e68b8b8f0691407e02c901e9e5705bc204485b90b621ba6e9c059002a3caa45cc71d162d112e0cd8dd28513106c2128ac305ea2ab20f1c355042e1ae432081e50ce6244448c891b16ba22345f290810d2a0d1c1a581e304760c74190851b03060a242258157109622e289fc0590bf217f4034513d8bde174a89dc41b101144e689c8b330fb62c2289cc7d70fc22c1a89bcb2b0fae2cb289ac7170e220b0413b513380b2004c0088015121544c638891310e290ffe02c87f10fe60ffc30051318cca0afc13b512f80b217d420087f29933016464c4de78f82379a896c059070e26bc54887d50dd62a2c3938b65152944ae10b86c50d2926be1c389aea25314a424584f0a24f006c2758278a24b016427380690bda04cc2e751238f821b94353512186260c4449d511f8eee207288ec6db0d4d446e09c83bca23309b438950f7a1ee2a4288bc749151d44568868a92a227166c54150f7a1ee2a2a888c3c5131d22064408878a21f1c6c545510d9506166c543510b836218ea884c71d151d3da6447883e90772554419894b16ba25344598bfb0fba0f141818c130e5e38dc1ce839b0a02053c38e883f003e06f47b441818b6e16c40c0883aa20f0b843ce5105832e02fa881c96b16a944062128303069d03f607e8080a1ff151c31950fd835618da87dc79905220bc287cc62f0f3943de3938a94a1eb185c40281830b2543ce6398f74a1e31d2469648cd97a2233440288010b620acc28b8cb2a1df1c7c54550ed8e3e2a3a875c30314fd43a628384f299930d4c66450e7957e43963938ab8a1c72a8c0f28a64a1c32aa486fc727154500f602c80110079437613783b6a1b71f9486ccf091a2d435e0b5840ca1ab0afc38950d38ee22052868c773102d433e163877c97032e045c250cd80b2004c00a8011128d432e3888e00a1931c9c57a50b9858a3b3602c8ecca0ab1c7c3938af30eb62bd2819d0b91625278e35c89e2990f0c0c64350198d7e4062039c23100e5137e33184de8ef70d7482a46ad80b2057c03446a98d5a1aa23bcc77901161dea7a0c7e31e81077601281dc98331b0c60c4ce78072339a047c317011d0f363ee83cc9cd31f7c7344e93806e3a4a26fc4df20653a764d48e9c9c730e5c71c4f758fc63dd2143c367050d3a5e3f28e969c3b14cc70e4cd98c9233627f4c6bd1fd1145604b85149d5b1f847564ee980723ba2711c6611c45))) (q (q (ReplayFast.packedGroup 6 0x46b658a91ab8e4e2cca8d4c5470c79469e0cd8533058e469600880151285468e299819b058e004a8d0c87d1085467e38f8b0aa33b1d8440d519ba06225028ccc0150022004c4ab4eef98260e742eb8eeea32f1c9c58e519580d212a42be51938a8e18d28c8cacd231f2b5c8c6c71f15a1462e56891898e3a2b4a8c3c29705e546168be8af88a47148c2635183a27e15fa8c0c1f9066945fe5fe8c12a2fb40ac579517984021a0a892c61f224945de1c281b102311d3e187830d1285075638a871103aa09da1bbc74f06ed3eb61fb83f500d1220644085ce9e9b157465888818b9a04e4273806881370f5400f844f063a026c119821f110207aa006c7d708361a2c325800c85170f543eb88c712c225b47f6845119720a2c7d681551e991bf61ea88c712c2114465c819f0df945ce2b18565125130ce2278c33063945961f88dcca2c70d941af8a4a9d1318f47448632a2c31f9c3f28aa0801b0f541a982fb100625b44b58973114222ac5fd8833068e0d2465c809b063e00a40ac8501001940ae38e8af49c5310947144ff58e92335c6684e298aba2bb48b087b70a922efc57c902b156a0f140988af70f660c0c3f488030e7230947fa8af519ba1f3457886e70ace2bbc57986410e26233c12c8e289feb1ce43f48a2113c2267439e8ff51e922bca8b0c7b70a9215748158ab5177e2be44b59161078a04c457b85610abe255c0da830315da17742ed896b116625b43f48a2113c226741cd839d119e0f3412c812b0e0a210c57988270e2e1c4c322864b0a5a2bbc5788e8b1d7145865fd8c12a12707c4198503993761904607502b82622bdc3d9902b199e1f346188387150e40e483acbbf15f140e65368397011e1b9c3708aef20722eba815c13115ee0d44667c7b30fa115de0fc86828263333c2bb8afb02622a7c2128131153e41d44a5902b041a2d7471b502ba0ea252c5ae8bd1129a40ac57a857715f615745768131153e1fa451089e10f6615243db90930e720c0c2128703068e371c47d868b15e232cc35386430db62bba849cb5515f541d666791650f91415638f8aeea05715dc57d8bbf15f204c454f855d15da28844f0899d22e628ec66787c894771fa44a6894b17f62f447eb902b14761d1465b4a3b88521cbc3f48a3b1096400a815c94b17a23f5c4a68bfb0e5e1fa44028c250c26212c5a7907520053fd63f488b3116e25ac4b28fd7100a1cbc3f786130bb617745b84ff18e4e2bba2bbc577199f0d442b0855f12ae1eec1ac836506c62a1c5288a6d01c62cf22bbc5770ac2157c4ab8ccf15ea3ba63d98ee90ed21d9c0098e4388723fd2667c5770aba2bb40988a9f0fd215842af89570a92333c21b843900260c0c77487750ee22bc46d18af2999f45cc2bb855d15da04c454f87e90ac2157c4ab8549060640b43d98ee9103214cc31180130ee6333c579864915e120ee208883a8aef1edc2a48131153e157457687e9177e2be455a85610abe255c7218af31fe215dc1e285d70fde256c4b0894f06be0c0c3e488770d62190c33e8aee9fe32ad47218af30f66152438e8af52056206440a82c70ece3fc4009502b8c42188c0098769102e0ae43cc86b106be0c0c26387c91c4625344d58af09fe3063431b4e43944226743d986fb1fe21dcc3ad87711c86004c57a86bb0c462064207883a9fe31edc81187130c42188c138c27100253ba63d99023102e066c3108437002538a645a839a9b4719248154ccf8f662dce3bb8816826315745768a2113c226743db9161129a252c5fd8c2f17a241545778ff116e62bec3f081310782333c20783a5100630944028feb0e72184c57c87ef0a0217743898af30e4a1d3c5b84ccfa2c22534617894b17a241545778ff116e62bec09883c10aba2bb43f08953171a2fec2b0855f12ae28844ce87bb0f6e333c0a383f302c22be41df87ef04ea07242808af30cfe3b1439286b10dd22bc45b78a6d0e92334466c8567100208547744ccfa2c22534617894b17a241545778ff116e62bec09883c10aba2bb43f08bfb0ac2157c4ab87bb199e0efc7f581451c522be40c486fd0fdd333e3db8da282632bec2b0855f12ae15743dd87b30f6e04c466783b71b4707241348c44999f2bb43f0840f10061ce466783bd03260512098c55d15da2bec3f085610abe255c3dd87b30f6e018c098840f1006201439c86091fd644fc57c8ccf077a064c0ae909303b207e45438da3002610c48588ab4a1271eec3db81d70586368c0094ccf84ea073c579856722f104c62ae8aed0fc215842af89570f761ecc3db83b7077236a4137827502c604c40ae8af30026368c2998cce9b47150c31a4ccf8c1214bc40086af0e922bc25b9cff120aa2bbc2b0855f12ae15743dd87b321262dcc8bb8069199e0edc1dc826f0262004c3b386211039333e82a8aef1fe2424c3dd855d0ac2157c4ab8b7322ee01a48b0894d185e252c207843d086a10ec0098ab50ece368c0ec81f9199e2a1c3f88d1307aa2be26d1cb5d0ac2157c4ab855d15da1eec3d985490f6e368c13a81cf15e61f948b18a8705f621dc3249179a23a2bc28b1c7bb01ca0cda6d1c3bd03ae057c106917e96e741545778ff1212645844a58b5d129a30bc2b0855f12ae1eec3db83c1203e2a1c6d1840f074a10d455a8d1316e63d2a6d1d05515de3fc4849916112a62e342b0855f12ae) (ReplayFast.packedGroup 6 0x1c7c48749ef802a00444f784b0a53338343fc5297a52e1f8c3ef8aa6a52f2abc3f38b26a51b101c122928b251a174a91cc0b524714a5670d8aad0fce2c92949c3032523152c80c528f9d0a2cba946c08725094a2e2b1856501054a263e8845f0c794a1e574859715f14a1625784b3003227ba93ec5090965495615c82c71f5a494e284879ca41b165c571509380ca019c2044245848a483493c801324a649f492a9092a4fb196c33d926ea127494c122920d24f2004c21d91d9074e1fe42ae8d590b9a1824188839705720b1c207849524fa486c84992358d6248d43769032a5072ae41ea8a8aa127486c00d928121261bca0fac1f505394a063ce8509095949f6929920d23b20e9c3fc855d048a35642e6860924f2004c21d8431081e1ac4913927d20761ac4913922b0c124a045998ac3100a0d7c50b5281a44e48ac3048e15100a25b44a78b370f9149f6915927ca4ff25b44a7922c9c4315fc0718fbb2456388493ed21f1842499a929c245241a49e49298012a4f72b5c2cd8af8a4f3066c0c98cb0a4ef0b5455c5275835e01a291bd227241249cc402923712d949ce56c859b15f549c62638e22a4a7494c92ac66524c1494e043920d0aba005c92991d8a41b091400d9255241a196c33d926f002604fc0cd85d11ab2139c255526f86220b0c936c26f03ad49ae21d843d002549a657b859914b9499e8b187c8a2eb165c8ba4f65a3ee45d42cb8b291eca2c42932ca7116162c342b38cf51a8148ae8f9922aa4ab091492a52639c121f8c5565261858e435292fca7d16622a5c1b78a7d163e2d84598525d9666496e92d8b14a45748ac599525b8e4e2cb292ccbd1100a45168a28aeaa4ab006c25784ab0cb619ec032850524aa495e0cd81930ba1495600b80131876050c15f85d30f76075a929c57f2473057c0a14cd395f62c7c6698ad8848b48e41228089002e3dec0a1815f1e41315e17e8c56a4a32a345438a8f1fd22a0a927c7c30d5e07443de5239803648e427084aaa49b1c7455e4db39b662b92925c11b023a059407552498c921a4a923cae50a962bd2922cae30c922b82921ca9b24832a7c91fc59d149148f638e854b15e548e6122861b247148ee54f854b153948e6044801b002e488c2e84ff596662c947fa8b1ca447050c03284aaa43b18942e8424581160c4412292231ef60ecc90e865b0cf61ba436d9206a46f24546798673246148d60f191f3243e48cc4b68804a4672454679922f2461336e4b6891519e648c49178ad715f22c9466d8b1ca45f48249175231961a2bbc5858acd097a3362917c6730e3e2a3c0f28a74a43b186c90e522d9c7a1f22915c7d70fbe2c92914c37b1d01487690e9222a44f2c8c588871f165d3c9e7938b22a44b2c343a48b0aa447186c00d84ab0a1218ca90fce15166547ee31291faa3fb022c044833701d23bec22242458622022c12291fd1ef615741d9921b243e196c33d92218dd6481a90fc61b243d424e1c09092a43f47f490ec55d0036173427084ac83c72c4c4fe8a3d163a29ec54a82fb03c5486e3308ba0a4331a5c56884bd15e5485e7c18afaa42b2cb458c8ff51641484e56b8af92423167452f520f963212f4569520d803612ba905c7df1fe948266ad8b0d0c922c2a903c22d03ad47ce3eb87d9164d09161228311011247cc32d867b23fa3dec2ae84a907660e9c09c87bd03ae01a43508191053a0ba437b51fd8c3647f2900caf915d2166452f4e859d0a2ca28fed1f30cf6196c1228311003612ac90085051a9a17443bc83b30d3e075a8f9d1f31ef60e9c8fe84ed240d47f68f98f7b074e1fe48fe51f38c3647ca903c7f9206548163e287bca3ff0cc419b837f01d147de56f8ae30e362b928bacaef0a3f147c57a42458622022c00d862522ea09143df91f70cb619ec36e86eb0f7a08b42ae81d709560ecc28285d0a3ef18948ba82450f7e0c448fb855d0b9a1ef42709044a3ef18948f9d1ff22eb47cc2709174a3e717441d387f8848b0c448fb865b0cf647cc7bd855d09520ecc1d38139213e1bdc0eb8069048a0a728f9c625003612ac28285090b9a47cc811520385f60d1a884d1091521480633d865b0622006c25585050a12174429a83b309921a8c0eb51ff880e47f66a69032987b1f0c61e51f78c4a006c8fb91fb8b9a47e62ae84aea3ef13b4819ce012065443e548910f151d47d65888b290e4e2cba8f9d1a30c6547c628484aa98c3318439f873d1dd624a28f7c08513363ca28f6c085010609e44a082950ff21c7486651eb827205ac1de51e996a60d1a7dbcfb7121d479e03484e70e21446e80f911a83230b0c22240bb832202ec08151e5963a176457f51e380ca019c20551e183ca0d9c11e4bcb8d6a42045e587c8a0a7158c82951df8842108c5a751dd861a0c4454b83cb155d1d2e10a874b0d25469600991a4a3b71424286863ca1b3192486c51d98aba3dec6ac85d2a3af1e743cb82b505221ba417851d58f62474e7d08710a3a309ac38b51cf8ed620728e6c7bd061a0c3c02051cb8f720cd28e4c6550d4a1abc36f8228a38f07fc36f867ea38b07ec19c4e5b824a396a82ad05515e5470e55391c18e3a2aa28dfc4a70cb219f28dec71d163946ee024824ea373188440a51b795d236866d08adea36b1c7454a51b395ea45b457751b1921e3f844a051a7a346469a8d7d0b90d55)) (q (ReplayFast.packedGroup 6 0x33cc6339198a64b27bc967845910264c92993c9ef08b20b1c992cfa3257d4c8e53b8abf1fc62a42835c7d720d54c862cf8a60a59f4a942ae8fa30b994abe1af87c8a54b27bc22c8245080e495c8248ff7254a4afc29992aea57f1c4438a87b70766174a952c2c71692020a7fbc5cd0ba21edc1d9871693df27bc7fb927908b219d493092a5088d4aee00891eea54b3fdc93c91318c3a3e82680c6e71a013fde22c89ef0cea49841228ff70336387400a8c46a097004498b8f289fef11644f78675048a414c6234f7b832602042b285ce988f4c247fb84aa93df311c122845913de49e42ae904b00224aec7bd504b848a11644f792790aba3e8c2e9814300ca018c82291349f43157495d85ce988f11641638fa1188d27be2039257188e27bc95185cd1c3a14cc8258067226127be20389ef002a174c25887b71fef019c89a4c47858e38d489844598fe20914623867b08b24afc9678675081e1ac47fb84a70aba476497e8141076224f43de881123de1b9c36e86eb263d3fde1228c470cf6116495f92cf081e1ac47fb86e70dba1bac9849049254a4c7c2b180150c364bf298fc94312820074486892916da4c6667a8566a54b412495280152607466c8664ff7848a311c33d8459257e4b3c981925f261e3fda981cb8925fa158c7fb52fd97124b242e652bf81160afc15c928b1ab241242e98083074e04e425292fca4bf004429590498aca4122016c02d12ad3fde4a28ff712a148d6014809a88b31fc496792c508b1342e7d6830f1a15328e2b38aa505fa0f2c4264459a60648d49678c470cf60914223808b2516356465186e70dba1bac92f87b508b2174a92fcc3124bd48f691e9246a5272c9458e8d4114f5116691c845924bd354e1aa8d52a4bf4a5492c923ba476495692a8a86a4770bec0478aa724762a945329019155149565488a7f151e2a1453192931519328e98192cf088e022c6ac8245251648d4623867b081e1ac465187b50b9a174c304923908b2495492f927f0dbe1f1293fd22d2609497e94a894b17a2201492c4ca3a6064b3c22382c3058e022c94a8c47048a103c35893190c12328c95f92e5261620144b6894f0f922f0c6cb5259a53a2cca92ac609252a1ac437486db24be4b2c93f880499470914623923526064c6496784470116356416182c7257e495494582b9058619ec37b837919464c6c0248fad094a020c18780d508b1495698192cf088e022c6ac8245251648d4623867b081e1ac492a931b06a2496298ecad515ee167452e5259a52a496298dc3392472174a95fc675257d4c669678447251619d4710502f954a40bc532525f955e0c0c92f53178c3600540089315a332165c4a853138efe42da988c957005a2512987c61b00294c365e18dc2a5ef4bdc556530ba5d22baa77fceff152d4c26282848509554c165558b31011e2a4a981d235259e311c12292c5086e4b3c33a9305260620442e68d590a4218ca5d7cbaf14d94c1e7d68336a60b4a542a485630aca4a8c4a0890b12a20c0c98286e70dba1bac00e90c12032374a982d1990b2e3ca2981c61d1c4148d691a8440a60338fc3e452ff95562a4c17e839ca5fb0a7403452fb97862aca97ccaad16664bde0478a94a5eb2a7c0478a86a5e72ba4978caf925df165456b52ed95a24bae2ca8af2a5d32b642ca8afaa5cf2f0c1b58ab29a4b18248a28bc3153a2acc6928a6aa4b3182497287c924b2252a972cb3116462b5457b8b1b25c7159c25e8cf519b148d630e9234a5c348fc54d52df95b62b1c96ec59d149d4b6e55e92d98e3a2afa96bd19b128d4b5654f92d38b3e2922968cab515622aec7f48abea59f02246ac9256a56b4a5495a92cb0f9225344a5894f11662f444019237222e4b344c689d114220a2c55652cd85fa0f0c1ce52cb95ce2aac5918af716362a4c17e854b0c92391c2b352b595d62bec2cb8b30a53b2c9c38e8b2ca46f2af42b38abaa46b091491a85630aca4a2c040843ea46b173c2e681931ab238be045843e9c431ef42e785cd017a4b22623c2451c5e157493c92b523b205041d387f92592173462384312595311e717855d256a09148ec81412592173430483a70ff204e41d9839724f2103c24a929d088a017c0c882b90106120c251848900d20a747108f03188e1bcc0fd9234988f076491586b10dda311c90f510f8e92202a623d209100a311c9324e2183b2182435892371c421be40fd910f255a4a82710c6090d621b8c7105237a45648da710ce21040d4a7621d92a525394b2e30d929d802a4a72964cd59090a0212871d0e314fd445e88b8a8ca58f0d6454b52c58aba15fc91c91d8a58748e44d152c1a33e2c5a95fc6af257b120c26352bba47215fa95ccb250e922c7295bcacd15de167452a52b59c5e47640c98f21a4723c82717c7f11c5d4ace103829c838b1b943e081c4a563004400e52ab8aca4a367db89469c5f091494692ab080e495c7174fe19fc2243a717ce2f0c364abe00a84ae9c5f101c5c485cd0ac638bc4a34b6d842e2db2955d28d080e091416382b92516174c1d387f925554ab659b835315814aae93e879d20654aa65e1835f15654a86915921f100a25b44a787c9244d4a36122928d0fe24a82953c71b15514a862039257088e101c95289ef25414a9631285cd2547158c2b28084a543487494fc01500224a7671790cca537) (ReplayFast.packedGroup 6 0x50a9d0c777044a1aba9cfc1fb06614e062cd8ad888834e04220539d8a5a35629cdc295066d4e1620d8a98a3f347e49c253999f463d829cbcaaf16662a5c704939587960e7a5b0c42516c14e4e33282710e254e166809384a3a319948e85385a70a4dac28284af271b4e3c2bf538b826604f49c58068a70b4e349c24bcb842e2f2a5cbcb971e694e46034827701b6020a9c7c5cd270e174a9c6cfa30dea1d64678538b9db202029c4d239066d43ae17d90eaa70b47e49c24f97a3b23e5c9c3c19524714e169b489ef270212ba9c1ca510b3629329c0c61b1ab2187c96185d299372bbc8b48af8938f047c4e38c9b02354dfe2c788faa6f32ab458e8b2526ef1d245aa53718b9a1104203536f9546105455c53699f4612b428685cca6672ab420a8ac2a6572a9c20a8abca653079454a51fd8be232827abc2e70f393876008814293df179c6504811955a2cbc53d8ac306c610447ab44418b9a3e840448d588747104455c42458d62103c122850d08820e8c99980190ac612142418489265227bc408867b0dce1b7437591fd0ef24d5470e8015088a302c1f282f52456186c2ea8535076614dc14e82cb2656354a9accad315ea167452d532ba61e200c67a932aa61f4c3c39f873d162d4cae401896f12721e3458c8ad315ea3454590530f96321d245904d539aa62a5a70ec04b0bae103c35882b9268e38741e083a7203e0fc43de85d524561f2c304862d0206047490987ef12c2256c6798bd124a220146a9526786fa0cca925c61b0a6947f62b193790f7e4dda6a9cb1f15b22cb457d8b2714fa192425e873b05f6354a610c30b26d1117637384ac874709142f593331022129c33d84410ac64ca44f7848909061214122850d26b217b4034926724564a3c22e87c50f7a0ec41d185d5268e4c3a22ec019020617b40348563081e1ac436f804b18424d1c00a84450c3617541d983b1053a47f422e924b26554d1e15f82b9053930862f6840f074e407c2ea80eb245a1824316811718424dc2995d22d26e2252c5e888031fb24cac9a34dc3a656370a933c5ed0ac6006420786b1087610d49bc80150baa0ecc1d383b1053a1ef484f82f7049a203c8ff8535020644540758631022e4ab4947926712a6253c5c6933526de1f6457185a514b14dbe37e92daa6b3204433d84412666158c99489ef09061214122850d0bda01a49ac85630baa0ecc1d3829d0f2a4dba9bec5f120654ca624484850ac61c5c9308b49076617540cd9328a6f71a6c3de53798876189400a53778baa0ec43de537586b22a2a9b9c26d0e2d4dc69958aeaa6df0a746b0879126db14d400a536b8dd212b24f7c19b13dd4da61888206a6cf1ee433292bea6cb1c5c38984ed0e7237e48d24f8f86163e3a9b1d26104da1c4c38b84ed0f014d867f285f69c3b0ebc1d1829c8883091440886750882498499983f31c3a066c00a52f5a5ea2bea9afc5bb0e2214cc3c0535d8bce32929adcaab1a422a4a9a9c011140e16644a84c0d862a34c46068010a69f19d43e18de90dbe2dfc3b592bd21361aba1f9c56307e54cee1b18b609fef1ef4705830f01010fce00c84ef07e51106408867b048a14347fb819b2666129c9a9933b0dce1bac30d85ed002a01a415f82b9053a4d3c7d68440a6af29f454b8f8b14c14cee9a988112666129c7fb82450a1a4d5c2f5819b0bae103c358935b0dee4cec220844706f23eb415c862d08e94d6e0cd93598c3618ac6b08014a6af4d4c4089333094e09147fb867b0a1a1b6c36f93570bd64d329abc19b0882111c7d682bf05720a749aac5ed00d14d4e30e8ff6a6a34cb4982859725ea4512825c08320953fde12293330032158c7fb534fa65a4c2c97a85951536023c541533995c64ce4575533ba5ca4cec9a092f31a4244229a6d25926824bd4047934b950a4d262ca8a82a68f1cf4572534595ce2bdc9a1c59515a94d0654e933f9536165454f533d8b2a2be299dc95b17a24c2c7ec8bc32673159c5705333848a179c99951c1954e470455651a78112469a99bcbd31d2149469288a90a66b2c9456b8af9163a3fa45954d1781ea345a999cca504894cc622f863aa65f075c041532d953a2bac0478a84a65716942cb8a50a4d349a457353298a660052993d0e115594c9600992a4a59f0f2c1e28a80a57f02fc04052a5a19a00447db4f57955a2c745978f5714f549e65518c13157135861638d60902309142f38810a34f022c2234ff7890a0fca680c50d095927be04481931ab21752408c24509b71434259445995d22be42cb8b2e87e717540b1819302850916122845913de0fcc33a867b24c23404253855d24f212a44088ff724be021449e92bb0dce1b742a387810e2609b403484db0afd3fde408855d24c22e247a68cb1010a09b41d383b10e260a7463187910d361e02408c55d1fee204c4088713075e1ef27fbc55d1e9a32c413683b10e26203c6314d019fee066c4f7845907e619d4930925f234e091498492bf0a66005449e8d012575469e1f9867513de11647fb881310224afc38985c5075e318a7fbc9ef08b20fcc33a867b20a63fdc2738f8c9f1f407c19b43f393de4a942ae91a70ff20fc41f983a71f1e01a28d3d325254a27bc967932708b20914358927924be18242ae840f1f464afc2e987390a66469c1d98015219a1f5c38b893d0c7e1974860880b12da))))) (q (q (q (ReplayFast.packedGroup 6 0x1e74236873906a24eda98dc013005b0044016527f900a49fc99552e59a4a321a93fc7490e9d3886825802b1c4136ce98d83510f92252c5e88e130c1217446d993889c434b145e14db38f6a0c347104bc3a51e2f0c6d98fd8a3bb4c3c69351cd9552023c5485157954e023c547504b805602246ac904b0aba3d82643caab190e4b92669cb8d19a5412e0448d5923ba12aa77ac7b31ec1321e20a8ac08e9f2a9420a8aba87232aac21292e484ef49cc59841d19dea2baa015d01d096219ec33a824500561b6c37481d10aba12a40df83910e9e09dc3af91570026430489991a51ba62d844a2474f872212c433a81d1203a00ac374874e84ef1c4c9c9827719624f0c0e1829505da311e31784708e9f15740df874f272615fc9c8801112174aec49e427784ee31141338e1c8e9f1ce43af91572176004c89991a51ba63ca449e884f06ea4cda1c8c4b103a212a4015861f19624e2c0c4878f0c710746258802b0cea4c242558c470e221c5c284875d1e4209c2015d01d096219ec33a93b903a21b7c6f4904b095200ac1c886b10dbe37a42a393d50aba1ed43a7927f260a252c71e8bd116ba242c9eb90b692171dbc34e9133190e46923a7c7b51a16382c3a791cd274e242c4a2890d0e720d8c9cbca1716a90e463588de90a8e4f542ae85690b521ef434d8713272609641c890eb24fe4be4982894d129638f45fd8c2f11662f449e993e1196218249cb8c01278a44ca9cbd0eb14822abc54b9397079634840a793eca7c309dc03493f51c390e466858390a3df47bc49e402b8d6212c433a867b203a4ee40e886df1bd2412c254854727aa37a42a3802aa7ab15749ea927f25f24c144a58e0917a218cc30493e2a7ab4f84684504ba61212ac82591dd8a123c8630f8f190ba1074680e93b9096219ec33a82450d621bdc9e684a90aba07449fc8f2119621f143de93ef0aba1f143de8609037e4f5418a939300261ce415d93f500d206bc9f2846b018203841a8931d05f24edc9f891dd16654f567058391927a020c8f741d1a7f215749ce87c50f7a4f849f7855d062a4f540e981d127260aec14e839100d203848c153f98aba4f7a0dfc4ed037d4fd613393f385be0a725b0c30306c62d829f4c271265d4f8e7098a4127c53b967728abea75f4ebc91c53e5a78e17240b8806904ce0b7414e53b9a03a12c433a86b127ca4fa436f8de927e615742548fad0a8e49fc982894b17a24fd46588609277215fa9fbc29908154fd66f4816108160a54389876f005638729f9c4ab2096142401553e9a7ca407425886750d624f3425493e8a77343ac1e080c102d6102c14a87130e724fc49dc92c6a7e34edc27d8a96a7d33eb42ae93df0f8a1ef49f493ef816e15fa9f6ce090fde1404796872f051a32a454853e9a7d232c4304855d273a15a41e085a9062a4e4c39c93ed136a28e45558b2f16622ca43ee8801084a32bc4b588b30e5e4bfc28083c6a7db43ac1e0857f018244541ac84faa7d73d3c79653cda61212ac62387110e2e4f1c0328017279a02243c053e982c234c29f2c4b10cea1ac4849840527ca37a4255855d27c24fa29f1ce091c2626f455793e316594f863da830d061e3fdc9f053e98aba1ef434d8713052a4f9e03480e523054f962029093203a12c433a86b1095615749f287b5061a0c3c7fb808527c14f962ae9204a7c720ec56253e181064f529efd39d0c3e4ebc2e753bf9216023c49d539d89da186c2e6532f8e2642e499787808057187c01553958b9e174c3128d58a4d30e6c0bf812e872301241c8824ea26320749ce85d0a03b44c480e855d0aca4e52836c2d520da25526e1cdc324d14e8e1cf839d0556097a9cac4ab2612019428493a2a3271f749ca501da262189c2e7901d0a0a4efc0c4808923254efe3138089048a20643d9901d0b9e14146ac875b271544c689893bea7bb004409b93ab00d14f6e1ea8a98a7b31d6c40d53d7a72215fa9eacf29002644cc86690bb003a2304482883aa7a72f044c453d1897a44aa9e7ca9f156a10445d753bf8c3a4efc2b29223261217429dfc61d2612173293bc7bb1c4a4a2a699c16b1a6509de0318137010609da8fecaab14f22c6c5948f1f1581412e9848c47278e004a7cbc62520953d966ac939d0c4a206a0f4d1a103d132862088abe896332848fe8f970aca157493e8407096201949d18f64a3f349dc5384f659f2e1574258806700ca101c2b287b7194247f47b287110e2e4f3489a4f659f2e15748fc8f64a74f42dc71189e689f713ec3e453a59f464e3a7cbd1f91f2e1bba9b8c41115653e5e9d38ca123fa4dc47cb84aea54f4a9c5534ca1a74a4efc3db855d0aca3284258927d080e019403387110e2e44d49e693a38c3e4e8a9e6c14304e214cc2e853cb86b24f26543859f148d4e469e384e727261c4c1339390a78f1c441608716a78b19743b793930e26099c9e1d3910afd4f065aa8aa2a77f4e948fc93a70ddd4ef64b58c00a777300455253b9a4c620029dbd2631a4d4ece13393b301054ed63b98e34a76708840eb53b195220d6418f41ef83de075a9d7c0870f024e2a9d6c0870f014eae3b982670e254ea609e80809f6f004c7db53a79bd219749d38fa3095a4da4388913d00ca1dbc0ca8e1ca39f1f0c8e753a78cba37a465084b1080e019c38b8f6104e244d29d2d1f920654e8e2e886350312) (q (ReplayFast.packedGroup 6 0x4fb6185801304de0edc1f18e88a7cb0c2c33a867b09521ef43e59024a4530c2c1f19228a7b7106c55c871f157947b639c8d26930712a47c7432b851215742bf80dd01ca40ec91d8c4f048a47b419593e51f4612b49b48f610a12260c30d93db00260b9c74453e5848a48ec1448c4f065615742bf91ed01ba3e8c37c93691ec2186c988830b0cc207c4111926c865715742bf91ed01ba40ec9f28fa30dea01249b48f610c364c4418581f1002609bc11082e5076e0cac12753e58dde47b606e80e50aba0c2c358867b0952409480f806906a20edc68e826d04d204fc4a2894712824bf43ec86090c3a250c8f68d27003a1d2436d89288513329414453e3802608849364289851212ba898c13f0c4e44c29edc30b0cc2004c113826f05920efc34d85c70f794aee009926d1c4a0adc3ce50f195e229b455a90f115e548765708a6b156643c45714ef9827e187c2e8440795c2165c5784289a47609142039049061619d433d8ef90dce1b743758f8d00ca019c284828923b9447e1d6826f2262487488f428985ea4124627830b201e4f3495d85d3075a1ac492c8289041a075c4a4841b263d4aee264900f0ef2492c17a830b0c66187c2e383bf05120834936928b04f10a263589259261e3e0c82c8d3722861c74144505992da33cc99a8cd121893e0e55e8ad1162e29d457984bd06b63e0a77cc67b0cea48ec12284072092313c18590591d8a12ac03285091df63be479052778cf619d495e92769e4319ec76286df0cea48ec82486b10c663c84304861b257a4f6c93b87bd0d4249b449e8083257549b69368012a7c3250c93691a4a4ef1ecc9d3927726254f6e38893c70e72374c86690bb1e524f6c8d253038fae349a77ccef9213d447e31380129df31f0c824861d1df217448e7911f027e004c9815059a4760c2c1228407209212ac82c85090cea18cc30d861f2622004c13783bf0b8e48129efcacf0b362bc29edc7d706ea349a82cc4ab0a124f5a77dc30b07c63bec82c53d78c3a18ca9eac75b23cd4f366a68085277d362e923923d1b154efe38893c70f011ab67ec8b22880f0c2c2828407203e19ec1db8d1d1f1e0504356826d04d24b229d7cfa3271948ee91d802b27a94e4658e8b13165629ec561873f1a59074e3da87cb03a60a6c1995291a5222cca962c083264948ee257802b805633140158ca50fe1334e9078af48057334c2f3802aa447023c5488a8d14c6291c10b873f06c2109467c8b549f07106c49041d38f6a1f2c19a402b99a612a401586eb0dba1b9c33d8675244648ec0e98f830aba11027c1c55d0afe15740df93af19621824060854727be18f40d781b100d2039c008939127ea1ce41e092f921d6382497a8f83100225b44508b61011e0c7c1aa8a6496c34ddc54141d3a476334c254802b0dd61b74373867b0cea488c35881d3258a2d8459952c5a522470c04792cf15222a34531895f15010c562ae938f23b23564044923883a7157487581bf080a15fc9d78cb10c124b1405b831503a61c4c3c082bb053a01a407093bf163a29ec5998ac3042e0d6c9318cfaa77f382497a92911c2625b445592e1011e2a345318d7515014b162ae81bf0afe151c2ae81bf27be18f40b281b301ae4fa49df8942a477334c254802b0cf648ec1be8fad06621ed4618523b99a6157401586dd0dce19d4911923b1a3e15747b092c49a3f4f1c0df8d1ea47700ac3738cd3095248ec6ac808925894a465578b1f165a29f478f8ac4a477157427685470afe40ec0728e8899a700ac36e86e70cf619d49118f8d194a4f346695093963a2cac53d8b2515f24a445744d318a9645f2669d29500ca4c2465286eb0dba1b9c33d86b12126334c9848d310cf60df419a938f0f6630c2849c065252a1bac36e86e70d62424c9eb8cd3a476334a9ebcd3123ba0cdc2b2938ea71b15749c653d58aba3e8c256850d27194f4e5858a73157626ec5464f799ef22c629e2ca8326f32a1c9bbc59d148d4cde3b98012a637104455d52b595622ad4949c59d1495488e122900f0055477619b8331070603a2698c7bb0ba63d84698500f8f7e403a8bfd1dd228943ce6688b229a17342c983830d1289412e8798c12a05f38243f74c73982631cc427501d86f6370a7fed17f1ff90e461c88a9c9ffb1f241ba82369aeb085c6ba4e21a59e4f6c53f4d77a52a349499a402ba6ba00aa692c7ef1aee1c745548c13157d33d695792fa80571fc40154ca39536166c54f44b18fc63dd477288008723165c54f402ba03a12c4358802b1c421b6c3748d250aba0e425b0d29319ea4de21c8c277072209dc6fe903b245a254c4a5894f171a2f44817929316c22c5c546842519452d869bb8b609b6703d47354b61954e2d8453a4d258d6200ac94a84b11c421b6c374901d19a63ff425585092612412c1228db323c64cdc94a8cd31ffa48b44a98b8d205e38f469284250ba2048495a4ffd95562c8c53c8b1b15ce2bdc1818d410c92152c7844db38d62407401592950962388436d86e919a612ac284904b048a36cc31986090c364c6c173879d0e724edc1a88ffd1c5536ce2559309252a19ec33a86b1212634946d985d10aca488a669caaf164e2c7c53e81d10606085c3248cd310ad321e6438b30a7871e5423953838c1218da6fed3831bfe37f29dcc15508ad4cde31986090c364c2c1c8931b05ce) (ReplayFast.packedGroup 6 0xea45cbc08320e5267e3fc8f970c3a18249df85c907721ed41899121128a00744a1894706b23182485c67b0cea07bc37786a324760a2412286b1133e1fe44858b971f2f0c4413a8da903ad2e5e30e8609172e17241dc83bb062609cc04091ee972f41247b0871122aa251449d8943128e1ce47cb499f8cea07bc37786a324760a2412286b10c3a249c28285c926120cac8b58609133e0c4c1d489451286251c71e87130fae47b24cfc9270b920efc136806902d615fa493c5d3075a1c5a485c69b0ded0cae188832a8de3066405f42f78c4e0c4c0a0866b24bd07be377869b0d4648ec1228b890b9a173c44092770a0a13b409f826d03de0bdc9b586f1076e0c4496246f184da04fc5c48b9b05361bc4997866525191bc609f901526490bde0f782890dde48ec351888104da173c09f85cd09da1a6c12284950d621bc417b83b718aa30843c8829c85ef2e245cd83e505360bdc3328e1f1c4a004a17bc9451276243c494890d260207945cb41ef8dde48ec351888104da2e2412286750cf60bdc0f783b706224c420f7c5cd09da173c09f888104da1c4c85c8b8917364ecc0f7890a85ef48ec37786a3110209b433a87130cf61734276869b048a249c1db829d0f220aec3c0901105ed249e377923b0d46173427685cf027e220413686750e2642e433d828924ee09f45c4869b0d622e6c1f2909f129225144a39301129a252c5fd8bd11252020c4828031051224ec33a87130e72199c37d86f70f0a1d6c4a19365083a1f5c7ff8801030e140439a8927109623944ab46efa4763fac351923b272a3af47b0899f062209143778c93876e09bc30d80128ddf1bbc994936b0a12019c64991fb051248ec35193951d7a174c09c8609048a1ac420682ef244e487c91593e18f3a1ce4693835108e606c46fe539599261a8c9b4537b963a48bc585534fa61e20028fdc99f19261a8c91d8245272a04fc37793291f4647ec009876904de088417282c8a653324c34d86f4a40b1da47ab46ef99261a6c3774c938d3619d433d899f19261ba4994923b0d4648127e7cfcf15e54ca691d86a30c3a0c442e692bf1ab209a40459206992748ec351899f0d36324c33a92058622481295fc5cd0b9e141409c8068a4db106c55e4ec19c7e349a649d23b0d4619d44cf83110cf61a6c1448245272a04fc64985cd0c4a49b400982210ded324e9ca813906221ac4282806904d20edc1e083f107ca4c249478b370f9225344a98c2f171a494417d8ec0933f1a6c351923b05121ac497e86091d7a41244a2893b125225041ac861d12861d243ef8d268d3748ec122899f1bd2262c34d831104ea004c09f83be8d371a6c6498bbf095d49de351923b16b62202649c99f19261a6c91d865d0d460a243588fa326d241243888609128a24ec4a189470e720d6498151b186261ef27cbc7d706de349a649c245130d1a6e4cf865d0d4648ec64983111c3e1a6c6314c938fe21a8c4cf923b131619749a786df0db637a414482450d62324c3048f970a0a17248d887b507720efc14a806907ce05ac8358199257d41ae304925f141e46948668dd320d642ea8d8cc630626251400e8943128e38f4630cc6126053e5e8248711128a250c4a387391c7a4c0a649d23b17124c424cfc6a3133e48ec7cb93691f463d8435882890dc6412464984ad00ce082c188861b044d3f861aa804301ea30b2649c495128a24ec4878941121a190c0f2836f0ce62e1c6494f97933e1a8c91d82451f2e476409f814123621be47f09368a2bf14bc29986ae9fc3088c33083110c36004c113826f04924dec1644f97933e12ba790c311044f198493682270025267e351923b051219d433d86db0dbe267c8ec84a9027e050409c80691f2e3c843de86a1213e2d6c7f0509f84d2075a7f0cf21010a4bf43048fe09f2f050484f83ab06221fe496b499f8dbe48ec35186750db619ec144930920923d842e68f970fe2457a497c92f133e25428afcf210c12186c7f04f218f6a0c447904fe1a4561ac43de86a124da4f844a2801d128238f439e8d269f2f427c1888f968d471574257855d0aca48ec98486a31a9a269a351c7f10f6e1a8c2ae867b1f1a14248af84c926121b9c91d8289048a1ac493b900f1fc14c4e5968a7d05f640627f0c7790f763be4925801304de3f841df52d987aa4b6293bc5650a9224ec49e894722e6255c00e8941097a1f64932c2fb21b1457e36e84aea263090c164511fa65229ea351c55d0d4612ba790c083010a02049894da588362aea351c5650aba269c6d286a30aba12ac28493090db619ec2b287bb247609146a6911f1df23c8493b861b0c6a370e0d88dc2a23f1eec3d987b72262447c6d4915f24d91a8e2ae8565134e48ec3fc855d0956142498486db0cf615943dd87b7048a353488f8ef924ee186c2e883ad03ae1a8c34f924aa23f1eec3d987b7223e0efc0eb85c70d3e20726d2c67b0aca15746d289a792a2269c49e4da5a47615749848ef9095614243dd87b71b4a18cc30d92ba9fc3171c3194da58aba4c2491d8ef90956142437b8da50c3618ca6d2c7bb0f6e4f8a195c275077d0a2691d824506160a24195850d0af6453480f8da51f1d3a2655c841b24c9313e7f08eea86570a2419589a301ba0394122855d207648ec9f28c4f1f4612b49b48f6100ce142430d93ed251a1bb410282f51d11))) (q (q (ReplayFast.packedGroup 6 0x1ac436d86e90c360054610929525ca4c2a649d27f10013086173847097cf2a140f28a6a840f3fac1034b9b8f864e82103c61d040d092e1ea8bd8840f039c2428489044e158c2e981391ec2081c12586af2065285e80f83b6938330841db46afa456182400c86b10cf6129c36f84a500d21abc185901f06623bec1a89259251e285c48546afa4b24a3c9158609245a252c5e8890b0d5e0f94351490b900a249c67191428d5f006c98b46a384ca4fca125c20701ce121424482272066039c2428489044e081c3bc85630ba604e47b08245094a1bdc30d8069002a0b74351824a8d43106c56043ab959a166c577424b84ca44c414e424383ca29e2103c0e7090a122411385630ba604e47b08609048a1ac448582430dc6081c185824b07c6487c1d58a791582106c1ad92a08757487c1d583ad86be0d8c53343aba4564a843e4894b17a24f6c63d8ac2849712241db83ab056a092a1d5c01b138209e2103c2430dc6039c24285630ba63d842448227121604e412282070c3600543b283ab00ce14247ab840c8757090c0738563090a3d842e981390912089c48586e3048a081c30d80150eca0eb41d5806905320b2435087bc840f006c103848909062e6c034850917ce1d943ce82b5056e0edc3da86ae97cf006c00a827904520edc3da915e973712244e082e104960a724e0c015133e0a441db87b52136457a121c0e7090a158c2e98f610912089c485813904860c2c12286f50c360054172824b076e407c91384a323223f642d08adf0e3e2ba24cfc5250a661e72121c0e7090a158c2e98f611216182430d801501ce121424482272456158c2e98139048a1ac437a82e50486092c1db9227243e267c9f0850922f5267e90f922724562cdc3e492a11a4e252c6d2874917a2249e63d8abc84970994160925300d1090e37a82e524561ac41d583b5243e090c14e80690a121e7439c92271a4e4f8459b42438d62090c12582c908da1ce49138b371a4d242e09c85630cf61b6c25280690c36005413282e1053a1a8e1d5845d8f8a21d21f8c59715d50bde760880116462b5458d8af712da19246798c66844f158c7b081bf03df4f1c00a40e783de1a8c91d822705ee039c2e685cf25fa4afc5cd85051ab20eb490d83f10536117404590330cea4882073c7f101cd1a6e4e0880081cf48ec17b86a3044e3af42e983ab1ec207bc34d80e70f7e18940098875041640ca43ac6750f79082e3df8d6a81cf48ec35181ef05ee089c75e85d30756091434d83ad01ce40cc91586090d6219d433d86dd0dd61ef40eb92070f96083415b92150512082c8bd8473095206c496f86f18e3a1bbe579859914b10a269158ff4841748ac90a9259261e21d482c8f8281cf089c91d82890d4607bc17b869b1d7a174c1d581391ec2412437386ed08ba12bc0338509081a082c30d92bb0f62394c073857e8d373af4824869a85ef089c0f786a324760a2412287f905ee4bf495f831122b10bde75e90491ec20bdc312869b06224374009469b9282251c81886e725350bde75e8f6105ee1a6c1888c928d373af482492d685ef18241cb84950d621b9c37686e1095e078c2bf80c105ee29cc5468b0b26f6079448c82fb06aa2f9a17bc2f7075343b454542f7a456487c91982f712da367453a42f7a41248cc4b68801244a1d240f28ad115e612f45d9422783de1a8c91d82450d360bdc5c485cd0b9e220493b8b9b027e0eb414d8e510a0a1174276923b0752199411393e88753141422e84ed01061bc4389867525190bde3f8824524763e5c17b869b03de403c122923b1f2e0ea480a8fa30753091491d8f9703de1a8c14486750dba06fc4939309075214142e483bf18c645ec1368f6b02d6305217bc69b03de1a8c91d86e71f4612bc2e983ad0e2a1d6c66282f68d3707bc351923b048a318434d87f90dde2e242e68881010602141368c55201e1bc63c086dd1f451bbe12281ef201e1a6c122923b18c21bbc80a85c91b351bbe34d8245247631840f786a3051219d436e86eb037e347c98485050b920ee41dd831304da09cc040806905e641ac69989a28d37091491d8c6103de1fe417b87bf0eb6205a17bc1ef0dce48ec7d19049121e1bb448686e112521254144893b03ca3cd448c888d12222f444a386a326d2182435889430fae200439c821706aa08ec165928083df1bbc34d86a324760a2412286b103de242c7cb899f20220bdc69a90491ec2020c04287f126490bde493850522d63e5c37882f725194056824928ca023242c4cf824524761bbc0f78f97202241243fd928ca0231bbc485899f048a48ec0f78f970b921fe46cdc3b906264a324cfc24524761bbc0f78f970c121a8c14486b11b36267c9b585052092174c4a2893b075a0d6438a87390eb6250c3f88d270fae251a7cbcd4d0b920caa69ac7b90b9234d26cdc1ef0c121bbc351923b051209143588c61133e4dac03280670a0a14248248f610ff2251449d8083128e02141ac87c912962f446cd87b9076e1c2c7cb861d12853e5e3eb8c7b12920bbc3ce4d9ba7aa479c8d2873920b531861888d9a933f1a6c37a890b83de1bbc34d86a3051248ec12286b10cea19ec0df890b0dd2267c493850522d61874378c9270b920cac0df860907520efc136827300d205ac63086f124bd31864a2893b125200744a1894706b21cfc98143a98626) (ReplayFast.packedGroup 6 0x2d2450fc78f0c751a8e2ea81630286021c28680690bae09ec35182ed0d5b0a747d68c928d471164643820787223ff497d405d848a081c807805c8b831eec2e08f3280bb01742f580e680bb287c33d867521da0b74073850d0bae0914358930909561bdc00c85630baa058c034937300ba407c18591fe80bb01748bd82e91b85017688a928f25ce4a3c22c92fb0f920f544a68bfb00ba1ab2103ca1f0cf619d487682dd01ce143412282070dd63e3498480190ac6120c2ea8163027e01a49b98c3f0bd6058c00c80eb0ef201a402580bb16c61a8c00a85350c62045c6ecd35924021c745688d7795e616545714c3fa03e0c2c8ee4b63a4561de400d822b0032175c0758b630a6a005413282c905960a641db82f9212648ac8848d7712c22594679883320e60d4c1ea92590836113a5b1c04b0bae18c408b9201245635dc4b0895b19e62f44839925908bb4c3c61f420781ce17ac87682dd01ce1434122820700d204e40b78edf07721eec18883130baa4b2427784ed04e6020479480132629081e87680e70a1a287c33a82dd0bae0914358930909561bdc9b985630ef2081c915845d027e37649478459222a4bec6bb836b16c5376624180630a1a45ec80a82e9002a14d431884709aef1fbc88492d921e5287e87682dd01ce143412286e70dd2287c2558819003601646bb822b02c604fc00a80690ed20b846ec4a1fa1da0b74073850d261212ac2b185d502c601a422e8fe5143d1176185845ca243085c53550f3964e2a3c7ff8abc943f43b433a930901ce143416e84ab0ac617540b1806926e61ba433d82450d62116489090f30e72455450f8b1b0b2e2b8250fca1f171a254c980934315cd45567ed8af6943f455468a8a1f15a945569068b22a263492434b84bd15a143ce91580e70a1a0b742b185d502c601a409f84830bae0914358913122aa005413282c9053a08341e087ef12c233cc4a79301163643cc59851558a86492a898c79505c24db2890c50d00d20bb48bd8dc39b8611c250bcf8f06160a4c50b4f8394e62c7c6d28ee69c2f19046334d778ece206a103c5d5040e3ccc18992c89a670bb48bd829c9a0f1b742594cef8dce12ca66dc2950e2d27be53b8b19042e4852252d17b07750b7616e8245201e039c2f584a48d5f45b457a44a58d5e129407385bb13de122486e93c720651abe16e86eb0dba19d425280e70b76182428685d7048a179c2f6861b0c3e18b42558069277e005400d930b24561de49a7896d12d633cc5fd86af1aee0b7c238822b052a0b22357c6eb202a3e0a252c0e705ba1b9c28685e709650bde54d8a69159e35d455842dd81ce17ac8768cdb05ee0b748fb917523e90b7635880e70bae187487682f708b214342f680690c5a129486e8cdb0c12091494786af07220b7436f934d1ffa4bec16f8fad08e10b76358839126161bdc9878e1720960b741a8847325f51abe07382f719b643b4252928f0c3a48ac28685ed00d2437430f85bd0c1209143588265077640541f586af166e45fa649c7c51a0d0bde87680e70a1a12cc25290dd01ce18ac28685ed00d20b843ce87650582336c30e922b0c5a43b430485d7048a1ac433d829d05ee34cc22c8c9312b633ba17bc0e70a1a17b403484a521ba0b84315879d058219ec14e86e90eca1ce466d861d24561824358901507d60bdc13b50ed8bce039a70bc3910fc6349a66dc4a501ce16ec24493c721b912969ae80e6840f0c4413483be81cf039c2b184850fe217341038cdb01ce121424482272066437424285630032129404585470ba6385c0ae863ca1bb186c30f8014a11f0c2c3de5073a5a22af2835d18d15994176572905b95ea166452d505986160f8c1be9058840f039c2b184851ec2186c00a8489044e091410385d30272336c82d905d20d61bac819506b8ac612147b0861b002a403c2e981390c1240cc7c1d22b00361ac436e84a50ef24c2c115806912164c3c132896d059233cc14c9335076e0c2c991871d162e29d410b8f82a0bb129c819505ba02a40ca82cc3b7056a11b2818caf31fea2b8a80ac67b094a1a8e8bd86a300d1336e3f880e7040e336c30f86e7090a158c80a92850ba54056242938ca0233e5c7fac5950b3229327cbcac91eaf168c5284ec1959a2b7c2d18a549b3729b46a08af099b7039c30f861b002a081c24285630ba604e4122900f09124f1c37086e70dda182400d84950d62366c3178ec10966019c1028cdb1df7487c744921d21e216548c74cdba456482417382f50f3a4c2c39c8cdb10013b061cb922b00321254251857f00d20b84132879d0e723b040d9903b03c6487c919905c9d8345ec8478e0d8f6a0eda6cdc4850ac6174c09c861f0c3600543738d9b24fa18f2493c8010e92249a6cdc6e10dda006c251863d00d208ac3ca878f1bb1081e07384850ac6081c2e64ce39f5a338c19b833102660dec0744d35985e0c72671ce0d2711081e07384850ac600641038ce30ba63d8494c4c9397a2324c9854d338c36187c00a82e70c1234cc2398fad06a24c2c69a93b71fb21d249ef4d35955610949654b738f862dca671c61d19c50e8e1d18aa299c7091407382070ac6121424482270ba6006470b8ce300ca11042594d338c3611c4173801499c7006424285630ba6385c0ae806519c6186c8d44ce3894e006424285630ba6385c0ae8f611c1a)) (q (ReplayFast.packedGroup 6 0x44942e646778f7219dc19853d58cae4f529eed39327ba020aa20c1f901010a4e8a68ec705261c4aa1fc7711bdd50f63b8903288131c4c14a8408a87726945148b0f154620ec55c5279a4f21fbc8708727078a2afaa1cd247284950de174846aa717139c9c54fb7802a00447db54359aea2c6aa19c769086e206aa18c4bd285f35d45c7912aa85b10f498a80809c3b1c4c1368f4c82bb06240ae8e1ca473062491c542b8a0e1752a14cbaf06c629b2a13c75b284d481e3ee9206993b32c464e81932471509e32b926127ab1c4c69f86829e930f143ee88b31e911f9e3f393d4a84b0c0c47d54238b362b324efc94b16ba254c5c6894d06c6085c18189dea843103c40d541f86de273aa0ec0f919cd506e0098015121d4e262f3938886871a541a18876a8332b1c5648a830a964f52a0bc08901161d9c21f881a8ae715cc339541594e235d455c54138c3a17b4a08c1af0c71503e1c28472a81b4ca4041540b8aba173c91c8582a81309b4a0342278cc613bc1134d438f6e05046a1904ca80f1c4c3dc83be92eb158c4ba540582ee068aa01c96d11561dea465c8cb0acd50067ae91d8a7ff295c2cf8af0a7fb09b482653fb857a073c1174e678fc6395c73353f98282021272bc7e31cad4fd638d8aa68beb45ac2fa87f0a7e713bc04153f189ce45aa897d12f0fe14c5e98b928ca7df0d6466153ed84ea075a8cbcb19232e2c2a102c16502ce0cca0e6c205039a07249a6509f8622427a9f4c31107793b3e0cd8ecea7cb0bec3ef864103ca0d546a093e39d6624729f0c2bf07714f5617e8876a76f0b9c3af90f899c3173467085d0a76713842874e358ebe38d29d0d17b086211c2759c913185e3acc47d53958b9a3e8c7cf53899f4a17326cec7df1b394dee0aa82a4a6db00ac643536ba2f64b12964c54525910abe84082af10054d961f581fb06160cc29b0c08509e5370e3328dc326bb004c3af9392a6ab0e149a8c1b108e9428606a90a0a69f139c6a65105881e0efa80ec313203a4414008534da236139c38b53438cc613bc6e18ffd040d446e185911b00d14cbe3db85bf26e54afe2a292be9f3f15747cf53298cca387a98bcd4d18c2139c8bd531586264072988c7d712c20a2c1f7c41d07dd4c0e450828a89871d4426186909e9b45347a641f584d607d297dc30b203e4b12973c093012a1152940d2810ce5374e0088dd2a5cb314c7308804a5b345ec968c27318a94b2e2cb8a20a58b0ee41db813925894b2607392be92eb198c4ba4215842a1d4c84052c584da01a295fc4e70bd2143a83dc955106625345fd83d920f61fba95dc039006e1a5282bc2d320ad41be1ee906ea12f0a4c84b43efa0e20fba950c189253305740d9528f9fca18ca751c7511d454a1667e8a70a50315cc192527f954a1d24553527789ce44d20bec303259a33240be80ab16a5497e5aa8aa8a4a7022430f8d5ca42b17842ef883e9a0f341c56a802b242a2bda8aac65722a9186651089e10c3148ee2cb8a9ca45b192c3484b3b8aba2cea910c1f30d054836617920ca43b0d6454152158b2a321c573520d968a2ed27a8c8b512da0e6c7a88802a40f0f2c17e839a9e5f19347974f99842a3e620d0c1a116e147fe2ae85e72075341e0158d06a3f729d453487491a2a29b28fbc3cb195d47be8f691370fae2c74561873f227547b6402880122861cfc6d251e7a61e200a350c6a1166147262799048a3230bec54193d114c52e663128b98a31f1674503518d95ae12f457c517f8ece1e728bad3610fe145b610b8d4105f62e3c800504d862641328acc56322ab13bc24987110a624efa88acd4d04ea075c2768713058a1e02876c5630b9e173409c84e300d1424e8a1871d24d940760a08b891e663f926d4c3e51b52427a0b1c96902c6080a794c0111e5100b60098015005940563dd83be9ffb1d7c8034fe58bd24d526e1c4ed0eba1c42610c4311841341e9868c878aba321a67ac2011f1d338e425889705b5324e2ae80e7190f179c2be4c1189d200525fecd1d077a0afc13c4bc386aa0bec10b8c108d5b070c03444db946227c44d6828b16490b7614d840c82c70a6c1dd40e78056058c073850d0bce341a122c6dd2065058e122802b05ba058c3e18818840f158c00a813f0ba9058e07385eb21da136c07385e700561b6c36f867b0cea0b74073850d0bae091435893090956006400d8563090617540b180691786050c0448087031211643568b67052a0a44103846b203a4d42103c20726891ab63bf934d251e1ab48e487b519c52f0e0349373178500ae876802b09b7136c07346a38ed2206a02ecac107aa2a4a015c0e70a1a0b74876805d0056158c24286a319de00642ea8163028602240c491408d47039c2f586a28efb10947b946a380ba00ac2428563003243b416e80e70a1a175c12285d502c6050c0348089010e06243518c870efa2d9c14a829108e21ac422c934525f60e446098bfd19e91df63be881a990f0174015848505ba1a8c2b185d50032039c0b181430312091450f881a96c729b45788af3042e4922356c20708b11a8e02e802b090a158c16e85d50032039c0b18143010e0224286806921da006c33d86750bae1a8c37b93bf04f609dc9478459261e0e4463992fb05d21ab2351c05d005612142b182dd0baa0064073816302860624876801b0cf619d435886e90d46) (ReplayFast.packedGroup 6 0x528e7fa8af08ae719047fa8ac9150e15cc53653038b32295a6adc2050f99092e6068b7906a2356c5528aa3153219047a88383071629fc8758a6504962a6a7a8ca9f1aff16645244d5b981a2de41a88d7f16162aec57884110606152c6ad8b8514ae0e0c1c59303163e31f48cf4d5b878a1f7445488ab11f618fc6ad8c7d1ea22c7a6bfcc0d16f20d446bf89a513d228a455c8aef08223d5c1c1838b151629c45668d75097a22aca17828b241231f458a4f5795de166452a4d7f981a2de43208d7f156a0f147cb8383071650645644d7f8c821f745bc854b1fea0e0c1c590eb11f622a42ca82f696f32b8456f8d7f06fa0e1c1c490eb158e2de47f08ada9aff2a746bf8adf153a0e0c1c58f571b4231f45754d7f8b52528a5a9c641115222b445588fb171a25b42aa8557098631046bf8b52a94b0d4c1ab8a4aa9471f744cc8a1d15be2acc527937115b60f14181835d170a22a45fd88b30e62304c1e3c3cd078e0e72a31c727248d504e2cc8a4aa69308146a852ef919e0a2a94ac28b1156332292ac36901963e4e7c9828a9f9b152c7ba8e5712d53e8614d80689ce302d40af80e89a2f2a7456f8adb0c82518a606c2050fa922e628587a08ae70f2c5ec447b8d8a29c2102cfcb1a0e15cc23d8b19163a345c9a48fa100561bac10288b914e62a341aa8aa507961efc2ae86570f7a48344628c0d1fde2aea68bc47b1a0e3e849778e70993b0b54619447b8056321c23d4c0d8aba1efc7288815193a10dc21c87710be6004c606447b8ae6341c7d09349040a1bac875900f0f7e205439c840f0d623f3494a941308f6027c813925506aa345c5b18b8f175d345e1aa86b11a2e1664a528a4c9a2f2b1c5278ae3097a345a7e6cd070f7e20540158771099625d480787bf102a1dc416394a30f7e3f348139353a332004c9a9409f813e29a4536939914e95296358854b0b3212f486c8a5892b325647a553498056321c9a4548d836251ee1c49141011202ca9a4c573040a341c9a48fa0a733192478453498dd64cb497a934928f61bac047930a9e133c246334535899214d20bec41102f93e86a46855d0bce321c9cc8fa0a94710fca50c18d2281527e008890ea93b52143939486a937473459654998e4e023c545549796561cfc59953ad81124eb2a4ac2df059151ae5758afb2883166453054138f7e394440a8e2f219d4f0639393c116293fde987873b164d081664982048cef07e47fc4205840a341c3df948d005615cc7fb900f102a433c2938e2f28d6504c1be8fad00d219dc8bc4ff7840a341c3df948d0056195c80788150ee61dc42658975292a10fc7fb86830aca5102a4ac7bf204e3f3400992b180224664503859d127948e691c8a9c92bb004c9584205a5e608142b9895ca7ab1ec43d991791fca45662e685218c66148428185469aef167452c447b95522c84324847a92bb52144ae871d15a12576a42871d1aed0816a46802b0ae608144ae515586fa35e61868d78840b341c32b86eb009600ac3d987b50f9645548bc868303f244d427684e727aa01a40438083040a036409b80b3020202fa4aec6570d06456410081f9226a13b49ea928b12ba020a9eac78127a9524e14b8299066d5236979948d290d5246577948f8b2a2b32a46c5730e4e521657a8ae50b2a2b4a670c06500ce139c2f4944319c111ee53b943908f5506e008941aa4732b945358f1f156515ce91c8572a6072a3451689ed135229cc5528abb0e9e4f4c1b393028ae715cca40cacf25df2b842ca8af08ae748e468392ef18fa4c2c91c857315d2341c3738b130c822b5c55692ef18fa498c37686b125922be42a59485290251a2a42ca95223e0bf4a424573a47215ca4e3c0e30706271aa45cb77123952262ce8a448ae7341c3738573290f2b3456f859515dd50665368ab5150e0d9c17e8bd89eaf266450e89dd14d62a1455989bb06ce10549814573a682341c37692ef18fa498c2b986410d623d5c5638ac905ee152ca1288a89eaf190463e92631eae29b451089e115b62ad4a178d75096e22a4398891317f6003c5d6907103b93d5e320859528c515ce9a086411a0e4b2437686b129023d5c5348ac728322a0c488895b113a0bf41e581e51a4215cc1914f57a7863d5a7f0ca6b22422a145f38fe1149d4f0e376804b071206c408e863b0166065c9e1548590ee24445d654838bda03aaa40c64100960df47d6947f1eae29345348ac7159203d42a58303042e3e148804f57a5ba3d5c56d52dd8b2a4b72a3fc1b1023a02cc0cb846ea8fb071c01f547b8b2a2a6a04fc09f14d948be24d922ea5df341c373923925de326a91cc55d0bce2fa431b92390afd4bbe977906b0b2a3682a3cc42515394bbe9778ae8a8ef2bec3a48af2a8eb48246338b8d12de200c70a54738b2a2b7aa38cad10e922b62a37d225162951b6571874915d551ae04480650bd213846705469955a2b5c53d94311585519e0c6863aa33f2c5c8cf8b1ca8cb215c3d78b8d115e319c17b546395662b1ca188a6aa8c30a5c14d8470a88f511c40d545f86aa2a4aa2ecf092255516e1b0834aa8b307f414e5457886e10e479454559632514e55f8d7514ed514658b8abd1aea29d2a27c35f157938be0448e2ea89b2a2c3208a8c8b7f1edc2df8710a8972afc1e18a90a89314c429684930109511e2f38c9ca88b21bc0d154439fca)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba41e187e3209610547ba850112d622cc1e354c79a7e1c4aa62caf321a24662a61cc991639434621b90d0a97b004400a94bca983004400a8013127952fe1c58d8ea97b004c4a854bb8cae49827e6cac315f23f34599541995920f0ca0c54b985d61e62a57c6ed0f3152b63738d50a95325ac42754a782864d12a4cc73f1ccd30362128c0c9d471ae4751525587aa4952801c72f200540fe3f0903e97030bec5c04e178d6e385a5b6c6bf16d94d9e33193669fef1e147fb4ca7998a329aa3cc76b0f7e205432e8621102e066c93090b6a3d30d2407c80f723d123363f088cc87df1f5c1f74fe18d6e3f82665c41b19951106220857ca0071f7480151918f0a52624efc6c313bd242e3fe890aa03b050480e400d806e003286dc64921b525661a989589c371eac8c84d259c3634929e1d3c31cdd338e04a8ce2a2db0d9c8b64bfd86162ff26d4c3111b514c9600a9324a49f1984927545384ea45c2848c6b5212101ce18b80728433193410c42938cae0a4a82cc43120b1085635c82149a67019c6994a1780ce285a18ac57b06293dee0cd8f7aa6cf1edc9b3474b8c921d2a664c2fb199150363b9940c9fef1a1c7fb519385fa464a1f9c3f320a5315e3ee8c56a27b157489e477d872e1df26bec4491af94ab618b92ac9bfb1f1c6fe5181861a4602893c08b224d01fe32a807e9d17121474554418126025422b42198e86086434954398e86007c34954318e822d3a9a9c0a52745050e7e58142a65750e44b552cf95b62acc2b98a4ea47b2bec5578a61158a07441818f850ae5369e6d38ada971f2e3c34b424b84961b1435e8a7684972b4c35f8a68828708140a1824b24230df43ea4ccd8aae33325d7c1f91915092e0a1824b040a39bc90082051cde43ac908923d15e22b6c54f8af5150e29441e580cb06ae0c7c44e8bd116ba52bc3df900f180e103c5d7523da422081473793491bca35fc1028e6f21d648f46de9222a47b39bc9954de59c122b845758a8515ca51e4527873f1bca33dc4015211840a39bc8758d51147e484456d8a9f150e2bec52884250796032c1ab831f113a2d744d78baea42308147379441040a39bc6a8932b21d6484491e8a8d14ae0f2c2128b80a47b08147378d512656484487594130796152c1028e6f084a2e0452c89ab115248f2931d12b148948f63ea89af06a23b9c5224b8181960d5c5c04d378e9226ac4b58d36a42338248758ae1133228744ee8a8528f22b8ca368a4f079637941ab88a9115630bc45989ab12da3b4c5da92070aaa202c0dc825b0c2a185c5a84caf8e7e1094401896b116625b41e58caf0bc2177c9674f839ab219f226dc01526a5050e10281431f06136a7d8cd7514f62f6e91e8bda9f072be4a5a8ef1a4222b5a26dc143152a2be45748b1d049608146a884db147f52b44c044db9666498c5618353155a0f0c2a58b2509b6192452f937128d1050e125814326923e0c7048205147e2a9454c8aaf15521cfc20d880312da22ac67991c32952299435f882f842e0d6c4178cfc947f0814125814326923e0c51f8abb157e2acc55a8ac51dca152c1818b5512da25ac4558cf313562af4a548a670d7e085c8808de38b161a5a51fc2050496050c9a48f831c12378c32b94a9252210947788b1914e60c0c85288c511863d245e88a3e9de3195c7d883510fa61ecc1818ef09f63109432b83031de215942b19431084a0f14427896d12e622ac419867f28a6113c0fc8fb09de3109477894318e721cfc7a488a928a53bc61e28ef0a47b1ec45f74de39bc648f48638e0924b24c3c427896d0606233ca53863f17dd3e0e9a48205296252d49218deba56a0124a5b92171c12380c6f588ab279e50c41818f82a96f07fc1c08c8b04ae094c172822ea863380ca188deb115615ca6f5c415078a231c4b6844f1bd6200aa18ca59149a29143249430a96b0e0c3ea54419492166454e54138b32291a995d44115d54b3e397883f10ca223c60652999cfe344a778c84f18e625ac2eb88b31de13db631c92990ba1050e0a1824a9303195c33e867f26123db226dc2fd0972227445088770c922c9c99584da828708149a48e0921d6504c4c08aa5135227b45168ae115762a3458f92cf082249542a583530516332c52b88cf114203bc31f831f0f9a03043d981432965504e8758adb153e267451089e1156a2a1c57d92cf082249541a9828b14a222ac5d7937187161f524c0c7cd0f621ecc9b894b31b5602ec0a1898128262aca0a1c7d50716012c08b81ad0352050c33e8019261232942e654b38f661ec4a5585d4930335f44c04b79882a2de29b8c7b30f6252b4670867d0cfe12ac4b48b669afb52941ae8a46930343ac7048981153a2abc53f90651491260696793710822152c4c08573115230bc4d584b9151d26065238a61130227145028a591afa0a2a9b8c999143a27745758a8526e2293c07a8ccaa963195c33e867f261208040fc9134a95f3ac457d54ad8cae19f433f930903fa07cc89a54aba61219f2a4ec657293952a632b8beea94f22ac467864928a1527633f867d252b4c247a8d3c71a7e1c5a40ece2f1039092e12592f299970c0c1a99294981b22ac1818443119e0e6c79d8f25043a440237ec8ab0df9092e125949c96f30f1417e92548ae70c0c1ae8cca849730341a88b7904960df41c383891eae43aca5185731ea1) (ReplayFast.packedGroup 6 0x20246d288091b3a49b2a65c4830cf953263f587d71a3247baa61c29b201552de32b8d1ea9631ecc3e74cf999f2200a7c4cf890fdd529e84b83b6a93f13b495185d289bf4d3c32b84e709be4a8c9df5499860e209a404d30f10115246185866504ea3ff4389875d002604fc1de948fa69e407aa3ac1410f6e350c2ea84e7203d51b632d92d78cb24b5aa31c02b1ff150b632b830b03f24fb2a06c2010cfd4eee185901f204a0ccc1008e7117f94d7e824894281bf0e0c06f44df8cae139c9e393bf1a3e4d7c26f85d502824f3206fc30b203e4094199820101be01a29abc657061607e488a53038d06039c33f42799e6609e294cc3d5253148b6260922ca5df1b9c69e502f85f60d4c8178deaa47b189c91cc43d103146de17d88cea35b29ac1b3912105f640028b4d0cd220310f48b4466ba2020c4c0a0866aa2d304fc1959168a33f10ec935843d002a527a8b4c0870c4e081ca16512f887610f485d420789de081a880c77304e6503433184ef0e313ec667988ab05f63c7446785550aae339c41386910e8220b27a4c31308963ccc86b80be9cbb200439c93289bd71f5c17d841b06a64bba6e1d4bd23321654a604d1795b62b845598adf28da2b1c20d86b728e93036277827501012f6e1be9356947f050c64c861d0c1228fc8cb8c99181a46cc5ed8d88981b326492e4a3f9932050c30f861b06fa28fc8608d17233d28fe0a1861d147e050c30d8c9906fa187c6068af915de46648b48d1785ce1d7c9db84751f5a4b243cc4c0d82861874304930b17b748f4320948e947f2b7c5638aeb15b6182425e86b7180225b46798c41135e4482258d3410286187430d8609269628fc8978e4909622aec58f8b1d082a412c40285d712e620cc5ed8b19218e195c11393bf09ce3e340ff90a514e52f6e89784b10286187458e86e71b8652d437d8dea896330343248dc30286182468b861d096225ac4598bfb0f56392430d861f0efa2f6c72e8a21133a2ad457c919918260f1483883cd053e177c981839a9cbb182430e84b112da22ac3248e490c36165456891011cba3ec45614e5d8efa1824258896b11662fec4b688f111561eac1e68f491cb9440637582f69cbb1934325899113aa285455f8e5d01ee208441390030bbe17844214e5d8f5239727a4c8b317f61eac3d4863f0c12304c1e28f490bae0e743c08227277e19fc09085c509ce08040fc80690106036418780bf01de39762c9868d2201370e0a1861d0dce52d4a588deb164930366e181430c12345c258896d11562f6c91e8ab515f22bd438e8d7515e630345364bdb95d248e43758bda9b87050c30e86e7296a52c46f58049296e153a68bc1430c3a4c2a606c65717df1bac5f74a3f947e2aec6068fcb163930365708b0b0286187458f87e315e2152c30f861b218228b44d489ed0c12412c2eb85df0bc21c9c38f8733107e2c6458b8dc3044e020c0508fe71cb928fe9a58fcb0286187430d861f0c1228fc57d8ab515f22bbc8cc8f750d5e1c7c4b68af311561d7ca578d7514d928fe0a1861d1c92345c30485a90a9628fc3d5864115722c4c58a8a29134a0f1482584151eea177c2f0896d12d622cc1e6883f10ca223c6064e498fba1f8c5994a3f9a2e152c0a1861d0c1246dc51f8e49235946de68b81430c3a18242a591b7247b152c72451b7958a48f418194b511f61bb44548d7514f9345e7e581430c3e186ca5e91b71b121d7ca578d16a6974d2c5434e498fc60c0c724425383fe2ebc12b8253056e08ba9abc6e70fa939765528e5d27754cae48e912a9bcb0e046c74a3f965a1f8c99591ec8a9f51a457c43c7a94e153c9a0863f0c3a186c30f83c7193228fc58f8b1d1bca2c64047871d0e4e2c5c9df8b0b25eb4c24375867c9bcb2bc497a8ae0947f326431f83170c8219246f2930b147e4bb404786eb1cde1bbca5593bea5db1904a484a3f862e1544a4886e7147e1bba8c8d191161d0f1e7e587ab0f46187430d861f0c1216a41e392ed135228b48608b1f15762c7414f874f209620142ef85e112d622cc1e692072607211c44a8f24a5db16a4304861d078e1eac31f83170c821924976930b011e524437592f1096225ac5fd896d11420f2c690867f03b215c419152eda9221b9c51f92eca5cb1654568502f801a40022a7d4a70c3a187c304854f15c22bc45528b1f0a96395c4b592e529862b84578854b205e4bd62a89302a05f2a941e58b1f0fc60bf443b895b1cae25ac51689a913da2c64733902f20de1cbc40285010e8a3982972cf7515753f3637693708a9f4d047e5854e9b7b53243e64bf9871a1f522a7d4a70c3a187c30483170a9e379497883170c3e1874304854f1bca2fe47e68dbd25ca2bbc37592f4a5cb152c2ca930b29322b4a6dece6f1b7a1f741e582fd062e023c0e88c0f26ad3f363ee82fd28c621dc47d895b12d6348483787330bbe1c9c4fa89b1146a4b945964bf987960c5c2a78de50aa23fd417e8afb14a230045fc90a69bcb2ba456d8fcd1b124cb43758e6f1bc93f3696f85519cde06c41c486ed009602ca2a7c2fd0b520f1c7e68a2115f626744f08ab515f21f8c82584150786177c2f08f7512da25ac45088cf116615442a7856b079a0e6c19188430372209aa64ca430fa93f362a582fd1f9a1f7447d896b0b2a2ac47ba8ad8a95f0b94a5743c785fa2acc50e899915d6)) (q (ReplayFast.packedGroup 6 0x523427485c186fa35e49dd44e98992362c4d341c981d2301ca68804b08ba45d45c481c9081e10cc218948d09d215242e09155134d13a65c490ad0b9a304498f41c9971203a4603845d0ef245d40e490ad25ae13a20e4cb89009652342a487bb0b82072473889a706fa46024d3d22b099224ee49d8b1f164e4c4c54b493ba18e027e98794d1278a0bec04f8adb248a3c24563409f85f6027c49d8af516424e64569493b85f6406437744c9952a0bec26445c18ac6269a274cb89215a1ef42e785cd25fa08ac185813f02720ed4274806926c2525460844e980ce2dea264d22b163a2ccc5958b2525721924264445d81d245d449d845d0bd23f948bd93fd0b824d8c3db866509d117067f293fd18c21704274445da2ea24ec0748b8920a64a343328c89086610c422e932499132e24829931692af0bec85349499f0e296a49dc0e909be03b449d84ed21fd24ee8298b890cae4f32076c4df0cae3f94136936326e6170c25240e9a2ea03a4076893b20661ed43d987b1129217a47f2826d26c61ec402c85c30e2d25265c4939d110213a4009900b0536445249dc0ed0f6a1ecc3d880e922ea24ec4a4801902824c545c485d5088a17a404584f2929345d407480ed0f621ecc3da893b245625442e6930927aa255c58f8afb03a22b645968b2712922a5a4abd309127a48ac29f909323ce1fb44b6868325b6228467981d91a2649424a8c93d2456175c2f485ed1fca250c29f9109163e2bec0e88ad9165a2c9c4a4c6bd097a49924a1c201187d14fe49e922b0a7e424c8f3493d95f22c745998b2b15ae2b0c9978b249277495c26f9315258a4bec6448929065604e416e8f8c925324ec4a88947127a007446080311252255c4a4890512861af439f84bd0a96106c1a98deb001a2482644c4ef20a609a69b98fe481db03a48ba80ed206632242b18565251a09a402f945284d315942b18268991336249788f6309d20c4c0a0931517121ef420785d71a8651d41e08ff9018202fc077925b0fae1fbc4b0895b11562f4485f8cc31dca200a274d28d0cc613bc82985e909661c444ba94490995117627693cc84d31edca76832a81db03a41348fe509d2111407687b7251607dc93740ed84d217a407680e909d21114045807d081e175c8ba90ad29de19643de830b0762117497a85d48a7f25b44b58cf317f641cc99a8cb924a113a61348fe50bae03b48ba93150b8242b4a3686590f7a0c2c22e86eb1bb9132657c8ae915ae152c35e8f0888bb4964a679093299e4c3c91588032646117438e90f284d345d4076922b01d22e2427487b70a9209a420784c9088a49bc0fc81f329a2354c98794cf10064c8c4b6871d11562c5c4d689f114622af48178a8e8993158c2a49173128224f400e8957128e250c7fb8d37097a1af4691426989d2158c26487bb171203b43bc80e922ea51b40e481390b9632241db826904de01a4009853f249532262b187b71912103416e80671f1932260fc9463191107262e883bf26120722a77c941127a00744948957128612f4a66c6bd263113a607690ad0b9a2e24a3684e909c643faa36c941127a007449489571292250c997c4bd0d7a5332076c65701da3f94997937304da4d8c85684ed0b8613bca03931501061e02076c6571712414c076946d29db172c9e6546d81da1eec26f90530956195c0748b97972e495e9308444a03b04342284b978cae0cac97d8f3316f503b68298b890cae4e742e790ad18c60ed45cb40e9811204fc07487b30b9e17a4a50805881d345d40748d8925e203b4700445d92c2256c6798bd108ba41ca2dfc13f29de3be2076c0e90112021c3c091751b96485c92b946d0b7e17a42f68fe51ec609b4946904d203a407c076546d9b9604fc2e794531ef5495e8ba92171b9603a46c492f10112021c3c08fbd0bae16fc7f28f6304da4a34826901d01aa0f040608ff89f7b063404492571f7a18d27fcd0e71b1242fc7fc940985f60d4c7c44ff98fae4ba20e4c1c91ff1485e6e5813f262a0cac0404dcb810e022410340e9a2ea53cc09f8089281248ac90b930f1b96103c0c692b5100625b44b58cf317f64cd407494ef24ad03a62eb85e90bda3f9465c87ef00fa03a492883c10616080419b4dcba2ea04fc98a946d01fe06740d294ed0f76158c1df8f3301023f9403481c91b963be2a76c7bd06161a02a04c089010e1e0409f84df29da06940c6940900d153ce04494f183524502a77c6350a06494aa76c089010e1e0409f865709be151c31a8fe504da4d8ca0354eb85ce1e62144cb1d14f6085c14453e394fa2c544b3835503ca0bec9f154e9935a27c45188b70a9cf26944f48a2916e136461c38d90a9cb085c53354e38616477409c93e0a15b196c85653e1a7c20ef2857cb1d152a2b0c8578a7aa9c31e843cb82bb05e1537e5668acf28e234b453454dd8d8a3502a67cb1d158629ec56b86c5299d078e5748b1315ae126c0f14f6386223d8a637cb1315ae2c9435b8bad18de3342877cfff21de43caa6dca590e3e2952493c9271b4a2012a6cc3d5174d495617d9254a997532c02054d7a456200c2b390f325715156a2a8aa8a9ab0d247359384a9a72acc1ae8a4e84a71bac1c08252a9a3092c58c8a730dae2b3aa67cb25152a2c748b68a7aa1d3175487485cea99b106c98cd31919b136761a9835b14c5330e1a98cc29013) (ReplayFast.packedGroup 6 0x6740d28f6b0fa101667f59217027e0e5c0f186b1035218dc0ce85d70bd23f9402c80ef1e661f4417c83510b7a172494185bf069117262de82dd069248942dfc8a9122648ba2ded2091b4a49b43a48c9b0a963c22257d4df1561122630d861f1b85088607680e9013e08842448445011204fc2de87831b9652442578f7b01024afc7f2901f27f916f618587970a8a407c87d83bc8913027c11094b5061603b412a879902ce37b42e2422181da2fe4076804b013e3fac07483970faa1f340f187b30442103c2228089027e06a40cb85cf022e175c2f485ed1fca03ac03e93fd07820a643cc873909920b763eb908884431ed4110825585e20a4414c83b684431e6439c81671bda46940c8cdd32176506c69690c082cf022490b878281db027c37682df013e1bb49b880ed0c36187c26d804902ce1bb416e40ed813e1bb49b8804901da021c17284890702095412b8191044207ec98a808309bf3f948764489813e03b40438167013e03b4376937100920b767f582dd0f99111e31690150b9d0b7617286ed0f6a52bc043808b058242e41df83b704a204e416e40ed813e1bb407682df87021f52076c09f0dda4dc47f580ed088a0b7c2a1848881db027c04480ed031a111c3c186ed0b7e52e47f24447813e03b4207813f0dda4dc47f584df0f661ed42e794430bae09b41de83c10faa111c264ca43152d111e22387d709922acc5428da71a8913267fa84c889bf265c04f44c9933a28844f08ab5150e4954528444795f22ba454a8b8114bd03b609f86ed26e23fac98a80ff033a06947b587cc81d3027c37380e90c36187c07684470b8a137c26485bd027239c450b80690a8a323c5ef45bd861634741df901f056a2f7a223c0ed01d2187c30d809f0dce52d43e68dc3088e132602f8d62888f1ed43d88feb088e04e433f82dd19fd111e3d987b11ed617b4a5585d281db027c7f580e90c3e186c37393710092094c16f80ed02cf017ca5740ed813e3fac07486e726e20124129861f0c360b7c1728bdf088e04e43739371295e0b0434087b5077d03a604f86e701d203b40458543088a4c542de84c902ce17a42f68fe5128637b41c68291053238343e745bd8a861b9c9b8848982ce3f941758dec82cf18e495081b30b9e059c6e040ed813e03a40768feb091213242de85c50b9217a42f68fe500fa250a2e4cb890b92538c0fc82010be918b65c4826f04ca17d687680828b93407c1f68545137d16f626484df8dce2fe2264c04b0dce3faca5a87cd0f621ecc3da94b3027202ec6d5867f022e19f416e896926120edc2e6805f088a0ae4318879e891303b437393710092094c16f82e517be111c2f681391ab9111e17286e700d252bc0fe90b904a10b7e85d90cd233252f48d28a0720ca283a076d2ef2686329451584aa81d31b9c09f94b30f99037e6b3867f091212aa04fc7c7013e0f1c258934b01be28fc64c932681bf1f1c1e384b126960df40a1861f0c3632642e080491af2094c96f80df24263fd48be40df8cae037c07492610cae11b415d82b50e2503a6223878113fe11b206fc6571f5a0fd493b409f81d2186c30f80df099218b42f485eb0bda3f9416f9325002243348cc94bd2182469407685c1134e250c3eb854b013d0b7e16f93a0899303a430d861f01be1fdc26493251b1210c497891b309be16644a444df9cde0e240d880b30de6093423944c981be1fdc074861f09be17042e49059245616f426445c98c3e186c2e2d199231e53022e0ce6f071206c405986eb009516f62de8dbb0dd639bc2e045bd809616ec96f8d31127516ee1c481b10165137e06f84df22f616ec18582f506fa366482c8201230e0ccc034816508e916ee06f80e90b76137c8bd86570c3e186c3d987b5296e4dac98485c908620ef4009826d16f516ee06f84df22f6195c0748c07009614fc2dd85c509de1ef48568313125d16ee32b861b277d14fe1c4947e81bf03a430f861b0c12037c2eb85bd0bd614fc9928d8925e2496ca6485f507820c2c9f0453f81be17ac7f280e90bd216ec2de861f0c36182433384e9261614fc4a8830b203e4f8400844e98cae4dca06fc0df0ef213a23facf530de61f323bcc0df01d2187c30d860922ea4c946c4827325e2496c2fa830b0ef21ec43fa901f20111fd6033934c8ef303a430480df22ea3624978925b0bea46cc2cc8bf7129117d66c491ef23661f5c4b6854b217e0bec46792ed1ef113a6274903281bf03a4304866709d2037c3d885f5245624f4985930f23de14fc4b68bef19e653444f78b630e3a1bc69728ae28a7f24f48f7853f12da25cc28091090fda2284455883305f64b6c20d8fe31e960d4c68981b708a24b9c5e0904f03d605548d045f581be1ed43d987b101d2187c26f94b7261217245cb445d913a344a06fc4e901d2187c06f845d1bb11706378905c88bb137c22e830b26ae4bec631928b0889037e27480e90c12037ca5f922b29a24c2c49e880913de25b4679907317ee25b467992510e3a3f8c53a44e98bea1fd206fc0e90c3e3f2c26f80df08bb11746318f63296e0c4c277892888bb158c2b285c70b8a24a45d2805f065503a68ba845d01d240ca0e4cf530de503a622e80e922ea07243bc85e91fca269c025948d0b8213a44d3c3870dd60ba40fe8e6f0092095a3bcc7b322b1072622e80e922ea301c02581c90bd2))) (q (q (ReplayFast.packedGroup 6 0x1641e384b126962f6c51f934080b3027c02c80df06160bd41f1837d066603a40758e71077a26bc84b40eb9cde14fc376804a81d30df4074843307c60bd485485c103f208043d98e711fca2ff42e9930925dd03a61f18b5708de06c473840df80b2027c7f5839701be10cc2188167135e012c0f180ed09b603a414882550eba08840754255834a4824915844704aa11ec37741678dce170426d85430c3611a4075c5430c361e7c17684611fca18e206fc09f1fd6016407580870aa2037c4d792010522059c39c875f241248ac0d28255088d069664a81a51599095690482550b7a528c91789111236319c5b14167813e016407580df135e059a2dfc259059111ee3a494a2888f2c7c57d8ad9152e12f49f1416785ce1e742a2917b274206bc317863100d218b42fa40df85ce1b9c06f8bdf058245ec1db87b50f9903ae04f8feb00b20e5c075873908f626bc02581e301da03a40b384db0eba48ac22386b120620a442df8e1485232a1417d82908b7f16fc12a45f5938234ca2dfd2090e3e16f65778b0b1516152c17d8f08888f027c0758059135e012c07680e902ce136c2968543088d12be5778acd16164f44538425584aa2a0a23dc6e7135e26043c185430c3611a629684479bda0bb47f286390b9a11a4a5840eb813e01644d7804b01d603b4074931501fe365411084da85232b6c5708ac71fc22b7a12acacf15a22b349f28a688443150c0e180e71fca18e40d793b300d103b69e1861f0b7503ae73780e9262a03fc6ca849d09b503a630d861f09b5037e37389af0f2e15148bd879901be0bb44b4820306220eda06fc6e701bd016604f8feb01d203b402c80eb061608843af82c1058e0aec1db901f0a8a1e843588efa8443027c07480ed01d601647f5822105720afc3cc86b104aa48ac1488545203e446c9a381d9088e4c2c74484af1a2e16548784447a4122ba458e8b3314f6085c6374291813e3fac02c80eb01d203b46b0822084ab3ff4a4892c90cc6407c82680828443022c26582210d62095477d42218442407c119c5450f2d08861858d1d076e04e40a0909723b9069623d8b0a81d70164076809f1fd603a41cb80eb0e721d7c904922b03c616f42578d17044232540d242218d0225b49ed880281d70164076809f1fd603a41cb878504421824075840f05720afc0f185bd0fae1e64358880512da24544558c6d052208cc34084ae84670a7c043808b27261c4c5b3863f0f62020c3e8904d06a20e341e0810504650a465708ab3235a2a12119c7d7100a25ac5fd87ef0a0225cc419896d1156245414881a5175a178439985f525ce113c2288b6f10de22640d182d902ee08cc1a640eb8442182402c808b099603b4025809f1fd603a41cb85bf0c5e1514315844701162fe43e687b50b9203ac00c91c881d7381408b8dab01d605ac9f045c98f62401a2dfc2210c12016404584cb01da027c7f580e9072e1e5c223c6b104aa48ac0f185bd095e345c493868112d9095613992c919de501c0a0825484430164076809f1fd603a41cb82210d62111c20782bf03c616f43eb8d6124fa16fc2578d171d121a043bc88c712da1ccc38f87311b3a4b9c61289ad13e24c4454745bf8fae022c2658087272625d4389928b010618fc3d887b902822e2482685d707821f441a885bf15c22acc54286fd235916fe14885c9018202fc07785f50fae35142df444784421ac402c808b099603b404f8feb01d20e5c98a84470f2a151493e82552456078c2de84af1a2e3a24340922f12c224443bc90f10fee175c87747f792364824045862d059208ac00d84f30b9a152443b871f1c362c5a3bccabb14ce2a049f28abc8d032454679922f2461111e31991071fc9088602c80ed0096027c6b182210a8a021c98a8103088e17b431880eb022e2fe2223c447027201a4244c2e10f3109569948975010508863cf82e1251d064615b879880b303b4074809f0912088402c830b03221e3c12a8445262a18cc2f485ed203e529c61f425581ce1e3c044816709961e0c0c69491259225d431a901f01024ff47f24191813e03a407680590912088435882550a8a150c0c88445002242ec00a80132332530486091a525f6106c97189408323407c185813f03220ef42f68fe5212e09b403e91dc84ab0c2c340844504a91a06a33830b04ab09543ce4059813e122411080590d021e3ca3384448d0301642448445031a18ec1cb80ed01d2027c7f584890442078c2de87d700b211140c68197027e022420786b1009615140c885d70bda3f94340807d095e345c74480eb0936045c91994a312c225b4a6b4681872e078c3eb826d0e2618fc3dc9367077a03041e085c91566502454245c9852217242fac595156917263eb94090b7f165454341a595de2ae44d289e91452069454542919592276450c899515622a0c0d2c54b1bd5064609f8b891df2494c2e78c0d22e1016604f8feb01d203b424482210d620e5c02c873902ce078c2de87d703221d742578d171d1248bc488891b0b2a2d8a02cc09f1fd603a4076848904421ac41cb81e30b7a1f5c02c81a505e21e5414c829118aa12bc68b86330bae3a2424d871f2466258487945bd963e2bac56c8ac5162a2a5c53e83d51b3a0bec78341a58f3a150c6e14059872e03b40748feb0912078c98a8221027e485c9158e15095e345c02c838d01fe) (ReplayFast.packedGroup 6 0x95440b87730b89095634e862701d6204c21f8255057e319212ac0eb10261a74313843f057e270c38a417b8d024662015d00f02f603ac01591750f7e1bf434e8293102a1dc412a42938c4a09520bdc7bf01d61574015866b22ea48f437e830b18c60a4c0bd932485270a4c30e881485271dc429f402b998a1bf4075869d0f7e1f3410286270056189440b9337125100ae3df87cd040a1bf407588130aba1f34379802b052615f2494c819102e05ec3138773219a42ec86080111ba600548998f1f003920267d187148dfb03ac30e8c7c81d71efc2ae86fd0c4a2e647288815198a14b440480eb206522061c0936490131bf431293488eff2aec5258ab51562171c533454f8a9e2c723a4d3d315491bf62ae85e7190e18746ac85cc8d3f10dc5b9469d8bce1874807902917551a062ce94c08cbf0e1c5d5462d802a4ac22e3c4bd042e0d8407a903722550bd637082f48b83131c0a140df8ede1c6203ec07d01be10f480740df80fa01643e080df0dc2082c5cc82f58ec2453a13cc01b0026131c3bb8e2282cf47e422740df80fa0164a3c861d201e30f48ba843b24d6433400a816680fb016403e80df0cbe198432e82f5027e066c13c42f580b2337417a44db9156330a17ac07d0c36016406f87b90b82050400893e100b2037c32a865d206617ac8b58ba92091037e02c8cdd01bd09e60438081062609e215dcba30025037e03e861f01bd03a63eb8d191001037e03e80df01d201643e0861b05761b944c5804b0b76136a15dc61b125e050c37e861b05ea0aea074c0df181601641228e7700b1037e03e80590f8203a4370847b01be2e8c30f80128967106c56140df80b203a403e861f0f821b8423d892f096600fc00881e301bd12ce3e086e108f600543b282b70f3111ee29785330d4903a68ba80e900fa01643e0847b0f76158c2e384b30c5a021c0cd83bf0656073c3bf8fc68c5b1f04009826f077e0b1c93844b388f603a403e80590f824a2c49d86dd0d0111ee02c879f00b22024074807d08f61b74316898b264a04fc259808109de1c44073869d12e91a0630f93248c5b11ec1228058898b0af41608f02896706640cd8f4889271fbc393928284f309e41df447b80b203a403e87c10c3e050c49782bb05ea078c81980df29950bd63b782730e32037c27780408577187c86e8011007d0ade15d82b70d4d078e15e82c10d4d03a603e80590f82022c8af852f0a661a9437280e921361ef2074c08b01121eec95185c720cd01f602c80e903c645d432e86550cc2197c3db847b00fa22020f1c05901d2197432a82f481d3016407481e308f71b843b1849c83c7016407491751be209140f1805901d237c48ba87c10aa2071c33f9032888f18b457241e380b203a46f881e3088e01620f1c05901d24a8c04587c10aa216f42e685d50bd23f940a08085098a124c1148ddd096503a602c87c1186a01640f180e9088f45d412241e380b21f040f1801b01d224a20f1d17500b203a412280e900b21f0449d874900fa0104241867d05e907367718b1481d301643e080e9002e006c26381cd00261dbc9d341cd80b203a4223879f0dba1b948ba868104ea0c4400d8017027e10cc1de83c128a61ce434f81e303ae0fac0e6444780b245d4074868104ea0c443e08447125e10cc09f83bd0782514c39c847b291e01643e0892f0036005c0f1493d8fae250a0f1c18d032e103c02c80470096078c7de9483022d078e90081e30fae200c991872715be2bbc5458b8114a911ee02c87c10036005c23d4681a42e1bf2223c93d01d345d402c86810dba03a42b192aa81d3016434086dd22ea1f04223854701d225444c5801092a325443b7932492a3352c4f340e9a8ce03a2340c0590f821a0402c87c11276372c8d880808d0324bc340407d828201f45c4494980ca37da4a1cfe3100524f6188921b00b101f6a15807c9277158c2b2803e925f050c61d8b9f0d4d24a6263874891033bac94d8946807f00fc02086aa8b8319542e0480986162e823fbce4f16251e7e188921a8ef30bec5454681a62a485c4c580150026010434047498d561a94162877e8dfb4ca43b780128d0346bc9d3462d8e7a2b8a2fac41b19f11706330865f189d050e35590b90d49011e37287c1098e011c0a1447b8caa131c23d867e8b7b14b429486a48aa31a9c29886aa88f751f43554143898e00fc355405980b218740a191750f7e403c21e843b08f615445cc8c7d24d64a7a2a8c0590c3a050c8ba847b0f7e2054807943d0a7f10f421d926b002a4a9223dc0590a7e52b423d453f80b218740a1900f087a10ec3df8fbf102a12c42e2852d0a4e3db407585e90bda3f942b2894289630e0c5d5447b80b2187423d814281d717540a083b101d61ef223dc61d22ea403c21d87bf1f7e20543e686eb005608b412a85270c663f9423d87b7254607dc84f447b8a5a42b42ea814101d6512212ac43d0876103c507926b225e005400890c1219a374c12a801c88d351c4567444780ce17a444043c79292297a17ad17520650a4658f8b2d158a2a5c53e825587aa0b5410b895884432c745998b2b15862a548578a7b292e367417d88ad0d7e085c5c686930f4633e20f1caeb15f62b1454b8a6107aa2e020b3c011233503b617d8e4681d7196432d808481d3187c90b40df8626313204fc2170e7e33e202cc7c7013e)) (q (ReplayFast.packedGroup 6 0x2daa6e5c727160d37060d893c328f536ae0b481b297ff2ffc3e44cdb82de198c66d4da782de198c3418cdb8a1a121466d80689b33089c9af4d95944a00ac5204d8b833204720e8c1d1005631ba6c3c3bd076e064c02f4d53881e0edc3be4c6f9aa631bc56d477d9ee61df49c24d7995fa2c1c38f8b009ac737ec5764d5d88362ada6adc1f91d89354e6378d869a972b0c2ec8ab29a931df471b4d1785f6345a6a1c21709761d0434b4d339e66435c1dc4d318fae1fbc27c814d22a1346663d841b09b7136c4b64d1787863b6c65f4cff96aa4e144014cefa2862afc6618a9099c34e7c0344caba232460a149c56105251cae394872a9937085c84a4919896e12ec5a8410985f6244448c8b5d111a2f9484a823d02120c8264ac82107a620fa647cf0b05fe1cd432888fa99170f547c941a1889e114416681a099132bf4642c727160531f62cb91b298df15342a58aec98cb00640814c4f86e20c048554c4d8a4e14cc31d4c4381ca0e0c8a5811e987f167457d4c3d987a379c02c4c3d871651aa61ac7bb1e3530461ea841b1ffe0a2c79f8964981b0da420d877b17fb22ac1454a1b8cae1a0c10081f9226a250e28380688c3b106c82892ae82ef05e40bb83488057286c30e802b00b251e47e5894317bb39e48194bdb86ba29724fdc9fb0f312e8e3e18d4892bb00544ae417582ea05247af4a1b943600ac9a24a1b80563f6c0158a1a97431c8c392884292830054008801312812e7e16a82131ebe11525ccc7b126052e5e0d3940e9713122c26340cf9cda033a1ccc2fd07860e625c0c12f03720e7a5bfc72f242a400a0e7c1cf04512d8e1ac8a8696b704bc1cf4b598caa471a5abc411154d2cee36986d514d113161f98b29161e1b3456943f3898a0fcc56a4b37878a3bba521c6552239131636384c4947f0d7c55c4a2b8cfe07f403441438dba19540a149ff8dfa2b3c4f7c6cd1615279ea0c8a8693970f0c45245bf859616fa4e0d2bd0cf926fe6eb8acf0da62c624d3c2ed0f31266e8a987c892f30bac14e493b915242523ecc94d260119ae5068fd114111716a0a8aa289bf42f453d44418ee61c4a13ccb1318862c72137d2ad166e2a4a0aecbdd0f9104f65928643162500ae0ae813d0eb617143ec861d005615742f38be919c22d6482984df102a3ca43d893dc827b179c13c861d0b8a08143ec815d00561574137899b20a617342e784e7026604f40348625128909be0ae84410cae50fc0ae84410cae00ac3ec82791e52132c4bc826f04f218742e2820502ba00ac3ec8f290ee632ac32b855d27ba173a2e2c7d902ba00ac33585c522023ca23ecc61d02ba09e4015855d0bce2fa45ac90530b9a139c4d3875b1a0e137c40a87b11c3a24ec9ee87d8934f266c0ae861d0bce414c5f482790aba269c10289bf288604f43128080937f18744d392c317d1269e30e815d0bce15745ac8be90cd604fc016499b8c3a15740ae85e716b21734273854717d23c64220492995362a8c70b8a9e888318742ae85e7088224a40ae444182ba179c2ae8b590cd63edc22049819a7e4e6a26fd05309bd24ee2ae8929a0a64da4a0547d9a98e19fa351c2011d8d110630e815d1e9a19ac2e2844122d117163b884ed174a1712279cccd11f5137e2e6938b0b9d11062f88b5a84df4eac8a6415d8c3a0574220855d0bce173421a8f650af905762ae861d0bce17345f48cc5005609bc5918b2f0e3a2ca426f84f30a863564a23876902ba18da137c26f088315742f3844084df1874279826f23fe37f2279cbe9027e15742f385cd09be15142a184f3182210ec35144df8bce4f5a137cfcf125246242ae861d0bce2fa42e6813f1252331409c814104f215a42d4826f04fa1f6459b90c50d821f244a6895312aa2fec6178b8d106641cc9288cb907aa1c7417d872328824ec44d8907684df137c206806909c209bc4cd4929998a49ea40ec04904a11bf635a86c115991a760718338817b0dac05e426f8622004c137926b076d189e23793f708e518960fb8c8a84f3157413c85e70c3a2fa45ac9053239e064c2638c3b193d09e63e1855d0c3a324c13c85e70b9a19542de8f82898b1b4c56643f38d922c42161ce3f09f509e630e82790f861d8440a4279a6fa40cc2ae861d272900fe32a84a7215a00fc3de420785d61e6a01fc313007d071636686cf14d102f61ea84fa808f45ec1db402b80561a743df855d008e19743b580bd038a18943138207216e4af42628712838b1dac32e87bf239e20741f984c7193e1a9492782c30389081e02380bd005615745bf876b0cba1efc3128627139609e485b8583271e02dc9f940bd805615745bf876b0cba1efc7b1866b062617144f386fd040d011e015869d0f7e157449d86550dba1ef4494867d094e260440e90e9257a170405e86ab010e011c84d49818c4a189c2e049298f7e1574015879f8caa1ef436e879f062624a249dc93b01ce354249dc02b19ba24ea40ec7751039254632a8eb892871d845ce493b9f3e40ca494cc85007d1bf6312862700291a06a5f8a7a8c5b0f54a0445c58aba18943b884ed1bde175433193f88a7f190417d912b03ca522a21fcdd312be44ca149c0d70b0109561c18b3b01ce1f4a075cabf21ca2b0a015c2550f7e03ac2ae8f630cd648f40158f530c3a20543b8862c84ab1efc6ad87bf00563d4c07586250c4e) (ReplayFast.packedGroup 6 0x2ac40168acea0ef2b7c54e8a6b15c22a140168ab2a0e709843709067998a0162832ce1d1acf3fd496f4c838112021c3c149b7956e105455040bf817e0202453ce6510311f3e21c84708bd7458455387e91601142e3e082fb15191006212910e84c31fc42ff87cd0f821efc13087f10fe605bc123806908020ff48b5829505360a643be90eb0f3237b439c85fb0bd631bc3ea8351099238ec28587cf0b8a25b44058bbb103a19043d788fb115e247417b8e17279d2076578860d15fd171687588a10b8a1d223e7cfcd1039142e0c8822f0f06006c45342478dce320c4db87b10f9e1fc43f9816f0532118c034850d0a16359c12394e0936f1b9c4db4c838dce098437387a1195a320a0c8c2c5032141668a0806502d243fa829c439002141463179204a09b0b9c21b8472a09329d438f8a70992b1ce416e49b3936625dc64a8324a07314b47454ff99ff23e324b8c9710b6140c6186830f0101286e30087f080172fc43f887f3001605bc50d40d981b20202732c6211cc940561c19098a01f18344055009881e376a803c72d1cb5400ea0188029ffb195c73d4f8d8cae1fcc3f8816f00d20a6c6d38f8c9ff31fc45d488378a1a20da732c62300210c4e18980808cc3006c3308e649fc3195c33e867f1ea225a4355ce8b0a5a1c4a2a8c55113821aaa0c7c78f0c7a063c3194fdb8eba1d7c0084f61a24a3d82041c08901053f4618583bc9f8f0c0c7c28e369f7f1edc7dec7130a5a1c5a7dbc0ed18f53ed60cd80109f2714342c04f8781c205bc2bf4f8385aa1b2c11d411b8706038c08d4f7b8e4e2bf26e5cdcb16053dce5698f7d15ad23ae6e58afc8633245447588cf175a0c642ba4f6f877a0edc0c984449edb0e2c6f34f6b8e7e3a327b2c507225120d6188883524353d7e21e843b00213d3677c857f1e36036e06d80809e931c9c9078c409e7f09d49f44f298ea6109c4014e958c963a5278cc439086e0042783cca315552cfe2568b3f01013c0e2ce8ad49df737f498e4ef9a27e4652777cee31dd719fc33e8201095201a2771c0e51db717f42bf4ecda4be2cb275dc7b506611dbe3b6876f00213a9e21980108acb15942b180809c5b1cf45944ce186f238b47d68ce09cef0f042254e718eb21e62736c6e31b1939668bd843308e1393e57385d916091d8e3b287630021391e32e8ea69c471f8c3f48afb00562bb270eca51159238562d18ada9c1b2cbc0748b3097972c645e58a769c0b0c0c54f4dfb8c16477a6d5cdab0c65071e0e382289bef077c00289b3063a055c72c4df1806a00dc84a4dd990020acc4024dd78dc21b940474c1d870a30726e9c891104604ac9d14dc38aa63c2267dc7bf181b390c8688b6b8022289e31090d283a71ecca5a903b01c6074c89f4a0f8ffa36f2503c657136f1fc433e850d190525763c48456928f2d943f983c11fd6255c44e85a315362ac45ae85a30ae62b224a2cab71f6a29ba49fc7150e261e74248854309e1171645588cf0c82171249ec7f10e261c542ff866309e1021671788170a662062041c08b08890206042808301020042487c55315691236732848d0d550f86190831d02ae0a3c1f0451998a61d4428c8696921b1eac17f8301104e3a4c41687530d2524163f2893e906f195c7b7418392962d7410b836312a62e3436186930f560d2c1a381830c961a5c108888b0b3603d407b8ce7104220dc7cc48c183be3a9447d42f589f216da0bdc36b0515010637189b6807b085c4018cf9007725b43d5907c80631bac7f5949c805b0bf481c401585f63032009c06729c100460bd8a07008225740088013002a00b48cc8945007642ec01891a50f7e0bd46a88f5317ee4304a6086e71ba6283c10b84bd121e31040f28641123a2494489888d0ce6134c8f0403b82f6281c0088013002a00b401d85ba806300b401e817b140e0e0c50782fb0716374c1a890bb0836004400980151b8601044ae8905118200c466e90c1042e0d1c455828b128d00f685d817b140e370c00a80130022251c6e1801500260044482803b118200c401e811b01c60304507809d88360d4c17d8c8a80830104a608785005a370c4a280150026004401d803d1d9a1f543e887b10f821efc86091a50f02466425e873f0b3a281c08d85bb01c642ec507841b06a6248498c821712822434375809d0e250106a608785005a370c00a8013002200ec02087b30f821efc86091a523321cfc2ce8a070b760e0c1c58a272176283c6e990cd083624f2020cdc3002a004c0088041128f2efc4a34a278bf62dac2be8115087f476c8d44041805a53040088013002a46642ce8a0707160e0c3c28041087e43040a18fb6887f283c6e1802d298200440098015233216745038e5321760f546e982d505f600f401d8b930f9a1e144a28687097a085c21f87f512b2324c2078a27028a154c86d894102c6195c34184a91d1613a40344b9381c206b408b4b6b8bf615fa016c02d1e5125164a290c116d63ca436094c096d725148608013002a00445b5801d0d7a53025b5d4c1128a430400a801300221b1448691990b3a3f3450349458d62004c00a8011005a39dc4a2469b8fc2183439f869a8c9f155432788fa849f03dc5c986970d2a1d0c75d42098a12143431c409d84120274127472986ce0b540f2841b18f60bec67d896d1866083c45088cf07a20f4c39483210c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bd43068cf726e229da00ec345165a007408ac38b175500761a28b2d0b0e1bcc0c584a709521efc7a98a770b52046c54882fb15a6161c58c801d227e04545908af50a7f12f42a9853e822b289c74593b51cca53c4008401d8f7e3d4c53b87d10b52062c08d8a9105f62b4c2c38b19090e04540d6857f00d22bd42a48561097a007429f8b2104d63efc74591d08a7f1924482932a890f18dc31e86210a8d0d16125811b0b0e1f8455f841b0ffa2a441a982fb16322bd42a9860d068233dc4b58a770dd63914587424b9ca639bc0c58f4915ea046c5488fd3204e2cb40c582fb0b0e2c642a9824b0c822c3c375830f80960a4e1c4853e84971ac45698b1915ea12f43d883451e1223ec39c930f123a474c89586eb14ed062e1878b2b03160e243e887b30bf615f20c5c30f1656062c2c38293115230bc1254293a2de5152125c30f1656046c548818b14ee0d5417d824b0b02030418f944b22de2aa2125c30f16563e7c08d8a91031629dc1aa85871632092c14982fb0a921ecc2af8d0d003a121c66f8584890f157c301860523a209ac7df84f0861f062c02585871632092c149811b15222b4c3f58345061e121c06085811c222bd43db85490abe0e2425e801d157e0f542dd889d168a344a2ddcb1914ee085c17d891b16ba21dc34b94550c921ce49948b20890f046c548818b14ee0d542c38b19042e092c17d84870f7e409c55f83d5063e228c44e8b8d16ba3d2c20788170e72334c34b453f836216ec6c58dc0890f27d408d8a91136228d4596809d157e394c3d9857d0bae0e247a3818b0fd60d1453b835500960bec8e68f890b7639dc6e0430f82362a442c38b1914ee092c5698b0f0de60d543e687b315ea12f429f418b831615f42c085d70182121c2fd8b2b0fd60d1418744878dd636bca5f434596561f6c89b802b16050c3e08d8a91068a18b455f418b8716333a08dc0e30206046c0c585810f76157c59e801c8317040c08d83831e8e038c1c190a31d022cf40fd8081090e128c7c380688237005c00c830f0ac20a4c850903b03fe143459f410381c60e0c0258c431a36046c0c58f810206271c18784a91d023e8419a4f8182360e0c68d818b0526040a7a4c0e7160510fe7c0896c868b3f4c2c3834503a61fd21a2cb2b204e2cb42c38b19161e190456986b715220bec72987b315ea12f40d8843f160618342a9903f11f623bc48e8593068a3d2221fd0d30bce321c9ce843e9d370bec32083550d723a6a671c6b9042e221c454891d12d608ec38182150a32338a7efc21706aa1ae47ef50f382522dc25fecbfd1e953ede3208341207e25b41828307115633cc1a6941d188135261ad82fb21fd33de5968b19228647b4677ccf717051d563f08fb68e9b01d403b87548b0f2f745968af5146a27d44d88e55157e450c73c8b0f21e60d441c5838314ee2a4417d81e51bc22cac5698c971fd62aa43f1944b1376228c44e8b8717a22d74458849f19de456c6a48f1d073603dc2c48587104e084c12c880b08ba20b439c874d0c7e1c4c59050ff83ca37825eec7c11ca62f74a3c90c497bb2f745958f6d1cf22c3c55f8a7715ea00ac58185530f821fcc1e094791642190c22e8bf71521117617d81e510ee11725eec7eb28f22f7287dc43508dd43ce3e087d09bc30a2c1ea8de0925f066c49750ef99261f4a876c71f28dd436e86986ed0faa436c1c5838121b943a6540841b152d43764d18c870bce500286dd0d321af337402c50d39f9640ca61ec02b187940163e09004967b0e0459e50c5a18a00ac9159175252d43365b98e64a18b43143f24e19887639923f2ce190fca2c92862cfeb0bd534360168abf15222c0c53b8b211b3a0bec482821722da1924454891d165a2e0c6868692a03301648628d9d21a6435c80c89f114ea2c044d682d5042e1f441c68feb020a43345538b57116a231c1e192cd089a3f1c09581250252193432588232889406686290d321ae00b4a68873b0c92406486c87af10ae26145048a69096e12ec45788b7171a1a4c0be8feb14c9435e5319019151d434e7f590eaa18b2a0417d90c4a19b22ac467864928a22a9a863c2751f7d43165339019157917d639f85f4807b1a1c5408a63152e3c0420d803ca1830bec608c367182130ce17d841b1865284e47c8a129b5731342938daa836752840d95059918a3dda0d9d14120b206ca469c7cd11a61f423f2c7e5160d42fe3b8877300212f0e5298aff15ba2b2c5448bc314dd42f65728a6b15c640645704d7d9afa529454050bb94de183453e402d96ca00b285bcacf14ae167457850af94d2522453650ab8b8e2a1a849d09314d142a62ff83fca14f10447e3402d87fe00b2849c5a3148941de57f854d15c141ce537854d14d52f663d687a90aa62b2c5378a530b8e2bfa4f3cacb127f167452944cd95f6154c5844261852a0a6449f4247915a2e3444588a91226190410b912b03ca47842668f34805b2efc7f5907304c21b843768247005a4d046378bd913ce2b2c3f4907c97b32b743f4907693cf521c5ec86410b2a279c55a4bd9a1d62a3457f8abb14e61d2498d87e91b3a0f0c44e8bd9116218fc904839b0eb63d12016d07318de098437086ed048e00b471d907720fa1654844402d952e2c545578ac514fa2c7c726802ca1132bbc54f8a87156a29b40168af0a0fb2b345418a9b14d2) (q (ReplayFast.packedGroup 6 0x363429382c710261e0a88dc59720a9445689f8854a21f1da437a8798a20f150c8bf4c0f85f6303c4ab51019ad6399440a50ff85b21152871c1ab0f26151472c50538c46414a801d0550fd641ac8018cdd1c01434e15c8010a1431d8c61d86a8a033066431d49ef8dfa27ba7e4c7991bda1e0a7a5ce0119ba2c34a6d90550b3a41aa744c6b11f92454a586c7c7161a0e2c80c4b0da0922c2c10b87eb244e2c2c5868f4b21420e241c58383034a1de474489ab243e00ac6bc90098aa62bba7a5c7eb244e428448e88a9161648241c4838b07062ae40d2928507521ce4a3790091e9542863f59227203338043f58e5f0fa21efc90f8fcd1afe1f543588e88893b1d8c24e9018a0bb169ca6d50538872467280cc76329d600427cfc7250e3e539a7c6c59b20a90c3e80c905520320c3c913859b20d50c3e7cf830f1f19406653d901906aa2a5280cca7b1f1a0d8c913810325e5400e2cd92269f3f3e7c53d835b15853e8699e8ae89f3f41247cf835b15713e7e824871f06b62af27c6cf8d14f60d8452f4f8da0920d84a6d4f8185da01a27b0ce65103506465218191038d3d363d9857c8f9f06ac3e74c53a2164814732406198a61d440304f498dbe341a7a3c35905f61c0a5e4c7511791371617d835907ba37145ff4f2f883605ea794c613083e2012783c1b11839392636e86551b4f19fc60fceeb040207e459e4c178dba1954775465f9c1602022f5c5eb267e2a743e087cd15361b9432f85eb1cf22a8c66e8aa9182e2abca3c93f4982f17ac73c8a7f0f821f3437290e321d629943e8835119ba2aa43fe8c17155a2d943f98a990efa0f0464e4c178bd639e466e90e0954312142be46158c2a307a524c6bf13a32e0c3d58cfc8bd72a6c54f85eb0b2a2a722f5ca49154217aa32fc103248117ae5528a4914ca27445548a7f0bd62abc2ff8a992486292418745ff8e7e1afc2ff45eb9492299455289d1042e197c9219027182e17ac8e04c1795522a6416a8a7f194e2ab47108959081e271a4e8c65f0dce35444e88a7f14922a8654f8a9b020648fa4e8c02d155a197c3738aa51492299410b89d1153e39bc97049d1955e263450889d115321df45fe4a49953e2a841c090eb14fe0e2c524838715322a9432f86eb182e2aa425f8d51155e1df439f9002982f292454c898d142227440168aad002a36f2550cdf50cbd1ace32c80808cbf2a8454d865f0d66490232fcaa10cbe305a6bfc9af061d35a63d98e9a982f2a7c50d802d155a2abc4c68a1113a22a8437689af1f9a1f5454c8a490702005453f4aa1954a2a8c53286b926822a7c3208a9b097a16748958a49123a24940818913111a29fc8718fdf09a619ca50dd0e1127b2ab45df934083931efc0e48d5092531bac33f46b3954a12fc7e68aa9022a2abc39f937119fe1bac4b68cf312511a363d5868d069517fe1b382fb0836085c5c18cf9115a1e8c60b45eb96ca3c1c3f885eb15460ffc0158aa1153e154c3df85fb153a35fc0168aa9097e52fc73c9019154917ae01692a6897f17fc25f8e490bd517fe556824b0056280a25fcb651532286c557826107fe2aa453f84bf15561fc4a3c87bf127a17fc2fd8aa50e723e3454e8aa3128e1acc5248f5314c912fe50d8aaf00561fc430085ff097e2a8c32b87f3127a0a5414d87710e2e369c27844bf8fe217ec54e8a1b155e2d941308aa915320ffc53f83530f4e1e8c4c68a1113a23ca45a0894d12a625546178b8d106635a43f9893d07821ce43b587730ee232a427d8aa52266077c0638691287205cc395884b097e208250dcfcb1c7524f60158a03155a1fcc0158a1b052a24f438987b123710986015875b0fe218042ff82610fe53ca63668a9a9e3f1474153884a87df41c4391883f07de0ddc4014f1b8ea639da5b8c73121222dc269dc41f1a753a063a38e77883a200a724c02b252d384618080c70641382689f857c9c0715fc0a280d69b8303743de4b9f86b62e7a127c0f9049d06861b981a0966f1f7459b4bfd86a62ff26d7c7fd29911bfe3ef86fe82130d840844d998ffa47b26c5c7ab1e5d30ce1a98c329a3f00ac6cc42c3862e0b0a68bc02b1a3d091e368824688031f7c2004d0d81ba3d32678c3531a2d2cf606e8b3c8ac31f8c79441d7861a075a2afc76b19e105162af8f1a81bb157c0a2408181ba020209ac135010104ee09d808081a7034c04040d781ae020206ac0d5010105060a08080816f02dc04040b9817202020a2c561010102d605a80808143028404040198032051207fc01901fd005e00b814499ef293c529898f14bd337e53785d914d5334e6a58ab6999f046c6314cc7803a296a04fca6f013e2bfa621ce8d097a331a259c4b3166530a64d889f5146a2cac596801d1522296c8a18abf24aa2b925b5cab70a9a2aca5a2d23900212cfe3df90d1102a20643b89052967b17f47a64a279c06292c1b08a66941f2be45788a9f14da3c7c55a443b8f7e271c21e843b16d5075e0fc81d6938f1efc72888170ee63992302cc291c0e0202301c60d22cd16ee8f28ae08a27007482e43459fca3d8209bc137010103665d780d906650c4e2898696849739247048aac83170cac8d18ba482370c44189401da90a046c548824b157e0074581802b165a28d44fa89b11346030404e8cc51655007608d8a9104962afc1a982fb0b0e00745078b2d0fc2) (ReplayFast.packedGroup 6 0x5f46a8820b1ca20b1c0e487670f1e519c00841c98f7e1f446a8817d03921bcc1c381b3011236aa105c17d1cca1da40e48773206605f43b9876904162efc96f93590e361bba1c6c3c107960edc2f5417d84161efc378817d186212c46a887d1070200ac1a8838d216e51e466e851f02fa12c42a783ff1de1153e3df86f102fa30c4258820b1aa21f441c0802b06a20e3480190b6871b17ac18186b10d0e1904379877f005a10442a78a03071a17161e28a03082219043438303042e3b9c6d088a9115a2f64459888b15da2b2451089e114a21cc41ce85590ab6010c0928812871b29bc5228a6d061f154c821417d871a05f4578838d02fa2b3c6a887bf061e1bb43fa845d8b3a295a187c02b071a05f457f85530f7e1bc42f58a8d061e2aec1e1931b0416446c6a886f314e61714016845d116a2c7431f92090d5f3d14903430f871a05f46a887bf0fa20e1c379802d17562c744e3831a82fb1efc3e883511aa22cfc1c686f10bd6082c015864102fa409c1c386f3005a2eac4e390c509021abc1878af88d5f19045ec885710ee2e3444e86af14d2273c56b46af897a167493144819506291c8558a6282fb082c32087bf1aa21bc42f5817d15062a0424086ed14c650bc25e8a8689032a0c1c687bf0fea4de20bec20b0f7e354459f838d0de200ac24086ed0fea05f46378bbf0d5e154c6e5417d8bd64d6432092b50f7e1f441a8802b082205f45648acb149a446c821417d8c821efc3e88351127e12ec25e84b71c4628844ce88cf11f6429c45a88a902f924fe20883c30c821efc3e883511aa21ac449f8e2314a228844ce88fb21b2303c83588a920ea4b3a49fc41100562e743f4893e973b410c96e8727177e297a240c20b0f7e1f441a88d51167e0e34378802b090200ac3df86f10bd62f743e883510aa62e725eecacb14de2adc1238d74973b2b249e78ab5048e29b2240c6410de600b42a78a030d6217ac84488cf10ae23ec43b907d116a2e1c4458b8d1152227425e8f0918da1cc433592bb128a2ed44e782b103be079c53384111e3a4b340928e5b16de125c7258480967f1efc87586f1902e386440a438d84160e34a3c8d510dca29d466e8e9e871b082c1c6947919ba147a1c6c23128f2082c3df8b3f005a20543e88e650d3e0e343f88bdd0bf61c6c3784b3fa8f23374819420b967e376c39c8b3f138e082c82a87bf1aa21f4481386b106a20e1c52a877914e22dcc5778b0b241203d410b903719f92cfe105802b15fa446c82a8a8b081e10d421b843921d639940088b3f173a31343ba90090362482452a904915dd2e7610584371cca2e725d5c43708720044732854326622eaa1d1c31b16250b362ce8acc84171efc80382cd041644043b3919e859b0e8c2f59055200e00b4589928315162ae41a9877900562bf488d89a513d228a43df8d5111a633743768105161629c4a0a88a9115630bc4598e95118e42c41439207259a06e472d8125025204ac411882710de224c39181a304be0b34226511ba18a1fa421d84bea00f401c82ecb130fe22b3457785fb28e5401e82a8ab9250641741d19007200751e48015007961e41742f5905515160d4c397802b15fa1f6c3bc89a513d228a4585895f06361bec804906b0c96193480388a111560c7c18e8cc90146207a803c7db116a401c966506b86a61cbc7e388fb119e21dc10e821b118a22d444e8cbf07360c7c0a8825f0e5a3da2804c02b20122bf282ec43b1c01415625892b6a0930d5c821502b8dce40aa80ecae1158e2b749228a8505fa370a7fcc59d15a5002e0058ff89f1b19244e04f4b95961fa4a124e8786aa0d8452341439aee022c04381429aef3a1c2a849c19aee2b420a1c9c102853a2652980cb15b9368610b90a68417082c6d04b7396e636867328e509ad3023c540493392663a3218dc31b20d50ac634a82b10d212c3620f901c86371fac18d8f8d244d0c6e18d9054816302c43f7481383ba08f21d4cc930f990c6e1878813200648243f584bd063635e4015921f27b60ea44b68cf32256436c82443a98fd600ac90f900300b2157486288050c124e2218dc7eb102612f486290032412154c58690492256167448e8b8d29b625bc18d921f11f61efc17d8bf707512c367008fcd1e950c6e18793db06350c3e82a87eb061e489c6d08e01135e41248358e890752204c8019209097a167489594db123a394c6b48b0c9d1341ac70087eb061e489c6d090551d123d2e2ce94da9d1339bc37681029b431fac18792271e961c7c6d092eb20d5372617d81e519c623ec2a48e9a861f41ac187905c93df17746e44813a0064b02187ce0120061fac0d8911b1b42204c88a885520d6019c17685d70bce27bc3f2911d061e4d541e08fad1d122ffa187d00320d627bc3e38e010fd60c3c37a8bff0f323f241e082c708e144763f5911b1b42380440988550bce1f94801906b13de442c2a185d7222a0bb40d89433002210e43e78c1d07820c3c5ff4813836238043e39003102639941738437183a443a409ce01200606c44098609223636843e387eb243e47cc88e830f1a4e1ce4892863d038644fa892c5450a861bd4025879905da0b9c034801103322e4a88ed1f30fd6487c70090030362204c30482ef183a267c9aa840f03362014008896d1ac2253c2a287c91f5a3a261ac83a890271ac48a98e89183a))) (q (q (ReplayFast.packedGroup 6 0x3fe67e687270b0d33c62b4805900de01b403580510126013402783cb05fa0c7c191835112ae281484c94e703ca28243728e6f19e22852511c66d1445387e70f8cb89fef17745ff4f8d80ce018c3034f458e5a42146744ef18056097c2f38c3c8993097c1c084c89d6f0f145ff4e9f8bce0162728d3a1002139364c580109c97097c53e836f166138c636d8d069c5f1b8c6834e2387924e8a70fc5d70b09386643f81ea9963179c09f861f1961385606b85809bbf006c3328b8a9bb70a6c0b580689b9715940a085d327e22d5a6d5c41b068135d64008603100533263938f56842b08543a9841d208d329e5dd860d1b9531c689c807d049530fe52d8abf0ae62bd2301c6031ab92e1e6ef8ada8d571aac38b4b7b8f6e387c06e496781821612438c0db0afd1ca608d87bc880707dc034439981c6280a148ce9b1239097e56c930b04be040c394425f95b229f40a48b2d19ba2c7c362802d1666012c54b8dbd0dce2c540f28afb097a30fc530829312ce2b1448e8c2f2161067e06b857e82932b640a48b15261639e458f8afb097a1e1439e800b1666195c53e86d7009629044de8a01042e30fc5308103152e36f417d8c9322722c24266945d0c9619341498ac525220b541488419082e067c6a18697169e1ce441187110e264ca4050826d090a2dea0cfc3d506aa24744928bfb115e20cc65c8d8b08ae177443881a28017329c00541498f0a1cf437d8ad914fa1b5c02589bd14021c9c5998feb16ca1fcc1ff85eb158a0f0454b82d503ca0d9c4dd88a3113a30bc5c3888b16ba22c4462849f18e208ec530877d15f633241078213089a03bc07b819f022e2084004816b10da2254201940504fa052412f839899f706ac72c4cef87fe46aa65bc193002d30561858e1f0c09302e1c481b108e611bc8f1829900d205ac5d5c04b1d6d2e2e38987170a5a13c2580c0851c9a44e48b784be81d31834074493392661e3253ace3b0bd6023c01e49ad8ffa2a345438a8921d2298c67783408e7b4ba45758bbf24b11ca661f8a608ddf2fc42f5444781164af2199cb8b0f8207343e6424581020cca017c8b3005d073622381cd177e0912223c2451f962eac223855315e62eac1228fcb088e154c39e8af4888f2c0c39e8b00839b2eac22387fd039a3bfc4d686ef1756111c39e8728935b2eac98787c117ed07365d58447062e1ca40e68bab0e7a4c3c3729156839b09146058bab039a3b82394c01d20b507362898bab088e1ff498786dd039a1b941228fcb218a1cf44f889ad14622c045798a750c1a1ca25d5c0851755303e0f28a6697bb154c1ab82fb20852eae5968b2717561b7438d81cc848b09145c5d30f171602145d5cff7163d2e76567873b15a12e2e987808516592dcea4b8b1c945b2aec4f68a2d135236946a449578796255a5b6c7590e252d5e5ab93e10b9e174c295801096af04fc5c54b4587b60a347894b438f7615f2453c7c30d3e229a59fcf2910960ddc65b4ad38b3e292a501c335040230542c08333094e40c219ac77f0669271e068800526a5270626e85b092c701f43e0903c927f1f843a286111a4d204e25e8ab08d67196c359477f8f722d0c81847779cca2d122d1c5a315091d0e3f0803d951a298c3fe8a910d7e00f226fc6b9042e08547db420b8bd6082c92e443b89be29c2110cdd70bd5082e04790f6807b2a045468d9d007906ce259822082fb47bc4b688ab06960d2420d94e51b49021604290c502fa06cc3df8c37003a2fdc3e883891aa21bac73c802b041610ec3a190eb0eee2bfc56785530e3a2c745df859521791dde87586b10ffa1cec3248777177e1c74a34477783a251923a1c7bf02fa3fac21d8c370366007473c91bd02fa3fac21d87bf186e06cc00e8bf7236a05f421d820b0366021486287bf186e00746a886eb0d6200ac3a18a6914de12f42a992648e8710ec3df817d186e3fac10581b3003a00ac38e8ad7160e0bec29f443b841605f40d98e79010a43143df8c37003a2fdc3e8838906a2354437586b1005627c451889ad16022b4453a8b17157a2a3c25e82fb042e10ec3788feb0e722c9434b872d0e5e24744928dc317f622bc6c58cb909631774421443b842e0bec56884bd157a26b451889f1218a17ac5ab83c31aea50bc45488ad0c96193461788b3171a0a1c718839b2262350c6e9812912c5082e04284b115e502160be81b30f7e1f441c48c370876271c32b808524c2082a258c17d03661efc6a886eb14da39e457887d1071230dc00e83510e3a2db457c89251fd622bc9e7445f9ff2331a0d9c1b3096233ec3df817d0fa239e461b88151ca2433c22f8c4c896305f40d987bf19f62d9461b862124264d64721871d15a229642ce94c4836705f43df8c37096210ec4e386571c5e498473281b2896305f473c84b115e205f473c854f94ae167456744b1a56a05f46a886eb096242ba28fd48914d112c60be87bf186e12c45798af50e3a29445648af9177e3852258c4b1218a05f46a886b11cf21efc61b802b1382147c5658a4d15a6154c39d871d15ae3fac1ff8bbf0bd62a0c80e82fd07861ebc5f28f8a8a3f27040be87bf186e147c2f58feb24261c749ac451f897a50bc258c4b102fa39e485b45098e8650c2258c6491f1a2bca0e4c069227e18cc284857c82fb05f40e487610eee1dd45b9820b9cca004404494a08393) (ReplayFast.packedGroup 6 0x301c91145bb855a0aa42dd87d1070e023a2ddc143185e0f2c17e84b9063e03044d188b30f621ecc2c08425240e0c6c12c86aa89730ab40a182a911662fec18b83510faa1f443d884b9084a0d5c9038cc704b227dc70085d70e2e1c4c7a68c93207112e61a887d50dd6012c149856c855b0aa40a184b9185e2fec3ee83cb062e2afc3f7871d0e4e175c55e8ab9028a195c1568351011e1bac6c7867f0f6635f40f9819e855b0c5c5da81d90cfe1bac6b442a9897230bc15482ad15721b9c3ea8351176a16be0ec85ae855b050c66e84b905522aec61787dd07960bf432088fb055a299c1aa89ce855b0c5c7e68d7d156a0c7c2a980c113462ada154c14319ba114c4598c2f0fba0f2c17e89af1afe15b45da831f03b203044d185bb139e16bc57e82ad13d2110c21282a9240d16be3738bd7186d0ab674a8e9716163ff458b42a9985e26bc6bf856d063e02940a581db018207645e08ed1104e224c39189d305520ab41a388ab12da202c2d788fb0c7e39ec4d18bba8b7730bc1e582fd0ada0c7c5da8bc108a622cc3ee8a45139229cc5378443084a030c74a9207050206e472d882110f21cc40f5456d862e3a1c1ab8a4489e701d409741438ada13cc02c87c10bc616ec56f8c090dba19540a145bb8bc615b42798059185e1c9c57286e11cde26bc52785bb06da29aa2f1c56d09e601644818727185e178c17e83cb1baa1b843728cc71f1629da481c56d09e6016461785e321320c5c3ea86e10dca46422f1c3cb05fa0d441c38389176a0c7c2dd81d9019628cc52a456d89e6016425c8c2f07960bf4559856d0e4e2afc37087d506a20c7c4e780cb14ce3fe4525456d80b21a1c1cb8ab91d56195466e8abf0e3a2af44a892950cfd13ce25c8bfb0fd613cc6698d2089e715b461783cb0bc639542798351070e2ed40ec85bb1466240a2ddc3cb05fa0c7c5da8317139e3aa45f344f38ada178c1e5909912061c9c72f8ae509e626c44fa85ba92072fec4c78ade8bc730bc2f183891cde42643708c888bc72b741e582fd14a63a247c5831f14de0d446f3456d8972114c617856d0bc62b7457e8aff156e240c4ab8a529207268456e87dd1cde1b9c6378caf1605178e2b684b9185e0bf418b83970bc62acc56f8ae112061b9c7378a4f18de0d5c4828bb515c607647fe49038ffa4cb43758e6f25bd178e5fd83cb131d15b62b689a915c227b457f90770b771c7c398873308a622cc61787dd07960bf472b8f0b0c8a19b472d93a31e1e3da22b6c4b90fba0f2c17e87270c8223ec5b584f315ba2c0c2b689af20e515b6617891303ca1ae42b6832289e72fec2a68ae51a4215344598c2f0fba0f2c3f582fd062e0e5c2d6839d135e103c5f38cdf1816355c1b68a4e897322cc5fd87dd05fa10547ff920718ae096427985bb0cce0c6c25c88070bc62b8402c864120122b722f1c41511662fec2dd86670636178c17e855d166e315c0908fff0bae240c2e947d38fa615fc1a88dac9207199c4e145e397f63ffc4598415240e096427985bb0cce0c6c40385d718ae112448185e30f621ecc38987170eba3a2c2be49038cce30bc3ee82fd062e0e5c4a2901d0e91178e4cb84f2897311246178bfb07960bf42b484b9131e178c02c88078cba2db22f1cc2f17f60f2c3f589451f9a33da2ddc4f30f0a2fec7ff88b3082a315c0a7850105fa0f342298c2f07961fac1a98bc1176a0c7c42381d912561cd437d831b1d8a178c2b4856b00b234dc2dd45e397f613cc3c282fd116610541e68fff0a02114c62b814f185e0d4c5e0884712561cd4903870500ae240c2d5cbfb1ffe22cc20a8c57029e14043ee82fd11f616b42f144f397f63ffc459841518ae053c280920705fa0f342298c2f0fba0f2c4948023014a211c421883f10fe225442e886509e6201c39385ab1aae0da406891110ad604bc03a8f2511f516ae0dc85ab03d5201e57284b9198d16ae7ff814f082a0c5c1cb8231239a1c7473989d3118601d43a38bd1025e16ac40344f397f63ffc28088b3082a315c0a782fd079a114c1e587dd185e481c494802310862174423887f107e02942b480d106d22ed40dc807303d6288c39389f509e62bd2494c31f06460d9c1b480250372331c42387271c31114e61783cb05fa024c04a8bab143a365451c9027142a412420a8c7f08a628d446187270e3a2f445148a3120aa195c060831f06460d9c0ec8929141131fe8138a15175628746ca8a39012a024c61783cb05fa105422988c317a240dc50486ed20aa030463f831ea0ab28841a089a3144940de20a806f00da01ac0288093009a013c1e589bb06ce28a45da81d91ffa3b14a7488cb1d39409e6ca8a39185e40dc8138bb5135e28240f28a290dce39bc823ca19144216745025037a06e030451a8bab143a365451c8c2f17f61f741e587ef0e3a1c9c2eb8a311452195c8238bb503b219fc375808f20930214520504786aa0d5c5048a05297e40f63d9857ea06f365451c8c2f07960bf418f832306a207648138a3506aa28243938a290dd62f5c6c750279afe0d5c502501d8c8240262d688faa00f1c9c51a500381820c8c0ec93030d0a195c18a4f31985e3cc26caca1919e3166c5104bab97f634842b48c2f0bb228946ca92cb147201643e08cf10182032c5028bab145230dca5f808e975730bc7fc8a09139e26ec1a88bab1429)) (q (ReplayFast.packedGroup 6 0x20a4423886b10be22544e3856b018e23ec0b792c70533109c2148f2516b505be9038c5709e63c92088cbfb0fba0f2c2f180030f0a1fbc280872f0e3a114c4598c2f05fa16a44c785dd1c9e2bac4cc89dd1052211c421885f112a01cc02d8d5706460dc44e3405b97f61f741e587ef0bba140422988b305fa24a40b7400388a622cc6178bfb0fba0f2c3f582fd0056000c02d87ef0a020a641718bc1176a0c7c7a7828d1052211c435885f112a044466986510e3a15c40528413025e263c505840b15b5104e03a84130d5f274c90346519606263c5724111985e0bf45fd800300b60a641718bc10fba0f2c3f78f4f08a614045da828d00ae24b442185691e5a04444fa8abf09721f4c39a411197f61f741e5805b0fde30bc14c82e31e9e114c17e8bc10a022ed414685691e5a211c44a887f1052217c18f88b30e3a271c2b885ad11f6169c0888a23156241b44eb45718fba0f2c17e839d23260aac4e9440b8b3e0a62171c36b1f850a6614c8bfb0fba0f2c00185e30fde14044da802b160a17742298b290e5e211c44a882910be1c744c788b3185e0bf418f8e7d138d0a662f1805b15822fec3ee83cb00061fbc0158b050bba140422989b516521cbc42388951052217c38e898f116630bc17e8fb906d2271c1918b6b02df1aac47d405b8bc6000c2b88b2911661fac1cb805b0e3a2c8c1ab8a5d02de515c3b889c282df0d4418b81b108e611bc14c840b02de0b8c732863685c70b8c1aa8a7880b7178c001857116521c742b885e3164606ec02d8b1a83771f0c3b5881680b730bc5da802b0bc615c45828af70aa61f7417e88fb03762c8c0018b29136a27e422988f911660f2c74a805b051a1cb46e98e5b073a37ec2d9405b8ae2178c0158b0515ee154c3ee82fd11f619045888c2f07960c7c06085d71c9e1944045877321a21ecc02d85828ca3178c2eb8e650ca115c62b88e6507961f745fd85e30fde175c328c8551df515c63288fcf011630bc1e582fd0fba2fec1ac831f0ee643443d887b30fde15c4001802b11662fec3ee83cb05fa1fbc2eb88c11d1615f49068db88ca30d6432845278a4e18e2328c0030e3a26c44fa802b160630bc5da84b988a62fec3ee83cb0fde17743288ba0800700ac2298c2f17f61f741e582fd0f0a1fbc28086af09721bec392831b10f222f45e08bb5063e3d3c5d08057125a24bc0018b0913ca263c4ee4b098fba0bf43288add0ad6031c7ce88fa80071c9428087dd0006323c328856b15b924be35784b90df60c6c43c88bd13ee243a45ec31706a238f417786e9220e1e643b48011087222f2487cbfb07961f743f785d71e611946280845311661f741e582fd0ca224a447d487997f61abc25c86fb06361f741e587ef0bae00ac2f18c2f05fa24bc1a8835714ba06c442a904d1cc91abe01585e310f22d143578b230e4a243a497cbb503b23b14497490f8bc6114c45982fd0822481c62b825d16111abe43c890f0eb61aba5a2c879121e2fec3ee83cb0fde14043c28453116630bc17e836b11f62f047a78b451f4e3eac3828411073521e64878bfb0fba0f2c3f785010056114c45982fd1322275455b88fb0c7e2e3c3288abd0e26096443c9421073521e617e83cb0fba22cc5fd890f171e114c3f78501132227540158ab711f6194455e88c10fd6334c2eb86210c464e4c74580dd0af919463ee86510e4a21e25c7c75b0ec22af44d58aba921f00ac5c7890f156d2e3e5fd87dd07961fbc280802b0bc6114c4598c2f05fa2e3c727836b197a2f0418f8f4f051a15ac796884313ba24a25c7c56916d700ac2f18b6b17f61f741e587ef0a02114c4598c2f05fa0dac65e8bc11e9e0a3479688430aa627844944b6b9ece2c125a8cadf0bb22bf259bc64115dd27de77480dc8c5f1da473289f70ece0044317867e925f24bc5824b1793f226d45a84b0993f226d45828e970e46396a453c5e3185e2c14537941f15f9205e40b8815086e3992357c8b30fba0bf447d84110c7e1aba25cc4b9114e0c6a4a0d0530939229e2f188b30eb6270c4538f6112820b9c8878a31870a3bea4e1c40f086e481c7328259202620524a0c75b27b23d849db904c8973178c61783cb062e12e40ec8d571386250250fc6570eb61c4a4a0c359164512e625c8461887210dc0088e65220e150c230863a897312e4a1993d910361d9c4a0862f0cfe27de3d888188c5f06ac50f44b98ffa30bc3ee83cb05fa18847328769240a0b9c315862f08e60d4418f80c113ee1a0c2c2863f097127de01585e311661f741e582fd1d1623047e78b229387195c3ad871312d2255e3748d8c928b178c4da89f908a622cc9038c5704b60494879492f95ee2c6c2a989aa92070304481487991663a5c3828878925316b475281b92325240e2a4857e91831c5438882590f62343c1cd48799cb60e7a3e9cc2f0fba0f2c17e836b197a3e9c46045e3810a178a355c28d2342288a2f1c2a902862c5412f8727165a1bb46de45bb8b76050c5fd83cb010a2c244c78aea8b77050c015825f187a050c015825f0b761b943e08ef1185e0f2c17e855d0fa516ee15481431de20e5c02c855d275e15f223dc47b125d12e60e888fa8553050c6de81430dd60aa2156cb83042e2e3a154c08504bd050e6178bfb07960bf40a184b9063e030415487b31e710aa615685bb1cf20bf415483171ca6) (ReplayFast.packedGroup 6 0x21ac41f8281019222cc17e83170362030c355824311f638f460e840f240e315c0dc80af0b5a3cb409780711d5d0a065fd87dd07961fbc28080a9004a044422982fd13ea01cc14c82810ad241bc355924711f50a060888b0313ea178c1cb8003062e526c5fd87dd07961fbc28080a9051a009422988b3185e0bf45728f2d029e464c57a81b902de2c3c7a481dba006268a0b7c28d004a22cc3ee871f0cda4e8c47d88950aae155400440c98222178c0b78b2913ea296c03982990b4a2fec3ee83cb0fde1404054828d004a114c61782fd06e20324796416f815204442f184530fba0f2c17e81db053e05bc52e81d903ca2c44617836d1da603241408723073d0a060f281e113f200947688af70c9e3eaa0b7c5e3053e29741ab829f0bc6297461783cb05fa3b4c06481db02de02a422988b30fba110c212920703720a0453c82ef13f207646c6804904a242e40b982a10e621c8c588839f98ba2c8a150c0251052210c355886b104e23ec2ac812e853f30bc5fd87dd07961fbc0618359050b3d3c121c7dd05fa114c054802517f60f2c3f785010d5623ec2a4828d185e0c7c2b58f2d0532243c4ee40c381522fec14687dd07961fbc28080250222114c4598c2f05fa507c212836f18ae0c7c7a78fab050a15ac06141db815200940888453185e2fec3ee83cb05fa1ac40ed87ef0a020a34121941f084a0dbc7a787c91f56253c42642438bc6090c4e28a45053238bc529429981522fec14687dd07961fbc280802508a6016c25842438b4a102a0edc16f015200942f1845311661f741e582fd13f229741218b0503b629e437486e316222c6c0f381df1d2a190447d87311d4a396c449871f2745076e2f180a904862c143588453185e1f741e582fd03ca0db458880c91da61b6c14c8ad5163613fc02184fd09f2076c25d86110ea2212446a84d483b7178c0548243185e0bf41e581e516221f74582845306da0324769829903b21c8c59186570d063a2c0f0802513f2076c36d8b1b1d2a209c44988b3274604a44118ad500861ac47a18e93162e481c14f82a10ea60964008823f0e2a06ac442878f17a2202c304863a848738c4717824316210a664fc802503ca3b4458886db1d2a2c6a0b7c54302de0e7c2f189f90a22022405480250222114c5fd87dd07961fbc280828d05322c142ee8e61128a2c8c7d58fdb03ca1e741778a78873f1ac428880a9004a04442f1845317f61f741e587ef0a020a3414c839f0ad2102c4e28a53097217747d5884303ca016a205c0a917f60a343ee83cb0fde1404358802508a630bc17e837101921f2479684251e810e7e0548bfb051a1f741e587ef0a0200942298c2f0fd60bf467b83710b4a03243e489dd15ba39847a042999c62341c6f4831a82df150c5fd87dd07961fbc2eb87970a6618ca089c0dd2305030e2d68f2c815330bc17e83cb0646008c6ab811108a622cc5fd87dd0fde14040ac80c30cce02a408988291f5621ac42f816f06e223ec382839b073e05fc0528299025d05be229811117f61f741e587ef0a0230bc17e83230046030c333815902263eac05480030bc622cc0b78b30850b22cc3ee82fd02df23ec2128705240d044e61783cb1aae0d6417e88b3079a000c2f18425166102a661782fd07960c8c5fd87dd0fde05642eb80c11aae178c22988b30ad602a40898285079a0e7c0bf85ad025e21a442e80d106e23c8c5824113815215ac2a481590bae140406080231052217c06883710afe2b9a061cc2f05fa0f2c1918bfb0fba1fbc0ac80231aae030c2b580a902de044c068416f97f61f741e587ef0a02000c22988b305fa216442f886510521ccc14283cd162a0e7c21485ad025d030e61782fd07960c8c5fd87dd0fde056428080231aae178c22988fb02de0dc406189f913d62c420b7c2fd06361bec61783cb0646355c2f1831702de4dd45884299931e03420b7cbfb0fba0f2c3f781590a02008c22988b305fa1ccc7858829108e21ac42f8895138e4e8c2ec816e8223114c4598c2f17f61f741e582fd0fde1c743978501022215a414c85dd0816355c19180231052211c42f88950226271a205c29911662fec1e585e300061e1438e87dd0e5e1fbc28084530bba009442388950ae216b443f882910be04442b48c2f05fa23ec511823100e6392c18f89c71bfe2b6214cc1110ad22fec3ee83cb0fde14043978453185e0a642058025084e0dbc9f544278532102c5fd87270fba0f2c3f7872f0e3a22cc27944138cae4c0a14cc397062e2fec2f180030f0a1c9c3ee83cb0fde175c0888569185e0bf45828b11260a3d248018f2282232fec22985e3084e26d4001878515ce2dfc44788650fba41bc598811107961fbc4598c2f05fa01cc20983230ad6031c0b788fb05320e72213c11117f6000c3c287270fba1cbc1e5871d0fde22cc205842715d601cc279c413029e464c2b881b9011a224a209c02517f61c9c3ee83cb0fde1404397871d08a622cc17e8829108e1aac435887f112a23ec0f58571015e104a213c40b004a2fec39387dd07961fbc280872f0e3a114c4598c2f05fa41bc5bf884710ca223c43f857102de0c7c1b781eb000a104e0dc926882df2fec3ee906f07961fbc45982fd0ad6031c47d812f02fe05ba205cbfb0fba0f2c00187ef0a021cbc38e8453116630bc17e83171aae0c8c1b8802302b2)))) (q (q (ReplayFast.packedGroup 6 0x7c685181f101b9024607190a303f6460a005c299144208e451a806b00da013c037804d00a2002c74e86bf143201ac036804f00de01340288e9d097a02540488097010a290439f8fdd126624dc51288d700b2321c24a84d484bf167451042398472285450c8a210b3a35fc502423986b608e4973841b209108e6035806d009e01bc026805100163a7404a8091118e230c4448bd104be1ac435c8a291aa2290414081d9042e08e2140c06b00da013c037804d00a2002c74e8ffd198253a212fc88900d601b4027806f009a01440058e9d012a024410b823e83c7286450e85951441002e140800b1472078c0ec804f00a201ac036806f009a539c367825e8017002c027805100d601b4037804d0502539c027806f00a201b4026806b29d21c7c51e802d0e3628d2140c2811cf228e2140ca190db2078c0ec825f86c60a120f1c299009e01bc028806d009a01ac00594e904be28f401681e284bf013c037805100da0134035800b29d201bc036806b00a201345198f9e83c728d438d8a331451002e118828103c6002c12f8a391432012c2d085a7143a28141bd829f8362346a12fc7c11779002e140865d142a0a7c51c8375001628a412f8a351d8a076414286d91431097e73f825e8017002c51e9007012a285414f8a3906ea0244367828120fe254c445823f041a391c1b587c314810a7e3e0828119ba28d463b829f0dae286214fccdd146a021452087c1142a0a7c20d92e683c7002c51e806f00da01ac028804d009e078c51a82a10e4e539a150c2a10502197433f41e38542078c7628a2883c7201c50682310cce078c3e08a390d9e0dbc1788bc50cd5078e140865d0462391c0f181ce85e30dbc76442a18cba08c4037806d00d60144026804f12d20bc4a7382a116da28d2150c00b05410bc6506823112d20bc414083718cba19f2178c1d9100e28d41788a390f821974118839f005605fc5b3871706e2157498443718e520dc21cfc65d0e261c5c3b68e8a86e3023c50842f186de097e36a825f13ad0a163e4825f978a3bca005c25f145208c4005425f8502097c51c87c118ee0ffc142429f8502197404a8091118e23244448939047e2fac7ee42858502097c51c87c116ca28541788a350d96199c32e8231141a19ac443888b111230bc4648937137651047ee8a1107821ce488c87f90d4a1c442fb8f6484bf0bc451a86cb0cce08c412f8a15053e1f244a989551272222c4198fdd0cd60a143f9429f86de2edc506425f8f8e0bc451a86cb0cce0a0432e8231012a0244224837516820a7c4a983c11272222c7ee866b1de608fc39c81d9041a1c4438987f90d4e1aa428387b30f6a3aec24591290a520cdc1ca825f01a90bc6140823105e10dae1ba809501261f244aa883308361152178c65d0eb21c4c38887990f2e27ec15a850305e20ff43f9428186d60a045b283ff142a0d4c5064281947a0dac140836314710a06027805100d601b4037804d0502539c370900686d7013c028806b00da01bc026828129ce365451c86e1146a0dac1ff82a086d708c46ca8a390dc228d4027805100d601b4037804d0502539c358865d0cd6222449b8727147a1fcc7ee87390e261fc414a860085431c9c51e429f9682309ca2042999b2a28e2142c09307820fe44ae8a148503286436e8cf1147109de4f28e8d13c109a69d4861f0b9d097e76c834504e1090e32b940c83b7000c1b78234837302042bf417f815209da0b7d03119c104be13683bc8223198c2778269044d032606485dd0bb6211a064c7ef07b21cc442340a981524c2a061c67d0cfe12a40f981fd167a01a2054cad901521f440618afa815302a4064873d16022cb456c825f0f621ecc3e084c915f6133458f87d50d7a1bac58a864102222a5c17d8f090e721c447d1857d0bf646aa088cb15019233bc59640c984be1bb43e684c90fa9030e12f838b1f2102a60548b1504be179c0578413173230dc39e40af83e607f468640a9990e179c12f866721b63e8c9c68d4d1a3d00fe01f89508007000c02d85e304ed01c624a858480b72fec3ee805b046202a483780ae80b701c45fd87dd0796016c3f78c2f062e38fc0618284815301c45fd87dd0796178c02d87ef015204444598c2f05fa0e5c11880af029e3d3c2ee839d23260dac55b81b9157e2acc4ea8e2f156a05bc0ed936e815f2fec02d87dd07961fbc28080a9051a009422988b305fa20a4355886b11f60324214841513aa0a640578005170103265fd87dd07961fbc05488b3240e315c0dc85ad015d01c65fd85e300b61f741e587ef0a0202a414680250222114c45982fd13f22b0420a920718ae06e40a78847105220fc495890100e223ec75785aa80e30a3433687050e69016e2f1811100e227e406480a9004a114c4598bfb0fba0f2c3f7828d0a0204bc21292070372016c0f28fab0e0a02a40128bfb0fba0f2c3f78501051a114c41f82fd097223ec7578f2c80b72fec3ee83cb0fde1404054828d004a114c42185e313f20bf4355805b015e23ea097c8b3185e1f741e587eb05fa0c5c1cb8147029e3d3c1ce83510362103c3134071985e2fec3ee83cb0fde01c41ac8f4e815f02a45fd828d0fba0f2c3f7850108a600944238895108621f4414886b11660bf40f5871f274602bc097807502fe1aba038c0a9004a2fec3ee83cb0fde140414684531052) (q (ReplayFast.packedGroup 6 0x57e3e08059190e3a7c13491d91346419c3df87b31926057c86d8fa3034a1734304828882bf057c3d981451df2189405a42698f8201646438e9f0f661ec413484c904d21f0474f87b3273a016464389a320ce1efc05487b50f62324c25480c30826369c02589691bb61c4c3c0900b0bd643ac125808f24460a4c01e42698f8201646438e9f0f6213cc649814509523ff40618da712d209a2279c7c100b2321c74f87b11f463bd47ed8710899b33cc2ce8e1714a913267d18d16823b1ec433e84a9094e09a433f87bf0f821ed43d98c83068a44fc77c857f23d6059408e43458f7e1f043da829b052e361c1db84311f9109a63e087b30f622e2c3898e9f1fb609a4312834481131f040448fda89731ec48ea9119227e3d32245c6e71dd5114e3628c66855b02a4875877d0bd60ab45318a670bc652a2156c7d7055a2a3455d8fe3109d0ab610b8cf8833329ec58e819915ad047662686290c6d004e373811d0f6218c40b480131b0a01a208ec6e717f202243ea802d0f62313400882c10cfa19fc08e8f8d216a329208ec1d9010a02a42eb84a106a21ce43da913f0536361c6a990eb0bd6047453d8b1d0333463436282ac823b0d444c989ac8113012c149802d010a1ce43d88089190606a4229811d06a21f2c0cc86371d3e44e42458ffd0cfa25a47458716891700b404280a90c6e175c24984b109421ce424544b1801600cc4ce8a8714da2ad48608af88943002c0198a8315ae265453490c11561124e005803315161de44d28ab914e23044589448b891612365468a73145a2c72245ce17171a25bc6ba443f8c822a046a38a6683331f140258293035202a43da86090c3e066c0cc81952272045c699877d0bd6202c4b688a1115633cc9e782f71fc21d2470b9414823b06a408e843f0fa9114e0d48383296a047421fc78f203107160e28e9914e10a2618d8288884f0d7c75b440b9a9a141c6ef43fb933e18ca193c59d198d0a0e1818aaa84ef4f04766425f80ca2e2a12bcbcb161d02b6005803311660c0c5aa8c01084a39ac80687030a3a218c03d80ad0156225447d844307420a0c78842558426087453941e387c643ea08cc01b226903661cd83a1029a3cea049c09314da275c57a40938b2e1f2453586d515c900e60d890310f6a0dec049881702323134193803881271ed47218c6480731ed4721847521a611ba01bc4d70e2900d681880d88067276401989f90b362782019c9d913c2024c4f687c1006e00cc12b859d138a394c12f8f6d13aa272401a888506b633a201ac9e10b3a27140f1809313da1f0472989d5010a280401b8b5d006a18344f28255213a273201ac8ed17a2021450089e10b3a271404989ed0f82394c4ea80350072164c3d28c7a84bf078c12b809313da1ac436486d713d2272432a80c284af024c4f68cdd13e9078e4f0859513b9024e04989e083ab0de437481ff05de095c5d7867f0cb2472c06a8048822b1acc2c040958e2609d42044093812a280404289f9022a024a04ac093012a27e408ac6c113b1025601c811513ca154c01a860d0b2623c44b68277007200dc08a89e50aa600d4306859311e62e3461589f10126025439c873f13ea025c4f486b713b1025e32b92ef0f2e150c7458710812704544f28553012a00dc01980350072024c4fc80970b2623cc46c8b8d18821a5434b89e90c7e1ce433e8495010a280439f89f50f2e14dc26a89d8829310fc7b54115822a024c4fc41158056280404a868700b215742f3814913ea045439f8095006e00e481d8e6f139a27541a98df105f617d445687a3171a1a620a4c059134603042f3855d005a1f544fe8351022a40ec73789cd13aa37c45fa9078822b27142ce89d8812b1a1c4ec859513ba02549b689e4812b024c4fc8039006e1ac404a89e91882248c47180350aa6164c04bc60d010a02a204ac09313f2276437389f50dd61ac401b8035007202140a4873f0d2e248c471859513ba324c4f285530c1a164a049c59b13b101be3db865b0cb23852036c305293101ae23c88d111ba137438f84a080a301ac02887f30eb219743888ba907f901ae5db802d16221fc43f98a0707fa1ba4283883680a300b456a87f3005a3f4c573849b163619045db8a930f0a0fa45558c9905fa013c2a687e900d60144177887714f22444682406b8a8a0ff2028c00b005a0fa4555878507fa326402787e91fa62b9c2a68bb715260bf427b83c116361adc24d86410df626d44fc80510f3a2cc439c8e5710ee1ebc48e8911116e2f2434886930ce612dc0db81e71cb6374c7a1839c80a30fec1fe83e90eb648145d481d4809f2c0c0168b04809b124c3938b508017286412f8a051b2a28e40058a090716024c51e806b00da013c037804d00a21f547e686eb0815024e0498a25198a078a049d0471b2a28e40168a3500d601b4027806f009a01440498e9d012e290404a86bd1431025e6ca8a39001604545044095944201ac036804f00de013402880931d3a025404b869a8817401ca734093801628246ca8a391bce102c0058a091b2a28e404a809306a20e041c58387141a281450a841b05f6115446388ab0ef62882205cd95209228e21fcc7c305310e7e207920286d70ff462d42f18bf23202150c7b709190a668808d6b0ece1dda142c6b30b050a063d991830473038477c409183e202420fdc6e917bd) (ReplayFast.packedGroup 6 0xb489c834d11ee1ebc2c98641097a2b321a6c2fb0f7e02a43da8be5115e0c7c1a48e6b0782103c1dc85ea84ab00340af87c10f662bf457f8ab7151235fc4d7856d1ac629bc10b834c849f182430686370c662adc0d881af0a8a4232078c02d039a03c4412860d1342027454441cd933a2be404e8a8681e3106c07888051a3225b45448a8d11e2154c2c984bd150506ce58e8b13160e2a54320855305f63e1466140f181ea1f1c418841b005a20144b68cf301e202745448a8d289a291c81f8fcd1c3503c658e8b13160e2a543208553236d00360af87bf01521f043e387b301e200345df9139236609a407591ef083625ac5fd824f21ee073417d8d1906a6175c418857f0182218c0d9424f977e00348d987b3049e40ec1e3859d1ee5093e12780f10f7e2efc3e080a902be003413491ef12d62fec4b688ab01d646cc89c85d7227e15ec0e983c70ae617ac12a888127211336048810284ab057c3df87b124f2285c18d80831d164dca127c0f10f7e2efc3e080a902be003413491ef12d62fec4b688ab01d646cc3da87b30f623d342c085d7227e073407183c70ae617ac44083eb27220c6c136824da0163dba0e6c41b21ee0bec7ff81b3963a2c4c583817d8c8240fa006cbbf0f62003437580c2801b03c43df815f227202a43e094d1001a2bc457a8ab514da1cfc20d835b042e35d467c896d0f56247a006c7c129a203c43df815f227202a40be81cd007a06cc11f824d003a1cfc6ba896d115633cc6cf824f04aa085c5338985001a20fa127d09d10261a5a126c7c129a21efc0af9139015242bc2c584cc839b03c43df815f227202a43da87b30f623b8c0818a031df2289c03391790402129c812833101023bac2f5877d052a075c1818b8b041a073467c417d81e21ecc3d887cb1dde1f2c1a887c129a21efc0af9139015200f45fc81b305f6007411f873f1aea25b445088ab19e62f04916824d0836180c5588a6702fa12f46a1824e849b1cfc17d809f170633e481f800d14cd08fe6d28abb14e62bfc7f1834081e31f045df80f106a21f2c1be8387071208fc85b87bf0152093439f838d88be2bd2126c7c10f7e02a40af90af042e534489c87b524260c9c2c58ac914a22a1c02182fb19f2103c5eb81d912d208f41c68d35110d08fe0788387177e10ec0788bbf06fa1f0487b835123660e241e380f5232e0bec0af87bf01521ecc10b834b115222ac74d896d15fa3dac58740f1849a1f5407887c104621bca078c24d04621efc0af8bbf22721f040258293216e1f54358815f0f7e02a43d88217099a162c4ce8aed15ea2b2452886130e7e0d84021893b0ce21a4c6cf87ab19f2103c2158425111217ac078868d185a22b40ec888b0d0608fc25482cb22f611b2338c7bf01521ec44928b8d111a22bc4b7823d047e42cc40181d9059617ac20786709277085c3df80a90f621a5c4908925081e109444685eb047a08fc0ec82cb0ce31a0c23684a922f5162e30689e6899b1efc054843f864e1cfc9ac4327842e20044b688ab19e61a4c6cf86970f560c9c4ce8ac914a20d8467c86710d1a10ac0788888864f085c25e8a4d0b16516a126c24d14da012c534859d05262912126c7d50d621efc0af8bbf01521f04375827904d209347bc4269994e46ca126c7bf01522efc3ea86eb1ee646cc126873f064d09363df80a90f822efc3ea86eb1ee646cc25e815f0d6209e489c87b5100225b445088f119e613346338697012200740d882930f52513412685930e5e11d407b833f078209a47894279a2722c744128b73231a335c13c434d9d3624ea064c0f506c20d32036c4bd087d00ce019806c8017002c064493380162c5a355c00b0d5524be0058faa9257002c7a249298066002c79749198066002c64844df8016137a487c03300162cfa486c0331b911426019800b0a1123ce00580331e3d23760198ce291b3002c0198b7091ab002c0198d4891a300cc0058bfc919b002c0198de09193002c7db43ef8066002c1f7472b80161caa460c00b1bed22f600580331365225600580331da12226019800b1231060e019800b030521e60058033121905ee005803302f5093e0058033049d1266019800b09310276019800b0139218e019800b19150686019800b034121760058d3087c3002c1f04015801600cc00a41758066002c0ba41e9801607a242cc00b00662e7a426c00b16fd212e0058ba09093002c5a94847801647a2422c0331999210600588409087002c750483f8066002c7d8483b8066002c6654837801600cc6f5482d8066002c817482b8066002c5bc482980164082006c00b0019209e00580331965208e005803323bd2086019800b1cb50a2e00580330515207e0198fe686ef00cc00583768fa7002c41d47a5801600cc51d4123801600cc09147818066002c46647778066002c720477180663a920eec0330016077228ac0330a291d9e0198d8a8e93002c0198f148e7b002c67346d980163c12365c0331df91abe00580331d451a6e00580331cc119ae0058f2c8ca300cc0058862801300cc004464f8066208a318c033104d189e01988208bf700cc0058b4e8bef00cc005882c8bc7002c019884a8b5700cc005882a8ae300cc005884480f700cc005807a8a53002c414451d8016211a02bc00b00ad13ce00588428993002c5b74289801620fa134c033103d))) (q (q (ReplayFast.packedGroup 6 0x34637859515622b2c3068e8d12d60224064c6eb26e102265658f73159a19043aa8f4b0dde2a0a009c00d0f825202007c00d02be1efc05487c100260e0c08e87d529021efc05481c9005a4bcc0cc87bf0152057c06482170dce1ac4016913918de02243a9875103a626745768adb15922bbc32087330e6208f462084b7049e3ca44b6896b122a2fec0078bad20e20772127c5f70bf600cc26488cf12c241c211ec91d171a2fec4b790711e52080a0e9c7bf0152057c064835b0f82074c565859515b9080e2f1828883a71b9c1a0896d122a22ac6798c6d1706137c3d584ae8113200c4b688ab19e6074c417808883a729b46968aee823b0074a6894810332106c01dc73f023a2bb453687e1042e0d6c2fa803b1005047604480f58e7e085c1ad892122ba44ec4b688ab19e62922009c00d02be1efc05487c100260074a68811d01ea2bc457f8ae1157636945398b7d00e62c747f585ea81eb0bec054873f03a603d455a8a67156212f46aa41d38152072620d8199956a2ac42ca8ab2823b1d0c54440f58bfe0326536808994d21654535401382be003463787bf01521f04016913900260694979806d011202c4320809715622a0c4ca8836812f025c5438595150902c65a88492812f0bec637864111f621dc4b58911100a2f1c5c38837181e2eb2044c41b21d22ad455c8a6715620bec166406d891a2c2a00dd03f0b2a36d2009c7b10dce19fc373800d0f6219f4009829729c2080c2a2801b0955004e3738bdf12d21f541a8802d001a1efc3e087b50f6219f43cc84ab0e72022400d820305360d146a990eb055a0662006c15f0f821ecc3d8800d00da1b9c058809701923f34140867d0cfe1894253829701ae1e64009857e8193025c058800d00da1b9c3d880c317f1025e058800d1afe4f143df815f00da03240068d7f135e00b490980f5215e1b9c3ea8351227202a43e082fb170622a445688ab05522e344b685eb012e04745648acb08d2403a07ac7c10f7e02a40af80b1019200346bf89af084a17ac04b81c9005a44e407a8925023a2b245688bd90c921eba08ec11d14da537457941c985f64f1207ac00d135e1efc05484250bd6025c6bf80c9016203d45478649090103d6457888d001a26bc6bf80c900da1b9c3ea835103922b245268a6901ea326a0e4c00d135e1efc05484250bd6025c6bf80c900da1b9c3ea835102be00b489c87c1023a29445368043042e1b142d7823c823b2f6425e94890b3a51743248a58812f02c4006806d0dce057c04b8ffd12d20472064c0b1001a01b437387d506a2199c3df815f005a44e405487c1163a2bc440e8acf0a162a340648d7f08b903264d48abb1b4a31ec4b68973114222ac4199001119a06dc04d40b180da00343d987b11dc6122a036c7c100da02c40e990b681630034036824f03a61efc0af802d22721f043da80b124220df43588255042e0724933833103b2425c13e8ac9159a29345ec864106c2032411d82cb08da11d4207818d1f8e3e541de85ea81932b240af87b5110e22147a58b5d0bd62da4064427d801a01b412787b501620df40e48331212e076412a821724221ac40e9802d0f6209f45778af914a219040218361047a221448d871f0d2634bc57941c98f663b8c006815f0f7e3eb41fa82f1039206ac233899f0c5109f610b837d0f7e057c89c80a90f822f6425e859d14a6295430686411882517448e8923124a0c0c48988e3111a17ac2c989070676076479a84d304790956006806d049e074c857424f8dda0b7a058c06d03a642bc03681d3256e085c3e0800d034a01b40e98a270f7e057c01691390152093c0d98ab115962654058424f8f8200340d2806d03a6289c016815f0f7e02a457c8ab51a5a43c439c84b90b8a17aa0d9c641042e289c25e912b123a244c5e3859d1496294c058c41b042a2322036c7bf02be0034016913901521f0403685d701623f346bf849309620694250848d03662a244c490e91502298c6ce8215042e23220d9c4bd0c82057c3df80a90366299c53790bb0aa61d520d9c6410f663a6c99540b18f8242dc036913f04fa175c006802d0f7e057c89c80b1036611244d782550aa62d8417d856d049e293452a8a45059b12f4320945c849f0bec07a82cd0c821ebc457834b0b3a085c53441b3801a01b42eb913f04fa02c401687bf01521f040d98641289a26945898ab9002a29520d9cd7d00da44fc2eb800d005a1efc0af913901521f043da81b304aa2a04525860d0aa60bec82188cf081e1df447e8d111e6506ce01693c508360bec0d9903f1ac506ce20d8d45036502c601687bf02be44e40548aef15f22a1c5288357049e2ad420d81cd1a8a0f5408380b0849f0d5c320802d0f7e057c89c8785015211244d7890d14d901b6006802d0f7e057c89c80a90f821ecc2be857f092a0304078806d15e22bbc55a8a871afe26bc5288a6d042e079435c81091e6901b63e087bf0152057c006802d22721ecc2bf80c101e2093c7e68d7f15762ae40d2806d1561093e3e087bf0152057c006802d22721ecc2bf80c101e209542a98f5d049e2aec5408ab91afa292c17d864101ea0d343d7424f8f6615fc7ae87c10f7e02a40af800d005a44e42be80c101e2095412789af16c2154c3e0854f0ada0bec3df815f005a44e430180f5148a29540f286411891180e17d87bf02be) (ReplayFast.packedGroup 6 0x2140068b1d096603d45928c370ddd03d69798657010a003424680f51d3e268c2ae8c93044e104c877832d0f7a030c08d92f881eb2b5c58e848d16561af41d4808509662b0c57c8b33001a484c07a86808ddf463456b80851666533459546d789a635da1d4ce79163a021459983a9104a00346038a7b0dae1b9c72980c88daf39bc90943a9a5e60af600683a8839f0af40e74093875a024a186c30d20c11b3e006879e8d3b24d43f7443988722e5a330c35f157d0dbe1bd869c80e30304038415d86de05722ffc7b70afd136e06e857e845f08bc9fd875f0e25118e28e889a82bb1b3c0f2815c88b70f541928f13063a030433987a7092a387a1b6c73f14910d762e48f60812b199404a41b3810a013e22d85eb015217fc537803b15fa1f1c4d0835d009e2c1c1b68ab7136e06cc54481e505fa0d9c46641b386ba2c0c1b6800d03650db6006836d18622a221b6c35d16061b5c22d85eb0f8e0d740278b07079617fc537803b15fa1124346879101510d761ae803b15fa1c9c3f98b0686bb118c0068c3109b62c1c231845b0bd617fc537803b1512229c17e88a906ba2c0c3388a5306da116c2f580a90bfe29bc66e8f5489b72d94231c3c108b617ac2ff8a6f00762bf43e38ab709b6013c2318fee89b7116c01d8afd001a2c1c2028727160606ce5fb81b288c7231c45089bb07fe2a2222dc0a91fd62c1c3aa8a890cc200ec57e8feb160e321426d917b08920f043aa8a890de63fac583868d015217fc537803b15fa1e1422d86ef08c61dec11986e115fe1e460f282fb06aa0c74617873311b91dee3c887d48ddf151437785ff14de00ec57e8a8903ca1e743bd8fdb035611cc1c482f11785116e219843108b63f6c3e044db81523fac58387551512198426d86f30bfe00ec3df87cb0fe210c496847cb81523fac58387551512198426d86f31fb61d6421981ab15fe11c416587ca8fe300ec2ff86f30eaa136c0548feb160e2a2433087bf0f820b2c36b87cb8eaa2a242ff8a6f06aa0bec26d86ef00762bf40f2868d0c82085c11d888712263acc47d8f3515ba152424a8e088f831e742a1854519f600423dfc06705da09b46ef92b28ef71b8473844db9fd6136a3aac03b15fa3fac58387430eaa0e0c64281b395da02a434685ff14de00ec57e8cdd0dde2bfc0d98aca8eab00343e84743801a30c2379cfeb007635e2377c5ff14de00ec57e86b90daf337457f468d815244e47f58e3a8cc32adc01d8afd0bfe29bc4d08d5d11a919669948dc08bff00342ff8f5314a517fe04280a900762bf400689a10fa21f34565838707021ac437686e5156e2a245818aff05f62bb4393877b097a2c1c32c884889b72c0c01d88ea86bb00ec7bd409f88563f5201ec4c90a2900ee00687c70d1a2adc04280a9083600ec73c8aff013e013c330803d0e7e37944018d6309b62a2204fc00d013e30dc581409f810a02a43468ab7160e44e473c8aff0076294c1ae841b001a1cfc401896d115633cc5248a6f1bca5364544403b807639e457f403b801a2b2ca5f8a6f0d1a2adc04280a9083626843628217007a2c1c4688a891762040c373803b160500f63438ab714de0d6c3e3804f005a198404f85ff0bd62fc401e468d801a394c5298acb0b3a2bb204fc303084a027a338c00d1ca519865828659810a3fac71d80a88c070c2c80d46019746261ca2b852b0abd06a652e8f031abd045e924921881fb06a407e81168beb34e42548ce08b8b23cc14445c187fa1fea2d7c00d061609d46e0458b87060e622bbc0dd0b05153e32b8eea8a170dfc8e244df841a35ca1ccc0e30732460406e44d38116021c2e041f18f7607c225cc0e306fe07fc19a44678f66119c06e44af89521a12246c00d186d122e56486c515e112065318a830dae2a42233c2230cc11176672879a82eb05d4228443f97a62d521bec0e50d6645e403443638f6e15dc06e434d8d8629a21a2c0e102e10b7e19982de81ab196432d80d48677407c9f0433196460d6454742df9c5a2c8a166c55d094e333c8ec42ad8aca05042e94293850621da13ec7250e460a2212ace3d28be29e2127c7ab12962d741b181830ece371c2fb41c984d601a20afc7331219022631885f680632a1c2a98a88801f2cdc578400d801e00340188ec30c0100c63f8800d811208c402581c9001a00c40af823d9fea29420afc5991c39032689c80a90462534421f4031811208c401840898112003c0af800d0f7e02a40648b8715d22a145358dbb0bd616ec9de40c9801e032453683871bea26bc8d940c9801e16545348599149a39bc7e686eb1ee5022604480c9009607247fa80c9009607247cb808883d3246c5ae89d083bb162c7cb41d395e22bd439f832683930a4c007411d91fa25844b685b30b62300442e40c98f622fbc044800f135e46cc2ca8f728113003400787b100622fbc4d78d8880630034007804b05264b7a00dc353051622ac4164013975a0a340f4400f8026003c0068d668027003c0068e1c801f057c0068c6f0f7e02a40078fcd003a004c39f801b15da2ad43f0841b100625b401891b315de19044678feb1c0900c6064800e8037003c7e6801d0f7e02a4009873f02be003463787b1011226645598add158e106c74686bd097a25b498c8d2311562b8c00d803117de4bcc4168a848113003c7e6801d0f7e02a4009873f02be)) (q (ReplayFast.packedGroup 6 0xaa610e8417068d05de4aa883312962d7420c817708a108463c4850902f3113c0bc8456811b1cbc34984f3036e02320bec3750d86085c3e48b5f20d1058e1ec93b882bf068c22b40f18bba176c7b5873f12da25ac67988b3245a084439782891042223c31383091cd21fb49d140d581aa472a038c07101e22c6a038c231062e11248a98071185e1f62038c23122a62c2c0f283670bae3b240af894d163a244c0388ae10ff60f04789928080e31fe41e08f13064a01c4339415f86ce3b244a68c2f122607942eb89a907aa1ccc18e8f13064a0bfc18086730182056424c84950b0a2b82078c449003b007402740c385da3962036c2ef26a900ee4a58b5d17a22534859820f0159006604280a9003a2aec02c87d70076299c1aa80190f0a123455c864102bd006600e803b14ce0d5455d821705f6021405480590fae0c5c00687eb01d63b940478cf90bd6103c16692db0cae01b406e8dc1199e30d425385fd227e1a0c13681630e264eb400c406d84ea31844a48dde8077007402c87eb07862afc07580c32499007604280a9062e1fac01d801d161601b41e190c2803b01641548317057a06cc00e803b010a02a43f582fb083603c42eb849302fa12c2078c08501521f5c18b8319004603c2154c01d010a02a401d805906a60e2c2f383fe803b01641e182a900760214054831707fe179c7868319179a00721ffc0a908361fac8d987d70f8e06cc13485531a3220c400d43c3801a265a154c31b0077016401d82a901871bac32b80c28553021401d800d297e12341ea80a90fae0f0c52d914305510f0e04280a90fae0f54246803b001a52fc38e926d14b20aa65d391e6847f0aa482c403b80b2123404280a9011e17ac166803b047e2bc2166c00d0bce321c2ae82cd028a42b40a0403b810a02a402c848d07aa0c5c3f5803b0786175c6d7860d09610f0e054835307170f5417d841b063200944d88c9d13090c6620d809d1206006a02cc0971566016418c8ae08713106c4684349986e2b92196c09725bd0c6604280a9012e266420d8c6f003508b67948ead0bc5088624f887883a716f45c441a581460d22058c2732209025e006809717ee404204bc00d012e394c05840cb870e1f42058c0b103a60e22058c097135e02c4743856d14c502c605881b303a615a404287eb18e206944b080cb0a9a233c17d83c2834b074c04b89af016206cc2a687eb0ad2021463880a9131e0a3c1108cdd078641bc7ab82fb119e21dc42b87af12da24445c688af0e06424c0d294a3178e1abc67e42218ad2074c065ccdd2946190476040b18ad2435a04bc00d0196234c0658785012e074c3f58569010a31c40548cdd1f9a01640d2806d016206cc320854d0bb208843f784a112c2126c18c40cb812e0cb40e987eb0ad2021463880a91852032c1ff807d03660134116895b07162f446f3826923dd0ffe0e9832d012e032c3f58569010a31c405485eb041616ec1c5896b1bce384c02c8268819702142b480a91afa032c02c807d0cba17ac875877d0b7622a44b5834716aa0ffc04740cb8fd615a40428c710152032c0d9409783a61fac04b90f687ff1ce41069122812f021405490e91506074c54587eb0ad231c40ee8cdd1f9a016454681a5012d0cb60e9831a83bb003446941d3801a30dc19683ff0366176404280a9001a1fac35886dd0dd6074c2ca8ff51ca612820e9c1b30bb21fac2b4808518e202a40068a6d0962394c0ee81d287ff00342b480590dba1f32065c0cb0787504c54340cb81962944525841b16f9032e2ec80cb0c5a166455a43898ad23324289422d8bb21fac3938492845708ac11682c526510a4601380230ae908f6052814b0259088632083d507b6299c17d835503ca23ec46e404f81ce08845df804f07fe2a0a027c04f07fe168c523422181ce2efc110804f128e08f2110d2df009f0214054802d001a2fdc00e8f530fa20d441c483c304423f2c027868d09a626445338a81156a0bec0f285530c1a1fcc7f583c10bd61df46ab889d17a22d7443b880b29aa1d1c3a280f901ee0a42269c02d003a0f0c00687f50fa20e241a887cd1ea62fdc7f58085009e02a42f5877d1bae298c54382d50fe60d041e08f58878700343e88389010a00b47a98bf701523fac7e58e7914e908860068085005a1f345fb80a90fea2a2c7f58220827704ec1dc43a99e5237642fd427984f2068a073cad701ce3e82109c747042633e2148c6cb0bf509e62b88872848f14f402b88e681cf039c90940f58c820a4467e40e7810a039c7b6800d26e21bb4358838b01ea2ccc8778278820744fc2c240e7801a394c0738103158629ec58e8217010a2ccc07a8b13152a42741238ad681cf0cb40428b3314f603d458981030dc22a5488f8b2b01ce1edc3dd80dd0fee2c943388ac305aa4bdc619827507820932073c00d1ca6040c54a82fb14f60d5419686e1165603d4589911f010a2ccc0828ac309660b5461983d301ce221c45488c512d63e0c22a817715f2405c42c40e78dc22cac35880f51626021459989b9185e23e45bb83210f461ea4060857f0b02175c39580e7103e013c41280a50b650cb600687cc81eb0214599800d15f20ea456180f50dba1954979848d165642641a89213202a52fc54a85510cfa12cc53d82fb041a129c16a8ff312b2134c58383c32136258c55640f58752) (ReplayFast.packedGroup 6 0x1f4346800d15c201645358b8700be2acc20d835b18f625b44558cf306da0d2202fc04f012e19c496f4059809a195c0278097002e36ec5f7879e809b013c04b8feb002e003402f8dbb009a362402c8d711509013604280a9009e025c00b805f1b762acc20d899900fa1a34006865d0dca401454288d1041a448c39c8e4710062b944b58bfb009902e611482a080bf013c04b801715be01f405c8ae11b02197400687590dc208cc352805f0d4d02e60278097002e29ac56f8999010a02a403e868d0366448435c80b91566106c10a835b11922b6a05cc04f012e0214054801715be1c9c53586b92242266403e868d08921d0c542867117ce2b1c17d83550f22293c1ee83db008604247ef8c2d110a03cc48d86af2101017e0e791290e31005e02f80b901ba0cac2ae8c6102c2005c0c480db0aee18da05cc0b900be00347b181350222046c6678729016a197438583b701da2efc89f83e5142e0402076c00d1ec604d408880ed0e51044609a805f001a381c33183b50e2e12140888edf1eb5044609a800d1c0e0ed43318717090a0c2c0888580826b003402f80b9039a381c0b2816b0b02128c09a806882d7003402f80b9039a0594703830b02230304845800d1c0e0c2c05c8739010a2efc0888e530152064c0d98bbf010a44e4054860d180a00345df830b02d605b46ce8353031d05b60b58085015200347298bbf009e0c2c17c907902da26b40c7c3c3297e43da0b6c04f19ba161c36789f282d70034729804f06160be454080191eda1b3c5338ab906aa34a20b2c05f0172019476d816b02da05941dd827303ba00448d4800d031e1f320eec5330a4d073608d8d030e5104d63dc811b090a4dca05cc0b9026a046c3dc932904da03740cbc711169213946b780688327073455a418d8a0e1c4209ac00d00be4ca406e8e071b82318c09a83b9031a06e42be9045177e25248ed800d08ca1f420c6c0b904da44fa09ac0b9001a4ca406e8e0704da04d405a80691f2600349948dc11c0e03b605a85fe8173017c994800d017203b470380b5077d03b6076932901ba1ee408d8aa10e3103b605c805f031a4ca462a8713203e45ac8bd87b90cc602d469940b981da02e40c6c5070e2902e602f80ed1dbe02e48bd8c5481db4ca426d40b9a652037400680b90e522d242c040b980be01a450b93290f72198c32e865722ca040202fc0ed00be0214041405f81da02e41d9800d0762381c0c680dd028202d40c9805f0e2a13c474585070b0503b600680b9076206346e0863f1c0e05040d980dd18c604d405a83b3074e103c7e985f1086a499c07681971b2220243df87151286160a0cbc0a921ee46cc17d903e81db3f4c89c80a90366103c39c875d04d246cc87b880b0aa603b20c6c00d01720ec470383b31ec619942ae825f196d02e600682bf01723d8c332827501b6377c6a6932924c23efc28191a30022063431a40db84ea102a05ccbbf001a065c70383af0cc61c5c073800d032e381c33180db01ba02e415f840f090a13ac7af80a9168616042eb80c109ae06cc3ed81dd150e00c43068971068107763ed80190c5a337475c90e6832f2efc06d800d01ba1ca432e8ccf0172040607380dd003243dc0ee87a3146e385206dc00d0202359406d41018be20034703866309d60ebc38b40db886a0afc7e984330be2037405c800d0236333c39483bd0c7e1974136870f0e16036c05f86710201036e89c81b3081e036c06b8069032e149489f800d2511065e0cb90f7078e2f748d941978a8214d205cc00d0616381c0cb83e324ce3cfc05c865e832f0afc00681970f6e03742d78f3f203e30548d1805f031a102c6a685030c69065e006830b1c0e3d8c8478a2f0cbe02fc0cb838b00be1c5413683a51721017e85f805e87171c3c7e8901f0a0e14142c142bf801a00ac2ae8cb11ec61a7c222838b057e3f4480f84e722791a7e2ae85f1293e13b42f7914d0baa45ec136869f077a1ee46f7438b801a15747b1838b01ce179c2e984ef199e1ca43d1865d0032077487b47af8636039a3d1c0dd033d0c4633283108f3f0064542477b80fa20d23bac023004a0c923afc5eb15551d560548b30834b029c0d240ad984a0c0c05680050ca11d16359867913051cf6180863081b32d3406c472b8856417a379c6630e211bbe32788228aef3184195819502c2005a197d01f09521a0c0fc832f0aed1bb6444869482270c3408944a18e6219aa0d9c1b309422c122dfc9551066252c5ae894d116610442df46eb85ca1e622dfc303078a35cc719839b041a16fa365c3d511a20bec91a469f858e1a4e0cd8533002117066e785c083f70bbc0fd468185f640322f8c4311d4d16f63968202886f150c2a280111f5a50cc21b82e7188d16ee39884c88b471f0c34f8e43102e1dd400843f581c602443dd918307ea142a2ccc1b105e2346c7d68bed009515b67eb85e3109914f6320806111b1144e177935089a703dc39e44b1842e24aa250cacb0b362bb216cc89705b1126e326863086230c449f644998ec6290a249c08f14c506e606e81b88833035c07e438b8be20e2c08d8dca882f1b0468a43ffa0621812166c5db05990e2e2f8822686cf025c02743098cba423a01bc7e90f5e238445b88f5073616c412c803683231b6c76287610f86064217aca6f005629f2166c7db11fa0bd215ecbb90ee1))))) (q (q (q (ReplayFast.packedGroup 6 0x2a403e824b012e0fac80f83ed09ce025404240a980fa00ac12583e522f6139c5d28084812f01f4015824b0236025c0068b2f13464a1a04bc00d152a2cbc1e087a7018234cc27d83a50e26197432b86fd163901f6015824b023601f427687090e1a0efc93080111962003401584590fae4c2a03ec02b049601f42ea8d4d0ac901f6015824b023601f40c580859fca0ab203ec26d1e660b1c38b87b70d26175202fc02b049613bc2b185d31fca198c9b940598056092c2e1805f0282198c388802b0496017c0a086630b8604fc0f7802b0496017c0a086630b8604e4298805880bf170c0158d4d049501664ba850d26e601a2027c769002100661818f8519a9005e6ff800d80321d0c00b804f001a025c042807d00320164604932c801b0164006805f0dca1f3202fc05f00fb337402c405f80be006400b8fd3010a082a02fce7900b3016400c805f150e19c49bb405f810a02a400b85eb009e000c45482fd0032003472987d106a20e1c2128ee7215d01665648019002e17ac0068085009e394c61880a90fa229348758a83084a0d440019040807f00ac0d9402d8caa154200ec8c712da054c22a8c251e5209e200cc04f012e006400e802d150a013c04b87eb001a0f0c6f28d88805b0074027809700322664559800d005a2b9401f8a4f297e360a01fc04f002e17ac04280a90286231445483c5082a0da422883691cd6041c04e402d809e005c2f580850152050c46288a9003a025c00c899915663f34a698a4f1cd602740838cbe803b013c04b8019002e17ac5598a6b005a2a1404280a9028623147bb8ae519ba0072016c04f012e00645358019009e025c04280170bd602a40068bf706062b6c55983c5082a26643ee92cf149e22a44558bfb1166231c4b68c13079a309469d803e8033005c2f5804f0fba0214054800d005a337424683c30f9a1f441a8801907061df402c88ab118e25b471c8c250c1208140d98bbb0c1a184c3998a6d156a26745288731078a068202cc0170bd60c0c7738e6b1daa4f3a00cc0170bd6013c0168cdd00322a04546800d091a51341e18a630fa20d443e687dd192600c46d0402d80b2017c03e8017010a00b43be800d297e35f4057402d80b2017c03e8017010a00b46f38f6d0efa0d44057c04f002e38843f58085015217ac55a899d150e29440c981431076041c61c407d809e1fac0068de52365017e02c8017001a01f46f2805f002e17ac02787eb010a02a4006805900fa379480280eb078a3dcc134859d078e024407187bb0afe175c6d7407d80b20214054804f002e17ac03e802d1bce3db43be90eb06a202bc7b68f0d21b501f602c80850152013c00b85eb001a52fc3be90eb1afa01f4057c1b3068225b44b588ab02862e14523407d802e268c2f38c87015e104c18a4059809e021405480170bd6003402c807d0172023c06491cd0926120438e8a8f0cae032c2ae89a30bce104c0a287bd039602da065c2d51312021405480170bd6013c1e284150fba06cc018860d068225cc419844f06a2426478080cb1519032605c807d00b2036c064845e81b7162c28f40cb81e231ca064c58b002e17ac02783c5010a02a420a8a2706063fbc46388ab1c923b9a05cc0b9002e021405491cd14da005c2f5804f00fa02140548059047e2a1a05ccaf514da005c2f58085015238a47718059009e01f41e2895f182e2bc203ecab100b202140548ab5002e17ac6b4858b2525016602790e7071a016400b85eb009e0214054807d03663fc41e28415068225cc393883302cd01f600b805f8aba268c2f393a5190d016602f8059157d017e02790e5009e1fac1ad843a80b3331c1b98a76807f14040d0402d809e1fac00c90f6802f00b401f800d009e0064065805f005a0c5c00b807d21ba013c00b831b010a02a401f80b9103a00343e6805f002e4314373833300b102e60d9800d009e00b403e87cd0d62021400b80b90a92154c5798a6d28ee03d48158aee8173013c00b831b0366003401f804f005a1f34358805f0fd6021405482fb002e43143738333215e03245f9860d0c922bca03ec05f065a013a02fc02d009e00fc3388018805b00b4027809700be2a04559830b099a00b495a805f809e025c04280a9007e005c00686710e862a1c5478a8d150a1f3489686b114c6085c90586090c1a06cc4d18f5d17d1016685790b729a20c9a016c0590cce005c01680590cce005c7f5903280b31f1c02c80850ea90166027841b002e431402c896d12d625cc4508bfb106601f402f80b905f632e41a98bc10d96175c18c40b9802e0c6c246910880bf106c02c896d00fa005c18d858b007e012412980b90666534402f40b9802e123418d407d802e0c6c04b800d15c61c741a4405f99e622ac20d803f002e00342c58de5216e20bc8fd40598ffa00fc00b90c523ce200c246946e809b122c536402d805a1eba01fc00d009a00fc02c86dd12a2129c32a86d680b3005c18d804e807f016407380170636013437284670dca0134006803e80b32efc026c367009e005c571871d19ba2b9200bc00d002e013c04b804d0cae016436e898b00be36ec6bb405f802e013c04b8ab3009a016400b807d036642641a880850152106c027800d0dba262c3438667012e266456d877b068225b44b988a110661b2c5428309070202e202cc04d010a02a40278097002e) (q (ReplayFast.packedGroup 6 0x44fc2bd83551dd60bb4312804b08ea03f40a14499893a06ac04386370c7a3b3c3c982ef0a46071c354448d82ca0b9424684a906d604d47d6810122f61d7c001896b02ca00fc1c683a90eaa15fc6ed8ec501ce1004304863310aa150c7ae8d5904cd1236254917b044e044424c8755098a039c2518e6502121da429f848c8947044425180f50b3a0422262c6db1281128e62991150a860a6c0e6862f10351266254836b026a3eb4080917b09271d7c001896b1802123e3068108891b255c0b542e5977e02a2134c6df0caa1d9411282e50d521e6c134867c89171ba464643bb8dd21e847e48799058e0b041dd83b702721ee46568354890b195436f8ddc89031ba40ff8be30e8a1a12091c6310245119620593870365118659d891714ed09ee3e190cd103107f637482eb0c4a1e6413d81fd12f109ee160827a88bf17642a68a1288b32a1c8898100849f03e412742558e3a095222ac54d1f52263a1adc35f06b605aa226cc3b0931111627e878c887b003c18d443b871a0ea4205400b8fb6002a000c2ff000110de2d48628884f16a427844138b5213d20d9c5d30365102e2e681b287e7173c0d94141828206ca09bc13703650f8e2f781b2878f17cc0d943c38b8606ca099c133036504e609c81b2827f04fc0d943bd89c606ca1dac61f03650ece30d81b2876317b40d943af8bd206ca1d4c5e703650e9e27681b2874b13840d9439589de06ca1c9c4e703650e3e2b281b2871b15740d9438b8fd601643f743878fd6016465c408d804a023200dc41b0035000600088c08687246c1a1435986b21a021c1c7e10751084e215821284af095c09d43818fba109a1b9c7df121d08b63f0822c86db03e42694369a85204221b3d43b01b50d563748a2a80d713fc03543538fc23ca21a4c02511290cfe35f8d4286670dec2cc433186a641e2196c0250d550a863d982a081bf197406f43278cc204ea146c28d1445075e32d81d68633003c0bf431596c60422184d44f02c90afe90e811085634dd406d42ad9b2e041a149d2c70ea90a0e7fd813484ff389c3aa426f9672041a134c48323e1099e2e881b284c317540d9425f8fc6201202dcc0100b625aa006c00d1e4d0956006833084a70034137424b801a095211fc00d052508ce0068600835300340d44227801a0a0a105c00d126508160068e0c83df003426241d3801a0fca0e8c00d28690736006945683970034350405d801a01720dfc00d1a15068600691f4832f003497f4193801a20420c7c00d26b5063600691fc831700346844189801a4c120b6c00d072905ae0068a7882d300344da4167801a2b020b2c00d16450586006838e828700341c9413b801a2ca209ac00d165d04460068ad48213003457b4107801a2b9a080c00d152503d60068a5c81e300343e240ed801a1bda073c00d1635036e0068b108173003437c40b7801a1bd2057c00d166901f606e8081037234042c04037a09e43fa015c00d165e2ab458989cb14f500660e986a48027227c64f400f801a02dc7e2875b015e02dc130801300fa300c0188019001e2ab200cc019001a1d6c05780b704c2004c03e8c0300622aac007c411001d00663ad80af04c2004c03e8c0300623d8402c802b03660d7c00c85bf153e2a8c2a986410d6a036a00cc6fd255d004e009875b003200c600693df1635006632e8ba321aa3992009c40f016e1d6c05780b91ebe0984007c02b03661bec00985d700321bf40188a9f1532154c00740318dfa00c42a980371572003e1af800f01b500de2a9830300b219042cd887715ae2ac44ad8c128063016457c8427156900660068059136a0a0c57b8ad515822aac5978b110aa61adc25e83c50c8223ec4678037123a22d4305860f05621cc41ce85e30e6604941444013801a00ac0d980c9020a01643fe8013006226d41418af715aa2b045558b2f1622154c35b83c50c823f1c00c88fb10ee233c10e821b01f203dc4628911116a1cc41cd839d024a039c4368289034609fc22640e7911e189c4e9849e8063032437e800f01b615242a981d115f22a7c81d80310f92000c4a6400f8d0e003c320942281b7036c2cd8a9b1e9608d206dc0591c0a40b2009c01306be3f0a009c00d255a09bc01581b3019201644da828315ee2b545608aab165e2c442a984bd0d6e0f141ad864111f621dc46788ef123a244445a8c410e620e7419f821b024a164c009860915ce408c81d40cb801a458c5ed8ac08193003477d40b98c42150c31985430c4202dca0b8feb0eb620543d89119227e02e40b4863a81731d6c015818d0c0d02de230875b1ec24f649db904d015e168c00682e70f3228c437a40af8eb600ac32b8a1f0e2202bc4ab80b727b23d842958623240a3a2c21b89da816f1184057c6570eb61c4450f802b23ae150c74580af2976004421e9426815f00343ad8a1f23ae150c32b87110056151424784f11ec2099c0cb930d268902a60069226812f0034742405980b21f94015922a812b046c09d4059801a01640d987db1f75021673291ce80fb0d7414c405f841a0c4202cc02b0496017c03e814104ea1994389805f0056092c03e8141023604fc09c80591a9a172c332934f037e01a400894c31c4901f602f8059044d017e02f802b0496046c03e83bd1e7e09b42b28fe516ad01f6015807d0fae05fa03ec00d165e02a4561835f0056) (ReplayFast.packedGroup 6 0x176c8bd8107286e0a040a2838d215a0be2102c5dd043103ee42086d909921e3441c85fb126e011430888d709aa15bc3354075857e068202bc09f10021454401403d857e04d4088813b00ea120415f813b0f160afc09d8293091e14ec29c813500b2040417d81690206092c1298351007a200438e820512da25ac0b283db07ba33cc47c80fb09e6015c6cf8e9511be1dc44e0403d857e04ec149848f0a7614e408081350206094c02c816904960d4430984e101f608741fe891d171a2fec4b7872f13de027c01e8802843b0cf410e82dd0bf61cbc1ee84c881f7199c07d44e1857e00ba247c2bf020204d48fb875f05af040c129824b06a20866069802e80eb0afc08081350526040c1298059022204ec125835100ea1af40f786c9005e03ee09a91f70ebe016417d81690df6034c2478801040a25b44b583db07ba1cb447c852900ae21ac46f848f0212154c2d885b3119e11fc26e885300ee0286002812c80eb47dc3af81b102d204141188449005e1c9c06d80d309b601d4050896b12de2fec49c8faf0fdd028604f88010c26184416b4075805e1c9c06d865723ee1d7c38e872f0e5a0bec0b48449081e17c440182dd0a2225b44b5896f07ba22ac67988f91272132429484f300ae1e34430886b11be21041518075069e3ef413a80a10e221db407382191d2a1dc431884dd015616da050c4d7224e028409680fb0b6e163c2da44db85d20f94136945881a7195c0d884a30be2034c1f2943681a706c417284d3072645ec069806889a74f1c6a68011071e0ed420544a3874e13a46a684a285af1cbc396807b0bf6226c26482d707ba1a743c644cf931619749948711074e0e541c985f1002245ec04a43158cba1db418a44cd8e2244641c9806884e30e348df8c8d05f1040e9e581030201037e008827101bd03160b485e30416031414440d382723cfc0b8838f01a60e540d944bb82660fca1abc357021112be646838e829318342a984bd0291013e21c82ef1b1a37b40274315874e1c4215fc315057d128e172838f093b0e9c1d9840a893345ec24684a924420372246c3e507ce3be21fec4cf0d2d0fa61fe83e9215215148d38d611f6a170218ac59b0629120639382b088eb04e40d944138d7e1aec0b543fb812e0dae09a836180de2efc0834357871a3a344b68cf31fd2044219ac96d19e6114c088419f833e032217cc14107e50bae81d80c8858f167407a42b985720b1c3cc42e5875e0ec403442c586660322160cdf301910a6e2a1852d28221ab2142c3b521f909f62a183b30c71096e09f83b507721eec1f942519842004211fc10700df01bc08841b78dd20bbc0d58bdf1cb106a608381478b2a0442091c0a50ae9040e1ab80f4805f044401780fd820e01be2ca8108805f0b9407e8103005e012632a86db183e3b12017c10301fa01bc172802f05f2089c024820103f244fc0a281b8809312040c5901f07d60fb42fc84a9188a0d8c142402f82ca039c324810305ca01bc07e8bbf026a1c8c392805902ce04440b481a90ebe0f14208802f0dd212e40ff91bf095e323407a8049019606dc0508123041a09441758069028e042413e88452085048e20886491ae622a445688b3171a0e741cd870104b61a6425d84b7024500be20880e702d60d6c0e886c5042e22a40178d6c8353039c0b38111090205ac1ad86c5042e08fc14c87b3035240ec07182810bf233d211fc0e702ca1d540e5800d1ad906de20881b504360974040839b066a22d41a888ab1ae5040e0b282e500de03f45df81350e461c9402c81670cce04440b4810100ba094c17d81030eaa00fc0db875f080a104400188a9047e42c40ec8ec501ce07446b9816b04361ba40fe81eb095e01a443f81470a3908fe3af8169113a22c41ce839b024a1c1412e884b0ee208fa0dbc03f05f60fe414c810901ce1ec42a9853f0c9221dc0b5889d0dd24a62081c2fb0e4a199c0b4841b07120274466828b03b206dc4558ec501ce232c5c1815103d621f442540fd812e2efc09a406f80de025c5b2813480df0b9407e806f00ca019c2a285f91df218cc2878145071a14ac209406f82ca0b9407e880d01ce192408882c122f6089c08186830d0a01bc37480f502d6171c08441038536376c08142c1901a0594073864902220b0407a806f066601b4341867d020205ac0ec86b105f6042425e853f17660e345ba42c1821206fe2ce811081fb0b94254848d01fa1d5413291070f9e06fc008867b0ed21e62132c2ed05ce44fc0348e65035e18da0dfd1070f9e0734008862f08e2414440d40fd89520dac07e80e700b2129c08881650ffa003423a82c502d61b1410b8d41124a2e34457896f058219d424c84a300d20a74132857b037e040412582fb1706103c238846d0362050a132c49d035606c407a836121661d7c13287c100221e3c1fd44a3835e17f424ec4710c6e103c65d449985da1e5489f8c45035e18f2160c4a9094e19fc3db865b05820bb489f887100d10b063cc8fc9058e0b04238829d24e90b1603686e905de255c0248fc9058a094223ac7fd095219ec33c847505de255c1aa8fc9058e36da23ac6790cf607643fe80e70952129c0b2816b0d8a085c6a08925111a11d43cc8fc9058e11c423681af03623bac0a1447585960bb411d806906a200d412540fd8952129c32a86db1d8a12740d584990bfa))) (q (q (ReplayFast.packedGroup 6 0x1643e4894b16ba2f445338359041d02261ad82db221a0f742b489b9050629ec88f8ac30f9200ac4a68955072e244c61788f91066029c044835b158612cc82740a780b2015427f850109f219cc81a87a90c8e19140c085b710d20294318408986b601643e4894b17a20d4c4aa8833129a23e461789131372056c12483d31f4e33b418e8673014e052c0a887ad05fe0ab422885b308f21074308808884930d6c02c83531372210c14483771cee0dca0adc35b1372056c12442dba21a1a1c22481c50f9225344a58913185e2f445ae802709d6126c3ff820f80b21ccc3e4894d17f627bc398851d11360b6c27984c90e3e252c5ae8bd112a6222c0f2823b19523d1c10787ed0bf61dc4308878089d70d6c93d415b82b2056c19242498492179225dc3b50975139e173801080eb01d406d44e580b22c32271c35b18f9138602c853c87bb4c3411f40cd80b20f742f080cd1f110abe02c8753055d11f602c8f0b21222fec3998731000623e430689ef06820a2446c87770c4e11f487a44bf80b20f745ff815909f512de1ad92f2826b0d6c3aa813502d2072c46a8166893701641ac449992522ad2247c40b072a0be2054c35b0151121609f82851e660b9202cc35b00b1120675a884288e7129c09b42098cae08241d384e888df077c5bb40d98fc63ac48598e6b0606109406c4245848a0fcc09f801083832a4458c82fb1c8901ce03981c1216511ae2a68dd088cb3a5424d88fa8897079c1e88d1280271c4c0e78012888b1c4c388896926123b1a013c0270046009481a898888830dd4741442d87661e0a15ec7e117a22d741fe8cff184a0d4c78d94d5068e17dc10d868f0d161a2415e834287fb2f445ae8353201a209a1f4c63925420fca1b0c13f076a0fca10fc1a3210d07060e0821e848f1114123435b86b60d821edc35f1ae50f0e11880ec87430ed40084247848e1e321b8c61912323dd425f435b977e4c3217cc38f05f109c632b876b0e26157c3e18271113e1b7c0e78c9e867b0bfc39e4339801e00ba191c2fd0ee220844498e2309e50bc6060815c85af0e4c0d9805180a204fc7ed42238dc6088c35442bf857e0d043f08bd515e10b2e1c68fa508150afe596834115e90ac65628a61155e15cc57d42a383663af41f9429385460a4c55a42ad8f4e1eb42db42ab987e2aa2151c7e10c1a242a149caf315ea106c62542718abe1dac00c425d86b60eb40b3425583620bc2125c1a501a109262948900848b0e9c20542398f7219943318244839b3d44232833882830e4c38b412983fe1dfc2fa410391663a5c2ed855b0b5a13cc318825d074101461199329028100f602882bf0212044401e83a9025100f615f8253007a0d4412581030a2606c4028803f1e0e0fa409a8101039a45ec3af8003123a469c0888293021208e4736895701ce0ac470b800d046612b42ca8637020e0ed42c2939301ad08e615f8253007a0d4412581030a2606c4028803f1e0e0fa409a8101039a45ec3af800312d6016420782930e724e0c40541cd875e478c13e85f080a30afc129803d039a04d402884e0839b0afc0e6875f04a6092c081803d06a2042408885950362144c08382f122f5073615f810904a6092c0818101007a0734149860d00b507361779107039a3c1a119c3950de5086662687c0832b000c881403d807a2d9412940df862a0e4c89a81b30816065406f420984da4dcc2f883c30949069e1d385f0825730346af87b10466039c01f8059086a04ac10c846f08e6399439c917b1b86082432080db1b7e08e201ec2bf026a04ec01e8480824b168c0738fe9021100f601e812504a60afc09a813b0206092c1a88255086a195c09581a703623994239846f049245ec1048682834f195c10c90bf034e08e632b812b086a3994237821da2f6082433e4219825610d47b0412b84e61102092c03d024a168c12941298b2a0ab2092c2bf0432036c09a81010ebe000c48e803d007e0164088813b05f605a4125823104a6039c35e802f0e5a1cbc38e8657024a04a439c871304b2464c45a88b7025625944f7832d119e30342a98d5e82531d7c001891d079600fc17d81691b3e04a443e81eb0256464c62b93a305560cf421188911efe17ea095c75f079600fc45a88b7114225941918d21131e03042eb8107207a3032094c3cb112613cc9d18be113dd049635e8129024a04ac26484f30a12367c318864b096e1a4210cc2bf026a01d6393813a807b0afc09a813b0206092c149803d0e720b7c39f80e70902197436f871106e24c24102806f890a44fa01ec2bf022204ec01e85d700ea1ac435e81ef01ce092c0818205055a0afc037420588ce15fc242823883bb195413884af01f752ac2054075807a0afc09a8111027601d439785d70206094c0d88293057e04d408082fb02d2092c118844906a203ec4b6896b12de22ac00189390ebe0774102878d005e1cb416588410cae034c26d842b054617641a7810701de051424c828122ee11ac39480d7218e17c20eec2bf026a040414980fb12d6000c3af85d70206094c0d8824b0a6e08642ec8107028a18d408d802f0cae136c24c828108961ca421b80dd03ba4ca210cc2bf05ad03ee2eb810304a606c415f813500b2092c1a8809f1002200c5aa8609085a1d7c6348609081e08640b481050462112410280fa8433175c0d884f70bbe) (ReplayFast.packedGroup 6 0x1644d482fb11f611bc3b840a780da09548bd4085863613aa038c027008727fc3e44001a21a0214021802722a60f744cd894d12262fec617800114fa0794053899b129a244c58f8a7d0e4e2cb48a98003155e31ac4a9888b089202dc0388afa816f0e341d48361016d01c602c891303ca3cd4393864117f61cc4399855313de23ec26484f3067a20e444c84971f82167c010400186b60f74013915300860214886899b129a0004861872714ee252c4768bd112a62e348d980590c8201844898c6b021e0e341d481e51b250006013899b129a2fec8a9891318d62554419894b11da2f444a98b8d07ba000403880590c8201841578785027a01645fd873314da299c69d8fff11b2178c16c8162827b30bc5fd891303ca3cd422d8495027a2ad2038cabb14e601c47ff40b7816e074e7ed87970f32150c27340018ffe01644cd894d22a6254c445894b17a2244c63580310e6219045c6806108921e140018bfb0df615a40f2822102622a7c05b8ac9093e00041d481d2800301640f2873313de0a2426488db113213740008fc08443253448981e51e6a12548a98c6b129623b45e88953171a04f6087813c83a70d840288fdb07e61e641d984e6827b0ea41c6857c821f0164320855311f60c0423e40b980b21f244a58bd1045a0a241ec8ff68113269c03440858636010e1ad8027163a19045998a7b22a60f744cd894d12a6252c4aa8913185e222c5c68bd111da20cc042804316562dcc60c404380b20d6c37d8b1d14f6447c79a84ff0c8201841578a950ad21e140218ac3011234ec57c40898b5624b439b83d105a6421c4bb8089021e0902021c35b152a29ec58e911f1e6a13fc37d8785008626e422483e106b601643d68b1d0c82018453d89b915f2463456b90f50441010e1ad89b900861202042c35b163a190459992b919f9009e05c8027027a003c587808503a61f22042c35b16261dac32e800f08b225344a5800316ba2a8c865898b113e021464f840f041a1de41a3413d86b60e8c05cc13d0e4e04f45a0894b16ba254c4458785004e02e41ad84592066157c44f865d193e2e6c106839f010902e61ad87850f8629ec88f871b164a06ec32e876b15863e0c10680b90d4d04f609e8027047a07bc013843d027908f602c8459007e1f244a68c2f00061c7c11e8b2103762afc1ea8af51f4e09262a982fb11f508f600783f9154d04f61ad802708b204f4595415b8aa62be209ec35b001e2c9409e803f07f22ab401585530fce252c0ad87c880870f24452402b86b62be2013c4eb004e1c9c1d5402786b6010c1d5802b06b62cac88683dd004e0e341d481ef0f9225340018e011552083e1b08151862a39320a5c35b206500ae015802702a2052a0c2cbd100b2106c63d8803184a06142c4865082a31b8c1ee831b0eb205441da83b30dd600420a8c3a90595052e1ad910d02962b5c36687c9129a252c5e88b5d06b60164561868715f2054469d84b30c860d64413415186b60164561823d15f100ae013910d07ba00ac0a88b0e83b7106c365415186b62c4c18d8a710752083c0e281db154500ae1ad814b221a0f740158c97165629dc55f87c903ca25344898bfb185e116a015c14b004e4434015805907ba0ea42b4831b0e661cc41078e2121d607145ff82c3097e008c335402b86b62b0c886802b07ba0ea41078150847b12cc17d8c7b26fe4fba107c759062a08cc4c5932907420be20a8c35b223e0a0c3e4894d12262b5c24f8ac3185e26e41ee813d164a19cc39084950b0a030419083011179052e1078151041e009c886824902960f741d4838d04fe2534001823d155109fe0f787c8849305740a5420f87ba009c886820f06b629c4589838d075207140ed8aa3047b08f418d420f804e4434107835b07ba009c1d4838d1656526c38f8b21047b133c4c5876f076a0912107c3dd075207143e4894d09d6000c1ee838d063619743ac8711099e3e8c532858321d60bc2013c02707550546587835b02ba2c4a013c35b004e010e5998b2d06320c6a013c043004e1f243668151221a2b244ca8ab10aa619a441b402782a244344a6894f0086009a0f0cabf22860a2a013c0270d9a26540f04027985e244c01381e10b3612620f0c9291561010e0a8804305a20576371831b0eb2363204ac09500210546021910d02960d6c0a8815b8d9a2b5a0a8c35b15861a1c3e4894d129630bc5e88353089605440ad8af882a314040a8415b9296154c30686ff0f0105461ad89551066252c5e88ac304920f4c0aa84b308a1052e1ad8b2b06b60bbc3718d8d0f422b5c39c87630d9a438c3e4843f1559010e02183aa8113014c0f082d3050e0c9422b83010346216c0684043a21a0f74044827f06b62ccc53e8ec9129a2fec4898c2f03ca010c053c45b1589010e02c835b166629f4764894d0e3e2c9c32e8b2d0eb21c4426b8bfb0e621ccc4de89ef0a3a226c4a9888b03ca15a42248fc115b2000602c8ec9129a244c5fd87310e6627bc294886b09e623e461781db03ca127c021833d0002057418e87710fda0602044d10d05b602240e280590e621ccc34387c9129a252c4aa894f12262fec61788f900062f4441989ef004e14742648289113621bc43280a707aa0a2c1a9841d0bf61844693851702960a940d18ed3025a16e42a98a6c829701640f28ced063a08f43d685b8814f)) (q (ReplayFast.packedGroup 6 0xdac0ae816b0da2044209ac00108ca021600081a1010a00041b5805d02ce1d5408080db02d20f743c2818f0ebe06f409a816b0dc6077e017816906d602740608389041a19743ac8e4722321ecc8c141bd800202140b387550202036c1b5816901ce190408481cb05f6006c1458555115633cc2618846832f198c213418f85fa000c20a88c512d6097c7f68245119a139447982a703ca079c16c40bba27e06c412a917b00d22e4c05d8344810b000401780010eaa0684000810107ba063c0cb87590cba036c1b5816902ba05ac042875f1316446499487110f8244fc44f82290d521e541604197800204041ee81970ebe1d6432e80db06d60574389816b04b2273c212889d1162481a0cbc3a9006d063e00080db01ce19043c286fb02121124080836b0e661cc40cb8553031e06f40b581e505f60a9423c41bd87ba029c064418f8aa61834320810106d605a43af818f05fa399c2ee903f0ea21a6a0cbc00106d6036c39887330c8204041ee8569075200dc3af82fd000624744b584c3055e06f40b581e5139e10944c9889d04be065c156858d0d2906f600080db06d604041ee83a9006e1d7c001891d12d60abc32084c307960bf439887330ad20bbc0888e17097a1ce434a82330f3a1514256819712ce10120cbc36b02021d7c1e582fd02d219ac7a7814f113a22c41569193032e15542ab81bd0852082a042c1e50006264c212888712d6177412f824505a602143098eed0bf5063e080836b02d21d7c0c782fd132625844ad81df058622c42ac832289df184c12f446581b6039c35b811087fb000c45481950d1242ca02cc05908c90d6e02c83fc80af016402b409f80b2027a191c0590645040e02c810282570d6c09544ed80b227ba22ac05908a9117e02c845e89cf0d6c8c2401d80b20072056c05901590c3e02c830e84270164109403b80b200ea26cc0590c29047602c811c899f01645ea44b380b24032252c0591e8d127e02c891880c30164030421580b2085224dc0591e3512661ad8b72892f01646e2448180b234ea23ec0591d0111e602c88dc88df0d6c507446386b612ca1f7c05907dd03ae1ad80ea88b7016474a444b80b2146221fc05917fd107e1ad8d4a881b01646e1434380b20d0a204c05919fd101602c8f8887c30d6c8d943d380b2249a1e8c35b1e550f2602c8f0887730d6c6c443ab80b239721d1c05913bd0e7e02c9278873b0d6c204439b80b241ea1c1c0591b310dde02c906e86e70d6c95c41a186b606820cbc059032d064e1ad819286b30164693434780b24e8a192c35b26650c0602c882685ff01646d1418180b2060217cc05912fd0bc602c907085b7016438142d780b22e52169c05918490b2e02c89e28587016446742ad80b221da152c05911f50a1e02c8e0e85070164709427f80b231ea124c0591001091602c8802848301642d8423d80b216da11ac0590b71088602c839c83830d6c59241a786b62b0a0b1c35b14bd057e1ad8b2a82b70d6c58e413d86b62cca098c35b15ad043e02c839a821b0d6c20240d186b61032058c35b14f5021639985ba80e305e40af4043875210ec1228395072609cc021405380b22fec1c38501129625545e8883311ca34ec78d85fb0bc623fc436873500a6421c2cf81a2800300041d54037871a014401b81a7036500de01b805122f612941dc826d023601a41ca83c70365011e2c88d7a806f0f8c16b40018002009c01b86b5046a01c40008047004e00fc04285532191021602c8727038101c60008047004e00dc1ad845905f62cac01f815b00b219045a540478002003c042403786b62c74861835b087a2c72000c001006d010e08d8046806f0d6c8d9859b1ee5000602c84eb0002009c1ee856900e2010c35a87c9129a244c5fd8c2f18d61ccc01b8a97158a0e1c39880b11b8a19aa058cafb00b21ad43e4894d0c82092201bc0590d6a1f244a58bd1129a1e1411880d1071a0ea401b8a8100061c7c54c8abd06c201441f981b30c120ecc1ca88050022046c058403780b21ad43e4894b17a2254c5c682af0e621ccc4aa8833021e043420f907b08c600da087c0590d6a190403082af09c201ec1ec889b26f62ffa068c0590d6a1f244a58bd112a62e343208061055e2534398873311da02e4540810f1569010e03884eb004e2c7c068894d008503460138a8d157626a41ee856917f61ccc7ff873101a219ac0ac809c81a3009c5468abb13521e141ee856915e201645fd87330e6227bc294885f10d6002c49884f3099230bc1ea8fa70e3e000c47c860d0aa623ec180833d026219bc192859f01a104c602c87c91a4e252c3a68bd1025a0e0c26c85b880e349cc03886b5010a000417784eb004e0f743e4894d122631ac09e838d075244340018131194504f602c86b50c821f244a68bfb0e66252c5e88953171a018417780b7027a27bc46c81730c263f6c402840f02c61e743e0854525b1058e78392d4827b02dc53f80a7279102de02c86b50f92252c5e88953171a02dc1e78ff6816f016439986b50c82018439888d90d362422038c08500020bbc275802707ba2a34038894d000602dc552838d075204c61b080511fb60fcc0d990f907660e4c72840b789d6009c546800107ba27fc02c8003154a029c52b8bfb13de1ccc61789a9159e166c09880b70e6219b41448c4f103d02de4d4873109e6) (ReplayFast.packedGroup 6 0x3461b0849d0021033601f838d0752380c07890ac817b0e1406940bb8c2e10a412f40a7802a0b4204ac51d09e621fc0f58c4f0c61022e10d8d9f069603cc28440858e5a015a031c4d10f19015e264884100ae1e32027c15b005b133c0af4015807a00b419c8014805b013c03180c9005a4c32036c7c304f611ec40a402d802a0fe4086800f010a01b40b0802c80db1b6c233806c80c713ac98680c9010a0054027845901160a643d887b30502019c03183551f8600c41ea82fb03be02f479b843e8117021400a804f08b2003c086808b01a201b2045cca3000625340f3406d828607f489f404f802a0ce400a8085098a4c34064804f010a005422c808b21d600c44fb8c5304aa099488381b10116003c7e7803f0c92077c78c847107823e1c0349461052a18bc40d8f610c560b242bf8e03041a03040da831f114622745c68b5d055a1a5408b85530ab6156428d899d153e1bbc1b4404f810a005406486e905de013a00ac01507b900de1928341005500b6025802c802b0054042803700da012c0b080c9005b00b403f86db0caa1d8c05981ad0cfe01a414b879880db021401b807f0db6195423383550bfa063a00ac085006e005403680c8810f3a345aa8a9e80db01fc36d8655005a119c0368f8706a900b604386db00963b140e3802d050246fc3128418802b021401b801501921d8c36d8095134e0a0204ac7630db6195435280950a5e10da04ac1b1221644547628543089a518201bc015012a039c01b816902ce0dac08087550212154c00d4037812a04240d480370192022e053808b009602ea04ac015010a0254275910d261a49cc0188fc30192041407480cd03cd03a67e183d5020a03343e486c1159203a4068814281d3175c2fc85fd01d20d5432b846881a3122c06e40cd87aa25344a5895517f630bc5e8883309da0e1c3ba8353093608b42ed886d043e0a22061c0b90bf613fc27c8867030215d204ac037012a4c3404281b70096032405dc1ab04aa030c05d4095a61a00dc064808b814e06c412a804b22f602ec61082ed0432004201bc015006e49cc8868ca309d6000c4a687c907fa00c201bc36b02021d543af800312d600dc0b384150682042201bc11101fa021400a810102220dac00188ef11520bf40738755021218342a984bd0b26032407780370dd2122c8bb91bf01ad00de73a816a80332a943608a9a802b021401b80cd06d605a40808755011603fc00c810902ce005407a408b819a1d7c066836b0202000c4548755011603d46d98108811703340888037010a025407e40198db6195404a8019010e0ed409f808b29560982045c4af0261006604a86db0ec6046c045801101a2006424482e481a31ecc15d838e80331d8c32a86db0022046c07f80d1027211d400c889f0f6a1aa485081cf077d034636d86550f320ae415b82e1056a1ed406883b681171b6c32a808b0a860ecc09880fb08ba0b92098c6550f6635da07dc65501f5046e3b1811b0db6150c1d98131040e0b92098c6db03b9046e134801081ff070409881ab076a10cc09f8485033a03fc08d41318db61d8c09881af0379070636d8655036204c40e083af01860b920e0c13f076a0d8431982670f66438c00c41318db61d8c09881bd8f2e1e642a28f8082630ec41f3827d04a1033601b808501924c3404ac07f071a0ea42bf8ec51c0603842014037806e04c41b5816902021d540738107012a059c084854b0035025609880cd010a00bc32b8051094617c404a832b1fb60e3c1b083af033f082417240cd806e4c2c01b81310202039c083875f019a00bc042865702020dac001896b084a091439c8957088903361b5800312d623141e582fd02d2059c066882b082a213c272845105a61d4c13c4131806e4c32029ca99154a11045324037810a00dc02987550262074c017413186d6059c080816907520e343af82fd082a3afc4314053a4e600dc04281bd033e079c4a98b8d03a604c40298a8d150e2a0c88b8417151d04c60ad813100560dcc20b81c080a7074c0cf83a9071a014c06441df8d861b04534405383ce199c3c28e030cb642b4140862503ee1ac484f820d12a62e344a68fc3006233440298af283a70ea41c683610cae3f6c07882330e51067e1d4819e837b00dc04286670f0a06f40f3910d09d6074c37d894d00062a645528053153d06f61d48085033f0e340c7c0c90287122c7014037875202141c6803702861d7c1b581010eaa039c0888109000612f4454891d12d6063c0b586c519b2077c0b2418f8752063c0b284011b66182442a80f48287067c2754037875200dc0de8142833f02140cf8143221a079c4a68003155e07940e9414387520e341b081fb00220b9c2f880f1215a380c0a1848d08d907ee1d4838d0766102c1d2829a83cf1f24026c04d0062166c1a641e587520e340efc49d019221540a2857f076a4d7406b419f875202141c6819e837b0bbc0fd917b0775067e37481bd028a3be4312819e83a725344a98003171a2a9454d8a9f24fe105c55341bd81923e1c036418f8dd207ec1d4838d0cae074c25d835482f739fc466409580a20cac3898711099a08cc13983a707ce025209aca8f24da05ec55e40a9878e01a2042c001010a003c0544085826a0214358800102020dac1ee81bd00ba05a41b580db0eaa059c3c2818f03be1d7a0dec00101b6)))) (q (q (q (ReplayFast.packedGroup 6 0x541248e8d00e9001e00a800504a600043338007027a2a5c58f8b2d137a2b1435d914907aa0bec4a9894b12aa05dc21f8ca9097e24e45c68b5d10661cbc154872d00be13cc2648d9f10fa17ec0f5821706263c5a003c00504a60024013808b000e01e4559859700ad01e6003808b000a094c01380090002199c05189a915c2369417d8929013a169445088ab018e076c66181851185015e002825315762acc35d807900ad022e003808b0062028e0028253013f106c2674007800a094c0138009002a26c4003894f012b26fc3e4408b800a094c0138009002a2aec55f8ee50d760d6404280758c120ea4290843a80bf257410881550991013e0028fc2804f001400a8463009d00260028015151a43a42678a90800f001400a81e0800b00f4002836b002a001c00481bb012d002600280e7000e00fc00a813b02020dac084855305f600240b289ab123a04940884009800a001c004843501ce01d400a8657181a1ed402f802720ca06c404580951cca0bcc23880ed043902563b985c88117001408082fb002a04ec0d8838502221af409540278012001c21a8005181a1ed402f807502120054013405f87ca3732013d13f00bd0026002801506d6025c002875f01ce0254083800502020bf41b583cb000e042401f85d9000622a400a813b02d211544c78993004e192c3268961018e193c004816b0826085c5c184210846142404540098c9a00140b48008812b0014003836b0202000c45482fd00ea042400a805f227e025432b80e70362027c0b58b83081e5184076867e813f0ba421c9355217e3dc2039c88f068d017e60681110b3a03d40d8828100ce121a004c64b001221fc118828c80b7027c1b54007800a04240038107000a051a003c05b000a1d54039807500be00541b580a3012e00141b5810102123a344b58bfb09da005409d872f11f225b447881110c1a154c1cb86870df60bec00b82c301ea001c12084d709d2353489f80a0800f154c333816906d6175c2ed80a1051206d44328653000e12d423f8593046a03e409640a380ea017c002875500e6195400a873905be446489f80c92652028606e8e0280f71bec2ec854d0d0e0924396872f12da25ac28e8529058623e422f886b05ae09043b7847f02e60284428407380b600143aa810109260daa02dc005002a0fec03a805f00b6023c8bd84a302a217c40cf825a80b70014084805f0d0e00543aa813b02020dac0c4875f04620bf400188a912d602ec7eb84d900f615c4441886b00b639ac03980d90b1e0b0c45a4075800a0dac00a8074813f1c9c06d405f800a017c11f408f875e195c1c984a309a5022e4558cf3212a0db434b405f800a1d5400a81a10212022c02f808f000a02560df80f4811f0054002813b01ce104c0b58109019a04447b5896d19e61cfc25e82170d2d017e0028109011600540d0813b0202044416380e70d7a04243aa873f01e20bec02f81650c920d5c20683a9215a380a02fc4bd0d7a1cfc05e84db1ed6052489f896d01de0514679917701ae1a5c0f9805e81171d5400a813b01ce1cfc080836b032a1d7a013c2fd07961012002c0050b4613ac01e802680df10a42774027819201bc00280270caa0054224808b011e26245488a97150e298c2a9860d13ae1b541ac894d1296253c3d287391dfe2f4453f83ab08be2a1406e8e030bae0472047d273011601bc053801508c20212045d10d24e601bc986801508c21f244a68c2f0096023c0d88005004e19541c683a90afe15f470180c101c212a4628806903b2328c1b08da901663c841d9902880df03249868005004e01bc36f8204810b0bec3e484bf129a252c6178bd116ba1cbc012809f094a018a03cc5d90a9a1f2449f894d129623a45fd8bd116ba0a44074809f094a17ea03bc27115e5018e49f85bc80b3085c4a6894b03060a945ae8741049e0d2a002c4eb007a4434002803080870e54731400581a60e5c0008667014e112435d8b47129a254c4a58bfb185e23e45c68b5d0e5e010c39684ed010a009414484f3021a236c0318553245a0cf402c82ff054a01dc3b38005004a13cc19e852910be147443f84c9117e07ac2cb80950642028c08b4063968e25345fd872f0d761cb42768c2f004a132445f84f308920e5c042894b16ba254c5c6888b12722bec17d8d9f08b61dc417f80ff15e642fc0b9808b042e292434b842f00f236c47cc806301f5022e279863105f614a442f851d10fe132445f886103d6022c6288e111f36045e1258edd085d0096011802518a1043602180d3014e021439c873b01fe029c2cd873901a64e0421a86f11ec217245ce40ff95f62bcc21a835d181903ee2fd82cf048d01de2a980770c1e049c26e8234810b2d1c4a68bfb09da1aec396872f12962f4439f84cf1ed624fc1248187133a132483185fa808703cc04280a7168e252c5e8894d185e034c224871d0e7e133c124840f0c120bec5e08043046e060c02b8ada80870e340218fce810b029c04280f3807e05fa042c231168e2534397894b17a2254c49c8c2f0d76112439f82fb0e56125c5e0808481170bec26486bb0116025202bc4cf0d761cfc1ac8187168e25345fd872f12962f444a98b8d127230bc396837705f610ac5e0861900ae085c22540e98e5e1cb41bb84c881a744340538031168e25340018ca280af1aec39f906300ad) (ReplayFast.packedGroup 6 0x1b0c21f88e917a20f5c1ec8ead06a6126c05c8571059a13fc43581230259017e5e88b5d081248dc34483db24fd0176986804380020e341d482ea804f105401240118022056c09e8043004e12640af86bb06b218340154011800a00445578043004e451494e8b1f165a2d1c4de804714fa0c0c57d855300b1009e008914500020044013404381e600466518011008602544a58bd1084a0afa01bc4a90cae00da021c00519460044078930d008626fc987939680af00041ca81cc806f0004775868303fe03b2008c011261a000400281d503ce252c5e880f1010e1ce401b806507ee03942fe830d01ba160c2539031260e19e43de4037800200dc25484a7011240c433d93070af221d201bc00106c6045400083630d06080489f858306521ef2008c00501e24c3400083a90086017401b867703f2196c2548c451f5a0bb414e826300ae150c142801080af070c2168632806f00041c683a900ba015c01b85830d66017a01bc0010952129c33d803680bf00041d4838d0d06160c1be80810a8a0ef4765405d80020ea41c681af07ee03940b88583061a11ca02bc0011dd646fc32d81b8808700041d4838d0cae382c24e83ff0996010a027d309023212aa023c129000100de8188081260d0026000837b07310016002800902b624f409e905d034e1ad43e4894b17a23dd442780370c121ce41b984b7008b00041c683a908760e541c993e70afe197c76b8080801349cc002800916162ae455189a526de27fc012c4cf0f9232d44a58955007a2f4441985670047413c00ac501125d0026002801513522a9455d874f15e227fc3e48cb50012252c01e8bd10e660d042504015800a190435a87c9129a254c4a5895512262fec5c68bd1106631ac399909100c200541c880b7004602ec2708025007a2aca00ac001000a1ad43e4894b17a219044a98b8d00c242444a689130e6631ac4aa8833002a02dc1c68023017613841e7843f0bae40ec569803d882a0e6a011cab5078a10542728370802b000400286b50f92252c5e88953171a42444a689130e6631ac3988a9f1532120405c84e1071a0f6421f85d720764b4a002c4eb000200145858b1515462bbc21284cf161e167c52a800786664c32002c007163e26f457d8aaf0c821ad418187c90b2e25344a583a315d62fec45982a516ba29f439985490aae154c2aa80470436211431888930e3e1c9c18d8731165a001414483c10716053c1a34007802a101c00380150d6a1f244a6891318d602dc9a04007802a101c00a86410d6a1f244a689531296244c5fd88b3171a2f44635873300c2001c9a040158062000400a86b50f9225344898c6b016e286c0118a9e802b00041c683a920764ffc1c683a90c821ad43e4894d12a6252c4898bfb11662e345e88c6b0e66018401e8007802a02ec46c83cf000e0e2a01ec00120764b52013cafb06664c82012c5e1079e0e2a011c33325a50056212830317a22d7460084b305a60b6c30c4009878a1f2465a894b12aa0e6c2ef8bd110661ccc7ba884f09ca17142274007829e110a002c00106f208e400287b51d7633841c98f50800b00041bc823905de1ef47059031045e0e547a8836f2375000e18b8001807a00041b58015012e000c0038001000a09c43aa40058006199c00081090ffa005409d800502ce04040b4836b000e1a1c0e5809d0516228445586cb1e3a23144618bfb17a20e1c39784d908fa1cb40ac8202800700540d0800188b213ac9868003000e029c00282e30002005438e807704e2166c8c54003a4e600141718001000e000c32a802700121ac4369899505f6106c0bd40098046009c00183d5000a0b8c00387c9087e00244a6894f0bae0e34617871d004a083c09a4023804e008c3698a9b0f0e0652014cb2d137a2b6455786d30fa5009e3fe800307aa001417180010cce001c34380151362450c14582fb013a0e2445088ab0052026c66181a51186042c0c24023a1d600143fe877d00060f5417187c909f6253c011828a8013000c1ea800505c61f2421f894d129625542ee8c2f17a220cc397877509ca11f40314003802a001455f80030da62ac2001c005033200141718015157e000c0428ac5249a00041388006800700141718007002a1f244a680031532252c5e8803f071a2b141d48361156a00240a88ee0800f013c07380150276009c0038459009e0bec0738015027600140b3836b04a600fc08485530e4e015c4b088a11156235c67982c321620cc41548f1d0c7e192c3268111097a167408881d901b6039c09d836b0e5a1cbc341805f018a125443f833f0a7220f402284d480af013c003845906d600140b380150276039c17d803f0212154c39380db00ba05a4129872f070e13b404b872d0cae13cc144887d022212f402b864b0c9a18c407b805f1a2622745ae88ed0e92182c2c9405f83b207ac1e1867e80af0b0c1e488c700bd013e27593df014e001c22c804f07aa001412980010cce00fc35d91490e5a10fc4a6895312aa17746178b8d10661cbc01284c900be21bc17d845b063a015c16a834908ae05e48a381a280af0cb4046401b8bb61774144882100e5001e00a8005000e0dac0b4810102ce017409d80e70eaa068439f825303960bec00d809d07121c740ca824505ba23342b5820d02ca1d7c5d385d703b2041c07a83110141009e35e81108013)) (q (ReplayFast.packedGroup 6 0x4c32012c4e3077100666fe83f50001001e002800700321df401283ad019600a437192a90002024407181f120761ed481891830b02175c28584830782325404c40078002001402280071c55011600c800506a20124022803b02b9012600082ef0dc63c1c2898fad0a8a1e6445c8763033618ca022c36502c500660028019005b1df40168031a5520012016c0010052009406583ad012207c425c80e3206240ec8c185810bae142c1e08cdb05ba43b4184402986be069a012c35f1589007e0d383750161004e1d983a0800b0014275400f8db600ac03f838d00d20f1c0184005800200a40028025007e014c007865516b2004c230805723864b6c20883030f920f1465a839b129a252c4aa88b316ba20cc1e6810f0442335471b85ad18b2007c1568289111e3c92014c005004a003c0008b59032100969868001008a00b40128053001e001494e91c300522d6438e8461157e29dc4be84e6808b1bec014403986a6018a014c001005a003c0028b5908c21f244a58b5d17a2253c4a6802500a60324082877d0052013c1a084090506418c3c48613003a02b454c402d80020014024800e804b0004002800f071a0094016805316b211843e4894d17f634942eb803185d60002016c02500a61df40148001000a0e34007802500a619545ac802d062a118401c87c9094e252c8188bd11bf20a0c26387390c121c4c0e786a90cf6062c022829507a20fca012c001071a001400786db005600c403f806901ca0f1c2c184a71ab60092029c0532619015e39687231641004e2af876b0025014e007803d8012032201cc001071a1a8c1be80a90b0500c636d802b0eb2201c7628d3d1dee34fc22386a8801f0c6c00781ef000a1f244a6805717f622cc018876b073e197401c83668063014c007d30d001e49cc02b800f006201740e287c912961e1437d877d00790176000800f0f0a1bec00286e30632119c3be803d12b63f0c0648ca31a9e40ea01ec0050d0e2f445ae8341007a2a7a02bc00503760064029c1ef0f92252c5ae8bd100621bec027925b03de1f244a58bd121be1e9421283411339013e0028687165a00f45544041858a0002018c04103de1f244a68bfb00620e7c2eb894b16ba2f44002804f261900a60148ac4809f000418a803f071a00b42a3903b05620a0c30483e880634c34002803f008207bc3e4894b17a2013c0188052809f0004002802d1f5a0e3432e837902de0ea402b404180824c32022c001046640c438883930e260114034839d04d602d419b4045846604cc9c98136808300040278041038a1f244a58b5d17a200143ac803f071a0ea4022903b0c120a0c1584041800a4c3400087590cba1c443898233113e40c41118041010208944c08ef6809f00149868759009e014e000865d005a1c4c119909720624c1c07281c90101013e3ac8e6c807b0c0c21284b305b60c0201dcb59000100e687087ed0e4e1c4c65082590606043a018c73904ed00b61c6865d00ce0f8c06f402b80021954a064025826e0a8a002c00509d500462649082800b4c340648001002200144df87c912962d7401284b905ee51542cd846e804b004400280af0f9225344a58bfb16ba0e7c2eb83670056000481d81f1004900ae39382aa804b1c9ca2a4005800a032400080e306f606c401c811f0122012a011d1350cfa1414027401189d6032400080230d62004402681ff0049008e0648019000a003c7e780310046192465180011f860c0c1c087c90bae253481d85490549009e00081ff0dd200961bf80d50cfd008e002803f08d63f640cc92af129a241470283032475006606480070001004621e8005802200640ad813d064a00b400c84b70002006409e8011127a00140c98c5f09720dcc0b1840912da22ac6d9802a8033004400c8023163e26f45578ac5165a1aec3e940238032017401189a9154a2c643d280948047006402e8011000a199c0118025082a133c4d889bf004d00964c68aa90d76133c396872f083a02e2011ca9913222afc3d28b468033000402e8011000a006458f8aaf158a0f143be8303267629f462f8b270c92115457584b914c20c3c57d40198f0a017400880050efa00645528abb078a0c0c0118ae10bb2263c22a8c7312b622c41ad8707050d008e0008acf0b36169c52b84b914e600ec748401980221df402e8005004a014c00c83c5004600f43e4805f12b6230c4c78c1313322b8c99c904f0bba0c0c4b581031a6d008e0008053078a1e1433386fb18be008c2208a6b0606263c15e895a80330004002801100ba1df4012805300c2317c93f8aa700321872029c00115322acc181854d267634dc5338c5f1579009600080110efa0174002806f00a6009401e87c90d62017c4ad8c130bae46fc5d781b8804b00043338c5f009a1f240128953132a26144458c7880a70004037800500a6019425c92d480a700044c6806f00221df402e800518be014c532804d1536252c99d817d03d22f443d587ad060a0c1c1a1875306a62222037c00100221df40028a9906064cec53384b91f66292a01ec415129a252c4aa803d17f62f444198c131d5a159c0378561209e1404a74406580ba00444c68aa700a629944a986c3171a1c94391874b0171008e20a83c5129a255401e8bfb1066263c60989990045018602e8011131a2a740298a650bb215344a6894b129e) (ReplayFast.packedGroup 6 0xdc89f85f9223209b40168074806f2dec039403380ba0234064400580020014014402d8e2a020c0cb402981920004013875f0042036c3aa8105002200040b380e702d6085420a83c504ba074469688a911561d4445988c702ea110a013c001047e009600f80c900be02240468073230601e42c08cdb013100860008041047d0016002802e803f00040174019800205a2008c00106d5001e0308006801701a402a8036800f021c03b40058032015c02e8051025e0062000c0010191000e21882730129000627580010006009c0f7803b08c10006001800500021c7400380110caa007400582711fb1002e01380030e4e0fc4005401d80be0074033805300dd0076050913f0145004600280270006000439380070016052c92d80110051002e57784e704e22bea003c0010e5e002c0018007004e1ff40128021003a31d4306802d00760eb40498359129a007c3a38bfb05e200e2016c01d004a009c014c5971b710076012802100021c9c0058003000e0414577803b075a4abc4a5894f17a20072012c0010016000c0038027020a001402e805f011a0eb43e4894b129e2f44149865d003a183474683ab0e720374655401d956a29b423e82d508360072010c007033100060058003000e009c002805d157e2bd4056805f011a00b43e4894b17a236ac59687c30022052c32a808501ba000402684a900dd00463e1805d0cba1dac32c400b801600940188027000e0044049894d184625544198bfb075a001401f8003020a1cb4397801f00422b1417a929d05e20b5404781510a5201a40b9813f10e6018c0d18d2a8043001c013803f006200441d680930016007c2cb800b004e001c01880110126252c5e88003000a2ad4273841b08fa05440b9849e803f1cbc3968c2312962f445598adb15d6106c23e84d909020e6c1014011800600ec01880271b720114005c02700623a3a001c003004e26fa001c007004e04140058003075a024c4a6895317f6222c61180ad0e5a1cbc11b801f0332101c2d082f10021007e003802700160eb4001801f005210fc04989531116041456d859b00e1007e0018027000e002c04983ad007e02b411b9145000e009c00f8597156a027c578401f98462b6c5708f3d0305000e0058003004e0014076801f0e3a3f3c025808b0501007e01382d08017000c04d930c8007007c3fe80250152001c0138105075a266c4a68953129625544458b8d16ba20cc5e7800b0e4e1cbc8fc8ab915de2c2c53885530b3633ac10b8059004208ec182883910f6000a005cbcf17f6052c37d8b0f157e29dc58c8af504ae1ccc398800b0596190410b89310d2a146c260875700660a9c159815309e5007e01280a9004e001c1f0925b0c1a007c3e4894b17a20e0a012c02700620092056c0271d1d02a6013800500ba02342718db880731f244a58bd1007101c61478ab313322b945358ae107b212c2008c01119d500a600383ad004e04142ec85db0bba107c3f6899915ca29ac13792af0e5e0b544aa8529106621cc0384027804e0014014930c80030d8c00040a78c0a0002052cc5f0001028e19780008143044c000409d8666000204dc4b9000102662858000812b180c000409183c6000201ac0350001023604880008117090c000408983e20002043c6b30001021684780008103153c000407f8102000203ec1d7000101e6818800080ef3bac0004075942e0002039d03b000101be7c7800080d7062c0004069a03e0002032cbaf0001018e68e800080c30394000405f81c60002001c00303d90176185800080af0fac000405587da0002029c201000101360fc800080930dec000402980020a643d9830b01c6460c50b94931ebe203c60d402789d649cc0028049004e00a4029804c80530014024802900a74c34027c0010caa1b6ca0680e300fe407c0894029809e001402480270cce001c3c283ad0f92254c4a58b8d17a200a4078804b1f9e0f4c3068d9a809700041858657045650b43024029800e0eb43e4894b16ba2f444a98b8d00522acc4cc8a6b158e2b8402583530e56085c8ad8b830f560c1c37640298b4200a2027c0312619012e20d8ab28053000c3e4894b17a2253447c8bfb11d2253c0038105000a0e5c2a685d90522263c147802906a60bc402582d307de24bc16684ff09f215d40c080a5019d012e3e4894d17f60bc44a58bd106a6263c147854d0bb223a414888f9000a0e5c20e8da51d5a030a014c003129a2fec4c7828f0a9a1764474829112962f4447c894f000a0e5c55d8029023a1cac75680550c2617ec45d83de80330b9400c404989d64c340008007000a038c0248001061644fc18d83eb292609b40fa8f6f049a01f42488e348093000407180052076161406e8fa31a9a0c6a018c00107520e3481d402980060a3c002839715662aec414854d0e563ab408e8157029a184c2ba823d00d617ea00cc0010616014400c838f036603441c9833a8033000402882751e7e19940a0901e800f000400292292619001600280190196001400c83ad0002001c25c80190061001e002801900520124275843d000d00b655f837514ed007e00f80eb06ea25ea003c00500320eb4000802d16b2001400c8029000e01261938049064e1b1c51f40498e4e0d9a016c005005a00669868019000a38ac00283510032012c14f8000808b16847be40198032))) (q (q (ReplayFast.packedGroup 4 0x1af43aa873f0342003c0b5821718860422007c0010029000e00080050022025c002800d0002039c08886bd03421d5400d816b01da022c10b810905ca0194007838f0006034200dc005000204440d08015808e03f2007c001001a1cfc3af82271d6210944b688ab19e6378c1a7400d800a000409d40058002001411f400780020044083827f08be25aa002c005001a195436d80070ec201b2003c001001a001436d802b0212003c02081670222001c3aa8dab12da22ac00b80f50136460c027825d0542137c3af400f801a003c002400d8192000419c8001005e0034018809d000a1d64016400d8002004400c8031013a1d540b380db0ebe0f1420a82270212183481f8dab2096190c322864712d61ccc459801a800b000419c8001047e00040178001001a001432b81110212167400e80f4801b000408481a900021d7c002875501ce00340148167082a213c4b6896b19e62fec459801f002a0422006c0010ebe00840028755001a02940b5802902ce1054084834112da22ac0e840298002001408480010222002416340218002010c11f40158002004400c83c50cce1e1437d80a502d6044422987ab18260f34110814f00290016000823f00020014014802101ce00bc00081090eaa036c320803302d600dc19a8e8c806f1ce4064802d80be) (ReplayFast.packedGroup 3 0x4fc047801300d23dbc79f826d071e0012005c003001e09c40068011003200043af800f004e05ac3aa8227084a00240b3825d078a0b54852821305f2231c46288c304b222ac5fd88b317a2456c66a900108860b4c16d80ef041a0484055856d00fa082c08380dd08ee01e403f80be8013000411f803d001d0016172848e8007000408880fd00220004002809700020044002800f0cae000c012818d003a002c076816d010246fc01a4003800a00440008097000a0004001801b001e195c084811101da167404580f50092019400481b10122008a007c00d0002016a001c0050002004404b8005001a000400180e70222)) (q (ReplayFast.packedGroup 2 0x1430681cb04ba36ac4b5897311f220cc0a990570026041c00385d90e5a1ce43b782d70a5201ec0b9886b060e04b2009c003000200343aa800902ce072c013825d02d60b5408480051b5625cc419844f0782002c02e800f0cba01ac0888053009a005c053828101e90016001800f0016002402e81511316) (ReplayFast.packedGroup 1 0x3e000c0078271000200440018019001a002c1cb800f0cce009c0b5865d0eaa00240b382d50212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h100 h107 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3232 u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z3977,Z889,Z889⟩,Z1526,(R u112 Z2371 112)⟩,⟨⟨(R u71 Z308 71),Z3498,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4050,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1661,(R Z2591 u122 122)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3746,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R u57 Z1226 57),Z4135,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z701 7),Z3903,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R (R Z2167 u108 108) u122 122),Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,(R Z3995 u107 107),Z925,Z925⟩,(R u27 Z1545 27),(R u112 Z2416 112)⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4081,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1716,Z2629⟩,⟨⟨Z580,Z3789,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4158,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1988 71),(R u54 Z2759 54)⟩,⟨⟨Z751,Z3921,Z751,Z751⟩,Z1454,(R u44 Z2237 44),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z4013,Z977,Z977⟩,(R Z1582 u91 91),(R u57 Z2490 57)⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4099,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1760,Z2655⟩,⟨⟨Z625,Z3837,Z625,Z625⟩,(R u27 Z1333 27),Z2040,Z2812⟩,⟨⟨(R u1 Z808 1),Z3940,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,Z2309,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3424,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1028 u5 5),Z4031,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1621,(R u121 Z2529 121)⟩,⟨⟨Z460,Z3680,Z460,Z460⟩,⟨Z1193,Z4117,Z1193,Z1193⟩,Z1880,Z2678⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1383 27),(R u121 Z2100 121),Z2837⟩,⟨⟨Z856,(R Z3959 u107 107),Z856,Z856⟩,Z1505,Z2348,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3236 u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z3981,Z896,Z896⟩,Z1531,Z2382⟩,⟨⟨(R u71 Z312 71),Z3510,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4054,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),Z2601⟩,⟨⟨Z529,Z3763,Z529,Z529⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),Z2738⟩,⟨⟨(R u71 Z714 71),Z3907,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,(R u44 Z2177 44),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z4001,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1550,(R Z2434 u107 107)⟩,⟨⟨(R u1 Z377 1),Z3574,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4086,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2643⟩,⟨⟨Z596,Z3811,Z596,Z596⟩,⟨Z1303,Z4162,Z1303,Z1303⟩,(R u71 Z1997 71),(R u54 Z2765 54)⟩,⟨⟨(R u112 Z772 112),Z3927,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1459,Z2276,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3380,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z990,Z4018,Z990,Z990⟩,Z1587,(R u57 Z2499 57)⟩,⟨⟨Z433,Z3617,Z433,Z433⟩,⟨Z1158,(R (R Z4103 u100 100) u107 107),Z1158,Z1158⟩,(R (R Z1796 u100 100) u107 107),Z2659⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1345 27) u59 59),Z2064,Z2817⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2317,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3445,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,(R Z4036 u100 100),Z1035,Z1035⟩,Z1630,(R u54 Z2542 54)⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,⟨Z1200,Z4121,Z1200,Z1200⟩,Z1889,Z2686⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1387,Z2117,Z2841⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,Z1511,(R u112 Z2357 112),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3987,Z902,Z902⟩,(R u27 Z1535 27),Z2396⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4059,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),(R Z2615 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3775,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1260 121),Z4150,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1958,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3913,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u91 91),Z2185,Z2892⟩⟩,⟨⟨⟨Z88,Z3335,Z88,Z88⟩,⟨Z951,Z4005,Z951,Z951⟩,Z1562,(R u112 Z2476 112)⟩,⟨⟨Z391,Z3589,Z391,Z391⟩,⟨(R u7 Z1129 7),(R Z4090 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,Z2647⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,⟨(R Z1317 u122 122),Z4166,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2003 71),(R u54 Z2770 54)⟩,⟨⟨(R u112 Z784 112),Z3931,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1466,Z2297,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3386,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,(R Z4022 u107 107),Z1000,Z1000⟩,(R Z1610 u64 64),(R u57 Z2506 57)⟩,⟨⟨Z443,Z3633,Z443,Z443⟩,⟨Z1172,(R Z4108 u100 100),Z1172,Z1172⟩,Z1806,Z2663⟩,⟨⟨(R u6 Z644 6),Z3861,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u57 Z2074 57),Z2823⟩,⟨⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1492,(R Z2326 u125 125),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3471,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,Z4041,Z1043,Z1043⟩,(R Z1637 u128 128),(R u54 Z2560 54)⟩,⟨⟨(R u27 Z477 27),Z3719,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1210,(R Z4126 u107 107),Z1210,Z1210⟩,(R Z1900 u69 69),Z2695⟩,⟨⟨Z682,Z3885,Z682,Z682⟩,Z1391,(R u44 Z2130 44),Z2846⟩,⟨⟨Z873,Z3969,Z873,Z873⟩,Z1516,Z2361,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,(R Z3991 u100 100),Z911,Z911⟩,(R u27 Z1540 27),(R Z2404 u48 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4077,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,(R Z2620 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3783,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1277,Z4154,Z1277,Z1277⟩,(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1449,(R u44 Z2227 44),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z4009,Z972,Z972⟩,Z1570,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u65 Z403 65),Z3598,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),Z4095,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,Z2651⟩,⟨⟨Z616,Z3829,Z616,Z616⟩,(R Z1321 u122 122),Z2017,Z2806⟩,⟨⟨(R u1 Z798 1),Z3935,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1477 u125 125),Z2302,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3412,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4027,Z1004,Z1004⟩,Z1614,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3656,Z453,Z453⟩,⟨Z1186,(R Z4112 u100 100),Z1186,Z1186⟩,Z1863,Z2667⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1379 27),(R u57 Z2081 57),Z2833⟩,⟨⟨Z845,(R Z3955 u100 100),Z845,Z845⟩,Z1497,Z2335,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3488,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4045,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2577⟩,⟨⟨(R u27 Z493 27),Z3733,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1216,(R Z4130 u107 107),Z1216,Z1216⟩,(R u54 (R u6 Z1915 6) 54),(R Z2699 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3898,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2152,Z2853⟩,⟨⟨Z880,Z3973,Z880,Z880⟩,Z1520,(R u112 Z2366 112),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3233 u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z3978,Z892,Z892⟩,Z1528,Z2372⟩,⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),(R Z4051 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3749,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4136,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1935 70),(R u54 Z2706 54)⟩,⟨⟨(R u7 Z703 7),Z3904,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R Z2168 u122 122),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,(R Z3996 u107 107),Z928,Z928⟩,(R u27 Z1546 27),(R u112 Z2418 112)⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2630⟩,⟨⟨Z583,Z3791,Z583,Z583⟩,⟨(R Z1294 u58 58),Z4159,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),(R u54 Z2761 54)⟩,⟨⟨(R Z761 u48 48),Z3922,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1455,(R u44 Z2238 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z981,Z4014,Z981,Z981⟩,(R Z1583 u91 91),(R u57 Z2493 57)⟩,⟨⟨Z424,Z3614,Z424,Z424⟩,⟨(R u71 Z1153 71),Z4100,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1763,Z2656⟩,⟨⟨(R Z627 u69 69),Z3839,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R u112 Z2045 112),Z2813⟩,⟨⟨(R u1 Z811 1),Z3941,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,Z2311,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z4032,Z1031,Z1031⟩,Z1624,(R u121 Z2531 121)⟩,⟨⟨Z463,Z3684,Z463,Z463⟩,⟨Z1194,Z4118,Z1194,Z1194⟩,Z1883,Z2680⟩,⟨⟨(R u70 Z668 70),Z3877,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1384 27),(R u121 Z2107 121),Z2838⟩,⟨⟨Z858,(R Z3960 u107 107),Z858,Z858⟩,Z1508,(R Z2351 u48 48),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3237 u59 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z3982,Z897,Z897⟩,Z1532,Z2393⟩,⟨⟨(R u71 Z313 71),Z3512,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4056,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u65 Z1679 65),Z2607⟩,⟨⟨(R u44 Z531 44),Z3765,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1249 121),Z4147,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1946 70),Z2739⟩,⟨⟨(R u71 Z717 71),Z3908,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R u44 Z2179 44),(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u91 91),Z4002,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u27 Z1552 27),(R u112 Z2463 112)⟩,⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4087,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u100 100),Z2644⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,⟨Z1307,Z4163,Z1307,Z1307⟩,(R u71 Z1999 71),(R u54 Z2766 54)⟩,⟨⟨(R u112 Z775 112),Z3928,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1460,Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3382,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z992,Z4019,Z992,Z992⟩,Z1589,(R u57 Z2502 57)⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨Z1163,(R Z4104 u100 100),Z1163,Z1163⟩,(R (R Z1797 u100 100) u107 107),Z2660⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2067 57),Z2819⟩,⟨⟨(R u65 Z826 65),Z3946,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1488,Z2320,Z3087⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4037,Z1037,Z1037⟩,Z1634,Z2545⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,⟨Z1202,Z4122,Z1202,Z1202⟩,Z1890,Z2688⟩,⟨⟨(R u70 Z676 70),Z3882,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1388,Z2124,Z2843⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,Z1512,(R u112 Z2358 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3257,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z903 27),Z3988,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1537,Z2398⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4060,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,(R Z2616 u59 59)⟩,⟨⟨(R u44 Z543 44),Z3776,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1261 121),Z4151,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1965 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3914,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1425 u91 91),(R Z2196 u59 59),Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3339,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4006,Z952,Z952⟩,Z1563,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4091,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u100 100),Z2648⟩,⟨⟨Z610,Z3826,Z610,Z610⟩,⟨(R Z1318 u122 122),Z4167,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2004 71),(R u54 Z2771 54)⟩,⟨⟨Z786,Z3932,Z786,Z786⟩,Z1468,Z2299,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3388,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4023,Z1001,Z1001⟩,(R Z1611 u64 64),Z2511⟩,⟨⟨Z448,Z3635,Z448,Z448⟩,⟨Z1174,(R Z4109 u100 100),Z1174,Z1174⟩,(R u44 Z1814 44),Z2664⟩,⟨⟨(R u6 Z647 6),Z3862,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1376 27),(R u57 Z2076 57),Z2824⟩,⟨⟨(R u65 Z835 65),Z3952,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1493,(R Z2327 u125 125),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3472,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,Z4042,Z1045,Z1045⟩,(R Z1638 u128 128),(R Z2565 u58 58)⟩,⟨⟨(R u27 Z480 27),Z3721,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1212,(R Z4127 u107 107),Z1212,Z1212⟩,(R Z1901 u69 69),(R Z2696 u100 100)⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,Z1392,Z2135,Z2847⟩,⟨⟨Z875,Z3970,Z875,Z875⟩,Z1517,Z2362,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3261 u125 125) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z913 27),(R Z3992 u100 100),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1541 27),(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4078 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,Z2625⟩,⟨⟨(R Z577 u108 108),Z3784,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1286,Z4155,Z1286,Z1286⟩,(R u7 Z1977 7),(R u54 Z2754 54)⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1450,(R u44 Z2231 44),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z4010,Z973,Z973⟩,Z1575,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨(R u65 Z405 65),Z3599,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4096,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,Z2652⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,(R u27 Z1325 27),Z2023,Z2807⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),Z2304,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3413,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z4028,Z1019,Z1019⟩,Z1615,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨Z1187,(R Z4113 u107 107),Z1187,Z1187⟩,Z1866,Z2674⟩,⟨⟨(R u6 Z653 6),Z3873,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1380 27),(R u57 Z2083 57),Z2834⟩,⟨⟨Z847,(R Z3956 u100 100),Z847,Z847⟩,Z1499,Z2337,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3489,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4046,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),Z2583⟩,⟨⟨Z496,Z3735,Z496,Z496⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4131 u107 107),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1918 6),Z2700⟩,⟨⟨(R u7 Z695 7),Z3900,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,Z2161,Z2854⟩,⟨⟨Z882,Z3974,Z882,Z882⟩,Z1522,(R u112 Z2367 112),(R (R (R Z3210 u118 118) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3234 u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3979,Z894,Z894⟩,Z1529,Z2374⟩,⟨⟨(R u71 Z310 71),Z3508,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4052,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1673 65),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4137,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1938 70),(R u54 Z2707 54)⟩,⟨⟨(R u7 Z704 7),Z3905,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R (R Z2169 u108 108) u122 122),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3997,Z931,Z931⟩,(R u27 Z1547 27),Z2422⟩,⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,Z2641⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,⟨(R Z1295 u58 58),Z4160,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),(R u54 Z2762 54)⟩,⟨⟨(R u112 Z769 112),Z3925,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1456,(R u44 Z2239 44),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨Z984,Z4015,Z984,Z984⟩,(R Z1585 u91 91),(R u57 Z2496 57)⟩,⟨⟨Z427,Z3615,Z427,Z427⟩,⟨(R u71 Z1155 71),Z4101,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,Z2657⟩,⟨⟨(R Z628 u69 69),Z3840,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),(R u112 Z2051 112),Z2814⟩,⟨⟨Z814,Z3943,Z814,Z814⟩,Z1485,Z2313,(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,Z1625,(R u121 Z2532 121)⟩,⟨⟨Z466,Z3689,Z466,Z466⟩,⟨Z1196,Z4119,Z1196,Z1196⟩,Z1884,Z2682⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1385 27),(R u121 Z2109 121),Z2839⟩,⟨⟨Z860,Z3961,Z860,Z860⟩,Z1509,(R Z2355 u48 48),(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3254,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3983,Z898,Z898⟩,Z1533,Z2394⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3515,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4057,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u65 Z1681 65),Z2610⟩,⟨⟨(R u44 Z534 44),Z3773,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u121 Z1251 121),Z4148,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),Z2742⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1422 u91 91),Z2181,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u91 91),Z4003,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u27 Z1553 27),(R u112 Z2465 112)⟩,⟨⟨(R u1 Z383 1),Z3577,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),Z4088,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u100 100),Z2645⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1309,Z4164,Z1309,Z1309⟩,(R u71 Z2000 71),(R u54 Z2767 54)⟩,⟨⟨(R u112 Z778 112),Z3929,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1462,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3384,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,(R Z4020 u100 100),Z996,Z996⟩,Z1608,(R u57 Z2503 57)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨Z1168,(R Z4106 u100 100),Z1168,Z1168⟩,Z1803,Z2661⟩,⟨⟨(R u6 Z641 6),Z3859,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2070 57),Z2820⟩,⟨⟨(R u65 Z828 65),Z3947,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1490,(R Z2323 u125 125),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,(R Z4038 u107 107),Z1039,Z1039⟩,(R Z1635 u128 128),(R u54 Z2548 54)⟩,⟨⟨Z473,Z3716,Z473,Z473⟩,⟨Z1204,(R Z4123 u107 107),Z1204,Z1204⟩,Z1892,Z2691⟩,⟨⟨(R u70 Z677 70),Z3883,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,Z2126,Z2844⟩,⟨⟨Z870,Z3967,Z870,Z870⟩,Z1513,(R u112 Z2359 112),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3989,Z905,Z905⟩,Z1538,Z2399⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3524,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R Z2618 u59 59)⟩,⟨⟨Z565,Z3778,Z565,Z565⟩,⟨(R Z1263 u91 91),Z4152,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1967 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z3915 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1426 u91 91),(R u44 Z2225 44),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3341,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z962,Z4007,Z962,Z962⟩,Z1564,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),(R Z4092 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2649⟩,⟨⟨Z612,Z3827,Z612,Z612⟩,(R Z1319 u122 122),Z2005,(R u54 Z2776 54)⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,Z1471,Z2300,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3390,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4025,Z1002,Z1002⟩,(R Z1612 u64 64),(R u121 Z2516 121)⟩,⟨⟨Z450,Z3652,Z450,Z450⟩,⟨Z1181,(R Z4110 u100 100),Z1181,Z1181⟩,Z1822,Z2665⟩,⟨⟨(R u6 Z648 6),Z3864,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1377 27),(R u57 Z2078 57),Z2829⟩,⟨⟨(R u65 Z837 65),Z3953,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1494,(R Z2328 u125 125),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3473,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4043,Z1048,Z1048⟩,(R Z1639 u128 128),Z2570⟩,⟨⟨(R u27 Z484 27),Z3722,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1213,(R Z4128 u107 107),Z1213,Z1213⟩,(R Z1904 u69 69),(R Z2697 u100 100)⟩,⟨⟨(R u7 Z688 7),Z3896,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,(R Z2142 u58 58),Z2849⟩,⟨⟨Z876,Z3971,Z876,Z876⟩,Z1518,Z2363,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3263 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z916 27),Z3993,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1543,(R u112 Z2411 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1105 u118 118),Z4079,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1710,Z2626⟩,⟨⟨(R Z578 u108 108),Z3786,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1291 u58 58),Z4156,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1978 7),(R u54 Z2755 54)⟩,⟨⟨Z735,(R Z3919 u107 107),Z735,Z735⟩,Z1451,(R u44 Z2232 44),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3357,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z4011,Z975,Z975⟩,Z1576,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨(R u65 Z411 65),Z3602,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),Z4097,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2653⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,(R u27 Z1327 27),(R Z2033 u48 48),Z2808⟩,⟨⟨(R u1 Z804 1),Z3937,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),Z2306,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3415,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z4029,Z1022,Z1022⟩,Z1618,(R u121 Z2525 121)⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨Z1190,Z4114,Z1190,Z1190⟩,(R Z1875 u5 5),Z2675⟩,⟨⟨(R u70 Z661 70),Z3874,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1381 27),(R u121 Z2096 121),Z2835⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,Z1500,Z2339,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3491,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4047,Z1057,Z1057⟩,(R u1 Z1653 1),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z501,Z3737,Z501,Z501⟩,⟨(R u57 Z1223 57),Z4133,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2701 54)⟩,⟨⟨(R u7 Z697 7),Z3901,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1414,(R (R Z2164 u108 108) u122 122),Z2855⟩,⟨⟨Z884,Z3975,Z884,Z884⟩,Z1523,(R u112 Z2368 112),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3235 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3980,Z895,Z895⟩,Z1530,Z2380⟩,⟨⟨(R u71 Z311 71),Z3509,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),(R Z4053 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),Z2594⟩,⟨⟨Z528,Z3757,Z528,Z528⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4138,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1940 70),Z2713⟩,⟨⟨(R u7 Z706 7),Z3906,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,(R u44 Z2174 44),(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3998,Z937,Z937⟩,Z1549,Z2424⟩,⟨⟨(R u1 Z376 1),Z3572,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2642⟩,⟨⟨Z593,Z3810,Z593,Z593⟩,⟨Z1301,Z4161,Z1301,Z1301⟩,(R u71 Z1994 71),(R u54 Z2764 54)⟩,⟨⟨Z771,Z3926,Z771,Z771⟩,Z1457,(R u44 Z2243 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨Z988,Z4016,Z988,Z988⟩,(R Z1586 u91 91),(R u57 Z2497 57)⟩,⟨⟨Z431,Z3616,Z431,Z431⟩,⟨(R u71 Z1156 71),(R Z4102 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1794 u100 100) u107 107),Z2658⟩,⟨⟨Z633,Z3841,Z633,Z633⟩,(R (R u27 Z1344 27) u59 59),(R Z2060 u100 100),Z2815⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2315,Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4035,Z1034,Z1034⟩,Z1627,Z2541⟩,⟨⟨Z468,Z3696,Z468,Z468⟩,⟨Z1198,Z4120,Z1198,Z1198⟩,Z1886,Z2684⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R Z2112 u107 107),Z2840⟩,⟨⟨Z863,Z3962,Z863,Z863⟩,Z1510,(R u112 Z2356 112),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3255,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z900 27),Z3984,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1534,Z2395⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4058,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u65 Z1684 65),Z2613⟩,⟨⟨Z538,Z3774,Z538,Z538⟩,⟨(R u121 Z1252 121),Z4149,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1952 u118 118),Z2745⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u91 91),Z2183,Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z4004,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1558,(R u112 Z2470 112)⟩,⟨⟨(R u1 Z386 1),Z3579,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4089,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u100 100),Z2646⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,(R u71 Z2002 71),(R u54 Z2768 54)⟩,⟨⟨(R u112 Z781 112),Z3930,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1465,Z2289,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3385,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4021,Z998,Z998⟩,(R Z1609 u64 64),(R u57 Z2505 57)⟩,⟨⟨Z442,Z3627,Z442,Z442⟩,⟨Z1170,(R Z4107 u100 100),Z1170,Z1170⟩,(R u44 Z1804 44),Z2662⟩,⟨⟨(R u6 Z642 6),Z3860,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2072 57),Z2821⟩,⟨⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,(R Z2325 u125 125),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4039,Z1041,Z1041⟩,(R Z1636 u128 128),(R u54 Z2554 54)⟩,⟨⟨Z474,Z3718,Z474,Z474⟩,⟨Z1207,(R Z4125 u107 107),Z1207,Z1207⟩,Z1895,(R Z2694 u100 100)⟩,⟨⟨(R u70 Z679 70),Z3884,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u44 Z2128 44),Z2845⟩,⟨⟨Z872,Z3968,Z872,Z872⟩,Z1514,Z2360,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3259 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z907 27),Z3990,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1539 27),Z2401⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3545,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4062,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,(R Z2619 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3780,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1269,Z4153,Z1269,Z1269⟩,(R u7 Z1974 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z3916 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R u44 Z2226 44),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3351,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z966,Z4008,Z966,Z966⟩,Z1569,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨(R u65 Z402 65),Z3596,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),Z4093,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2650⟩,⟨⟨Z613,Z3828,Z613,Z613⟩,(R Z1320 u122 122),Z2011,(R u54 Z2777 54)⟩,⟨⟨(R u1 Z795 1),Z3934,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1476 u125 125),Z2301,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3410,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z4026,Z1003,Z1003⟩,(R Z1613 u64 64),(R u121 Z2519 121)⟩,⟨⟨Z451,Z3654,Z451,Z451⟩,⟨Z1184,(R Z4111 u100 100),Z1184,Z1184⟩,Z1852,Z2666⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1378 27),(R u57 Z2080 57),Z2830⟩,⟨⟨Z840,Z3954,Z840,Z840⟩,Z1496,Z2329,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3477,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,Z2571⟩,⟨⟨(R u27 Z490 27),Z3724,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1214,(R Z4129 u107 107),Z1214,Z1214⟩,Z1905,(R Z2698 u100 100)⟩,⟨⟨(R u7 Z691 7),Z3897,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,Z2148,Z2850⟩,⟨⟨Z878,Z3972,Z878,Z878⟩,Z1519,Z2365,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z921,Z3994,Z921,Z921⟩,Z1544,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,(R Z4080 u107 107),Z1110,Z1110⟩,Z1715,Z2627⟩,⟨⟨(R Z579 u108 108),Z3787,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1292 u58 58),Z4157,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1979,(R u54 Z2758 54)⟩,⟨⟨Z739,(R Z3920 u107 107),Z739,Z739⟩,Z1453,(R u44 Z2233 44),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z4012,Z976,Z976⟩,(R Z1581 u91 91),Z2488⟩,⟨⟨Z417,Z3608,Z417,Z417⟩,⟨(R u71 Z1150 71),Z4098,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1758,Z2654⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,(R u27 Z1330 27),(R u112 Z2039 112),Z2811⟩,⟨⟨(R u1 Z806 1),Z3938,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),Z2307,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3417,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,(R u121 Z2528 121)⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,⟨Z1191,Z4116,Z1191,Z1191⟩,Z1879,Z2677⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1382 27),(R u121 Z2098 121),Z2836⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,Z1502,Z2346,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3495,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3739,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z700 7),Z3902,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R (R Z2166 u108 108) u122 122),Z2856⟩,⟨⟨Z886,Z3976,Z886,Z886⟩,Z1525,(R u112 Z2369 112),Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
