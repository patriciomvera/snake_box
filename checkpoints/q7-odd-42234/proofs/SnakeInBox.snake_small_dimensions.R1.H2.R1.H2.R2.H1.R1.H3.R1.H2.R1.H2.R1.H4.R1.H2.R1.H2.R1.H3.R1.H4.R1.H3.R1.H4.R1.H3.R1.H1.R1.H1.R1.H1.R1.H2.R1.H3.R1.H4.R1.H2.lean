import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2464240 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1080994218402152652) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 16107217008) (lf 6644080675) (lf 6644080675)) (lf 4362575917) (lf 6107619411)) (node (node (lf 647199) (lf 9445818463007429755056) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 16643981329) (lf 101716705222821) (lf 101716705222821)) (lf 292768064666468384) (lf 122060556427418)) (node (node (lf 118208171532435) (lf 3178761) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449600047) (lf 117660629778496) (lf 7449600047) (lf 7449600047)) (lf 5839118407) (lf 9371954918370892693662)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (lf 104465954168998) (lf 6241755205) (lf 7449665575))) (node (node (node (lf 73733) (lf 7449960527) (lf 73733) (lf 73733)) (node (lf 10773348923200854310916) (lf 12482723847) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356244535) (lf 52232641470487)) (node (node (lf 401425) (lf 141303956185273) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 136349643374616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695665) (lf 6510321741)) (node (node (lf 88520954929301) (lf 3178773) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672361) (lf 119861129461846) (lf 62125695672361) (lf 62125695672361)) (lf 43985364631560) (lf 123710025179297)) (node (node (lf 4228128799) (lf 3162463) (lf 4228128799) (lf 4228128799)) (lf 11511056563710617518104) (lf 5436465223) (lf 1117024664621449416))) (node (node (node (lf 1630343) (lf 1080995317913600174) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 16107044871) (lf 30239321546787) (lf 30239321546787)) (lf 96111964126363120197550110) (lf 123709622509769)) (node (node (lf 10403094675) (lf 141304358887615) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 12886376512) (lf 1417261) (lf 1417261)) (lf 5570650179) (lf 69825498701911)) (node (node (lf 7969822190145161560200) (lf 3293473) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607913) (lf 136354475212896) (lf 132504104607913) (lf 132504104607913)) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 12819095703) (lf 1105925) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 14966972615) (lf 131407546245323))) (node (node (node (lf 630829) (lf 132507192074449) (lf 630829) (lf 630829)) (node (lf 819750800901554310) (lf 12885426193) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551833775) (lf 52233044189267)) (node (node (lf 47830433718291) (lf 141303956250817) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685025453) (lf 125356540198966) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 129207314784459) (lf 59380406698020)) (node (node (lf 106113677910169) (lf 12483338298) (lf 106113677910169) (lf 106113677910169)) (lf 279255615845777434) (lf 132505178595533) (lf 7315742765)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080994217999302828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 17046741118) (lf 3422904355) (lf 3422904355)) (lf 106115557187757) (lf 6107586579)) (node (node (lf 1433745) (lf 6577340466) (lf 1433745) (lf 1433745)) (node (lf 101716705222793) (lf 92369177608216) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421857) (lf 6510321755)) (node (node (lf 7895918115861830975622) (lf 3178765) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 12684861595) (lf 3211591) (lf 12684861595) (lf 12684861595)) (lf 104465886920854) (lf 13758980293) (lf 7382548518))) (node (node (node (lf 1122437) (lf 8523735119) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 13422362631) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211759) (lf 51682885648406)) (node (node (lf 1450129) (lf 884796) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 88520954929289) (lf 3326229) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494582086001678942224) (lf 131955757547606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013063) (lf 123709890961617)) (node (node (lf 6375596059) (lf 3342687) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 6375989323) (lf 1925227))) (node (node (node (lf 79791760533807327459983364) (lf 62129856946257) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691323431) (lf 17046683655) (lf 3691323431) (lf 3691323431)) (lf 106115691405471) (lf 119311441666201)) (node (node (lf 1677893651) (lf 140754603065534) (lf 1677893651) (lf 1677893651)) (node (lf 7315234859) (lf 15033860192) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 52232909938767)) (node (node (lf 32437673615379) (lf 3309861) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 6778806307)) (node (node (lf 1318945) (lf 1187845) (lf 1318945) (lf 1318945)) (lf 9150449853405299277976) (lf 1712209) (lf 130857723322570))) (node (node (node (lf 1679505) (lf 132507057856721) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 14362001425) (lf 26940786663433) (lf 26940786663433)) (lf 9371810785588751548574) (lf 51133398278171)) (node (node (lf 30238650327059) (lf 1157564758855909568) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 918844288368394372) (lf 123710025162911)) (node (node (lf 981871590655615122) (lf 3309875) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 129207314768067) (lf 130307766132933)) (node (node (lf 123705863938201) (lf 13422862408) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 123709085556937) (lf 7584194637)))) (node (node (node (node (lf 1204359) (lf 62129856929871) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 6241689621)) (node (node (lf 1695879) (lf 16644866228) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 105563317338136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 6241869901)) (node (node (lf 13745439023113) (lf 3293453) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 117661166649416) (lf 12819226791) (lf 12819226791)) (lf 963883583378350214) (lf 53332622934048)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (lf 66524816023607) (lf 14832771277) (lf 132506789388457))) (node (node (node (lf 1105927) (lf 132507192090831) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 14630469639) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956063) (lf 119311441649815)) (node (node (lf 1812111379) (lf 7248511036) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 121510666272924)) (node (node (lf 119309428007063) (lf 3277079) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783085) (lf 125358956118106) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 123709890896033)) (node (node (lf 3468267126628559306774) (lf 3162479) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107875993) (lf 7449862223) (lf 59930565173323))) (node (node (node (lf 7379382255801213173892) (lf 508967238280806448) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 11274616849) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117047) (lf 136904298930329)) (node (node (lf 86321931657363) (lf 140203706269886) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 16644472952) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 69825364451359)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 7181459523)) (node (node (lf 35736342732825) (lf 10201636888) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399003) (lf 53331750395977) (lf 130857655943338))) (node (node (node (lf 1417373) (lf 141303419314385) (lf 1417373) (lf 1417373)) (node (lf 252227970163589156) (lf 15033171985) (lf 252227970163589156) (lf 252227970163589156)) (lf 1581121) (lf 414381199000682522)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 1026932878649892996) (lf 140202699612375)) (node (node (lf 1946378261) (lf 3178813) (lf 1946378261) (lf 1946378261)) (lf 279253966913945622) (lf 1679437) (lf 15906676933)) (node (node (lf 8264866511433774596240) (lf 14630821978) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103366643761306) (lf 8265082710607389065360) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1597587) (lf 7584210991) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 1474567) (lf 55528088969251) (lf 55528088969251)) (lf 864795044787617948) (lf 50583038361620)) (node (node (lf 927837191354318982) (lf 17249018041) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 6241869853)) (node (node (lf 252219172996694036) (lf 3244303) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 123710025212121)) (node (node (lf 8117414157133615939732) (lf 3178833) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 15906611405) (lf 136905372803273))) (node (node (node (lf 581639) (lf 140203773485263) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 15301640199) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705583) (lf 122060287959190)) (node (node (lf 5570224147) (lf 8523726910) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 53332690034767)) (node (node (lf 7969714099905612644488) (lf 3277083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607919) (lf 139652607492186) (lf 132504104607919) (lf 132504104607919)) (lf 128107668971721) (lf 8302034753247350751392)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 16040730831) (lf 495455339820105770))) (node (node (node (lf 630801) (lf 141303419363565) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 12214255633) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 1117012018962432152)) (node (node (lf 702645114753925252) (lf 141304358904033) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 105785658228184424664121374)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 87045020344130017658339344) (lf 1474693) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205636650) (lf 101553310987325458780586000) (lf 7315742821))) (node (node (node (lf 253969) (lf 9445818464107210014896) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 15704342545) (lf 97318121824421) (lf 97318121824421)) (lf 35738222010401) (lf 121510733373595)) (node (node (lf 100615985504407) (lf 3260675) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (lf 5302198343) (lf 140202699579599)) (node (node (lf 4093911069) (lf 3277119) (lf 4093911069) (lf 4093911069)) (lf 105015777091735) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 1335331) (lf 15301910628) (lf 1335331) (lf 1335331)) (lf 35738222026781) (lf 712787) (lf 130307900350669))))) (node (node (node (node (node (lf 286739) (lf 1080994218402152620) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 16643981317) (lf 2886000675) (lf 2886000675)) (lf 4362575901) (lf 5839151171)) (node (node (lf 647215) (lf 811091) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 16644186232) (lf 128104984289445) (lf 128104984289445)) (lf 292768064398032928) (lf 120960977551514)) (node (node (lf 118209782145171) (lf 3211529) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 119859653066816) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 3394471143134332141588) (lf 3227973) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465954168982) (lf 7315497029) (lf 7382777926))) (node (node (node (lf 172037) (lf 7449960495) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 12483354682) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 47834326425623)) (node (node (lf 663569) (lf 1153058409375531192) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 139648178307096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197695649) (lf 6510321693)) (node (node (lf 84122774184073) (lf 3195157) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446957) (lf 123159664394326) (lf 62126769446957) (lf 62126769446957)) (lf 43985364615176) (lf 141302345490641)) (node (node (lf 6375612447) (lf 3277151) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 6376005711) (lf 1117024664621449384))) (node (node (node (lf 1122313) (lf 1144046262788145326) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 16107233392) (lf 2751782947) (lf 2751782947)) (lf 96114251522628260181950494) (lf 136904298930391)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 13423247432) (lf 3288703019) (lf 3288703019)) (lf 3615931174303144902723) (lf 53332690001951)) (node (node (lf 1269787) (lf 3178789) (lf 1269787) (lf 1269787)) (node (lf 7084346957107568115856) (lf 139653010145376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769480) (lf 827491)) (node (node (lf 14966579351) (lf 1089543) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 16040714439) (lf 131407546245291))) (node (node (node (lf 9887797121271134814212) (lf 132507192074417) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 12886089792) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 52233044189259)) (node (node (lf 30238650343447) (lf 141303956119745) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 128655075131446) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 123710025195679)) (node (node (lf 120409073901723) (lf 3162419) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930791) (lf 120410416439491) (lf 55531914428452)) (node (node (lf 123705863954585) (lf 12885426181) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559979) (lf 123709085573321) (lf 7584194661)))) (node (node (node (node (lf 1204357) (lf 1957999) (lf 1204357) (lf 1204357)) (node (lf 3615787041520735256611) (lf 139271) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187741) (lf 6241804357)) (node (node (lf 1695889) (lf 2040037) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 12080840728) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744829) (lf 53332555817037)) (node (node (lf 7896026205551422750854) (lf 3195149) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 14832345243) (lf 3227975) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 14832738507) (lf 60479716769830))) (node (node (node (lf 1220741) (lf 8523735087) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 13422878792) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211743) (lf 47834259308566)) (node (node (lf 1712273) (lf 753724) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 105564391079976) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 123709890977949)) (node (node (lf 101715631349911) (lf 3162391) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645491191824) (lf 136353804124246) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035271) (lf 141302345474265)) (node (node (lf 4228112407) (lf 3178861) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 7449731147) (lf 61030211084387))) (node (node (node (lf 79791760605864921497911300) (lf 62129856946225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 17046757502) (lf 3154436131) (lf 3154436131)) (lf 140200686117051) (lf 136903762043033)) (node (node (lf 1946329107) (lf 140754602934462) (lf 1946329107) (lf 1946329107)) (node (lf 3288703013) (lf 15302295652) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 69825364451415)) (node (node (lf 50031738740763) (lf 3162407) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 139653278580836) (lf 3691405347) (lf 3691405347)) (lf 50033081278531) (lf 876643)) (node (node (lf 35736342749209) (lf 1089553) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 53331750412361) (lf 130857723322538))) (node (node (node (lf 1286277) (lf 132507057856689) (lf 1286277) (lf 1286277)) (node (lf 31338833174537) (lf 14362484822) (lf 31338833174537) (lf 31338833174537)) (lf 9371810785588751483038) (lf 423388948615282762)) (node (node (lf 47832446984211) (lf 1157564758855778496) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 105565599039546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412634141899923931268) (lf 140202833862863)) (node (node (lf 981886983952629915) (lf 3178809) (lf 981886983952629915) (lf 981886983952629915)) (lf 30239992635415) (lf 981897982156300482) (lf 15638241477)) (node (node (lf 123708011454621) (lf 14362001413) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637226) (lf 132505178579145) (lf 7584194605)))) (node (node (node (node (lf 1335431) (lf 62129856929839) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 10201653272) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 6174687300)) (node (node (lf 1433759) (lf 2039929) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 761947)) (node (node (lf 18143619768329) (lf 3326221) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 119860189937736) (lf 16040452263) (lf 16040452263)) (lf 963883583311200390) (lf 436900847076114464)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 15906513101) (lf 136904835899593))) (node (node (node (lf 73735) (lf 132507192090799) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 14630838362) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148527) (lf 122609976533143)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 125355600674856) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 123160135041180)) (node (node (lf 88520954912905) (lf 3162395) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 128657491050586) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147913) (lf 141302345474209)) (node (node (lf 10805829787) (lf 3211631) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 14027448523) (lf 59930565173291))) (node (node (node (lf 7379454313395251101828) (lf 62129789599792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 99516071190675) (lf 141304358969585) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 17047126142) (lf 7315234853) (lf 7315234853)) (lf 5167947843) (lf 69825364418639)) (node (node (lf 10404369013426366930962) (lf 3162411) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11289668611578869858322) (lf 136355548954736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 12175328513094859710530) (lf 7181459491)) (node (node (lf 53328528777241) (lf 11274616837) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487979) (lf 62127843418185) (lf 1941613))) (node (node (node (lf 1679517) (lf 141303419314353) (lf 1679517) (lf 1679517)) (node (lf 252224121671548936) (lf 15033573472) (lf 252224121671548936) (lf 252224121671548936)) (lf 35738356260913) (lf 423388398255423514)) (node (node (lf 84023517546408279781031942) (lf 3195139) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 122610245099679)) (node (node (lf 4093878299) (lf 3195197) (lf 4093878299) (lf 4093878299)) (lf 252231819058266134) (lf 5436448843) (lf 15906676901)) (node (node (lf 8265006124671624773776) (lf 15033171973) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466155389082) (lf 8855378520966094717072) (lf 132507057873125)))) (node (node (node (node (lf 1597603) (lf 69826572574799) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 1474695) (lf 55528357404707) (lf 55528357404707)) (lf 851282596235411612) (lf 6174572564)) (node (node (lf 1187857) (lf 16712016089) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 6510321741)) (node (node (lf 252215324504653832) (lf 3260687) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 35737416622121) (lf 131954818023496) (lf 35737416622121) (lf 35737416622121)) (lf 44535120437257) (lf 123710025212113)) (node (node (lf 1302559) (lf 3211601) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 8707854109071898132676) (lf 136905372803241))) (node (node (node (lf 1122439) (lf 140203773485231) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 118761685827734)) (node (node (lf 3422773267) (lf 8523595838) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 7969822190145161576596) (lf 3178785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 125359358771296) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769540) (lf 9445746397716005191840)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 13893198023) (lf 495455339819909162))) (node (node (node (lf 368645) (lf 132507192107217) (lf 368645) (lf 368645)) (node (lf 783718705347707014) (lf 12215001142) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866551) (lf 9150593986187843141784)) (node (node (lf 810733704834072708) (lf 141304358904001) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992683) (lf 117659958689846) (lf 12684992683) (lf 12684992683)) (lf 6778593349) (lf 105785658223678075989245982)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (lf 12685058213) (lf 129206509478091) (lf 55531981545509)) (node (node (lf 87046200935750735069642768) (lf 12214255621) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279256166205636634) (lf 101553901283135817486237712) (lf 59930565189709))) (node (node (node (lf 385041) (lf 8892402629997261095088) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 15704662122) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 122610245001371)) (node (node (lf 118208171548823) (lf 3293443) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (lf 5839069255) (lf 140202699579551)) (node (node (lf 6241394717) (lf 3309887) (lf 6241394717) (lf 6241394717)) (lf 101717107859607) (lf 5436448837) (lf 7449894983)) (node (node (lf 2617548835) (lf 15704342533) (lf 2617548835) (lf 2617548835)) (lf 4362575931) (lf 745555) (lf 130307900350637))))) (node (node (node (node (node (lf 548883) (lf 1080994218401956012) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (lf 11658630518499585654812) (lf 5839151123)) (node (node (lf 9961593105864873607174) (lf 811059) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 17046683665) (lf 128105521160357) (lf 128105521160357)) (lf 292766964886405152) (lf 122060489179290)) (node (node (lf 118209782210711) (lf 3227913) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 1843297)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (lf 101167352037526) (lf 7315628109) (lf 7382777894))) (node (node (node (lf 303109) (lf 69826438324303) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 12885426183) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 52232641372183)) (node (node (lf 1187977) (lf 7315628093) (lf 1187977) (lf 1187977)) (node (lf 10994736881380318609451) (lf 12080971816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197630113) (lf 761933)) (node (node (lf 101715094462613) (lf 3227925) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446953) (lf 125358687682646) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125765) (lf 123710025113761)) (node (node (lf 2080595991) (lf 3293535) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 7449747535) (lf 1117020815994978472))) (node (node (node (lf 40134926082057) (lf 1144045712696787118) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 16643981319) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 123709622509721)) (node (node (lf 84672462880915) (lf 140203773386943) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 14362771542) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 32437539397651) (lf 3195173) (lf 32437539397651) (lf 32437539397651)) (node (lf 8855234388183685070992) (lf 128658162139236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443753096) (lf 7181475939)) (node (node (lf 14966841503) (lf 1106053) (lf 14966841503) (lf 14966841503)) (lf 9150418326558640242840) (lf 16040845519) (lf 130307900137643))) (node (node (node (lf 1286289) (lf 132507191877809) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 13422362641) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 52233044189211)) (node (node (lf 47830836387863) (lf 141303419248833) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 131953610063926) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 120409073868947) (lf 3195187) (lf 120409073868947) (lf 120409073868947)) (lf 34638441930775) (lf 129206509461699) (lf 59380406452260)) (node (node (lf 123708011454623) (lf 12885991488) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559963) (lf 132505178595529) (lf 62129722662989)))) (node (node (node (node (lf 1335429) (lf 7584211051) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1187847) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 6241804309)) (node (node (lf 1302663) (lf 2039989) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 100065759117336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 6510321755)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (lf 927851487757353094) (lf 53332555735073)) (node (node (lf 10805813397) (lf 3260743) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 15906480331) (lf 136905372803301))) (node (node (node (lf 1351813) (lf 110621361578709332567638062) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 14362001415) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956087) (lf 51682885550102)) (node (node (lf 1204243) (lf 7248511036) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 123160135155916)) (node (node (lf 119307817394327) (lf 3211543) (lf 119307817394327) (lf 119307817394327)) (node (lf 91882494649641645356941328) (lf 139652339056726) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 114912455614601) (lf 123709890961569)) (node (node (lf 6375596055) (lf 3309933) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 6375989319) (lf 61030211084363))) (node (node (node (lf 110512261243017) (lf 62129789829200) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691307043) (lf 10200743953) (lf 3691307043) (lf 3691307043)) (lf 106115691372719) (lf 136904298930377)) (node (node (lf 1946361877) (lf 1153061708313116862) (lf 1946361877) (lf 1946361877)) (node (lf 4094042157) (lf 15704948842) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 52232909938719)) (node (node (lf 50031738707987) (lf 3211559) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 131957099724906) (lf 3691405331) (lf 3691405331)) (lf 58829979639883) (lf 811075)) (node (node (lf 53328528793625) (lf 1187973) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399027) (lf 62127843434569) (lf 1071986469458493610))) (node (node (node (lf 1417349) (lf 141303419347153) (lf 1417349) (lf 1417349)) (node (lf 31339370061861) (lf 14630469649) (lf 31339370061861) (lf 31339370061861)) (lf 9371810785588483047582) (lf 423388948615282714)) (node (node (lf 47832447049751) (lf 1157561459784024256) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (lf 1026930679425286276) (lf 140202833862815)) (node (node (lf 1286173) (lf 3211577) (lf 1286173) (lf 1286173)) (lf 34638307581975) (lf 1053955576194228418) (lf 15638241445)) (node (node (lf 123708011454617) (lf 14362386518) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637210) (lf 132506252353741) (lf 7315693645)))) (node (node (node (node (lf 1597575) (lf 8523751535) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 11274616839) (lf 1351717) (lf 1351717)) (lf 864795044787683500) (lf 6174687252)) (node (node (lf 1695903) (lf 17249018089) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 6241869853)) (node (node (lf 18143619751945) (lf 3162383) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 123158724870216) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 53332622835744)) (node (node (lf 14832345237) (lf 3244363) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 14832738501) (lf 136904835899561))) (node (node (node (lf 188423) (lf 140203907735759) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 15033171975) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148511) (lf 122060287959238)) (node (node (lf 1812127763) (lf 69826438225983) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 1826911)) (node (node (lf 119307817394325) (lf 3195163) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783081) (lf 131956025983066) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 123709622460577)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 14027448519) (lf 61030076801067))) (node (node (node (lf 237585) (lf 62129655382064) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 1474577) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 1117015867454570696)) (node (node (lf 99516339626131) (lf 141304358969569) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 102266795671606) (lf 7315365933) (lf 7315365933)) (lf 6778560579) (lf 69825364418591)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685090997) (lf 139654083887216) (lf 12685090997) (lf 12685090997)) (lf 12175328519692063703115) (lf 1876069)) (node (node (lf 53330676293661) (lf 11275378728) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487963) (lf 62128917192781) (lf 62129722712165))) (node (node (node (lf 1679533) (lf 132506789224625) (lf 1679533) (lf 1679533)) (node (lf 252227970163589128) (lf 15301640209) (lf 252227970163589128) (lf 252227970163589128)) (lf 35738356260897) (lf 122610379350219)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (lf 279253966913847318) (lf 5167996997) (lf 130307497435301)) (node (node (lf 8265006124671624741008) (lf 15033475168) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1548349) (lf 8855446076609906966672) (lf 132507057873101)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574767) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 12214255623) (lf 55528357437477) (lf 55528357437477)) (lf 864795044384964764) (lf 1761367)) (node (node (lf 139273) (lf 16712016057) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 794717)) (node (node (lf 252219172996694024) (lf 3293455) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 62126769446959) (lf 136352864600136) (lf 62126769446959) (lf 62126769446959)) (lf 43985364631620) (lf 141302345490653)) (node (node (lf 2214846491) (lf 3244369) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 1695823) (lf 132506789159081))) (node (node (node (lf 1237127) (lf 1144046262788374734) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 15704342535) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672815) (lf 999917878962077846)) (node (node (lf 3025491222364862709779) (lf 69826371108926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944579064430763) (lf 12215287862) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 7969822186296669536392) (lf 3211553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 128657893703776) (lf 132503030833321) (lf 132503030833321)) (lf 7969930299079227113608) (lf 9445746397716005126304)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 14966972619) (lf 486447590205374506))) (node (node (node (lf 368669) (lf 132507192107185) (lf 368669) (lf 368669)) (node (lf 819747502366670982) (lf 12482723857) (lf 819747502366670982) (lf 819747502366670982)) (lf 140200551866543) (lf 1117015867454455960)) (node (node (lf 1237015) (lf 141304358772929) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 119858981978166) (lf 15906218155) (lf 15906218155)) (lf 6778626117) (lf 123710025195735)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (lf 12148056213) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 87046201075363972919820304) (lf 12214902838) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279256166205571098) (lf 101553901350691461298487312) (lf 59930565189677))) (node (node (node (lf 647185) (lf 9445818464107209818288) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 16107044881) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666533936) (lf 122060556427466)) (node (node (lf 118209782161559) (lf 3326211) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (lf 5302181955) (lf 8265145767599913156766)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 6241787981) (lf 7449894951)) (node (node (lf 2885984291) (lf 15704563818) (lf 2885984291) (lf 2885984291)) (lf 4094124077) (lf 680003) (lf 132507057823949))))) (node (node (node (node (node (lf 548899) (lf 1067481769849749676) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 17046683653) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 6107586627)) (node (node (lf 1302673) (lf 679987) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 17046839422) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421873) (lf 1810525)) (node (node (lf 6715326495144419672198) (lf 3326217) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 14027432139) (lf 6577242150))) (node (node (node (lf 565253) (lf 69826438324271) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 12886007872) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 51682885648454)) (node (node (lf 1319057) (lf 884828) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 761885)) (node (node (lf 119307280507029) (lf 3277077) (lf 119307280507029) (lf 119307280507029)) (node (lf 91880723694654925561987088) (lf 128657222615126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 5302214727) (lf 1117024664621220008))) (node (node (node (lf 79790579942186610048679940) (lf 1974385) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 16644104312) (lf 3154452519) (lf 3154452519)) (lf 106115691405487) (lf 136903762043081)) (node (node (lf 1220629) (lf 140754603065566) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 14631207002) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 131956697071716) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 139269) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433495704) (lf 8781650092566125297862) (lf 131407411765419))) (node (node (node (lf 1417361) (lf 141303419347177) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 13422960712) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588751548590) (lf 51133398278219)) (node (node (lf 47832447000599) (lf 1157564758855909600) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218149) (lf 136351656640566) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 140202833862871)) (node (node (lf 837756402579759250) (lf 3277107) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680295) (lf 129207314800843) (lf 15906709733)) (node (node (lf 106113677893785) (lf 13422362629) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 132506252353743) (lf 62129722662957)))) (node (node (node (node (lf 1597573) (lf 69826572574827) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 1105937) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 5570600981)) (node (node (lf 1433735) (lf 1876149) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 18143619768341) (lf 3260685) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 963880284776317062) (lf 53332622934096)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 14027432133) (lf 132506789388489))) (node (node (node (lf 1613957) (lf 140203907735787) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 14362402902) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 423386199232135190)) (node (node (lf 1543675923) (lf 7248511036) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 123160135155868)) (node (node (lf 119307280507017) (lf 3227927) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526761) (lf 123159932829786) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 141302345474257)) (node (node (lf 6375858207) (lf 3342701) (lf 6375858207) (lf 6375858207)) (lf 136902151184567) (lf 7449731143) (lf 61030211084331))) (node (node (node (lf 6198790635083801870468) (lf 62129789829168) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691372583) (lf 10201735192) (lf 3691372583) (lf 3691372583)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 10182728842672787832836) (lf 1153061708313116862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7315267629) (lf 16107602032) (lf 7315267629) (lf 7315267629)) (lf 4899512387) (lf 69825364451407)) (node (node (lf 10404224882845128286226) (lf 3227943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 136355146301546) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 811043)) (node (node (lf 53330676293663) (lf 10200743941) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399019) (lf 62128917192783) (lf 129758144315562))) (node (node (node (lf 1679493) (lf 141303419347121) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 14630920282) (lf 26940786647049) (lf 26940786647049)) (lf 9371806279240076607646) (lf 423388948615217178)) (node (node (lf 84022336846697872777953286) (lf 3162371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (lf 1026932878448541828) (lf 122610245099727)) (node (node (lf 2214830107) (lf 3309881) (lf 2214830107) (lf 2214830107)) (lf 279253966913945638) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 7084274890716363292816) (lf 14630469637) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 132506252353737) (lf 7315693613)))) (node (node (node (node (lf 1335443) (lf 7584211023) (lf 1335443) (lf 1335443)) (node (lf 24741763391523) (lf 11275395112) (lf 24741763391523) (lf 24741763391523)) (lf 864795044787683484) (lf 5503483924)) (node (node (lf 1695919) (lf 17249018073) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 6241869901)) (node (node (lf 31337759285257) (lf 3211535) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781505959783715651750) (lf 125357748158536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 53332488618016)) (node (node (lf 14832607389) (lf 3342667) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 15906480325) (lf 128108474212521))) (node (node (node (lf 319495) (lf 140203907735727) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705591) (lf 999917878962077846)) (node (node (lf 3422740499) (lf 8523726942) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 131952670539816) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 6789122479188201341064) (lf 3244315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 136354072559706) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 9445746397716005191888)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 14966989007) (lf 495455339820105802))) (node (node (node (lf 368657) (lf 132507192107241) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 1474705) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 1117015867454570648)) (node (node (lf 99516339658901) (lf 141304358969537) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 105565330604086) (lf 11879686315) (lf 11879686315)) (lf 5167980613) (lf 105784551419033653416149022)) (node (node (lf 120407194837147) (lf 3244331) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622757) (lf 139654620758136) (lf 12416622757) (lf 12416622757)) (lf 113813212455107) (lf 59930162520133)) (node (node (lf 53330676293657) (lf 1474565) (lf 53330676293657) (lf 53330676293657)) (lf 2287666513556575436826) (lf 62128917192777) (lf 7584194667))) (node (node (node (lf 918828892453732484) (lf 9445818464107210014928) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163572744) (lf 15302008932) (lf 252227970163572744) (lf 252227970163572744)) (lf 35738222010417) (lf 122610379350171)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 3154468903) (lf 128655343566906) (lf 3154468903) (lf 3154468903)) (lf 4899528771) (lf 140202699612319)) (node (node (lf 2214830101) (lf 3162431) (lf 2214830101) (lf 2214830101)) (lf 279253416822489110) (lf 6241755211) (lf 15369543845)) (node (node (lf 8265006124671490523280) (lf 15301640197) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222026797) (lf 8855446076609906933904) (lf 132507057873069)))) (node (node (node (node (lf 1089541) (lf 8523735147) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 12214919222) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1564735) (lf 52232641470535)) (node (node (lf 270353) (lf 16711884985) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 131951596797976) (lf 58827831861283) (lf 58827831861283)) (lf 106115288670369) (lf 6510321693)) (node (node (lf 252219172996677640) (lf 3326223) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 35737416605737) (lf 139651399532616) (lf 35737416605737) (lf 35737416605737)) (lf 40136872591368) (lf 123710025212065)) (node (node (lf 2214846487) (lf 3342673) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 5436465227) (lf 136904835670185))) (node (node (node (lf 1368199) (lf 1144046262788374702) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 15704580202) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 122060220711062)) (node (node (lf 10134659219) (lf 141304358887647) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 12483723322) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570617411) (lf 53332690001999)) (node (node (lf 7969822190145161576584) (lf 3277089) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607917) (lf 131956428636256) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 9445746397715736690848)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 16040714443) (lf 495454789460115498))) (node (node (node (lf 630813) (lf 141303419363561) (lf 630813) (lf 630813)) (node (lf 819750800968704134) (lf 12483436602) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866527) (lf 1794139)) (node (node (lf 30238247673875) (lf 141303956250849) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 123157516910646) (lf 11879686309) (lf 11879686309)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 129206375243971) (lf 59380406698052)) (node (node (lf 106113677910173) (lf 12482723845) (lf 106113677910173) (lf 106113677910173)) (lf 270248416591036442) (lf 114912858317001) (lf 7315742797))) (node (node (node (lf 385055) (lf 9445818464106941382832) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 16107315312) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533920) (lf 999920078253801626)) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (lf 5839052867) (lf 9371954918371161129118)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 7315529805) (lf 6644359207)) (node (node (lf 3422855203) (lf 16107044869) (lf 3422855203) (lf 3422855203)) (lf 4094124061) (lf 679955) (lf 132507057823917))))))
set_option maxRecDepth 524288 in
private def p2464240 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f26acc01902ca33ba6abc7e30ebd35563008d0c9aa71a1c4554d5181ba18a26a7ca7b105e21f26a6c82f0e9629ea6a5c78f0e8629da6a4c7e3114d351e3a18cd29a8b0fec52f4d43901a35063a587829a7f12b45314d3d89e633fa69dc80b119134e623a87109a6f34cc43e4d3589b634bc43e4d33901622da698c8430f9134be3e9875e977f140c5df80849a5b1d0c695c2490f0934a62eb870e9a4b03f41d6813e9a2303f409f47198e3201a403286b30dba1ac238cc6b50d0e022c0438d25150e1c0438187190cee344453188bb1156107c21383f51a4f0fb452f4d2580d2019435986e10d61348e2fc8ca69a4314f427d8a669a23348c5358d110d6a1a1c6908a4f0bf202a40538d0d14b6295c1d18cb10961348605380a51a41348e03480650e3a1aca690c139018e33da68fc40708dd34761248d1b864a09d268cc4f30a79345e0eb87109a2b17e435a86289a231ad46884d13911e29da688c0dd14d6343e2fc86289a1b039c3144d0b864a213a684c4db0c25341e405887a9a0b1a1c39e4d038bf2184a680c6b70e1d33fe405878299fb203c45b4cfb89e614fa67cc80b118d33de2fc86149213018c2a88991121133d62fc888899e7207c45b4cf18e8a1d82677c56d0d092fa62138be899db207c3c14ceb901e33a636088b699cf0d241b84ce58bae2132671c4fb0f0d338640f878499bf0e8c2584cdd90161e1226cc4d90ebd336e26884f50a3d336630188ee99af10841b84cd586a22222669c2490f0d33462fe85ff17011f6e3a287db09ba1d7a667c26f023d333627d862a99971f644544cc9941a272404d80c9019a2e02663c349111133163a287d50ebd23ce4df88f2998707545c3cb870109330635a871096ff018c5bf894a997f039c3154cbd85a20b2c2424cbb8f7e1ee42bc85509973207c6314cb7839e10ac2414cb58bf61a243094cb39212018a658c3f5115532be5398cad8d3a229a655c41f07d523c6266853e91df23c44774ca9883e0fd42564ca789f6189a652c7d9114d328e22884ae994329ec64d8c9f94ee32764478a5699371d143ec829e99331f5c4534c9794ce0a7e26d875e85370a6c14f866d0cd6051c0a6854f0a922e024c8c9bd1321105e263858909dd105620b8071082930ce2f68c32992b0eac1c04c938b2a13a2648c59509dd323e03380690156201c4404c8d808a047a645c6390a5218fa644c50b0995321e2df85b310fd321622988cf906e233a641c451119532061df81ed027d31fe327873e98fb1b9439b4c7b8d6a317263cc341095131de1128c7584a60a4a639c5090c7531c612a838498df1b94636c5090c7931ae35b871098d310dc6014c6793f61f644fb4c6585ea120a631c42d117131865f989ea974b20bc5d24c5f8d82317621688ba98b708cc1494979810a110448d89b512f1316611f878892e726fc4b94c578e96315627d8782982f168c60b4c53876e2fda5eec3b717b926864de89a098a30edc1a084a6923f26a447fc08511fe247a627c41f180531362eb87149897180435b866c989305943424c47979627da622c6b50c7d2fb6013802317d9310e35a8bd698831ad445d4c3f898a143261ec16507e530ee3fe807698730c3c1f54c37905222da61ac7d3115130ce3fe8880986311445f24c2f8bf230b63a1888898572054614c7430f05309e3a18786984b1d0c40a8784984711141c14c2188b60fb260fc82b1171307611f838898370c4404c4c198d8a1c5460bc5a5116d305635a88b698271b7431c4c11861e0fca607c6e7119530361fa83ec9817207c3c54933937a24ca604c1c508d9301e45d85b1117124d64df8934980b1f8c5d84c038d8222ea600c815116d2ffe20f88ba97fb189c5fdc5af116d2fe640d88b697ef0d042574bf3804e008c5f94bf58e961e125f9c5f90c2d2fc61fd88aa97df1bbc2b3868497db1a7430d4beb88962dd25f4c6bb11752f9e35a863897cb0e8c1c14be38bde1cfa5efc5fb17bd2f86379863e97bf009c011861697bb0d042584bdb8ad21a121bfc3a506fd245e45c8917105602125ecc3a507092f5e279863e97ab0edc119828e97a7205445c4bd193ae2f2c44789f697971d0c5e54bcf8f3a1e5c4ff8bcd8fc627da5e5c027004a1d8a5e4c6f10c7d2f1e34688aa978b13e43c14bc38e861d8a4a7c9bb129d2f0628086270b621e0a5dfc919131726ec4c54bbd8e9622225ddc6010d922ee62808626976f13cc3c14bb591ba1904373873e92b324e44da89589767136c3b14bb18e861d825d7c5fb11112e9e2e18ba6975b0adc3e84bab8e8a1f543dc4ba98e8a1f643db4ba7862a02625d2c8d3118d2e8e2b482b700392e863a287be973f16343414b9d81da03ac5b44b9b88be1bec4684b9987da07143404b9782ca1a025cac44907d92e4e26a875e9723039c1b84b8f84920dba5c6c7cb0fa20ba42c6807697170c441094b89842a084a5c3c9171217018c47ac8f512152e16406878491df23bc0044b838ad21f3a5c0c00900c623bc5bfc9bd12112dee5bd891496fb26445bdc9bd13312de62b38b778dea19f25bac40707d92dce21b88b896e3136c58a4b6f8a0a2db62b184ca96d70fa43404b69849a093c5b3c009010a23cc4df891696cb245c0424b63898e1f225b0c0fd0c752d7e56b839b154d2d7655e8b5b87222b025acc02b0182061c0b3808700ed) (ReplayFast.packedGroup 6 0x23e24b3c9b5131923de4dd88f6928f26ec4a3492f937624ba492c9bb124924164dd8904923b26fc48e4965937e264a4aac9bf12a925164df8944924726fc491491b937a246a4b1c9bd12ed254e4de8952929726f44a5492b937a24aa1a9c96706a524764b283529237258c1a9491392d20d4a042c91d0109243e48d808480c7244c031490d921a018a47ec90f00c5002647e800891f723ec00448f991f2002247bc8f700112e7601a8b9c96d300dc5b44c8f8152323a72ec80d18ad302e3a58c0a9cb70eb46df4c8591b63212078c03501e10cae050832a86530284194432d81420cb20ecc09f03b1077604f81dc83b7027c0ed432781420c9a110c0250441087e012821e81e700d407940ef806a03ba128c03704a1140e01c850289bf009c26f45d981461762024c0210091011e01080468bbb028c2ee45db8146176a025c0210095033e01180ce9bfb0b646fe4c3f808230fa649c02f192532460178c908bef02ac2fb45138082144a287c0410a1d144602085108a1b010428644ed805e13b2029c03b00a517c605585f08beb02ac2fa45f3815617ca06cc02b01b1036e01580da868b02a41a2434381520d0a1a3c0a9068d07be05381ee83eb029c0fa404f8076013a0fbc0a703ed014601d805083e3029c0f84ba780822e9a083c03d020d042601e810884bf00fc12f410b807a042a274c02f09d108f6016823c83e7029c0f9425d807e0972130c03f04c1096e01f825a89df00bc27744eb805e13aa278c02f09e108ee016823a847300b411c4237805a08da6f3c0a71bcd37fe0158dfe9b4f16246d34417805e105a72cc225045e0aea72bc8850696087c3b04e55832e1acc729c07508393946026813e9c9f159c33e4e4d8bbe14f2725c73d0e6e07b432c4e498ace1f22723c5c50b6e21fa722c8790b722202721c04d0a8539062b385c69c7f190431a4e3d809a050271dc5c50b8618fa71cc231052d38de3e286829c6b06142554e33854e0c5a718c4e3099538be0df83ec9c5b1fd43fb80769c570abc1f54915922a0212714c2dd0575376e27d8dda9c4f1bb44654e2583921c5a711c30105fe0dba710c43f1c3f1b1c45d4e1d910e0dca70dc5bb0f91244603189a71221386636586010c4d385e441875e9c2b065439c4e138fae22a2708c8790b2621fa707c6a1114d38360f584ac91e723cc0044e0b8d0e19f2704c4f3188a22da703c0dd09e618f2702c68d193123d6193806311ea257a4c1c9bb1305380e15a83ea9c030fd41f54981937e26026ffc0c1030e036a6fec20f047537ee02681369bf31f8c6f14df784220faa6fac68d114d37ce40588d09be31c9c2534def849a1d3c3c24ded8d7633ca5bdcb7b010937ae15b83ea9bd31bc44684de589e637926f3c1b3030a07c26edcddb0f0537962e4853c9bc70fd44544de18fc622a26efc7e3109d37762b284ca9bb7220c3154dd991ca17bc43f4dd781ba0e1a6eac3f307d606245c64c3b880e129a401c7ff1875200640080751005261e4de89869ba70d2421b83da9ba32dcc45c8469884e2b5a233c4690126119a6e7c4fb0c59373635188ab02f21c426e5c43f1b931b5445d4dc78d121aec68b4dc58b42189a24bc49709160e026e1c1c508d537062eb880d0fae21326dfc44f1b7b03e41c14dbb95ee0fec5844db98e860a7a6dbc3491b6b10841b74c1b807e306a6d9c83708ba23226d8c337106e21fa6d7c5fb1a1136b623188ca9b57291c04c4da9838218fa48ac9bd1229369e263856c9b4b1adc3134da391a2231c22588ec936326f44d84da1810a03bc48d89b51261367e22d83889b3b136c28e4d9b8fa6229a6ccc23f0f0d361e19288549b031a1c5f84d21815602942798d209abf1d0c6ab4d3f864a120a5d1cba3150632864468a56974729ac6c08d3f00ca01a43598ca10d0e229c3e98d8714fe357c38c872b11ca18e431a8a6302062fc452f8a5709e6365454389cd142236643c1881f14f61f245d187ca9b33202c3c18d958e86344a6c0cca1150e361c53f8d5f0e3202ac05480a7011201944e68a11011601a434388a711561f4c1fa887d108a202c45c841f095a298c5f88d2714be295c33c816507d60adc447801d14ee1acc3a1873f0f06190427984f1099534fe6508a871b0e29fc3438a5b1b0202ac05480a7114e22ac3e983f510fa202c45c841f085a34fa6c0ca5b19422a1c6c38a7f00ca01a46c0842d1b29365e3a5881f1a55365635988e514c536066c080dd0e32019403486390e561aca6c0cca111261c6404480870d0e3654531846d11d61cac31c8a5b07222fc452f88ab07ea295c6c083750152029c052823f0492294c1dd828d06ba05026cacd8714fe019403488e50d65364e06e863e9943364c6c38a7f0e3202ac05388d90e7e231c320882f1942299a6c9c06500d21aca677c019018633ba6c8cca91171363e3a187e3053d363611f8c949b171f4c6c4c80b0f95361e3438c9f9a92327a6c2c3bf094d360e20f88b89b03021c50881071aff030c1f64d7d883e120a6bdc1d70e2d35e627986349aef18d45354d75901622e26b9c42d17a5349e20f84271a4d35c63008ca69adf13ec2eb851c9adb1aec45b4d6b884e22e26b4c4fb185133c63ea8cf09acf1e3c4404d6586da1e226b1c371173a0dba48cc9190109358606e81369abf019403486b09abb1e445294d5b9016)) (q (ReplayFast.packedGroup 6 0x2d9436287109f431fb44458aca9f372b2434e8a551432275c45588a717e23cd41fe83ff1f3622e445d86c71f4220ac792c69d16ca24547b2890b12ba000c00387e90afe160c19587170c363bec7924fa18d3a229c79a88ab07fa0ffc5f88f9b11761b1c45c8a551432275c7cfc82b1dfb3cd448a8f87127615fc77e4f9d9e7a136c3f6821919a2184a7cdc69d14aa28644eb843b08722d9448584d30afe160c3878613116a220c2ff8efb0f0919961ed866511753e660d280b502a13e5e17982749f2b06ac0d0811c9f2706bc35f8b649f23004c4d34f8f802627c27c6c62d0c4e02e40774f8b815e18143144f8792163e1c5b24f89903e2d3a7c3c6c51e6a305c3508ec50e293e162918a649f07181405a86289f0306843884f7f83520f6a7bec93319651ed63da82a29ef71e644514bfd8da62ff27bcc5af0c4d3dde3698c369e6b1b1479a4f5f922a3d7c5b24f7589ba2e1a7b9c74515993dc640a8ace9edf075c5454f6d922a2d947868f530c2a184c26e84d51966032c4794f6b84922af27b4c4db0a3d3d9e7a986129ecb24545b28f0d1ec23d8e7a986149ec303340648f5f9966134c4794f5d92ca2d927adc6c5186d3d663a4874711e53d5e40f8b3c9eab13cc11f8c269ea717f42ff88f29ea324545b2891911ee32cc78684d29e9f084415c4f4d899a184a7a5c5f916593d26587842115d13d1e3608d0e9e8b13cc6144f438e862eca7a0c09d014209da79fc1430d013cf626d861311062eca79dc2f505fe09c279cc4bb11113cde48a8b6519663c3426e861a89a717f426986129d8f0dc47118ec701e13cd660b870e9e67136c3b24f31902a2c2a4acc15112b20a8a797cb47101e2d12796c4db0c353cae15687ca9e530054008803e9e4f011413a4f25822a09d2791c7b90af21efa790c0450a451f963f285d510993c7e2de8da69e3b0b9411b4f1b9016305278cc74d1e2f1d3c5b34f15904e22e2789c815167d3c462bd87169e1f0c644294f0d8d3e1a6c485460f9106183c3b14f0b902a2dca784c5fd0bfe23ba2e8c69b0ba13c1e30488f69e0b109c45d4f0384923ac2780c0fd0c713bfe30388889dfb076438b4efb848e090c5b34ef98b921c3a77bc91512fd1a2e34585d18ba21c3a77ac1c909593bce1d68ef181fa0e0a777c32510a53bb65a685d716313bae4c88cb29253137c067892913093ba634486149dcf0c6c5c34ee5886e0dc2771c60111113b8640f8b329dbf1d2c5a24edd903e2d1276dc43b08722e1a76cc7d30ec13b5e492890c9dab16146594ed38bae1482768c0a3013e1c52767cb250d6e2cc2537ca6f002a004400989929d9b137c004898485370a6c3dc4ebb9d76053a765c19f016a05bc0a747dd8fba286a764c74f11dd3b1e49789189d8b0764761c8fd127d3b0634d8ebf89ba184a75ecac70d6e2b1275dc93516c93ae62fd86289d6f2b041cd8aa49d6b2a941ca8abc9d673acc75a8b2f0d962c8a75ac6bb0d822c82759cb43165a1adc59c4eb186920dba757c2a90f993ab65a0868d166d3aae37c86fb00293aa62db85c10a853a9e21083fb08f93a9615b8dd49d4717542e78b869d432bdc584842107b53a7e4da8ccb13813a76073862c9d373a6c553839f15193a6e1cb839515113a6626386829d2f2b8c3ec8ae09d2b06fc0b44e93873e011413b4e91861e0c4c1094e8f856e38b43e54e8d9c5a1f22745c0970b7a1f4451582b89d13010401e863a9d0f17042894ce18e96338273ccb3d0d1a2cca234c4691cf13a16213843715ad11a645d8e7308d139f673e8e8396a21f645a54e81901a1eda73fc1bf02cd39f65a88e75169539ee3a187d90ebd39e65758c5d15a939de4e089b51ceb1d143af4e639cc62d343ec8b469ce710dc45d4e7196962aec6a38ae89cdf024c4214e6d81261c02735c85f10ce1f22734c1c30211399e0e1810a9ccb203459e4053814a014a731c7d70fc62d12730ca9701ce2b7272fc103070537f64c9868d141d292e4538a478fc62b2a521c07302cd28fe3a18249147722243c386238c460dca51bc7c914562022519c2110701288e1078a22945f15a42654a2b8f920b743e84a2783ae0e642424a2385b208da50fc34908420e345c74a1b843a2ec200eca010039285e4f68a1e9427279450d4a1193ba285a507c9f5142527c65028a10939b282450749c193fa27024dfc9e9137d26f64ec89bc937727444dd49b593f226d24d3c9d5134d26964f089a4932727c44c94099939a02624c6c9cd131925f64e5897c807700a401d4031938600c24bbc01f12ed27160168dfc80a700a4029404f8052013a028c02900a1012604e8048808f0274023404b813a012a024c0330091011e0198046809700cc0254099938a026200ac0150131004e00980988023004404c401d9486007250fca2f0039286e513801c942f287c00e4a13946e0072508ca470039283e525801c938328fc00e49bf945600724deca1b003926ee509801c936b28ec00e49a7942e00724d2ca230039264e519801c931b284400e497d941e0072047c08f00390236046801c8083010400e403f807e007201dc03b003900c6018801c92ef270400e40918122007201ec03d0039018e4be8062801325f4004490792fa241a494c97d125102164d3808491f7269c47d4941934e25024b4c9a71349243e4da890e91fb26d447e48f9936a) (ReplayFast.packedGroup 6 0x114c41d856d21e617ec2fc90dd1326285c33e906b0d654376007800d001617ec2fc90dca1e32774036800d013220d42e285bf10720aec87890f393fa2ef4007800d00160d2487b844b134943c64fe800f001a002c00e90f111ba43cc64c50f180d6002c87850fd8896232a87dc9930c0227b2878c8cb21e2112c0b350f986922ef287bc00f001a002c1a489a513b243d620383eaa1e7003c006800b0d0e19f46fe50f1801e003400586850bf6264a877c38b051943b61848344a177037407e90ba9c3f10ec70f50eb808a27a2874c48302f211f2873c57b0afa340a872d0e308fe05ec0bb8cf6a1c706040be8cf6a1c3192431c50df90361b1445b50dd942e1bc44c94bf98da62fe286dc6e11195436612b844d070d435e21e8e231171435609c89d0a1a710b41b750d18a7e26fa867d0cb114d433644189cb1386007c35286a70c161d7c3b187ef04323342865c8890eae184a864c5db218f074c38b50c583da12ba6c5cd8b138142f6014802d2179430e0e08136a1831bb404c50bf839204da85ec341052d42ee68789eca17320dc41a8098a16f1a044c950b59e12250c10f50b38e8e1d2447750b1902a213a857c69d13e93f562a08fd50a8942b646b8a12a1570c045c350a98f0e039477d50a78fc60072852c5170039428e26e90a189aa2e0284fc69d115542762fc8d0ca13706ec3405099837a119284bc50d0c7d07de0fb81ef0e4206dc4655095837207ca849c7ef080222c2848c7fb0ff201da847c2490e9a0dcc846c0eb11ed201e0398071100d422e27d8cbea1131e642a2508789fe14045b35085898a144a74ec6bf1d39420e0c583f085b70fb416d83f2a10306cc39c42f785ee080c150507f87da0fc41868e28a0fb100c0e88484a0f70dc4831842b122940a645488a7080610042be9028a0f306e40f7507788b60faa83aca730026004450750738d021a140cb858b00ed41c63f788a88a2f1d0c40a85170f0541be01c90708a2f205445b85ad0a2e00e445c906f035e1d0c3f18fe3109a245447f8999131e1d7c2d684b50af6140c36085d8a0e3242c8334517902a1d0c3f1884d0a2e1d7a837c2fd184941b6444837106de1d3406f80e316d141ae46e8c0ea0d306ec08350678b5a41960d78b64a0c70dc417e8372a0c31e5c0268540970b1d2c5c2505f8026005401e505d83da050282dc6cf186d41663d587f098fb179c63e4fdb8d6a3f6a7c2c0a3013a3e1282bc6cf116d41562f68740a0a70cfc25650518bf619b2827c33f10f941361958270858b07f416282a2a0971f8c42a5049902a3f8a823c7e31099411635386a51db5410e34b86991db541064998f98a07f03c41b8503d8a4e1314275503ba0762d9248fc91f0dad40ee7ac8888a0731ba43728f28a06f1f544264fe381463f8a81ac0a701562e8c39e503388724072818c4db198940be26b851c8e3340bc05380ab0e321d02692c1ed0c8a3492817c0a701561cfa816c039006a18aa815c901009140a62ec902780c6267a812c4d70d22184a811c6451e0140866008f051615403e60b85ad0a413e6e10182a29dfb3e6c5648efd201e238480d8ac0a03f1e0c4418626a0371a745f8500f95a6295450c89d715922b3c80786c70d8a406c80c901d903a22e280dc6c50d8e295450c89d70872406648a90179ffe404c65990158d421fa445350138d4640461ff88aaa01f2b4c806cc01159d402e3f5900986422152803cdcd0ba232ca7ffc3fd1f3f1fac4544efd95a62b247cd88eb1f3e3ffc36386c51df9401617a82ff04e93bf65688ac9117211c452a8a1913ae2a94415869d1156229c1fe83ff1dfa0e7c7924fff91763e7e564843b0872401436286c1116a2b147ff8a8b154a295450c89d71ff61a747cf8f64a00b295450c89d71592373434e8fa2a0073c145604399873240060eb84829fff1ad420f8437116a2af41d680fd0c7e0e1c2798c589ffb19247804ffb8e9e090c3c24ff9898e16242754fa7884e3e9a7fbc5fb0cd53fd6482890c9fe71c3c0d187169fe317542c1884c9fdf17ec30944f589ea3fa27f6c1d502fe1c427f5c0af01e13f167e281da9fd3180c3134fe786421fac4274fe58fd221327f1c0a110a53f860518ea29fbf1fb47eec7ef12153f6e06e8d0e9fb317e43134fd78bae214a7eac5b50be93f4e05883e09f933f2433e4fd189c61e9a7e7c95305453b0e388870f033e07642ea8ec29f9b154c3394fcb808a147a7e4c1bf0d053f1e0ec8fc5921e24fa7e1c7150afa1c427e0c66f1f7f151c3e44fbd84b20e02769c03900663b4c5144fbb8e921d1c2c28b809f7313242dd850c9f6f240402385209f6b0a643e54fb38146027c38b4fb18c9214327cdcf9b15a53ebe1fe88a905920f627d5c7ef14353b961a48ee49f4722ec21c843b1156229c3878f3507fa15fc5c34fa187b20f741a881509f3f0ff44554f9b95923e6c5688fa31f4222ea7cdcf9b15922a941cd839f1f562b2434e8a551432275c45c88bb0d8e22ac45383fd07fe3e7a7d6c5870be13eae21c843b0d3a295450c89d71156229c1fe83ff1df93ea61fd8fa783ae11fa7d2ca570022005400989bc9f373e6c5524fa195921b14363869d114e22ac1ff83fd14aa28644eb8fa1122f242c48b4fa3884e2b0421b8abd075e10e421d841f0d3a295450c89d71156229c1fa83fd07fe12ac0e48fa11216))) (q (q (ReplayFast.packedGroup 6 0x42528afc9cb138600bc014800f001a007c00588a7053e1a1c34986a5137e264c48685ef0a7a19f447b84f30a8e135426150a193b2223c4fc89dd18220d2c1a688850cca27944e589c3003e35243f1915b0d4e1a943af84012141456e4ee86a50d4e19944f2912b141210b473389cb1386007c45488b9180e22ec23f847d05ea068c1678b86a257002c006800f13ba304444290dd0d0e1a7434989f513261b8489583f522b6107c1b3915f1402236466e88cca2bf276489583f511521f8c8ae515b93b21b848ad915d911e27e2895c00b001a003c4ec89dd18220d244d290dd0d0e1a744fa869313261b8435286a706960d34442866513ca272c4e1801f111e1a044fc81632256456c20088a5121a2e4c47b515b9cce19944f288a908fe1f8c0e48a0111b21cea8acc9bb22af039c1ba50dd93ba30441a5834d110e276433289e51396270c00f88ab114e100c200888f13f242563f6890d11ee330626a8612982330444fa800b001e00344ee866513ca425421089a5085a282420f89d900da223444789f90d3a330486e88d1106e20bc74f82bb1c0143764ec8c1113ea1a7444789f90cca27944ee9095085a282486e90ce9983002c006800f13ea107c4f2801d11da3dec46584751981304633289e513ba42542168a090016003c0068421134a107c4ec8c1111b2007444789f90fc63a54665915513813a56005800f001a277433289e5084226942168a09083e01ac1fa847307da213c4058e9511a14556007800d001645547bd88d10d0e1a4c41c883b132643fc04c4c11a12a277433289e5085a30445045155801e003400586e121aa264a84ace672129430637590c09ccf276433289e513ba0e4473351519396270c00f87870f0a16bc5b2890b09ba2f0c3af82190b0a3d9a86ac693115542564ee837101ba276433289e500d600ac014800f001a002c44789f922a227d434e909322aa285c31c86b5212a345c86a51558cca27944ee89cb003e039c07590e51a0633dc26e8ed7019d45464ec888f13f2002c006800f13ba0dc406e836f0cca27944e589c30056007c016915108fe120c1fa840308020d7c8a98993182627b407380eb13a20eec4d3824104ca428c7dd51538bf630b28a8c0dd005600a4007800d0016072409c89bb01ce043c50b914f1826264a8a7c5fb0d2618528a6c88d13b1452e3c08626a29311741f55147859611f28a2c1d508fd450e41788eca28304e484a8638a27f0ad41f9513d9fea011a89dc5ad0f0544ae33289e513ba01b4007800d0016107c21089a507d644ac468513986161f2a89bc31508d9304633289e513ba01ac007800d0016107c21088cb1192269437586ed0dc2304289ac2b508ba0fca899c66513ca2774035800f001a002c20f8421134a232c1f68e958dc23a52898c429225f093c1b7512d91b2231a895c30f013220e415d4fbb9396270c00f8d030eca3eec3b1512989f6329c28e86b50b921cda893c6b5118d3da636e8c130c7e19042798f6913d144964e589c3224722ec603891ea24323cc833511f8d6e3432608ce95182202627bdc7e311612816502888d1379389e4708f7a8ccb19941e589dd1c4e2824238802b001e0034005802d13b2101c1af888f07160edc1dc89f9134e26ec3a1824922421e143f687ef0fa61d0c1e589cb1386003c006801f0016202c414881f105627043e587c905320ad488f88ab0d261a9c4c9890b0ace2d940cd8098a23f1fb43f789cb1386007c452911f019a05e430a861b0232221c3ae80e304163d4c5b251219152229c50d86a50d4e447e4e5801f220144764fc800f001a002c4fe8e778fb239da88dc3f51aa544664128914a22f305c2ec5115887e0dc4889c1ad11754446058814ea16f10fc07183709f3700bc01485ef0c821512792c31304c1146e08f851b0bb519964f08f2513b21994733c88d140919964ee8e2713b2282421b8349005600a4007800d001600b47cd838b072e0d7c4e8888f07ea07b482e864f13f204dc32289e90216399c4f684db037617e430986870cca42da7cdc4370692272c4e1801f1f5e22e47398c0706e20dbc71181ad010a24544ad888f13f23e6c1ff8cb3220f1fb4878c6a5114d3e6e1ec8ccb1f354176015802920b93c96007800d001627d44de8e27141227844ee8437069211c44e589c30056003c006801f001600b434e8cb106be0e2c1db83b9134e26ec45390131f5e388445c8c071c463c92713c9dd001e003400590f11c4e112c229845501321be437a86eb132637f44f6860113c20d244ec888f220d389e005800d001e389c46488dd11b627d4884801ca21f16ac886c4b70aa1442634e800f001a002c4de888f2211442e65883eca21335244fc51058e8a2222878ce2721e13e063618f80a1ef03b431450f1801a002c00789bd005600b446888c7091612341af4e2793ba43c422a90f71c4e276422a89f5220a232c0df8b7513c20d24447869d220f433c4fc510593b2003c006800b11b6007444789f922071a746a4510191fa25d420250fb82c643ec34250ff82c61a0287dc7c707e5389e46e8e26a1ef277440590f121f61154049800d1196098487b50fb801e003400586f70df643ea87bc883001e00340058d2b13aa26f40158029005a0edc1af849b051943ce007800d0016223c4de50f193ba01ac007800d00de002c8788097061e) (ReplayFast.packedGroup 6 0x1fbc34e86a7140227d48608a09219a3d0c4f450cda1e627e44e5801f0f3a1d0c86687cb101622e43c188b7085e41ba866c665001a0f8c15a825b0701430646c90c09b13003c006800b005a00ac4ec835f07ea43cc4fc8ccb138201ac0368419079636244df90f313f2460433283611396003c006801f001622a445587e30fde1d643ae86a7140232cc3ce9183134e433430b4d89a1e627e41fa9181079619941b089cb1386003c006801f0016136c45487d30eb222ac343869d0d261a9c4fa89930fde32cc8c186170bf23c2450b81fb0dba1a043c283e71b11460e3068889016607fc48d51818fda1a9445851719202011a85dc4f70a3d39a68b8838121e627e43a18665001608fc12b8785184a202c50488d10d6a070c85d80990df239a2860c66508b623241c088cb062643028bfc45b119145f62188b86a2f71b2c45d517988b626928bbc6010d6e18a2502c5f919991206006800b001e120450251759192003485751738d3a340a6c5c56710621f22240c4811b1627d28b8c3830cc941761af89bc9b170e2c4e8c02b005a27641af890787ea427a240c893071643cc4fc866500da00ac014800f001a002c016905d14021d0c2408a1319f626ec1cf89d513b20d0485e835f051a1e741fa8407047e095c4f48ccb05721e146c5829e890343cc4fc874314021c141c5802b005a0e6c1ce89d913aa27441af83f509021e744f4829f09b61fb486887830a3a147c2d285dd008e241c4cf50d18cca003c006800b09e613ec50b80fd0c8a18ea240d0f313f21d0c332802f0052003c006800b005a0a5c1498319066e08fc3c384f309020e0c07e80f913da026427d85e721a11206332802b0052107c1be90bf090145be2fc862aa0bb43cc4fc838b005600b46fcc9d91bf20d7a67dc6650052349482e864f19f545b62b388ab11521a1c3e9916b8cfa45a62e287c8a2cf20e437a88d0a2cb06840d188baa2c7234442f88caa2c30eb48afc0fd184545762678616a2b303f43228c12a2ab0e241d68108a1bb0c4412d50af8626096a76ac3ad03da129a74ac25b0711399e1c0838901fa0f225bfc8db16fd358634388a699f727a4015802913da196432a85f909f607b46b0862a9823079439c4b7f88a22322386c2fd0e1927765bf82508e1b0bc423e466593b24574007800d001642bc5008e9513ba399c4ec866513ca00a40168cfb08fa11fc18c870d137e458c4f68c110f3a437414b823f07764562608c66513ca399c74a800f001a002c6088cfb08fe1c344df916313da458423e9155059e272c4e1801f134e0c6c8af8ed513a2193c4fa81cf22ca246448686bf0afe16143875165801e003400589dd1cce19944f28e9519f611fc8aa847d059e1c344df916122c627b44d3831b22be3b542fc89c3003e24144928049019e185c3ae84d504e6090447b4ed58bf23a544ee8e670cca27944e589c3003e039c0e58d0d06ea18ac2d68241122a3b547af5163982219944f2800f001a002c32486411376075c4fa51619d2a2774007800d00163044733834d06e2037c07589d10c92285a8afc00f001a002c6088e671d2a19944f281d521ca27d43208a16a2b70d342ff8888a2ab33ec45450dd805200b43ce82908e1b33ec454866513ca399c74a89dd19f611fc23e89cb1386007c16790dd02f616144868cb3128e1c341ba836f033e22141a6834b11ee13443b1821f04de0c6c291851f0b422452386c9cb21ba161400f8e670cca279474a8cfb08fa0b3c23f817b1216266c4af90af05e20ca413484db0a46147c38691338b42177286ec8ab19f727747338e950cca27944e589c3003e100c20090dd114a1fb46598cfb09b6186c30988870c1e3c240fd836e99f7272c33289e50016003400783f50806007c20090dd0fda242c4cd890d124a22944ee8c11215e26fc67d89f52256274432489ed0bf233dc865834d019d44ae0eb8d1722131c5c2d185daa1bb229c33289e507ea100420189dd1cce3a544e589c3003e1a7435289f5121a33ec4f48e9f053e22143a4874706e202bc47b4cfb93b200ac016800b001a003c1af90af140227748a68c110cca00bc01486410c9e17bc4f689bb078e17e4073879d19f618aa857ce9513ba003c006800b1822399c4ec866513ca272c00f910913ea42bc4df86410c9e27b44dd85f91a1a039c1b8862b110a16b444789f90fc6352445490290ebe2154308847b023142be4ec915d0fc619944f289dd1d2a399c4e589c3003e428414f88850e921d1c4548d4906e2100c20086a5015e2e02850c7e31d3d3a8e2678b809d3f136c14f88830c2d3a56007800d0016276433289e513ba272c4e1801f085210ac74f8403080211cc44789f9214200743f18e9510aa3a8c4fa50a19d3e0fd4005800f001a277433289e5084226942168a09083e0fac23a806d214227d434e87110d6a234441b882f0575428674f83f50cca27944ee842d14122364899509589f6176a74fc00f001a002c4ec9095111e3a7a84ad095140219944f289dd085a282420f882f1192236484f89f4a12b003c006800b0cca27944ee89d9084226942168a09083e223c4fc8e9f22aa42bc7bd4c11982227d434e90dc982319944f289dd2256282421689d91822223c4fc88bb0d6a4284500909522b622aa84ac9dd06960d3444388850cca27944e589c3003e100c200915f114a)) (q (ReplayFast.packedGroup 6 0x9a42414379848e090c01685f921e627e44e589c3003e2d9484380c90c2e026408c84dd04ce07447ee8bb0805b272c4e1801f0059060e03589ed0bf243cc4fc800f001a002c4d387431782272c4e1801f0c56309c3c180e501c2091c77d8b6509aa130c4b2875f0af21eb42aa4099a1e627e42fc861709aa1d0c4e589c3003e046c08f80e501c2074477d827304ea087418d915080db13ec26d8fca80d743cc4fc800f001a002c3328183176e27d48ac89bb134e01ac6098f690c8243aa035d0f313f2003c006800b0056199424090bd0306152c5048bb713ea1b748ac83a90a2e28044dd89a70e86272c035801f01ba0de41bd810500da07bc04c89e909b62ecc022829f1e420b4c08d87ed1e8603348134099a1e627e43a1800f001a002c3208f9b0bde18d439f84f30a1221cc6768099062e0ad44e04bb7801e0034005854b14122edc4158829137a42f44f2802b21e627e433289cb1386003c006801f00160e9c4dd81d70d3a345c38b88a7212622ac363857f08062e1a5dbc54b1412305433290f313f21d0c0158e6906f22edc31f4e698a96282433290f313f2003c006800b134e42f44f287430902272c4e1801f1cd2025c12d838901ba03f44dd81d70f0a1e0c45c88b7023a091c8338269225241f47ef4e699cd2152c504866521e627e4007800d0016269c85e89e50e8612044e589c3003e02641768fa71376075c3c28783117222dc11f9067071244a406e87ef0fda0474485826920f93e9e332800f13c303f478089d99f6218fa036ce6900da00344ec80971062170c15d86350c7e0fac098889f06aa0f224ecc06d00d6026418783eb06aa10722a5c18307521994007800d0016269c22d86f11cd2234440590b9003a42f44f290f313f21f8c68543a98306197c332861d001e003400590bd13ca00ac24089e113b20e9c4dd854b075228222a5c3fb084e35ac7d3847f1056072c89243a9890242f44f289e107f6003c006800b005619944d3818313b20e9c4dd90f313f201ac37883a90a9627d432089e9008a3da41bc81051196059c39586808a97003c006800b134e075c513847f064a107c5008e69217223421d4c66521e627e43a186f10c6a18e427983791be61e0a0c1d0bd13ca42bc4f083fb215e27848ba90f313f227643f7800f001a002c4d38993215e060c4f0917521e627e485e89e50056120433289cb138600bc014801f07520e9c4dd8bc3043217ec30b8613019a03242c28689121632cc4fa88ef217626fc320854b09e614f42a085ef0f45152e87989f90e86272c4e18c270986091c132854b16ca109423e50bb808a42ea0c1c9e121e627e43a189d903060d3c5d7418393c2199485e89e521e627e43a1802b001e003400583a7030626ea8bad0bd13ca43061fd88a8830743cc4fc89cb1386007c2fd84dd09aa22241a888f7121a1a540a381d1019a060a857c00b001e00344c989a70cca42bc20f845b218228242ce90bd13ca43cc4fc89cb1386007c45d88b90da220ac5b2891522521fbc3f68cb322db100c89cc699115544a687989f9217a27943a189cb003e22a450d875f114e100c2c0890aa15f002c0358e6902d2002c007800d215e264a85ec02b0cca003c006800b074626f2857c3ed1d2b0fd486a4e698cca003404981051d2933ee36888ba93a304141c44419905e2322037c2ed04b500b607280e1210d00ae20c866513a200ac5048451070200b467d9175047e43cc4fc802f0052003403788db11ba096c613809709e617d429f4cfb883200ac504802d19f643cc73488db0f4539a620c866500562824228800d005a42ba67dc00d0cca11441c088d704b60c4c464402d801e002c00684190cca00ac504845113a200b4734801c805b1e7485e402ba1e627e44e88419001e0034005802b19f61e74852402b801e003400589bd21e627e420c86650056003c006800b005a0d7c1fa88ab1152332c34987d31382264c8b6911d070211342278098a23b44e412d4cfba1e627e4014800f001a002c0168293217a08fc612801c93a333ec4e889f499f7453420c8cfb21e627e44f484db229a44744f68d030d0e17e420c802b005a19644ec835f07ea22a43f18a0111ca44a288ec9e90cca461c1c18381020a43cc4fc84db083201ac015800b005a27641af840707ea059c88e9185115202643e99139862644e28c3d0f313f227a426d800b083219940358445089a113c0b38099230b43cc007800d001644745f78993230317ec3498612a1a312ac253887311cd27f630089fca15f23248578380a19b207c45c505d8b9237e618c887a883343cc4fc802b001e0034005802d083237e400e49d58b9214fa20cc9d5001a002c00789bd00da01ac015802d08320d7a4eac02b001e0034005802d13aa4172860c66508b2115c04c4d8989e6309a4fec6cb0c5127561fa90f313f2275445487d913f92756007800b001a0fd44ea89bf1b1200bc01488ab0d3a1a4c4fa89930bde3e6c8b685130a7d27564238d89001e003400590f313f219944e58029003e00b426d918111521fbc45586870d3a1a4c35389f51326018c860916d133e28247a185230a3a13cc27d90d1142e26ec36e80450d0218fc4ea81bb0526095c04c4f43982e17726c4c00f001a002c87989f913ca01b4035802b005a27641af83f50832332c4e091811b1222a445587d30fc6) (ReplayFast.packedGroup 6 0x21c045869d0d2629cc3708a6ea32f1a4c64c519382ca297a8c8c693114d463e34e8c98a15305943414d4f815602a43e987d91a9d40d64178a7a9f0329ac37390349abb029c05283a7027d31ee0a0813f017e042a4f6c7d310f50dfe05580a51f020dfc4f68a670bf2189c27985430f1e300453f49ed941a02ac054809b139213ec653862d203e220c30286031016205440f882911761e1c53f8a7b03561fcc77d8d5d10f50dfe53b8c7b06fe1a1c4f68a729f031b0453980a70d6a02ac39c85f90d0e1b4c36a8a0d0136272430984cd1a42185445388ab02fa160c16a890b16ca20ac3c482fd117131ee53b837f14e61b0453b837f14e61874459808b010e31ea1bfc37f0e3131ee3808089010e022c2fc86271a42133420b86130d1219f453749ed8d82283404d89c91b9a229c6748f7718061fbc3f6882b1f022e1a1bfd18f14c602ac05389ed0e7231ec1bf49ed8a2e187450680ab014a026c4e4808b0d0e229c3e987d914f617e430a861313da133426d880b14ce464429e437f94b6224c7bb918f116623a452b8a630e86283405580a70136272439c86b5117622dc20f8431085e202c40f890f14f624c48c98a6709f6373c3c38f8d2152037411f837f14a5464e30e80ab014a022c8c991958a8642142a251938c3a1d5405580a5011601a443391910a7a2d8c27751918a2613243e4518f91ca145c53f4951810a25441284c3b8152029c61d47f98ff213948c6c7c90b86132a8c5c4452316061c5ba518b911e01c422283a306be0e041f583ed0422061411c8279094d46261fd8ad4a30f0d0443c51858faa1eda311c8870c4545e656a8afd1b2e2bda015c02b070945d615b87cea2a310342078076a29b1a3435d866e97171f041738b8b1ba944b622e883b11a144a6179901ca24b229c45587e907fe32ca854d01f0c4e18b441488830c06181485451218de6058434050f38b32065c03b4f078c0e3c1a875c18502d142f63359051117616ac0d380b102e20c04487891916ca24e447b8f59029e3aee1a788888ce719cc33581a702ea3aea26cc7ed09b142e62e8870f0e22172c0bc8b86a15f1154465509188a62322839ca5b0026004400a8a10a0cb22ac384847ea0bf22e4603916505ea2d9281cc5ef11ca1d027f4c027004a1d927efd15b069623da7eec0631f9726bc3f849bb949e004c00a801113753eee2ea869b13f13ec60ea869f0e213e9e4068acc9f373c0c5774f7586462e1a7b4c4b51fd1002e00590729ec3002c81c4f298016417a752c00b21213a3e0058f289d1b002c7474e8980163a92047c00b011d39a60058e8c811b002c046403d801600f2048c00b012100fe005803e9c5b002c744404180160102401c00b100537560058dd49c4b002c7164077801601da5c6c00b171937960cb818b07dd36960c48166976f0b6415c4a098d9622da500c5a320c927e6360870e93eb221405988b711721e0c3c284b5040a0bf489049ed914e22ac45b88b902fa0b543098583122226b43f890cf035e221405983cd0f061e142d6820505fa0d9c042891293cb2f044e5c4ff1387155426146658e86060c08a84810cc9216e31585ad0c5104565d88a1b0229199677d8b6504e20b3c4854481848e3cec3c2437981ca18a40d181188637072439e4183843a045610c8b808223114404cc3ab070d00ae86e8382803f011479091330a3d003e0dd8108801b216c39e400b80561994007800d0016007c1d289bc80d713ec017c6011b4900b606e838880531724712401f80d627b4007800d0016269c85e89e521e627e40178029003e27d42fc914d06f226ec32b81d700da26fc01686271bca1c52016c00f0016003487989f9134e01ac4f6914d06f226ec03689bf003e195c4fa802f00521ad436086b71412060c279853d0a821e8c4388861118d007e007800d001600b44c990f313f201ac4f68601001e003400589a7217a27943a1848106f226ec088821917820dec04c8c270f0a453c4e589c3003e0324843831b060209d408a8482813343cc4fc8219043a272c4e1801f048e099c5b28915013203347b083a98d22242a088d0f313f2003c006800b134e2f0c26a84dd0e860de44dd806b13da180485e89e50902272c4e1801f17820dec1d4878513d2044479d8cf70d2b2d9434a890a875301ac4f690f313f20dec300800f001a002c4d387431782272c4e1801f1df603248a7437b81ca0dea088c0c9019a09cc138811107520dee3668d0e86f3003c006800b00560de4332402d801e0034005802b0cca00b41bcc3a7137900b603589ed0bf243cc4fc865f001e003400589a7217a27943a1848113762f040c183790f0a0dec07280e1140200b410c827304e204441d486a719ed2806405882b10322824500854b8dc244b21bdd0f313f2120485e89e5001e003400589a70cbe26ec1bc89e900d627b43a187851016060c2fc8bc11a1e1ad41bd854b03a245444158819141244b450049e9863e0874138454b80d627b487989f9001e003400589a7217a279424089cb1386007c08c811d019a03241d4848304e20c0410c9086875343cc4fc89cb1386007c18f831b04de3dd47dd437b8d6a1994007800d0016072c36a81af141211fc46883fb22f10de60c1806b13da17e487989f9001e003400589a70e862f0485e89e50902091c121802d1a1e0de40e581af023a)))) (q (q (q (ReplayFast.packedGroup 6 0x464a4facc9d02a61c643278a6713ea29da664c0ab014e1a1c8cc873c94ef02a4055887d0fa636e43b38a7693eb054c38c864f14ce27d47c04c9d9f02054c38c864f14ce02ac054887f13eb202c6a68c5482a732840a989f5150e327435a80ab014e1cf4343919f14b642842fc8a4f0c26295c8d0862b096a185406687190c3a026c4e486590a2a22ac453858305aa018c66489850696470686784dea33f232c228919ea343037407391a114b532764fa8a8702a642842fc8a4f0156029c686862914b6037464e873d0d0e295c8d0c8cb1862467e22d91a0993b27d45438089010e022c370919914de414486a8a5702860fd46188c21234127d60a98719214217e4527861d141a02ac05480a70136272464e8a7f13ea1cf435a88bb116e202c180887d10fe1f4c8cf86591a961e743c78a5314ee22245fe87611f56229c8e78d0d0c520864822808501c2244a8cfd0a1149e19343c6879b14ce29dc0368a5293eb054c38c90a10c3a328432c8c9d14fe17e44fa5117883e35d24fac687141a02ac054809b1392185430988a70fa6220443e8d4b101627d44444c9da142054c2fc8a4f0156029c04d89c9239e295c64e8a6323ae300435a873d0d0e229c45587e90806242c8e24c9d949e42842fc8ca1239e2ff40a987190c3a196428a87050156029c64e86b50e7a1a1c45388ab0fd20b548718815238d327605480a71176343420f8a5b074612ba0a9c1531506214646a8a8711be29fc28b919e82a7293c0a9839d222e298a0a9c89302a61a9434986a70d0e42842fc8a4f0c3a283405580a70136272464e8a5b01ce3434315885b0d6a1ce432c85152382229442884011966243483d91d5910a13fc7ef485181ce216c3828a0d0136298c47288dd14fe2a1c8e78851059a474447f899f0bb221528e8c81d087a22e2428ca0d01362724031890b133e2d942ec881d225221428e0c0e710b6343438288a923a2470453151d1813627248e882cf00c6242c4d491d50db2072c215847ea3ab283404d842d20be11fa8e0ca5711ca470453f51d1941a026c23e8429085a10ac69fc8ff193f26a436c4c9da142293c44980870112022c0a9869314de1a9435386870bf2187405580a70136272488b8a63193e221469f885b17fa3de406e8a8711b21b8453f873923ae1964031890d130a47448ec847d090a107c8ea810f0706185c1e484cd193947667bc88a510a214042d18626a3ab107c1c183a514ad474628a832514a6475445487e323a14756239847b08fe0fec52b8a5f074a474e22d83829a7f4284527911714c6224c04380890116054c3498a6f0d4a1a9c34385f90c3a02ac053809b1392474c46c86e114fe1ce432c851523ae242c48191d501ca072c314811d035e34fc02551d788023e7a8eac0870112022c53786e10e0a283404d899b16ca176418e885310160c044688d4588fa116c6a251d3a142293c88b8a630bf22a1c8e791c51126428430e8a8706fe196428a8a4f0bf2473c88b88e914c6327c0a986a50d4e283405580a9013627244c0890b080222a461a82cf0fde11f453b842f0f1e246443d880b23a322142fc8a0d13921e0c3c284ff040a473626f88f70166185a88bc89302a61a9435390a10bf2293c30e8705141a026c4e488e511ba29fc543837f17fa196428a91cd103a473c5b28915121626643f5911711520b3442a51cf81ca1b5431451cd8e0a22dc36a91c723971fac45491c9859a213a8e3ca0d01362724031890b133e2d9488b912910a53de62d88f789b2b283404d842f08622d9264fd0a114ae17e46ca8888993b02ac05288d110161e143c1823f09e613ec1c08a67074a14fc0d8c88f0f45054e64e90a10bf2293c04d89c9193e29fc47288d914c62a1c30a80c9019a184c45588a717e2160c16a88fd121624e40a981b1238b283404d8f7716ca470e2178c1e8363039436a9165086206c28e0c7e31a25327664e8a8711b2327c53f50ab8d96300264ed0a10d9617e464e8a77141a026c4e490aaa33f222c53b51938fa61f22850ca4f193a428453b51818fc64642850ca6b141a026c04480871392022c85086b50dce1b745438a6f0d2617ec855c6150c2622dc26a90bca14342ac5d18a6b0156029c044808701161ce43208a6709b6428454391c10fc61fb43f78a7f11ca298c8e18bb323264604537519394d6029c5d180ab0e72190453384db0fda1fbc8e187d914f61f8c506809b13921a0433e81430ad2467c79686170d4e229444385fd0bfe243447b81f903fa26341ef9192a33f1c1404d89c9019a018c488899f12923d0c790821f03f207fc4c6888902ca18348cf51c391061d1c3a48cc90c2d470626d829f1d3e22a445387650e8e1d2435282d11991428646c88dd14fe298c3f190a1053e22a445387470e9210043528cc8a36315a48d850ab974629ac50680ab014e026c04480871392022c38c873d1f02190435a86dd150e299c53786930bf61854066861321aa229c828866b116e22ec26b82d5034e16ac85551bf911e3e928dec40108f946ee2d185b1109946e63e98db8a36f15a433e51b590861f2a8d9c0ab014e1ce436e837f14d546c60fc898ca35f073438851ad859e11f28d5c38904fe0e0a8d4c16507e1469e3ec8760a34b249406751a38fda229a8d0ca63233f2fc452f519d82ee409e81385daa337266c2ed51998112) (ReplayFast.packedGroup 6 0x27a609c8a73141a026c4e481d503ae073c48c8915125e32cc7c6878109f6299c3ce8a53073627a265ec13914e617e4760451b827229cc3a18d45149e075c8cc875f0a361604788451b827229cc5418d45149e0e740eb9199176232f45d0882b10522054506809b1392146c36388b5010a2454241847f12c232cc194817d199d146e09c8a7315063514527839d03ae46645d88cbd174220ac4148a0d0136272428d91271965146e3a1813914e62a0c8cc875f1a8a293c1ce8ba1105620a440a8a0d01363e045bd851aa36704e45398089010e022c35a86bb14de2634340451b83ae1c547f6851aa33304e45d0881514fe202c23888b3015602a43e9919391d621f2893cf811229365616782d5090935762c2857f0e2d35161de80fd1aba0ef407e813914e62e8441588290e86026c4e4864914ce2ecc14f8d4505a622d46ca8fb10ba2242a6aec089010e022c6ae8fa49e6f0b341944d4589b604e45398a0d013627246a28e9f0c36185c34f88831176301c5d986c705a63cda6a2c3bd014e029404480870116031c6a281369f0304e45398ee78d8e2e8e21888ba974304e45398ce9116e04e453983bd1172109c52f841f17460224043808b0d6a1aec53786810cfa151c65483811dce0fac14c8ba114f626362b4898c9dcf0224043808b06aa3e92654c23f14af1d0c3c249f58d121c42384c20d04710ef652d842d027211c445980ab01521c241de87e314fe35d443e8ca111d50ef61de8a5313ea29fc40a8d0a93eb04e452d8a570e1210b423888b3015602a46ba887d111a23aa384ca5b077a294c1c6842d027229cc506809b13921f4c45388a91c42317460381810d421c242008ee709050ef605480a5011232a453f89f515061e6c1de49f5827229cc52d8ca914fe27d44058391112610b423888b3141a026c4e48743105220ac664879d14ce13647108c5d122a41942008403196526360438065131a005c15b8166931b0224033898d02ca0ae26b9c4c90a19332609c80ab015223ac43f43bd94ae0ef414b8295044a0982654cd7314b527d66318a5a91c7107c1c4485182f611fa38cc9b11965194630086cb194d0ea634c83a882a7005c0b341398272054c05580a70112021c04585f90bf629ac5d18a6f0c8a1b7439c41398ca227d454381530e321914535813914c6193c5338bfd10a2026c4e488e30d0e1a9c6548a7f1f02449c52d9193196624ac8cc8a5f1876333408680a7014a019406e80ef026e02b406d465182a61c643288a8313ea2a1c3228a6b1992468645d919f835618a28ccc9c90136242c5068edb206622ec36a8b64a3273ffc52b8a5f1877111461d512797fa283404d89c91b9647445b2890b0fd6295c45482d11e66344a654c13914c6054c38c86510c9e299c3228a6b0156239472586b5194d238e4fa8a8702a61c643228a6b0272298c47186d30daa32a453f88e5214302ac05480a7114e22ac3e983f510fa445c2564ca993ea2a1c0a9864514d6214409c8a63141a02a404d89c9114e22ac16a83f521c632cc48a91d12066296c52f84451da9238e0a987190c8a29ac4fa8a8710a2283404d89c911c629fc5fc88a7115622dc45d862905aa438c40e81ab170d238e4fa8a870272298c47280a9014e22ac65488ba8e3304e453189f5150e054c05380a50112021c045871911c62a0c1bf8ba3236629bc3498615018e05047c0c089010e022c1dc8fa490a31a9445386a50272298c0a987e90b0629fc47287190c8a340c535413982a604e4322864f14d6299c2fc8f751a4e21427bac4030d4e22aa428c1530272191453585f913ea2a1c4288f75141a026c5fe91c312293dd60a981390c9e299c3228a6b13ea2a1c6508a8310a20434382809b1392240449d89991966076c2008d4d0736011c27d88a90a421fac7a14d4d880222a416784849a4f1a9426b8612827327d45438ca1150611c40a980ab014e0294044808700ce0194045837f14d62e8c8d9873914de1ad434985fb1a9a317445d8a5b01fa0e9c09c841d1bfe349a6a6c0a7014a0504690c0c70c2921464fa8a87086221445418cc9117521460a9865110a21c62664c9f5150e054c044808701161b543688a6b174629bc32291b2993f0e441ba4c9d863a3dd25acc7eb0646213a4fac9f502a6332446a8a8311b229fc0538c9d0d0e02ac8cc87390c9e299c34985f911ba298c4598705141a272427d8ca70c5606b4690878316b21d3c3a686170a3a02bc2d18009193d2d6627d85f90c56037435286a7141a026c4e484cf16b2296c0758def11de475c6594d21941a026c7bc88191a7d2d66043808901161a4c53791990d0e2d645298325073634841c18d45874e3e92690c41f1a892d6605380a5076204dc8e9806700d22d643404c9d82a6332468185f91939332653586451a4132760a984cd193a3324690c0ab014e29ac5d186e70e71332605380a51a4233dc31580c701ba04e264ec9f511b229fc46e8a6302a6283405380a501362724322864f14d6299c27d84d7099e189c315861501ba06b405780c7026e32745e087871df62da452983b114b53276506809b13921d3c45591d711de438c65949f582a60434506809b13921c647c0864f0bf2299c66489f514fe184c267861509f6329c31586b5035a02bc8cf8a5b224e202c3c48def04922da447785cd1f6d29de33588a70a8e)) (q (ReplayFast.packedGroup 6 0xc5474882e507d547ee10482a2a3f347ac56951f7911a479c4638ad31176107c5c651f580ca15a42b0815d02ca01dc5c5808e971b01944468dd5157e39cc7828abd15820ebc1c0830b060a12a4257818f171947ae40f8acca3cf22348f391eb15a6235437586ed0dc223247d28ac708ba114c8f8c69323db2afc5f88ac0a3d71ad4446888b1596145c56791eb0f32348c56151eb8d6a479c446888b1596145c56788df23da47ac8f888770fa647d48fb8fa4a3eb1b7c8fa51f7911a1f4c37191f5a3222b1a8f8c88d11162b2c28b8acf06720c1c56091f110ee1f4c8fa8dd521822afa8fac88d23e733cc56651f1911a222c5658517159e0cdc552830506060c1c44e886b07021f2c55e8acd23df207c69651eb8bf221fc3cc91eaa3db17e42f791eb994e2b0a8f3c5c50d6a22346998ad30dda1b848f38fa5158e2b3c41d869323d3326456651e78b8a1bb441b8fa4a3cb343454551e39b722b0a8f0cabf06922af28efc58b0ad947760e08464a3b71a1433e818b02cd476603886b2915b1a7445651d395f21f8c57a51c78186059a74ec06511963a7446351c595822af45458abf071e10847d44a47914e291c56751b380ca00447944fa79f4e2b3a8d8c69d0d262cba8ccc2b107d5461689386850cfa062c8a6c5910d65449e2d985870be9436620b86850cfa062c2ca86b2a143095c1c041f383e607d40c6804d0279375603282b51ba942560c9841ca113118483850878df2421641c88c6a0e320ec4645069909611f2833c31510813f7e37c8fc78a1218d27cec5131e9f15042a1858f09dd3b0e46a8ec3181d3bee18382949d87019432186e70c72231c31a8e9d83822e9a747c04d052d3a2e02682949c2f0c4c043483f820a18e2043c065010d20f6032818700ed1abe41e8097107d1ab635680730d5d353e7688ec29a9722147ef4183804a060a689c039210d1fe601b8efa8aaf155c3fc4ced813e3f1a661c745230932f62e28e8a995f1d2c6764a0181462802650c03920cd306e1d590d8976f0c2c7a74a87841e2eda541c0c320d129fe266853a94f715042da8544811701940098011002a284a007c0c3001d02260328c1a810f004c74740658116021c04480651f4929ce1d184510701299e21b8eb094c7073c6614a5fa0263b6a52dc8ab0e220b548b290b894a7116c1c0406580ca344a527c0fd074e0e12506c80d10992726441861486ff00640b341398c921512054c2d1059a09c2032cca100c9026e06e917680cf083c11c4065997a353c5418065150e29fc46d8a6300ce0e6c8388a5280cf3a7453f90711c2e353c0328a8711b6298c65787ef0fda1f6453d80a91cd60dfc527813914a6217c43387cb0eaa283404d8067139222ac5f883f50806297c47e890b056e249c481823906be0e9c52d8f9d14ce01246a5915b019e092430d875d04e504e61bf8a4f027229cc506809b0112021c4e4808b018e034c34e8f750c2a453c6598f09236229ba838c37f149e3a7453f80a90f3a0eec53387431c2e22ac1fa90359766136c7c0c2151e23186c063835e9d3b0224043808b1f4902ae15b87ca815332bc0328a87015602a43e987d9206a21ea70bc1390d3a29ca6a7cd4f195d35de12a83809ae7005c06d4ce78842339a6a7c065150e1f8c6a78a7e9a8b19ec1f64ccf8a023a72664c47f090a0bcc1944c8f905e236c22588c886ff32f453f874300ca2a1c66488d31a9e0dfc0328a870eaa02ac054887f105e323a664c13914e61a7465e8a7f021a0194543809b1392022c6528a7b105e32bc3e987ef0fda353c3e488db14c6345c35a8f751216266c895851509b635cc32e8d031aed32be09c8cae997b04e48818a72992f385c3094c3b803613ba5d0c4ef0a8929ae20088a8931b1d240fd8760814f114464a40658116022404380651f49029641588b905fa295a034c3fd20e1019609c8a730d3a352453f806900ca1acc0528a63014e29ac2038ba114b630ec6288a53114e32943e98a7b07d62dd44c687c9101634b24c6c143027229cc04480870116151c8a6898d14dd30ee09c8a730112021c045841f117222ec40586b50d7629bc34083e9114e32943e987cb14f52e861d18c3a94d704e403480650d6629cc34e80a514c602a40538a5f14d6296c1d18c97101622e420f8ba0992f04e45398d4914fe02945318a0d015602a404d89c92142229c65290130fa629ec7d1887b0f9646cc7354a6b827229cc52f8e1f0d3a029453188b30152029c044808706c22dcc739846f0d8a29ac1c58ba19962129a535c437069204e4539869d141a026c4e488a720263ebc71187ed170d146e3a1875e86ff1e6464b40a58a3629ac1bf8ba10eaa02ac0528069102a29fc65e8a670c8e1e648448543098a13ba65ec37f1742205453f8743101602ac054829f0fa621f444a887a8a3704e4539851b149e075c360813914e627a634e87108cb71b047ec451b86fe04e453986c10c3a2e8405580a50116205453f8d2314ce194c3cc83bda11242142a1437f827229cc54188b308e22e84405881514fe33244158829077a0d84506809b0a3629ac360837f197a27a438a8ccf021a196c28a85db1332351448a4ccf827229cc28d8a6b0d822a0c1de8361174220a4415881514fe22cc238880b199232f44f48715199e35162188c02999f283404d891911fe24bc4cf90951f19) (ReplayFast.packedGroup 6 0x228e14487551121227e41a88c6912f1e74440488b88aa114c7d2464d8d9622f2323c5f9198d190e37286e91f490ef6080808c876707040624289911a0ecc5628ec3159a23845258acf174a2b4c144888b1596275c52a8ce91016300c20f86c10d3a17e43a18a191112340c67b88a71156135485e87d307ea0f3456387c9157e47d41f6428980ca0ecc4468a4b159e23847618acd11162b2c56488df0c862b0c3cc864d0bde228c39b873f0322389443b8881221620c47d281e3077a0194144804e8c872234564888b1596190c3238fa5033636e444683b3158a222c56584db0fa6227c44b8d030d262b1a44fc88d07662b1427d888b15963b0c566874319fd225e445888d15961fbc3f68ec3159a23845258acf174a2b4c1d98ac51eee29544eb8a191a061a1c3538681196647d448a8abf0c9710e460f4647911a0ecc5628ec3159a23845258acf174a2b4c4458acb1062348c6dc86cb0fa639245634643911a3b0c56688e114962b3c5d28ad307662b147bb88df14aa222c5658a1905da20cc8fb86cb0daa24548dc8065111a2b1c7618acd14962b3c4198a5513ae222c56582a91b721f4c3f687ef0f9232cc2b0816d00ed0ece44688e10c86191c31c86350a12192c1d991e31f490ece0328647111a292c567879911c218d428485070c96225c7618acd10661f2c3e887f70fea15ac1d98abf23ea002c1f843b3911a3b0c566864714962b3c3cc88e10c6a1424283864b112e20cc3e887cb0fea15ac1d983c39ac21a021d9c065111a23845258acf1d862b345d2864710661f2c71287d10c6a142428387f50ad60f0c3fb86391116030c5418e2d04b2084c11e83b31c4e22668608ac08787223444c86811bfe06141e18be31df922663558191032a3bf41e1c3c31c79225e470888d1d862b345258acf174a222c4e2889f23fe3e9415a830b06062afc44b87c510f2226446f91c4a3ff238431c888d23c706ec45386870d263dae3408ac6912f238444b489f91c222347618acd0f8e225e8ff88a68c97238432386350a0e142431c888d1d862b345258acf174a2b4c4458acb0fa6192c3e487cf1016442c7d2810502022af471682b71135192e3e988e10c8e18d42838509111a292c56787991d862b345d2888b113e1f2c32589c5112e389c45188df15923dac7d282b506160c0c55f91c5851e3bf27b5c88d11c218e47618acd020a040471682b72389227e47086470c6a142431c888d1d862b345258acf174a2b4c4458acb1016442c3e38fa5020a06ec0e08abd07e6226e5b98abe912f238432386350a0e142431c888d1d862b3407d80f71f4a0acc716464b80ca22347618acd0fa61f2c4458acb0fde1fb447086470c6a141c284863914962b3c3cc874314aa275c50c889910ee21e42f5830305ae15ac03b8fa502da055c0828101038232cc0058abd1c5a0fb40fc8abf1e12331a321c065111a292c56788e11586478c3e986432402226c44b889f0c9601447b58fb90c7e483443b85b31f594836446888b15963b0c5668a4b159e1d0c52a89d71016442c4188fa50f06295c0cd810509f213dc55e915b16d13dae4468ec3159a23845258acf11162b2c3a187c90f9e202c8858831138a3e943c18a5709e608fc31f8293020a3dac5525201911a222c5658ec3159a23843a192008c8722344458acb1d862b3447087430c86480631a84f31f7233fe67f87c8a3c7223444591e31595292e446888b1596292c900888d0d3a2b2447088d5118e48344654a4b911a222c5255219886e2af2908c43706920dda900c51715a52386446888b159648044708d49159d483e77e8abea40b3174569510b907620cc5698b8d8a2e2b3a470c8e110161ad44468ec3159a20bc45b8ad291c322347618acd11162b2c90787d30fc61f243e59211159e16f45c68fa5038623848858abd070622741d783b310f20b5c1a1510b911a481456986b5221639cc55f510b911a3b0c566920f0fa61f242de8b8d1f4a06fc9089201221523864468ec3159a483c3e987c90b7a2e347d281c311162b2c3f18acf2422481456986b5113223841c18ac118ba2af25c6c88d11163b0c566920f0fa61f2c4e28acb0fc62b3c902830b06060ad455f8b8d1dfa1e6c43c8899051d2e36446888b1596483c3f18acf0fa648449028ad30d6a3b0c56688df1719485e032872503d6389443e521584ae325205dc0bb029d4816900920511a623246cd9210a42717e42fd8ac50de22b1a908c1c5111a3b0c56687c90f9616f41868fa4a37346e43e5520fa402229a902c88d111648045235203839e3f82761c88d11162b2c901888d1d862b3c902920e97c7237c5f1520f911a222c56587d90e8a0a7c561520b82020584062520989e632ba902c8df240a222c56585ef0c9a1cdc903c68719494816900888d111632945655201911a1a749004ec38f52211c90286af241222347619206a4134814446888b1596482490588d511963294906c315111a1a1c34991ff158e16fc34081bd1f49482e3d49205108e1aba904c88d240f2b24446888b23ce2b2a902c88b111a2b2c28b8ad3240a231c46a9202a40b22344458acb0a2e2b4c76192039592479e34e8ca49d87223476191e715894806564869323ce2b1c36e8ac4a3ff2234343869323fb19f456351f580ca05940ae81630ace15842b48fa500ee26f415991f50f96))) (q (q (ReplayFast.packedGroup 6 0x17e430a87111f1605dc08781d9019e248c49e4fed8e1e3fb481352318c6a18fc3248106801b21640064f9180ca00547c8522f8b7e48b63428bc90cfa48ae0c58fcaa45302fc083522788ba0fac18788d09c5f071471752259a9624326e3cb0716622d2c6e38a9aa4471f3c3e4830f057148860328013002200544d2521f884248761c88d62a4370c3415c52138b7613242b5520d8d561a02900c01b0aca0aea8ffc0650ac201dc8fec6ab23ef055c3404145921623cc06581450179471e08183889f9706ec8e346438ae62b4c20f91c50ae62b4c7e587d3114e1a1c20f88bb0d6a190c8fb8e4f158d47de7e5912b8fa646427e5c2890ae62b4c20f88bb0d6a22e440586430b3a29544eb8a1922562b343e485670b762b1c8bd86bb0da22b1456486350c8219145618891151617ec8c890d523ee453c3aa80cd1a4e0b545b28063103a3f2a895c57322232b4c20f90cc8c8744443e9864324013a2e3eb8acc8c8715cc5698643083e22ec35d8ac70d6a44ac5628e8b038206f48fe863ea22332b4321c289112244442b98ad3083e22ec35a8643158e2b247459201038206f490686810c7e47fc56252018ae62b4c20f88b910163e941869200a41b06f48fecfb90d09190e56482891d162b0c2b98ad3083e29544eb8a1922f617ec60388b911762b14368920d0c86191454591911122453c86a8d2723ee1d5406682d516ca018c8fe520d8ae62b4c20f88bb0da2301c7458ac314aa275c50c82ed16ca47de2fd8693229e435469388a705aa478e0be890a9d173a2c56291e322562b242b98ad3083e45ec563828923fe47dc0de8fa5061a22442b98ad3083e4444900c7cb238947de8fb8680a3ff0194144857315a6107c8bd8ac714aa275c50c86870d561aa4681807711220b0445c88a70eaa301c45d88ab0b061b548718cb300c624548fec9af103a209c3f851f78ae62b4c8fac41f1881478e2b9911715a547168668acca37305741f8512b8ae6313c5694e8ba2563a2c320857315a6107c7d281c5038218fc64585250a5e35d42b98ad3083e433456682891f9e44443bc87cb150e2f4c2248acf11d621da745d12b1f4a0714745512b8ae62b4c20f8315061a433456687cb1f9e44462b98ad3083e433456687f322172f4c5674fcf85122242321cfa50c863a2e0e0863898e703f46394e1b8dca3f1a5adc79d1d1527161cb8abc91c306f434045738ae6271437a8ac71c362b3437c8ac50c021bac56486b511c211442258abd157e3f3c1a488890f621a7433548e18ae61ad44e286f9158a1bd4563860105122b443758e1b159a2b2420f8ac122162afc22d8abd1f9e2d6c3138a5513ae286434e8fb11a0618543f087df096a32cc470890ca21715cc4e286f5158e42f61fd90d4a0831a2468b4fd3819e18527e7c573138a1bd456386eb1efb37d45644f6b91322afa761c04d051935466a883849c3715cc4e285bd118a1f2437a8ac70dd633fe5648baf8fa637d24e2c573118a07144458fa515820c3422e8abf138a2b343e58ba58fa643024e2c573038a3e9422e8abf138a2af41a4888b1582107c1fd90c107b21ecc9098888938b118c2308fa491470d245d745738ae61144560846108c63e9422d8abf114633fc5f8457391462b3c20f8abd0ae627145d28abf08be11742258fa51582199c70d4e278492093410f4e1b959e33fc64c8acd157e29544eb8f75114e1f4c3f487c90f9623f42a385670aca0adc49c8ac7012217ec338866b015a06a40a74cff959e1a1c3498ac70cfa2de42a38acd1f4e1f5c5f1c74b0f6d2e964e28abd0ae6231c4518acf083e29544eb8a1906923ffc0ba8eb106e22b0412788dd08aa114c5648fa5202e404c2ce8915035a038c34e8d4e938b2af42b988c705122b444518acf083e29544eb8b5b072e237422a844b08a62a2c5648fa5157e405c2ce83491ffe1a745d28c99114e2b1456687d31c3627125d2c9d714aa405c50c869d0bf233dc64c88a711122b343e9874d0e9e1f2c47782991fa527164a9834914aa286431a863f0c92037456183771b821a74127824d054634a448a81a907c1199e200832308f915ce4518acf10160c542b9845508963e9455f88390b7e0d24566874b0fae2ef464c87b70cce1a1c8fe48bd83da1cfa2b9c28915a2228c5ad8ac1062a202c567841f14aa275c0ba8abf08be3e9441c8acd0fae32643a5878516b222a442687b90f6e06042b982f712a632ca0bac3fb06922fc48608fff1d620f6c1ec858502ea1f5c659870d04063f3a451c41f05122b4452a89d711460c544178835159a3e9422a845f08c62b0455f8abd07f60d245ad8bbd17e243047d783db06e216140ba8cb30cd24102451c41f118e236446d8ac91582228c22f84631179228e46388d911b627144518fa4938b2b04564841f08c2117445ecabd157e0d241fd8bf107b61a1c34681431ed5228e46388db158223645648847083e0a245688a5513ae28644518acb0d3a2fc455f845b157a2d6c45e8acd1eea22ac45382d50fbe32cc486890b13362714525c8871e1209341b749c5924a184c30a88e1000a133c89580ce91c3352c1b78371111202bc10388ee91bf19c433581a9222122f60328ac117e22afc52a89d70fe61f2c3e482af056e151c2b3855b0aca01dc4de8ac7114e05b405685fb21aa19c4335861305aa06a40a785831ef9) (ReplayFast.packedGroup 6 0x36e29c3c51716a54d1610a9344a70b14d42c784f0a707163c43e53518a4e1314276532584520baa5c4c325160d13a6992801b26a22e243b7937f2706004c0b181c50cfe369c2b082b709d21f2c3c78842a7070c449c0c2b104254dfe22e845f00252e269a89325099a105c33e81c500261174158808917114df65a58b51198a2d525c4c41f22ea2e249a2537ba19a2d129a8c76b26a14de645d88b9102a4cea9bbc315061a1f2a9a8c01b09de105c0399350a6eb0fec709537391ca21f29a2cedf0ec64d145a55351a6a24dc60e281bd0cfd4d4600b9350a6df118c2308012a6db3bf49b5cafd15ea145c57c5369830e059a9b3caed15de2bdc72e8af8a6cb08941094ce3965a338c58f53258ed64c929b1c325101a4d863eb884ea6bf17e4594535d901a4d6e3a58d2aa47348e4558528d88a24a329acc5f915dd4d5e29b85270c694d563af9353a652229a992d325012a105c00b801b09de01cc9a8c1670d054d3e35a934d917639f29a5cb45164a2c5c27d8caea69322e476e93479cf62b329a2cedf11721d8c76e533d91b21cda992d32500364cf49a1c7990f1a13b299ec76b26794d069988b42a67b4c9400d84cd09de105c27680750b1e1e748ba8edf012e107c341867d07d21ad436f86f50b8a4cf4109821511764cfe3b18b4aa67b097c22291938686464a995d32b16494cee5aa8b290d822cfa99cc4fb16354cde12f82129dbf1d0c76f5335a66a2cb2992c76b26494cce9998b52a66b45cc5a15333969e463c5a053318d3a184a997d1750d5e171a996cb2b0d822d02992c4cd082e4c92995c6c116754c968ba867d0dde1b7c99253298d3a2cea993c69d16454c967319325264e1a7430988830bf2355c59253279676331459e5325995a2cfa991cb25165233145934b6b96d6084a990cac5159e2b3472e8ac2a63f2b2498ecacf2637463c56653198cfa16fc4635317914e1a745825315882e19f2989cacf159a3314565506d8ed613ba78cd06d111210f478c531196d20dba987d2ad20e6004483a89b512ee25f401888a71156301c71080a5261b1fb4985c2d5170d429685289b4a61316643e4530780ee4c162b08e68a6071f2c3fa8e25260345448dc52ff838206ec1f952fd862211b297dc1bb0186042a97cc07300ea106a97bc8e511794bd6219843516c94bce1db835ea5e3091c4118784a5df1ba437292ad80264ab282ac8e520a94bb62c785950e814bae3f18760a5d3113425752e7906220cc8d952e590fa21dc18182d70f220d0a971cd030c2617ec59052e189c214fc96fc58709954b760498095108131fe2f78c7ea5b7040431f52d9845e0d7a89ec1d503ae44f296bc97b08854b560bb8ceca407480c24152d3882e14fa968c2d521714b3e46d88c8a59b03d41e452cb88c61bb446852c98fae342a963c933029d4b1607e83ad070d4b0e4b08cc8a583095c1c452bf88c2118c00a52bd866a0a3295cd2a70df64ae2755c0150a163aaa95dc46301fe0e2295cd2a70df200424e8c46313a14ade0eb8b42a55f4aac95752b593162432959c44507d94ac6183887ca55f07142e28315255b004400a89cca55717140e2831500254aa626788eea54f040c31f52a5889e02241d1844d23660e12951c0c903054a864a3890ca53f15a4911529d802a00440098a16a53720d470b43f987f23f8294cc41303e14a5e47688ca9e7f2fc41ed86871e7d44ce28f91330a454a561fa835ea52720e44685291874a4282947c39f008a046a139c39f008a09ca946c8ed118d3aae755863ea517116c46851ff8dc647fa944c833066e21ea88cc3050689209e4139118a05f439c8175287875a308a942c45511914a0e6d988c9106a46ca69cc6c10d3a22ac69c8c02a503193c52780fd1de2396c6378088a4ff1a4c338527d90e6219c175527b8826104403b5279847e09245278ae0a4ef1a0433e815d24eb158403b5273885a1df445c5271a4de2a441c88a8ca4df0e741cb8ad6a4db2a741ce8b08a0f31d0483c87369a031a24680526b87c20f741a7835107fe0ff45c05269864a0e627cdcadb1f362ab2933c3fb084e2fc4860847f08fa1a5c34c91ad1216417a821c3d30f710ea681983a92086415e40d9056a08710ec7ff9043122a44921d4d0331ffe22ec60386d1122a2d941d49124a4cb013c29e526388fa0c74192884b04a20a8c3c2888507b105d6210817485670acc009526184aa1e9a92fc8710e75497642088d0a4b7102c20480769cdf02547375259901a2ca292bc44507014956556839b1601494e27d86cb162546b616a91aca28f0b448a35251871a0d2c12090d2a49f0aac1f5524d906220cc0084b8b8f921f3c18788311f2101960328b8aa1e70194879400b80ca002a7b0c0651ec13ca60328f289d4b01947524e8d80ca3a32744c0651d1139a60328e6880270194009401180ca004200ac06500293aae0328eaa900701944014e2580ca3892027c065009d01460328050974f01945d3407780ca01da925c2d5220149261448ad1111e2d22923c5fd0bfe2da2922c06507d60fb4157815d00ed34461d88d10a34f1d148d3524387623bc2920c8d9181d3e3e03280151f1d36ae03286f50dee36aa91fc8c91c2e0e2291ecb55085a2c2a91dccd3110a0dca91cc24915bd05d61c88174a46f1cec39f85910be545460329150a46b0ba4173835ea467)) (q (ReplayFast.packedGroup 6 0x1a0c37a8da69adf2b0c6b78ac8a923214c167884ca91f0f7c1ed82f90545523637b83e522c5522e56c8ae515c6397456d5489905e233271ac1891c69521e13e84a6917f22fc2564ea1a8aa4f647098ea0a90b13ec669548395de2b6c58084211f354cc69989074a90309641c4547f970a2cf2a3ec07102b6023c15c547b9da229c2a3cca1f15cd51ce25484ad077e379a950d2a1043d5156585842115c9512630b817f0c252e265c48ab2a62b0d24573508181d6344a293cb2d15d2427455140bf817e00f2275d4491922149c37184eb0d0214dc29a90808a4f149ca2a944928e64c5436f90a5082e51de3e4830f0f9d51d657a8b7315c151ce64886e116f213ac33e86810a6e14d42b0873903660614a10946700ed5126a2a944921b151c640a8ae51ce62be2852c011214950265a587432811429600990a5255951be154946d011d512664884ef082e01cc03a9448a8db094c109546b936a357c00e54698446084aa33c83b28cb0aa43e5546382c20232a2ac52728aa4c5435a84cd28c34df4a2fd40b116d517612b838107120ec49d2545191a2514433e54539cc61334a29545b91d21cf40d981eea8b32b8428b8ae4a8af145c58554559cc613346489453882e19f476f86e1278a1d7c99454518b7e369aa22caeb085a2b52293cc91288a149a9cbc1e52071149e2939451106620c49cb5451a87a149aa27c437171d513615987caa8970ab43e754498d0639fca23c0172445511620b8fc8a8773f242b0809328861a040e186e3018a50ec8c9544382ae0584a1d8076a59b0e241c092cd007951065878b0119d22c12a1fc67d28361a0aa1ec4170f9150ee795808ca8730e0c1c0803d04b246caa0dc1bf2731149ea0d93150a4e13b429a84cd19221b8c36f8e7d1b4e13bc34180730d6a5084a1b88e5067234daa1bd34d19e6507aa19ce7315cd50aea15934c8a4f4c54a0d83e509da14dc29385350f3a50cc26686b5285d50d67e58682a867324427784170d0601cc03a8e7f1f9606fc00b863b0e02025c2e2825b23260e1c1d1920ea85f50bc73e54318c2e17e45928e7b164d50be45d942ba85210dca15542d8a6e14d439b542ba8562bd2a14d42915c150ae73d8af6a8532b8c74b8e74a62b324498a542795ea109c58344eb9ff213aca12c5950cf9507e57b84271611506e27685370a6a507c293940107ca1334a0d88db22c639dc41b9423867221f273bc6f50dee39daa10c01102cd507e37088d9283b324439b541b899a5066a0a8e7b282f2c949948d02a82b36eca09d09f1679503e9eb88ab194a36eaa05c815103e2d329ffc6df0b8d4f463c6879909d50f963b583e4a69f0c3418382ea89d32c243eb8b0a87cb4d3c9ff83e5098e1f3c9bb8b6307d21a140e293d087cb13a41f2868727894f4e22e86f500294d1615787ce87cb13a42ca934f27fe131c26293852816107c26693d321b21a14355816307d20f9403b8b83268a503aa08cd031659503e93e82eb2562218ca06c5c700294f4e9a793ff098e13149c2940b099a07149e9937716c620c400a540b88ba117c00a86f5106a171aa04cb4b1aae2d52a03c7910f3a13aaa02c6f128022e9c46354038dea20e472054018de218d29ffc4e927fb1dac64853fba6ee0abc3e587cf0ace210a9fcc1c123654fde1e284b0a7eb2d3c55c8b5326ba2b9a9f9cae30fae2b929f8c2af05d54d8e5a78ab916a64d8c58653ef901a342a9a7c76b269d4fb633a87c90b8a210a9f5cce915dd4fa633a88c50f914f9e1ca8b8ea71b00642b4938ca7cb1aac03b51e9a3d22b3a9f1cabd23d62dca9eac09527a94f8657780e7151d4f7e18a88c6a7bb4d6430953db8426023a45ec8dd11794f462e28014a69f4d3c27493d10cea4f1c0e28c91003632f400a53d987f62b029ebcaf517e22c1a958c31525614f5604b846e9cef00540098e76a793340c991534f89d232449c28417083e13349e4934f27a14f4e35a841f26994f462748417192200649c6d38d0d094f2600c938d0d0e1a140e288c3118a1bd400a830710fa4f1673188a6a71b062c0de816689d31dac9e4938d09d2107c20b9371215219f49e887c9118a171400a93c4a7a30c545b1808ea7931dac9e453cf80224f129e6ce4f00214f269c684e927914e1e5a4938716ad4f2e570839715354f2620b9371278e4e5c65e867ca72f105c9cb53c7862a1f229c6c76b27194f1662089cca7532e5c9d4867ca78700442de90a89b832d4458f8b551b822d0a9e0cabf157a4e545665179a2f22aa29dfc81515f14ef67e5867ea77722e456953b9967e2cf456f935d156118be59493390c5d4ede58f93b59a462cb29d9cafd161e406c5a153b196a21f5c5aa53af96022bfc72e8b0aa75b025c23253ab91d621f43d053a99b4e131c0484e2d802a004471653a7a366040c2858040a74b030c08453a38a6a163c2f853a19a462caa9cfc011003922763418165113a00f4015539da14a27329c6c4e9271a4e7c20b841f27394e7e20b9371099a2ddc00a8e778022270473b89b4a73b19f4266934ea72f1a0c00a8011148613ba9c6c4170cfa4e349cb539b842a0a329ccc0c126d14e5e20b867d272e1ad420f84cd26994e5e3709390a72b0d249c9c5f917794e46266938f9dbe4d529c6c307062a4e14266887d083e230c9a753559cc64d529c5ce6311514e265a58b1f1d06) (ReplayFast.packedGroup 6 0x35146af8b970cfa1a0493b816307ce0b947fc889511953fe62c493d10ace527c2c493d10ace023c8da4d5f87ca0ebca82906d099a3fe48f9801d0ed6357c4da4ff987ca0ebca82876b07823fe2836d3430a6935161d783e51a8a540433e4d4587ca0ebc6f58535099a351446a86f123e6460a73bc7871106329a6a2ce7707ca0ebc6f5876b1a8a3fe6854939c9cef0f941d78deb0a6a1e341d787991ff242a45c589bc8a6b39dc1d783e520da1dac29a9407099a53bc2c49505262647cca3554078ed614d41f283af1cee41b4a8284cd280e42a4a35540787ca0ebc6a2906c8a6b0f941d78e7720da541435a94ff0a6a501c2c490a90d060f9c3e6880b105e504a29ad4ff07ca0ebc73b906d2a0a1dac5c587a50a6a50eaa82d1750cf6537aa1dd4ef0b1250ec8f989bca87753bc33d83f3055e0ad43e380770816064c4de943b278553fe73b83af07ca37ac8368e77075e0f94a7f882f1a8a1f22a7fc6b529fe54062c49244a62753bc33d94df0d6a0fcc15782b500ee064ca8093132785540e6a284eaaa03007460089cca9ff42a43e48d33139953be34183e70f9d4c4e0e180c4a3e71bdc0b29135278539de98986b51cee2e2c8f98ad2a92733cc5a75451903e2ad2989ce77075e53bc3b58b8b07ca1334a7a82ab07d60b945699349262608fca755349a68e5382989cedf15a64d2445a87849cef53bc3b583af07ca524c0b193131cee1e747fc8b77002620dc1588253066e0c5a73bd313075e53bc3b58b8b07ca1e9429a9451292605742668e7705620faca7e841d00ea13baa7ec83711b6508aa28c3e528a14c4e3b58b8b099a4c4aa77c3af27521ad478f90a9138253bc1d7876b27523c7c854808f099a39daa7dc6b50dde1b7ca7cd4b9266953de45a8788a9eb19f4340858902ba01da930c2ab29d60fac11f9261081253ce569940b11722fd4a78cae3085a2c22a77ccf3139941b633e858920d953b635a92ad20e6317404554eb8556084aa74c8cb11921bd47488840a47b48f457254e791ca392aa72cc5729c72bfc65c8ad89213384c64c87d70302213c3dc87bb059a1d4448454df856e0fcaa46cae1160e10b49bd5413916e2732998cb070fb22c225c5d3fd171614dc3b584ec971722345c55183941e45cc50b4b8b8ed613bc2b883af09da0f941e090a9099a2e2c8c1879d266245d4a4694df0cfa3f2435a86ef00260ac41f583f51cfa33cca0954e19dba22daa6fc4cd215213bc2b8933122ea39f433e86b52971537640f8ce8a9b7004c9c08e91060a21f2a6ccb3d19d22c9aa69c01304b24e02a46c76b07ca0ebc1e084cd215213bc2b88b8b09da460c3ce933122ea4d445bb948d2802004c15894d307d5535e3b19416a9a7505c1fa8ccb28254cc64d3808f136a00c44be8091011a283c3a1869d26621d8c2fe85ff030650d630d817d1155460e5c5876b075e0f0485484cd28d645d49c74b8b8ed613bc2b883af270a13b41e090a9099a52fca6994350f3a4cf45c594d71dbe42a410a87632305535e26683af078242a43b584ef0ae252fca69943509da1e749c28b8b267a534ca5f90a9230639f433e86df29ae39ec4e054d780264e0412c91ef0bf23b7c8f7876328922ff40128e7b0ebe50a48168a790fde372ca6ac0a5170d47be5568b2723de2b6a8c1cedf13ee29d45598b4b136a2c945a294311dba07e445b8cf50daa02cc9788d13195d2e2e1e5865f0f5245d45c589b5006225dc4be8a170e86340c2fc87630d4e185c10e890d00c632cc4448997230627946a55435875e0f04a69876b26a24e1485487a3286a4e748ba82250d5e4ffca6754d382c61b8c33f54cfa702094c85254358dc219f29c0d38100254cf6370933ca77b20bc9834e6da2ea0244275c7c928ee210a1e0c76b082d0ed604b8e6c875f1dac1e084eb09da1e643cf93bd26da4ef4275876b09da1e642778073082e32441e083e5099a0ed41d794091a634b2455f43af875e50d21dad3bd09d61dac276879f0f3214dc2778073082e4e1464883c107ca228469883b5286b50d41c153bd911a13aa964cacf1e162af2698cd31154a2b0450f8abc9a632aa457e8af915d62bdc40a92c8914351dc8b58d30876b22841da9078a5f34ef431c43c187ca13ac46a876b09de13b403980750f321e7ca6788d7111a232c46492f90dee43b425484ad078207c2a67d4cf29a322348f654cf91aa2234a66c69d1591532e579917315dd436e34e8b3e91ab235486d44eb8ed613aaa64cd031601531e58a8b2318ae2cf2a62d4011bd2170c28654c3a7b22afaa60c8ab114e36ec3eb8af917e22c2aa5fc6dd0cf952f60738ee499c72d4455d8ae90492338a4d1c81f0e9632bc67088b700720bf42d681af121e268c36b8c55158504961c08125071152ee0bd8484a97322dc40f94b7964e45cc59e541f9176207ca0f54b5810e46cc1c354b3818600f2745ce8b159d3d267a48afca9632d44671c74b19c552be34e8af2a957070ca5554ad885a2baa996d32d16ad52ae0dd867ea95351c445b5441a5ca1f2a9f5d4411ad64fac57954a7a1a20a2c25654a596e62af28b5c56722d5528e15494a186620baaa27c349072a513aa4fc2b327b552761598212813300f401f8098a2d3159c8b4549b95e61b045775499902a0072a4bc5670dbe19f29edc7cb1c2e4f6c4215495960a45cc58054938d02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f244728fd0866708f42ca876b057e43643558077082e1a1c9a293c526da08f42ca876b082e0afc86c86ab00ee4d1427893850d0e0f94266879d0666496c19f88e526e612a44059347074650a46818aad1a5a2c92199c23d0b2a1dac278879d26da105c27782bf21b21aac03b93450d0a058c00d8537270a40f434383e5099a39f49a3915107d60b64263833310be1cfc0f791ef26fb0e9c1c051efa91a340c8f75347a68e2b2a9b6c23d0b2a1dac15f84f10a6e40f431a44c7898e096a742ce851e91414e355872d0e56414c03b5343955a2c9c9ad8adaa4bf2bec8dacbf116193f469ee8bf129913c7e6818b269c67303c39594009a8b340c94e48758e6212b2199c68502c60ccc43a8e3300290f16472833f24b612b425481ed07892d8e5fa878909f62c6243ac5e727fd0cce43a83332819235e4178b6291ab20d446688710b8d1e4e3ec8b068f1b010401e863c8edf0cfc92d82ea857f0afc11e86770b2a0f943c6876f0dba1bc446a87930f3e4db4359819707d9235611e85950ed613c23ccd25b07dd1dbe3b783e5057e23543c6823d0cee165434386b300e206440cb876b09e21e7c46b83ed29a11dbe3c682bf047a1ad43cc83b527da1dba3ccc76b0f1a08f433a86b5099a3244469947728c11e3615f823d0b2a1e343cc84f0917f2bcc5f88b04898f0c2c78f42bf898e08f434382bf0ed64f1238ecd45193252da15fc23d0b2a1c7435981970322131c15f86770d6a0f9426688bf0de21bcc3b58e7d07da46d4a1b48bf847a165438e86b3032e131c15f86770d6a0f9426688bf0dea1bdc9d1801529fa1daca0b83ed268522fe26694f88e3b131c11e8687099a1b7438e93c90dba1b8438e82bf098e1ad4271925e8e3b08f42ca86ab00ee1c6c38e82bf11a6131c266833310fa202c45f86e10d6a22dc73e48bf857e08f42ca84c70dc21b7438f86b507ca138c9be88bf1fa14df611e85950d5601dc33b83e505b5131e15f823d0cea13345b1916928ee202c469937d002a1bdc35a88b726690afe9fe823d847a131c15f867c91af235c25690ed119118be9af862ea6db22349b6537d8dde1bcc00a48d38dbe1b8c00a42bf857e08f426388d305ca4df29c1d3af16114df63b59390a6931a7456f4dc18d3a2cf23b7c4cd28be37043c98e7c857f08f426382e507ca0afc469876ea4bf517c9db476f91aa1dba927c3eb060612a23cdd25b0f3601da73fc3390959234e11e84c711a60afc3cc878d003213c40398e7f0d05234e15f87990f1a08f426382e51f92234c266888d27121ad49a448d38dea234c00a43c1916e207c1e042bf847a131c15f867ca3e70eaca438c94a3330d041d584a6a307497c39c4fd1a3064eda45fc6e30dba1ad48f9927b215a2b4a1d7c81f1a6d0afe1d7823d098e0f94172924f0de21b849be82bf099a3514a4a94b726ea532a15fc4c71f921bd400a801b00321a0c73f8071057e06146d288bf1fa2514a45fd199066a22fa9bed24f0dc21bd49d1823d098e3f2400a86f105ca0ebc26694fd0ed650629a1ce7b2829493e11e84c70d060ebc1728fc90d6a0f94266876b249e4d0c7318e7d115222ec6dd8e75284d4d0e00c8e7f030a369426687a32686239ca5353438d6a1b7c00a8335094e0eaca15937ca49f0f9411e83af098e0b943b58683003239fc0c28fc91b4a1ad426691b5286e39f28dac6b523e643448da879d241e0e8ca1751f391ca1b7c2568339002946d63d28341094e0eaca175199866a129c13f8316a307507c45b43af847a131c17283af0ed6514c11e84c70d06057417283af0de21b847e486f5002a1dac35a84cd1dbe535c10a918309c2505c73d8d36a30701dc153833305d645444484f1f860a0baa6a2d0db1a062ca23cdc2a729410ebe1d7823d098e0b943b7c6b5099a1e6a1d7c23d098e0b947e48683075e057435a84cd0ede1dac4489151080e138447586dd1a6e39ec83649e984ae0c5a3b7c3e5099a1dbc6a28e7d07d61dbc35a8f1f09c21e944f488eb0dba42b66798d36a0db2c5c7fccd23164927a635a88e518a2072467989e916793c7e35a84cd00ee0a9c00a86ef0dbe52e26a2c76f112134de58c8d23164d2d7e452861a8edf13343b784e529f601dc00a82a724f922765af889587220e5455543af847a131c3418fc905ca1dac0ae83e5112a0ebc270807722a20fac15382d70a6a00521d7c6b507ca13343d2889d002a0cdc1d783eb22a239f42c78d3697170b5c1f5489d899a53ea44ac76b11211e5615383ea8a6b16dc2e2887c87832c2462e8ae2875f0a9c187938300ed0b967e4916b28ee005211ec23d078219f211ec3af1ff2351478f8fc907ea14d45c583e50f2a227437a801311a61dac44a94e905ca13b43cf823c91a7234c6d9489d9a8a1ad4266906d0f371daca3047959e3e42a4048879b0de2285c8c1879527151e6e78f879b11393fe66a28535075e2e2c1f28ff92752493ca7a4ff9899a3c7c8548fc91ff21bd437890ad2332004a856c9c1142e460c00e8795198a26d23cac9c1003a1f5c04787951082269c40688c91a1642b28c1c78d0f32234c4da89bf119213ec4058c289ff33c7c7e484cd268622741f582b100261b7c3b58e63114e4d1c994489d9e3e42a44e0939d215227343ca889c9abf208c5c3479b8f3642a44e089cd113b269c44e8d971421351629a83af07ca) (ReplayFast.packedGroup 6 0x2d0432d8b2a8f3701d403882db0f3605945b790528e3b11149fa44f18f4e502c11e8d8309e2002c0ae80770e3a07e460a80132702534c45b82ed047e37dc75a94f307ea22ac84f88b90d0e4ee40d785e9187a19045e893430da61e246708785007229e455a8ae3110a423c48c4c3d8e6e127439c4c15a816177c2ac859b265e399c2798509195e536238ed40b1b06002c38e8c148017002c1f6471d85da1454a05816502ba023c03b84b30ae2157433e84cb0d0e399c27985070e3a137c4c08caf28be22e453c8a3d167a3e4c5934c15982a0aec61e44f1a816360c3d386af047a434415383eb05c213c418b50fb8e7a14e439d50d1a816360c16d8165182a0aac10984f1847e13c260ac25b16de00548d98f9113820e243a58d2b20e52dbe5b78090825704ac4d1c88f15a504ae4d1812b0f1e1e4435a8a5b21a20abc15b825b182a1b8c71783f514b6362c45588b70d0e202ca7793070ac2102c2f89192982b362c52d90d1056e0abc00a91b3182a202c9e787c9260e107c33d83ed0712102ca7650d19e361f2a779c1c11de542b60cb83f0a0a700447c749a3911e268a779c1950189268e0958a5b1b161e3c3c889a31de6058c34086850ac2414a84bc80b1e55414e34388ab07ea190c9224ef3810e004c00a91b300224a744d389bf09f617e465386c120ea3bcc40587cb055e40f673392769de722e43c4841f049239fe1c48a109c074ddc7014e678d524f924d1c78f1345380632292f69347268c6c58a5b0782058c3428fb90c6a338e31f80fb0cb9296e9bb88fa9347362c4d1841f26ee22e41e0880b03821f24511cfb90c7d268e47d83c102c643ec90682db260d23ee4198dd4878300548d9909682570f043c78b1f0f222d4409586b5276a2aec3a592f11492281c54286b507961b745a18dcd0ba21a7445588a70e221f8485c81cf24951ca62238e7e87830f0409586b50f1e42b21e0c78f02561ad436e83c0898f1f845c043c1916e207c1d7c8bb116e0c04a3d8a3d13f62c6459e869d14b632b2195c91512ba0caa095c78f02560ebc4478ad3078204ac3c78791047a131c33e8fb90e5218d431f80fd0cb91ca6095878f0f2208f41e084c70d0219f47dc8b970c6a18fc32e812d0eda04c439490d107ea22ac34e88fa8e53058c22383e904be1ca24b4c563012114de2b18014898f14dc2228ef30cba131c31a48d580ea476229bc6871156471420f83f507da062c35980750ae2107c34388ab07ea0fac51183ed02c619e40b285371bee4e042ce88fb159a107c34388ab07ea0fac14c881f0e9632bc67088b70f7e00e427982fd0d8e12f446a48fb95622cf46cb8ade8a6f0aec04784cb098f13cc6578acc87831e3c09583c1075f223c56984c7158a14dc45a83ae8a6f33a4a6343c182561e3c3c889690cfa151c7dc888f079618fc31a865d01fa2b4c8e283c1116a06bca78874b29c632bc67087bf0f6e00e427c84f724720bf410182c905422fb44ad80850a6e23ea4b4c12b0f1e1e4411e888f15a623ac4b489a3083e47124d1ce5507da0fac0c586b300ea1644972830f057637dc73349699caa1a1c8e283c1159a229c20f88b5035e1d2ca718caf0fbe338401c84f309f213dc91c82fd11ab18fc5f68d7f0cbe0fb41f586790532132c3df803d0aa207e44cb88ff001214de8ad8a5887cb1a142c59151078b0fb41f8830d057504ae1f2878f0f2204ac29b94e70bda1a040ae83c500ed14de1f2878f111e52fc2a3861d0e0a0f2c32f853715a5233e4d190cc8a6f2b34866881f13461d2c45b80790a6e1eda3b7d04f00ed14de3a58ce1195e1efc3f085ad05ee1b5c4b4895a82570f943c787910a6e223c263841f0ede338ca58823f02551dbe8e2876f025608fc6708b271a6e22d45b1412b87020e241e481310256460a3b7d1c5078222d49a18b6329ca2c645718b0924e6315229bc88f07ca1a040b1878f297e3ee45cb87910c7e18d432283c9020e1db429b823f07020fa422b8729842646cc2b1803c8a6f2b4c278cce115990f9635486ab00ee1e441f284f1078b223c1e2841f098f471456943c5867e239492d83c5095a3b540f282db07d64e9415582d9098e0e22278c88f0d521aac03b878f0f2214dc31a8fb909e21db43b745378d521aac03b833f11ca496c829872d0c8a11149fb43e5847a1e443c786a90d5601dc1f2888f158a14dc279850f0a22006c04b8acd04b64444394876b871203748b745378d0e2b144558acd07ea444429b4729959a338c40f94e48a6f0b6c1f581650cf2058c16c84cb07d60aac15384c7138202444df89a7259a1d2c27d8cd320e50f96447878f0d521aac03b868707ca3ee4566911109e2380445544f18d0a059415582a70082142c15f43e58d521aac03b8791047a18d431f872b0e5219141f281c1256211b48d9810306fa1db4a758b6d00790f961e4868705b6059433c8a830702132c01e8cb11bed0cce93d82ea857f00540b18684847b1dac11e859509de00642788537270a105c81e82bf0d0e0f9426690d90d0a1aac1998e33119e059c0d9873f11ba3f42467c3e5047a16543b584ef057e436481e83331c661aac03b84170d0a1a1c2668163268a4f2446a88d9119e0052199c23d0b2a1dac27782bf21b21aac20b8685003213c429b9385207a1a1c266833302ce18d404a81b30e7e47bc73584eaa3df)) (q (ReplayFast.packedGroup 6 0x22dc3a683730f1218942d68bbe89d30be43b5812b0ed21e9c27489090ece1db493087a72216107c8d580dd1aca1eec45a88150c5d1eee13183610f7622da6b2c103020a00f4a4f856722d2476a3ddca5514322b0c3dd8ac492a3062c34249098ed22bb457c88150ece1db493088b9116e107c35a91ab01ba376c5778103020a26948ed8567293d13a63b592c909d11eee369895089d304ac55f43cf89f635946ed42f982561dac8f7879727720be43cb940b116e22e46b593210d6a502c20f91ab020a040c8f483cf0d0e1a047e58da5030a47cc27443cf91522b3c56683cf0f750be6a05865f13be288452e8aed15f22bdc72e87d7116e21349dd85d70ba617340d7890905f2247a9dcc65f2772502ca5253b9a816288452e8aed15f22bdc56a8e5d0fae213445b93bb0bae173421f843d123d47bea0587a7159e2b3455f8efd2772190436e91ef0c694ee656285f927762ef41e68e128ed7268c447876aa4330234509808f074652d2467c15b0d011dae3b58ad08a3f23fc4cf851e8ed704ac46787f31b161e3c3c8876a988706b49dc476b98862afc90c876b1549254627d88b918aa1e2421c843b0e9e25423b5d3db10161f2c9f28ac30c862b1427d876aa7cb084488e53dd9586348c56253db9172107c21d842714aa275c5618ac1158a13ec62a8f771bb61e243a680dd047e1fe41c380e1075a2a2a90ccaa51d6a478490c8b8f15794f4648c93c38e9e423a621cc430c3a197c55f8efd0e0a1b748ac8aa52786202c3e485691f724a9c31f8105289a00f29e1c8b927862b0a9e7c39f15154f0e21c843b14aa28645458045116e247c60b84f90a413e5e1238f969887310c75a8efd0dba529440587c91f7218fc06e8ee51579310e8f08eb50c3a288452e8aa915aa09245c7911506e610f406e8c43101620a43e4890f0ad23ee4498863b17c218fca2686dd134a1974056810d01e1310e06e88b718861e229dcc1a30239147e28f85210af61772467c88f119d3c8e1fe83ff079e3c8c76d53b795520e5456a47698ed208f2467c12b0f221e3c569865f14aa2afc5668efd0e0a233a095c76702554ebe92d92b2a7531a0c3e283f0a47b22ec45b881524794e46a0588b8a703102416e83eaa6271d2c3dc4e6d91d21cdc327945a96d71a745a1441d8f1e1e440958e6d0eda223c20e845d08b6117c12f932f1f4a4c4c37a8b6a883b08f48b186f50dee4e449d48013270236cc1588df711b60fcc0ae841ca7531bd4378851127520fd437086f10d6a4db69b688ab1fb24c9a9d4c3eb07da0aec0b2867b2747132c04753918dc21bc437a85110d6a0b6c0b2867b099626f4155821307d608fc1fa8d370e961e1c9b6cac5115613ec9b1c69d16294cbe9e18b96a62725a400a90731f2246cc4e089bf00821d2c5e49485142d4b9656194851549463641b8ef386720c5a4b4c96916ed39b6095876d111e39b4733918d11b639543218ef2a31b399c6d992cd231a395422591630cee1bdc1f98013057546369668ef308be4dfc8c652cd8dea227a8c6cdb3057646a41f889bd0cee227c00a4ef387da19dc8b14e6d80ea235437088d922c6231c6d9845f10c220d4a6d8d59002a26f26f2c83510f90f9e22c8457002504ae11e812b07ce46346f29261139a3bcc8b48e6d26ee07149565273a6ee0714829518da2ea0adc93985610ace1f2c1158077108605749bb94de9bcb223c1f3812b1bca45a427585691cda107c9bb81c500264f3a736d16909d615a433a85612626540a6f2c23d02560f9c8c692611de639b496685610ace0adc11587cb24ee01dc42193771bc93bce0b29111172e1a149fd93770ac2159c03b8ef300214b3611e89bd24c315a426587c90b8613aa8c6d27324c24632939d175056e084c2b387cb0626210a930c643222146369308567231a0242930c4eb0ad20104046808f007a00749ed863f102a0abc50b927719d2399c83a43e79346223c1f343e582ca0f945cb4c3d8a0e132a1f3c12b281630f46c183e6a30745645484c898d0219f40ae855d00ed13c66b0867c87cf1db41f384f10f2e04aca0586af0f3605740b180771912460c109823f04a6004c2ac867d0b22171c2798788a307057403b81630562004c2ac867d1cce4c7a644c15d00ee058c8888c8907d60fd48c151ef89e6350a8c1d1ef2306023a8f7d183137e024400e89c10782397494e51838aba4b32644c15d00ee0aec047855d23dd0f9e2788797025608f4118926105b605940b1918307ea0f9c20482e1191209fc01f940b24e6095ca5a8563259b354c33e4c89a8161abc18b927323560e04794803d0762158c6448108a4e722e491e8e1329e1460e16d816302ca0fac14c82a7230646ac794803d0ac647be33e868723d1460e0b2940b116e502c45c81af23062b343ddc7d719321eec8ecc687238b151c33e518394fa27fc58d8b4d003a2b943a58ce1195e12cc8ad84f916d144460b28b9705b60fb43428e67032e43462c586b289e304ac2788c3d8d6a517a38ec29907d513c6095871d09e230560b1879b85b6002a38ed40b1b0513c63b684f08cb7399c87d44f182561e9c3aa823d09e22d4c5a793630e3a1e6c60a800b02ba01dc32d9381047e2e1232dc5df0ab219f49978e6709e6142432d4c15881237dca75479b8f36002c0b2815d13e201dc2ae867d0996399c27985070cb7) (ReplayFast.packedGroup 6 0x28404f904d0905099e88380a51f561d0c7b38bcb0e0a1ad432f8f651172301c40594a10efa4594a4f826707360e541cf8b011237460c56b42678d6a527c7d587431ece2f2c32f93ff1236099c580549f8bde239432d87f7209d196e03b81eb0cb53b6693d844523160fac48ec2af00ed099e0cd87430d6a190448e8ad722b218d46098a9109e6142428381030f0e284c621944d04ce3b6248dcfab0e863d9c5e585151eea120c23f890b19660fec4c4949f1e12222448d80b3000a140c3c382650ec2229430a51e38fea15848bec6a90b354136050809f083e109c2428a5d07ea0fac6f583ed055e059473391b712f921462018851115535e652a87431af23d9e01c80370f0d35e632f87051f563d9445c880b180e1d0ca4380a517961ad43be94a122ca06b4562891d1d6e4ffc0528bcb0e8645f43208ac11ece35e43c34f6789062af41349159023a2a2a7b2c743290e02945e588b5035e295c3c180370b5a1df6a50891e86af04ac1a987a51566224451c8a7513ee3d94441904d06ae2cec99486c50d8e32b445586130c2a2d9416a858323c50d5e826874f0e9a220c32f877d06ae3d9a826c2ed105622e420f8439085e10f457a8b0715c2101c5ba918b0746058c7128d8b29690d5e35a859d180e3ddc2d885ad083e2c943c48641047e09245708635238e304c1c08507008204141ab949c8efb221435a819b22ca06bc36a81ad11722c94405877d0c8224741bb8b0715c20e6c23f863507f6304c284850715ea040c01e82b326053d9e2f78705147229d44fb86b50a2a247c48c890f2972260c47b893f00ba018426f861701922a6c0ed864f25ee2c1c1cd8d4c9ecb28e453a89f70f521454423904d16764ca499586c10d8a1b1c65688ab05aa3d94415808512322d944d6898b0fe2527c2c18f669ecb28e453a89f71ff61e1412392791eca2a6a826c6b50bde41341cd839f160e2a6ca09c64f25ed413632f851513ee29d451c8705282622e44158c070bde1ad482694b90582399c8de8b0711ca196ca1681eb1c4a01dca63c5610b3546f618f91bca09b22e4415880b180e1c1451c8a750d6a197c592891f0c8224748b2904d160e120c57091590c6a2a6c279878704d2310aa5cca3914ea27dca50942f8d4a340c2c188a6a82722d40d78ffb0f0a1e0c12385ad1942247c4c08f531a2613fc44480b319ee50bc30b497b9316527a48ec8e50bde1904a0987370fee399a1a9c12b0f4a24741a9897aa3471a848d154b180c6242c4cf8b650bb6459438a4d2f899a34bc11e497b956a2d1476f897aa94b0b64033497b917622dc4158c3713f628f453c8fab290e3db4a0c8b3d14f228f44fd8c37117622dc4158fab290e3db4584917d164e11066878cf50bf206ac05b862706d20214689897b069e1102a0cccad0d3a37347d19407a49622aa8bec6dd28313db67ba917c86a724740958b451dbe0d4c3d24a1b87361b1c36286c1280e22e441589191316527c7b691ad1435501e1cd86c70d8a22d42178ffb28d6246450d821d059e0b544828277144e01221a9c3531569413612487871c0e0dd21a9c0a51f561ad44fd8a3d14f2521c1a9838b072a0e7c5718a9d209a301ca508ffd164d41364fd8a3d14f2107c45a8ef10f062c9c2d694a086a7521c0528fab0d6a27ec51e8a790a2a211c32f83531612501c60394a1164e506459e86c728d6021410c824312c24132a50c6d516ca5214485541991ca17bc7d594190c821f4c6b08736a8d71b1c7b653ff971e09241a593fea80f3eac4fd8a3d14f222d4a359407290b1a9c87188aa86a7521c0528fab13f628f453c865f1eea51ac031890b180e263c5b294850daa2c9c1a9949f800e090ca4ac5030f0d521e26e87ed0ebd0d4e5718c071eea27ec51e8a7911fa242c6598b651e12459436381ad111211fc59e83fb22b20d4c54e80b302315216124925127ff1e1c1ba8625035a4ffaa35c9fb147a29e445a8783280e41bc26e86a51a05516e2d4910c923b516c48e5461a34e39ec6528ccb195e029486682d10b020604837545b903e33cca29c6b527e912fe2d6861f097e140aa1dc3a3070124760958ab30f4a197c28a891ca86f2394a18c1ed18fd247651c8a7513ee207c76f88b7195e4bc46cb8ffb219a16b465081af13023d4c48c8889131650c448e8d13079a427c48f5431800a02cc281861d19ee50c4a17c6a509bd50ae0d9818503dd50a62f786410e6d507e17b87bea833197c30e94131016501aa09c8e50bde190436e904f281b399c39b5407916e1e0c7fd88b90b5a06bc9ffcf6d123d4ff622283eaa7ef2acc6958ae0a7eb32948ec8ba8a7db04ac44853db81ba04729dcc50700814b2695284a8a4c34a941c151f38bda01da544c39b073a2a228f7c81f15ed2f8e5f18eed969a2cf4776884c8ed70e2c3b58e9aa2d31b8c340412b8256268a822c6a70d4a32ca31bc6dd0c8218da6d2ce5f28713596342818b1d4904ae0958bbf911e2b42484c0f5007904ae447812a8ed7035c1af462f8e9a1e0a274d3f3072a2adc3eb8ab485f32aa457b935b15a904ae095876b0ed20be427485150f2e18bc55f8efd177e1b743b3876d24c224225dfca1913ae29545678ac5221617e421c843b17fa3ffc48a9045224924266b287bb8c7e14bc31c462f959e478475a92c9144229745548ad5102a34ac12491d1222a))) (q (q (ReplayFast.packedGroup 6 0x430458681eb15a22bec2098cdf286547ee55c8afb0e862a045228a03293e2d0436286c7290e3eac8fd549f8d6a2beca4f90c116194ea6133945304ce196c3fb8e250fea1f4ca49815d1cce2b448a893a8a92732b45a052738e1e242c2d0899b24e5196e133865b28a7524c0958b49169e207ca2953ed82ca44445f783f30de60ad4008465b8cb64fb2a7dd1751bd641362b0925a9edb10bc7b64f8f905214043c1465b84ce04ac5a4874315721e947c7865b209a2beca7d8c371f561d0c5a09487150229145018a5f117553ee133812b16922ae43d287431f1e196c5a08fab209a2beca438a81148a280c36286c723f5508e11f8380a3f753245b2901312154136203904d28262dd41f5856129f6058c15a8d8b002941366c584470892414a32dc5ef11ca196c37186df20a620cca11465b8bde0d5c93d88e50cb6527c19f880b106220cc82981e519be34ac5734f8f95722c348fd8f8f1e0a2bea7c7cf8f17fe504c03a85610bd634cc475904ca4e72d942ed81cf0e253e3e2f7835728263e3c36f9272a3f708f435a91fb0ac217ac2cd83570d0e4cb4a75868529f253ee8ba816513e147ee35a8fab047a1d0c8fd8b41265a1a7436286c729d6521ca7c94131b062a045228a03101620ac5b2890b02da01dc3598f2b172e27c28fdc6b51f1e2beca7c86a70d4a0fec21387a9150229145018c07117220ac7d589111216256c5b281a907ba47ec1ed54f997e22bea7c7d15129f22e5c8db867d13e2159c15b8a5b07e2058c7c754f99cce0abc5c191a907e227c433c9174a64b0ab499254eb8ad230f2a72d25b24894c168838a1b014a534a8a5c09f0142120a50ac0111f21246e2d0878286a715842f5859a84cf099c09583530f4a1454423891b13ee29d451c8a1516764ca46e68cad115622dc61b870f05aa20ac2bf94b0942b17bc1ab8a15160e17bc1ab8a3914ea27dc45b8c371176202c415949f0dba2c942fc84410ef6189a50acf0515ea22ec20f924522a22b2a48dc26702560d4c3d28515108e246c4e98a1514a2452c5588dcd220e32b40528c370fde52c28a5c74322962aac2f7835714a228544e988b7101620a4415949f11761b742208aaca297294450a89d3116e20a44158a1b29c9246e133891b28f6452a8c9c9990bb5452e13388b710160d4c8a580732609452e133891b2296464c45b882906a622ec20f87431ece2f2c8838fab28322b24a7594f395e653b676d94e98d4e40428c9c74317963d9c5829183a20e50628a5c91b04ce51eca74504da32621f418187cc92371d0c133812b06a61e942f78357209a0e2c1cd8395073e246c36e86e30dbe452ca768a60923717bc1ab891b230629528a5d14b29db23942f788b71176202c20f876f0d5607ac81c84af0c9e0ce44dd514b944a2c0404585f917fa0bb46878889117606ac8a5491b8e863d9ca6485ef06ae22dc61b88bb1016527c48d8b011a1e17e40d588892297246405b892f01dd41361a9812b0f4a17bc1ab8267209a1b7437186df229653a4a76476f9c4a1dbaa75d27b29d62dd2a77c8330672111c90b84aca9db53243a18f67179622dc61b88bb1016107c2208b01253a239419c9217095a49ec562514b813a028453482750bf2452c45b504d82560d4c3d28267209a53a4a6487431ece2f2c2f78357116e30dc45d880b293e53b42208b00a9db22ec20f85ef06ae25ec2349413158153ae1f5815d123941362f78357209a2952a74cfab29921d0c7b38bcb186e539645d94e3a20e3db2a6dc1d71aba1c5c2bd851aa8d708643ae861b0c2605f466850c9a2361cf21abc7f5047a478a133c35702560d4c3d28515108e099c4e98a1514a251ac55886c50d8e1a748838cad014a1fbc5b2891529a64a9c4858999219151aea6d85ef0e0a29443a186b50cbe34bc8f1946b014a441c3828a51142a274c35a865f0722286c5538f6512f6301ca508aaca9b717bc3828a51142a274c3a186b5108e197c69791e3281a51ae55588e5293e196c40582c11eca22e2a06c0a5220e3dd450d8f651222242c603896116ca0ca49ffc1a30905286e3f78a6a92f717bc3208c13020a4b9ca3587f710ce5032133c26706ae1d0c09583530f4a211c697897b07360e541cf94c91f56536488387431ece2f2c35a85150cbe4a9c7b28a1b180e528459152a78d8a1b1c34e89151f0e22ac4cc81791c83176c38b4a1b95be3ff454c497b943653647d5910729921d0c7b38bcb0d6a145432f897b160a3d9445c8c0727fe202ca50877d15be2c8c0cd8ac91b4a18d429c8e409b4b0e8c2848507254a3692720c3a31c824a9c9528a2f287151ae31a86390a12141c081944d0f1925eea6487431ece2f2c36086c50d8e51ac4bd8918943711c44758a1b29b3028c04f94d794e21a7438b4a1b9f56441ca6487431ece2f2c35a85150cbe534c7b28a1b180e14ac29c94a10c6a2c8aa69c6c50d8e2d9448594d18d46532e20188aa94373eac88394c90e863d9c5e586b50cbe3dd450d890b1eca22e4603880b16ca068c241847f06320fec43e8af31af31f4c3fb88a70d0e49da133c12b0f4a17bc1ab87430d6a0d4c6978d7923c6460c13354c9848e20ac52b5413a2a24912964c5850ebd099e2f791e304cd460e2f7904d07360e7c530941314994136050809d04ea092452c904d14c223941d1927b293e218c41892c8a09b) (ReplayFast.packedGroup 6 0x283e35a8a0f0e0a235447591fd8d3a39aa475cb9700ea103411782eb05560a9c4754a0f941e22428fbc9031336011c89950ef9eca4332735cca51599283e1e580750d6a098c32f840d045e0bac15582a706661a1c5cb88eb8d0219f40b18537119f02442b64333994a229c4558a79147a27ec58c87ed09b6186c063817d06be492c1c5940c84131ad409582090fa6219c43487f71c4a233c1999352919f082471287f710d2219c3e982670f3a1ad419988a71b724d8a199ce670e7a09fe0c28680841304ac1048acb041223ac199828b0d6a04ac13f932b119e1a0433e856100ee055c0ad929f1369233e133812b0f3a0a2c13f932927ae0edc45583f5119e511c2b08fb90cf201dc0ca920d0189233e3ce828b136a08946c5835f0a1a0654735427f847a478c733807704fe233c4da427fa3fa4a7a104c8eb06660a2c35a82670f3a098c104827f21de1a1c93a869d141d43be45588a705aa43ba13fc28b047a1ad48f18e6700ee233c35a91f71379082619988eb0d6a099c104827f275649d6340867d02b649d29d5c79d0efa0a2c35a8263141e1b14363869d04c61e741458a0f202622ac45383f505aa1fb4a328d8b0a1a39ac8fbd1f7253f362c7c0d3ab0025283e58a89f314e228d45078743220e136c0fc829f17661fbc10f90b512925124488477d95da52bc6dc877d115509fe133879d11d60ccc104828b0d6a1a1c13f88ab114e0fd416a87ed0efa2fc41ff8f810d821b1436394470ac23ee433c8077032a03149068a6913d628b4a6a520d81ee197431a4f81962a2c143a184db076e3e045d9428b80364a7a13fc8eb0d0e22ac133879d06660824453877d07fe1fb416a83f50d6a483436286c728ca08946c5850d1cd601cc0c5819506be1a141db827f0516540c1094e6b9b1601dc2b093070f9e39ac4058863056622e4342841f1f9651cc5f093eaa8cb00c44be897729a9483658a89f314e228d450784db196607e478486128efb1fb45768af313be288452e84db260a186c1eec17d2495082611e86b50f3a098c8f18e6700ee46dc3be88cf0d6a399c8db823d23c601dc3ce820907ba483442f88610e6e1cf49e6c1e90cb148366c591b7047a478ca26944324190f7601889bf12fa25dc50b84db0e86441c05286d30ec6146c16994a0841305b473391b70f5252fca4b868123fe050c0c48185212e4f3421390c107f6286c6b587ed07ba0f6c40582fb04120a8ca26895b12fa25dc48853cd9426022c9d5c8332899425e4728bdc8efb05b435a8aed13be297426d8743220e1d8c28d82d31222252410f81f9119e2692199c8eb0d6a04ac133877d212e04ac1998acaa12f2b2c57a833d00e208bc9d591b728a62c1ca8c8d6b212e26d29d5c68719624f5c1db88e517ba544c1af951501b149362b484cb1a7a39a2877c8ab114e1fb456486c50d8e2afc1ff8a5513ae2864a6a477d91d61ad43be826711aa46dc03890ef2a3a1a040b0924d28ca4f32877c33d055a3caca4f880b07ea22aca578b7326920954a34433391aa46dc133833d00ea04ac3ce822f21de1a0433e81610ace49349e685f105520ccc9d550efa1de52bca7f82ad1e56527ca34880b04aa10446e850ef845e32c4a4f808f1af11df63be812b04ce43bc448551d811a546e0b38680a93f088c15682eaa1df1ad48779453845e0cf40388075076e239493d949f2a26528c1af93cd01b143be11786b5236e1c1419e88470cbe546487782ad28a55466340949702c200449269464a1df098c01d8a13006225f44bb803f21de50323bec12b0d0e1df44485517808e148aa8ac1e50e6249349b95513877e07b425855118ad228aaa87c78d01ee18e23bec65f04ce1e7447582c10e0a08bc19e8cb12a1e0bac1548d8b0efa0052a87c22f0e0a0cf403882c10d6a197c65882eb055a0aa46bc91fb0d0a159c008877d83361df4a4fc8e503ca2f723bed4930e863d9c0528bcb114e1fb426d8f850efa3d94603549395da2fc457f51fb82c2362ca104d79934a0234048803b007e2fc414683b7011523ae35a8d79025623ac13391fb159550ce2b09174a3f71ad4a86865b23f64ca499588ab07ea49dca4f82b7056a26d40b2868517de0ecc856c561032a01da475c2670d6a50cca4988eb215a49daa7fc69d141d42b635a950d215a0adc15a94ff0d6615843428165137953fe0ca815d0d0a159c4de83b3a2220ecc00850ada15a53fc35950ad82ba42b2475c2670d6a50cca49950d11d649daa86c5691b16296c15f48eb84ce50cc35a949311d6218c141828b2a12542e0399306aa1301dc8a8930f832a0d7a475c74304ce1e7409586b52866524c47583b7080e527c15b82b5261e158462489bf007600fca83d39b17654c3e343807728263b640b6841f0892362c987549fa6020fac2b0841f1aea1f32475c26728661ad4a499501056a0adca1988eb04ce1e743a18f6717961ad4a4995070ac21644342887d1062527aa83c0772a0654160ae8684aa0704ac2b387c70be24eaaa80d30129ff15843e7549f82ca058c83a897d260a284a980d30100ed524e46a865b236e2e5c15789bd28a73caca348ca9901632a2a19c6b50256099c8fd8890a753296c00951fb8cb640f28f1c5ed23c5196e206833d055e08bc175426784ce514c13393a90256196c42b886b10ce1f4c5a487a51c4a1fd48fd949315f6)) (q (ReplayFast.packedGroup 6 0x33dc26a80cd28cb283c659533f8e8622241a78351290e1a9c65989912a0623bc73d89e48e5b082456986870412312457e897b02562d2c3a1872d115640d61fa8cd50f3a0edc81a4cd59686404c5a58743290e281c54283fd1966261c4538a490f4a2aec28a946b267e13545078243069e3fec61390cf0b5e17e42814a0f9e123354477472d841231244bd812b169623943548e6724f60cfc396879d2a262c7c02884db141e39f2396c97b1cce0cfc354927b11ca1a1c1048c4915fa04ac5a587430f4a17bca3281ed03ca1cb40278d2f0a7a13cc7388783074636944058b2d26e633dc0639234a8cb1cfc66f864115d23d2c66354338fea50ca624c20915a625ec20383cb041211c40958b4b0e86281c5428c4929da3a0c5a894870ec2329466582d10d4e4402624c20912f6101c0959465168623546245035a06a2c7a624c2090d0e04ac5a58ca516a21d0ca43897b08e2542c3ce8b1f1b721fbc624909eaa1725ec095820916962aec7d58687194a2d443a1948708e2312445554e18472083ca804c498796281c542910102da3894a86816d00ee162ca198c48a8cb1a1ca3294e0aa071354305888924fb0d4487fc34f11dd4346659890b122a266c0e78e4085570aac114927c92f708240958b4b21a225ec1fa8ccb16a2446c87f87d305d222c481e8b6aa1ff0fd46658b51236e2e5c4e690ff253d312662489cca1a343444bdc12b04122d2c5878afd21821fbc3f68e8307f6332c5f88743140e2a1432f8f750d3a32cc4868b431266251c4bd87a5163e098c5d9821f00060d3c0fe83d907be10940a8497b93222c3c3a18a49140e197c3ce8abb143e2ba44bd8b2d1e9633d45e08351069e155447784d509fe130a868c12b04124344a76812b0412538474188a903022c3c20094e107962d2c3a18a07150a197c3528cb312a62644a858b5116961d0c55d92f12a05542e7418b4b0f3a0a7c58f55038d4a2d447418b4b0e8639f426a860b177a1d840ff82a10f721ef44108550a9db2e5c8db89cd056e37ac1f881bd02ba389494f50d1961e1a1ca708bf115fa43442cc87f71c4a062c56993010f8a1a12868d4652a1a434494f94ed139a159c62454f3855e0fc2868c16307da0fc40e082b7139a0314342819521a153b694f92ad139a0ad48d454658d56399c7129465055e20c441992ad02c60fc2a70ce83114d5196157950d1e5646a44e65447a3720574a0cc30d07d9503619c8833242d4fae6d28634941f399c1a086ab1c4a527c507909712aa4e34a8a803ea75712b439081ed009e34bc29e5353802a41d2757ce2510663aba961d25b088e12b2877c01701b125561db822f051917464aa896505ef0bdc65d43af83ae033a133c3ab1aee397c04c420984ce1e7410485d102560ebc9a590ef186e47f427d8dcf01ba407c5e58f11195e309c45d84f5173a08fc20f8ae3070e0e948f5527582f633228feccf3164d43be6798b188efb1fbc3b082d111510ebea70877d1dbe22dc45d8c371016207c415841f14f228f44fd8b19075e0a7c56694bf0fa61fbca718b090682279c2c393728efb1a1c45b88bb186e207c415841f14f228f44fd8b191b721fbca718e6b075e2c243be8e66a007400c55f4f118146027453484fb0a41174609585d1112128a62d785a51b39245e26c88831a4d196e042817b2585174632d82090256099c48b879d13ee29d451c8b1715ea22ec782841f284e283c59d85d12831283e1ab89e6922f196c1048743122e30dc5078bcb014a3d9ca3d8a2894bf01a452f4a299176441c3a1829f0fde538ca0c94f2941f245c32d820904ce1e741ab8a2900ee05b461b88b7117620ac20f89e70e86136c5d98025220e0a7c7c28f670fde3b6c5074a29858230dc45b88bb1056107c3be8a0f1e0a289453089e3220e53b2507c9df14422974a718aea8efb0cf43be49178e86196c10482670f3a2bb448b83571e0a22ec57f841f13cf0d041db88e524f612a21abc5ed06ad245e5328a2913ce4d8c58a8bf1290e50623bec3b708222394254465b8412099c1ee88b71176202c20f950b28250f763fb865a86671b14363901314be245a162c0d906bd0826104812b1dbe099c3ce865f058a27dc53a8a391dba2c5c5a28ce1195e315c86682fd0b5a13dc0d78ca1123e25544b2869d195a22ac3f087df1e461544a0f42c5841204ac76f82670f3a0b143e99274858b04ac10482670f3a197c50783331dbe0f7476f9487058a1df478886c50d8e404c8f38cad17da29e451e87ef29a90b1676f82630e0a43bc8d38ccb194a0b4416250ef8e0a3b7c58c8bb3053e08541699352866708240958edf04ce1e74131884706652d7e7dc863486670ccc1eed0ef15990ccea4383cb06663c448f3869d195a2fb453c8a3d163222ac98284db07ba2d7a788cb3d13e629c4a3043338e0a0f2c32f83330d4e3c44877c7d91fd20a7c53294609e23521c35a8e67172e29e44fd8b1917660a7c169890d128e087c0fc8c8913810cce65288ab16320fd45d982150665283e423833d141e0b0432f93ab1e2247f459e8a7121dd3c46160822f26a61a7478853ab91221c14160865f045e4d4e76f82631e220b1616292759fd20a7c532946116310b1635394870fb2229453c89fb16322bdc659890d1eca02945d98953128e0b1410f834f07b13c466528cb1281e2c641db84db1e21) (ReplayFast.packedGroup 6 0x20541628b3b03de1e843d188b711721ad4363841f18922d1c40a88b7167628e453a89f711ce4ca465688ab0fd61fa41fa8333294e346457a4c499676437c40a8a3914ea27dc23886491e024ca45708cad115647446f78b730fd2492c0be8f6316c9110609582090f42145416284410a2e312268ccde707d9312653e89ff14822cfc99d8b290e86441c6e6877d1f1e0294a584441825608243d187a103de0b142208c01167e11c452089ff14fa460a220c5150882145c53e89ff14822cfc54f87430d8a1b1c883877d014a24544cc8cb30bb61a8c863444188e201342204b8d8a2e2cfa220c7430c921ad428a84411a5e30ac8c28d1888832cfc0528743148227fc53e810d220e1df495342c5841204ac2208b47102a22dc220812b1596110409582090f461e840f78eaf164a2d1c40a8b8d168e20545928a9b1172107c36a86d30d6a3d941628af520663ffca5c42c5876e101c8c58c4922220b127b2c5f9102a22e420f8a7513ee2b84a3a80e71bde474420383ed22de344c0a1834d019202f25c6c3b703da193c0268141027e17e406380dd0c2e45bc26684f3117214f45c6841f0bd209f493d84a69d5f2d1c40a88b715960edc32086dd168e205423888b9083e3d9475794750c6a397c28485071aee4862757c3b70dba101c62483ed22223abc1af4f65917206bc20f83b70c82187451c8a750e0a197c0f6804d22b204fc570947501f6474420383ed123e3d942ce91b29ecb0cd40f6804d0282129c223939884a7094c95e4b8d8c9e0edc0f6804d028214f406b85c90bd2214c03b831912a911060f7820902561e843d18b8d0e8611c469780a5116e517c45d8c371016107c220903529d60eac7b294708883145c52089ff14fa1d0c220872ca06b202c36e864129d63d94a3886351cbe35dc0204f659d124fb49ce4b8d8412145c4ff8a7d0e861c140f7812b270e1e843d1865f28c2441c5a68d2f014a3d945c688909ecb1d0c45c877d1ec92e3628b8a4113fe29f43a1880b105222d45c6872d0efa52825c6c6b5148229f4382865f0c3a1904a75891f033606b48b28b8d206a2a7c1cb93eb15c940d632083b703da01349408c8102822b9407b80bf044a40d457c936924222fbc11f949ca06b2eb42b394ce971b06b44ff8a7d0a2a098c5c68a9f188604643be804b019a3fd25c6c641076e07b402692811902050457280bf1dca0dd41128af9047e14de15b821283df07bc104812b0a6e27dc53a8a39168e2cec5839329102a229c5ac88b9116e1fa421794d28a6f145c53e89ff14822c2c59f9305186e2e320f7c209025607bc35a86dd206a2d1c5838b25102a14da81ac7430e5a3d9c7c78b8d97961d0c45b88bb1e6220544158a7d0efa538a0f7c1ef02562b2c0f78209171907be10488e902561e840f79035168e2c1c57a881517e214dc3438e6d164940d60f7820911d204ac3d0874317963d9c28b9107014a29f457c8b0b204201a46b58bf110521a1ca50872d1cdb190439b852b0c690cbe5478bf1152107be10488e902561e843d1832f168e2c1c40a8537164a190462486351f8e14ac28387bb0e6e1cfc0da86ab03de533ca8745378bf22ff45ac88b7117210bca5c432f841223a409587a10f46312481a872d226e2e5c33e868102ba058c73685e90bc601dc919880111d615b41978536a46746dca3790a4a26f1a1c3548e6719ee4544063835f074a4f148a89413055e0fc40b18679226e28da81ac7430c8225ec31a84f30a561e0c39b940b0d0e399ca0988a70fa64fea757c15d01b1312611782251cce32245cb939c92f71aa42f487368e5b145c5944209825608245a5874312f61e7458f8c4916861cb434e84db176622ac30d821507ea031c9798ad28e5b08244bd879d163e04ac5a587431892136439686b5161e2d0c5038a850d3a3ec426d8d17212624349a0861b124a33562ff80ce989308244bd879d163e1cb435a86dd276925ee104872d02561e9455d897b15fa31247578b4315fa1a7466a88aa9d5f2d2c36e86df0dc617bc9569035165a29245038a850cbe3d2c3a188891f56521c28d8351267e135445783ff02293126104897b15fa04ac3d285150e5a2d2c4238b0f07f622ac45487ef18921b745968afd1492281c542865f1e964cfa4bdc209157625ec7578b430e5a1ad4095820916961d0c5ab869d1a5e32943888b5115a6101c717923302ba0594712924d253e2732919c4071c5e11c435a92b307da2ba420f8447072a092495683750dde067c9198b2c9d5f25ec104812b0f4a1cb436f86e311ca17bc95683391d5e2b4a81ac3390fa63a0c41993729d5f1b7c37192ad088e2d2c3a18407249e4eac1d184f31ce125ee09587a50a2a082455d872d1696211c5878fab12f631265a186b50e86281c54294870d3a3ec4387890b1336176c2d2891a92f72c3c36f86e3255a1b745968abb0d6a3d2c687862709fe31241ab8ad322a225ea624cb4b0e86521c5248a07150a3a0c7ba8889016e04524bdc357056a0fc4980867b02ba3aba396c20918922bf44bd812b16961d0c3968b430d3a22ac81a8ad28e5b0824569820902562d2c32f897b18922bf439694110e862d2c3ce8b1f09b60a7c73e87d306ae514c93d807703d6425aa08c8e516961d0c5248a07150a1e9455d90fb0bde07b439b8aa30c822cb47a58889290e3eac1a7933f2822)))) (q (q (q (ReplayFast.packedGroup 6 0x114194486b8f76288a434c1eb0e791c2622e8e89011d195600880151425152e1a986f50be10f1e039807527790d6e35a8d2286a720bc46342e58ad20b9211ec70f1591002e0058890831b004433b4067802226f2005c12b105e002c433886b1c4a1fdc3fa876f047a0d4c20980670f3a0edc5ee84a9031a114c1af8225118e4b3435a8287802200541ad4067850e20bc1a983c70e1208e403387d10ace004c287c45323190f1e209835316fe2324966876b083e114c0088f9124423c0c83942878896504a11ec12b0a9620bc00588670ede1fd43fb8e2510d21f4c11e879d0caa0f1c6a288a907ea0a1c00d82250a1e500c46488c70dee0224a4e42879c6e1dbc8fd88c9118e486c35a86f71a1e037414381f5033219ec3e8428787760a1c09e4e3781aa50fc2b486769ac74d8ca494d458fee219c41788c9118e4b3437b86750fa20acc90d4287850e0d7a1e3c79d105e0574a099301226a0adc22f876f118e4b3435a93d300220d6e94e8d23137d08f6095854b105e002c433876f0fea1fdc71288690fa61e9428a823d1ac20f1c00d84ef11520fd41ad804f0cae358a1adc0d706b60d7c1c583a7114e2324a57841f21824a9a1adc21500ce1f441ad88c70d6a19ec0cc81c91a8a35e638888be9a8b2ec499443c78ede0f1c02786571a8a13bc6b1c53d16f2144a1e3c3c71a8b15a43e8921b11911dbe37888c6878f035c33b815b018a1a0406e80f70d6a48ca11ec7f50fee3894417840f02ba504c9809135056e38dc22f88470d0e231c96686b50de24f4c0458011253a41d438789b5134e351467b857b0bf21d0c926400b8a9604ac417800b078e236c1a9929f047a1e741a0887d0ede01cc5bc85f08edf323c6b1435388aa1bdc466423d8256152c1e3823d00161e941a9927b0ede35e40278c8f00e20a2c4178fd10f9535e603883b901ae079c794476f878e08f400587a506a604ac46d854b105e1dbc03b85c90bca14ac7958a2f11b64a1446488c708a61ad4008907529fe1c3a1e3c00b0a9604ac41783c71af201cc038828b0f96483433b80d528fa19dc34080c50d6a1bc406e92339a1e47ea7e8d21b1fa1483694f86f728861a028fdd32716022fc457751dd910e28fa7e8c12b22c623246f48e8710e23f426bcc3c70016152c09591dd1ac74ef44178f2b045e0cf46c587c928ce15a46b194ff1af14776095882f047a002c3d2835300ee3cac1e3854b1b161f24a3385690cee358e8fd80110dee1a02509c9a517e2284a50bc5f9205a4ca434e94af14e24cfa33bc9a5142653fc5f843c78016152c095882f078e01cc0b68071081e0574a099301226a308420f845f0f920adc99785670ad200c44bb897d142626d401e8041142253fc3a18bc90722285c6a285f909ba13548498bc1121a352c6b143c7825620bc9de82af2605002e2a5812b105e002c46a88db078e1f2c3e48675119a19dc90d4f2991b62f741af84ab047219de22a929e878f112c466867716e9002e2a588d50d0e04ac417800b0f4a0f1c32e8f2905160cbc9198195032e362c3e587c90a1a19d4a0091dd044a0d7c1c59163083e4834681949309b64f5a906cb2315de3ea458051dda436458a794c8d5246601cc0c58197248a4c0489a8c2108be0adc6c593e9078200544dd801120e64a740738a05137d0f1e46a83bb078e0a2c9198195032e06441af8225050e050409b86550c6303dc01e43c7877623549198073031606540cb8191248a542489a845f050e050409b8d8b27d21954318920d1e51002e2a588d5025620bc3ce800b252a47740ca81971b161f2c3e480670cea0d7c1e3916326de486a94ac79d11aa04aca7091dd00e6062c0cb950918420f1a8eec8d5277a04aa7e8c6570a79002e3ce854b11aa1a1c095882f00161f2c3e493bd00ce19d40b68195032e0d7c8b1838b074e107c9bb921b23ba07e43dd8fd1290633dc953914b27ae1d0c5e58f67290e135494a52a795ae2bac7818aaaa52b424c5f8890d15522b5447b80b3171d40d65f88af2801704ac2a5800b246601cc0c58195032e40d4a23924527d2362ca8683b3136948ce46a93bc80171e742a588d529c21a1c095882f14b6362c3e587c9277a0adc33a85690cf205b40ca819700164a2c91983b3083e117c3b590731a8a00c44bb897d134e2e3c7d584dd09aa4892926ced117963eac5e08feca4671bc4324878d01ee1eea2a5c12b105e152a8e2c81914ae0bc44274ff3903221247f98b64a26f0abc89b8b83139946e61c8842b1ac5460e36e8e3ea26f0abc8d450c7861608441305035856e46e27b2c16501213d8e44386149c6f057471b91b89ba337445758c6315a93abe8e28cc28abb15642ae85129cdb193c1dd80d703d238f2162cf01149e3bc437786f30111082631584ff16d20dca0f7c6871a9104ae0f782c5168604ac5a5820922062d52624c0c725290b160f7812b169608245aa8c0528121f8c3a18a49140e2a1462481ef058a04ac5a5820916aa30143a187e3140e2a143d18263161e3d2ca438d1991523dd44448401121a07fc4a3821e858b04ac10481ef16962d54602874328121f8c5248a07150a0b14624c4710883521c199c8a9114e0b4435391012a0632ca162c12b04121e8436e81ef16962d543f188e91ac239b20f7c20902560b142208b47102a07bc99588b683df04ac2208209168e) (ReplayFast.packedGroup 6 0x2de244ac12b0016188c22e845f20a62d2443388d91682362c8f38b4e855710341554623801604ac31188db112a04ac31188db0016059e22a845302cd35167128d8a8c47002c57d812b161a351437088d922c60fec20f862315ce0d2479f4d45801633e65a08afb20362c3244ad1631b561dbe41b88c88c47118c2308167a59a414a054c3fb21820f643e98fb4801704ac0058edf0152236c3b78623164a2d142fc8167177a1b846418ae11ff20d243ce8af50896357a311c12b0152188c37088950896458a44ac12b0152236c31186e119061dbc0058edf112a236c3708ca50d0e19f42a38cf9175122565938af70c8e2b8a311c0a90256188c22588db0ede002c76f865f112a458c35a947b221d225646d8edf108e29e44fd8b27167a3704a5b8d45290e17e430a84db0f3a2f0455a8fab112a1ad4388919d0e1d225664188cd0e322b8a311c12b0152236c3b7800b1dbe197c311918d0fb2469c6528ccb1fd20b4450b462394f228f44fd8b27167a3704a5b8af7290e17e445384d52026433c3f7834f28c9059e5928a7513ee236c59d889515ea112c0b38b170f3a2acc6af86b50dea1bdc311928315c1188e97883950492188a6afcc83119a202c9fb416794ea27dc46d8c5709f6202c4108787119a2dfc35a816715c1225646d8895162e1e745598d5f0dea1bdc5658a3b15c23c7e1d18451296a20dc5bf4a3b872a09241a48a3a9abf2acc6418ae127ee0e54124880b1d62107c466489594ea27dc62b84fb101620843c3889516fe2b8244ac3491112180c3028b9d16d21b0c6e74719901634aa13fc8372121059e6e784f5173902a60058edf0256059c054876f112a1b8491987191abe27dc53a8a39160e2c945708cf51eea3fe43ce827f15661a1c7338249114e0b043c387df09fe48926afc719025622540548d5f0f4a481c13f4d5f8e3204ac0b380a90ede0f2c0058edf04c61e746528d1919961f648d38e7b1fd2326a68ccf1114c9326e2c082d1030244043058d188e3304ac0b388950dc248cc054876f00163b7c42388b3168a29e451e89fb16122c9c57185f9290e2f0438c8b190f3a09fc55a86871f563c7c26a8f75244a33d238cc5f909f635a426d829f0f0e0bfc41694490fde1c6244ac12b02ce02a43b7800b1dbe326c3ce8d5f112a1ad437a86f728f64a0c90689f714722acc5928ae127ee505c97885f91a1e20847b48bbd01da352c48c520d8d6a51ec37b86f50cbe3294887868708ba4f4c9bf932f29fd22566af8c9b0f3a1454095816700163b7c4239233112a27dc53a8a3915662c1c59d93f725e21a7441088ab114e3dd416a920c912b04ac9198894a31b479c5914d5f99361e7428a812b01521dbc00588471abe1ad48c64d5f99361e7428a812b01521dbc0b3800b108e48cc6af4c9b825602a43b7816700163b7c64d906d0d6a48cc7fc4c9b801604ac054876f19363512311c7870c462ef4314928586960d34942528388b64a0c91f528581da344a926c013002a26d2919c45b22c535165a28b3d16322c9c69b84fb09b636743838f1e8edf1bc43b78d448153059c0058edf108e04ac32f88d901521ad437888c328f6292c28a879d231a443c4fb8a3915662c1c59d9417164a4ca497885f91eea1c3c45588a7178215ec16a90d0a21f329473d8ccb0fb2469c013858107ea060416883eb19660a644c887b9221e1ef28c6cedf168a2c2459e8ab5164e3704a4385f9249a33da525cd37193641b2475d3631a464c9a054c12b10be23640b3800b1dbe211c94588eb0a2a1e744488a4b1abe46344fb8a7514722acc5838b3b164a4ca49fb8ae107364bc412485f91156229c7bc80a91eea48363ef90d0a31b1e74095885f2516236444ace7b194a009c2c09349112a32943438ccb234e0b440c083f50fb20f2c9fa867d0a8e1ef414c81fd05f60a841f5895b083e2444735d14b14c1357e76f8b4514f227ec5848b3d156a2b8c5938dc10722521c2fc8cf71f56092492687870c4a0dd47ba842920dd292e9458b9b1bd21eec22e91b30a1248c400b8b9711aa0f92475c12b02ce217c945886710e623640058edf0f4a292c44888eb1abe39ac7fc8c9b994a326c9b14ff9962e2c9457084fb0bf22814755c78706d62222735cdc11d55357e5cd8de90d0219f422e83e9078215649804a4b8256217c46c816700163b7c34388d51cd63aac5258ca513ee29d451c8b17160e2ceca0b8b251ff222ac7ba84d718aa1b0c35f88a705aa357a525cde92516107c65289f714ea28e458b8b0715c222ac7ba839122b6229c16a87df1966292c444861306964aa2755cb4514f228f44fd8b091632424ca438f7509b622ac659890d296e184c30d83f51e1224945cd85ff03f2033c945922707ca0f144e0810d15063aaa735ce6b15951dbe3b787bb259a458c41b93f8a1f72bbc5769359194d3516378876f259a458c41b8e370781059e6a2800b025646340b3827f10c31a1ca07427f8bde1b8487d933d0c9e09fc0fb416782564634370800b281e1a1c340812b001635148c6920d281e1a1c37092cd118e458c4308837037a4cf439e8011279a059a906c6e1181e1dbc71b9405259a20dc32083c0a31b002c5114fd1906e3ca623088c89e072c1c8608af49c6f1bc40e081bd10d61a126a2c00b02562364511d40f295e4ca46e087d92182479c58249bd9886)) (q (ReplayFast.packedGroup 6 0x20e4724486b9cce47fc33e406783e2223c033800b263d17de2e1922e84fb030c67786850b161a02033d16303e21da4005812b107220ec13e87970eda223c8c286770bee144c435883b1072202c562806711c2097c67186870cfa1a043e38161146d338e75a8bf323c22b3c56488ab114e3f8c16a87e90782404c5528abd143224347fd908f19e90f065f98a2115522b547fd8cf521c60f02470c4631cb64a5a435c65724c919dea7587bb236606ec0808105007a1a1412f87c7042517de8db848d91aa3592033d22123660054009929d002241d4033867712ee53fc7c8897d006200748098c31114e3f9c7fd90730fd20d241ca8d2b0783423c486427d83e21da48b1812b107220ec00587a707821444517888f0ece17dc405806711c22b1413e868726c619f434094c709f61f1c0ab81610f1201dc046823f28d109f65628d191156229c5678ac907ea0b543f48ed304fa35bc0138abf07fe2b0c55e890d1bb6133c6f7908c84fb1154053827d09190f0667183c111aa19f434081bb10d5238647691ed11c2232a671c12b078238dc6b2850d19c653126b2c569236e35941455163825607c4896c88f2123190c46842f985f22be44068af69e3f223c8f440678026019a740c74b1d012f3e52e91009457159c5154333a51a23420f8c12b00161e840f887a31e3e42443118263179e0ccc465831521f71154853d221002a004c94e801120e626d4617c349185d2f3e64188cb062a4afc2318bcea12320e42df84f19cc613c2311c62311953c7e0f888c7025528de109808c91d7159c51b4623862a38dc3dd8ba7245e46ca143c349243d07c6095828711ba002c0f88622850b1f8c86041f182560a1c46e81f100161e843d188eb11820a12757d4b501f246aa142c83b10161c1413188b30cbe3abc199828513ee29d45a38af5164a2c1c9eb8fff0bf23dd4352868700c646dc4d48bcf033646ac06e8d2f9a1e0ab642d86d8850b20ec405874314ae34bc3c1823f09e628bc5e7838123564aec142803d04261f1c1568e6729553abe9ab864129d61eeca008bcf020a13cc6b1cc2908810cce199844193ee29d45a38af5160e05d457043338e862f2c2208f67066523ae095828711ba07c400587a304c623444758d629b1b06dc0e0813e9ac723446b189f714ea2d1c57a8b0727ae05d43438ae1236e4b2c2308bce9ac71d0c5e584411ece1a1c8db8d8d179e1184199cd63112a1f8c602851b2182160453083329ac7358c2204d8d8882238634388e09ac71d0c57c8a5d23a630144548c9b0a352f3e910808b1abe4302475c00b0f4204ac3208e370f7650048d9852b08c223ac34389a788824f5a475c6810e723f2c0f48a828883229c45591d30fc60fec5854287801611040f882871016398c453868721b64ca47578dc08883002c3d081f1025623ac41d88c1101623b423887a3134e46dc6b188611b1a2f3c86d93291fc61d0c5e587e3180a3d9c220851a979f14545e788aa9b1b1a040dd87ba9ac700440098d5f29fe229a4d3c6871016145445589a710c22f3e1ff83fd114e2f3c6b18a75168e505c3f4890d1306137c25d84b50f05358e3a187e314ae363444a4d5f8022004c85389b4934f1a1c45583f51076202c3dd935729d646cc08081bb011a1a142b087c70d66065445389a71596285e1db822506bd269e3f18a57159e08fc9b248eb801607c41434895a6be331c572486195ea2be48818af290af158498442878f4604ac14388d08447023420a8223042609f4a4f47fd8676129a246c3ab094e06d41c1428791da114c22a8491091a00540088087002626d401d801d0e864e6c97541f18256002c14388dd03e2188e7318edf10c219f42a3841d915236ec3db880d15f243045854287801607c47318edf0cbe0a1c9aa8027114e22a4a57932707fa285a1e1c80d27e90a1e00581f11cc61e8409587bb0a1248b431a85bf0c9223449468a83078507c6005812b1072159c0f88a37047b166433e41f18ace04ac41c87c8801704ac005878f03e22c7431186b50de24e820f8c00b0f1e04ac0f8823d0d6a1bd437b86f10dc2215c20e87fd10060574143845d07da0fd48a8936c850f004c14348578f1e1fcc6af93a9050d08f600581f1025648cc3c78791047a225420e8857118d2256433841c847b20bc3f9912d2a1a1f2c6c582b7047a0f1c94e801120e625f401889bf134e25dc2a5c4fb04920e542fc916f194e06b46698789110a1d3c8478e230b6224621e3c45f2222023211ecb9b078107c609586230dc2002c3c786f10dee1bd435a879122c60f1c69b90fb1a32358c11e8f1f11d6152c176889503e2348c9b141f1867222ac45383f50fa612b425494fd077217c403981f0912b2c8c4f58a2d264e2c4456d88951156229c21a92d08a97152c94e48eb883e114c44a854b802241cc8488f90847b23ac11e43c7905e1fcc1e3854b0f965134a20904f29fa0ae211ec8a7047a3e943e985c929f9458e09586230dc2002c3c786f10d6a236c6b1cd631a4647ea311c12b0c46458a8cec6810e7a06cc0c29420a1231d2c51d4ff9835a34fa7dac58b0d0922567cd8aad072a2b6a311c12b0016223c2b9400b801604ac31188951b56357c5a7845d16921d0c540865f221d357e52d8e2502ba44d244ac12b22c6002c095862308ba117c8298895259925462b38d4512a2) (ReplayFast.packedGroup 6 0x505aa2ec85700ed2e7e404909b173d42a6039807110090f168a8807702ba0f124e6d0a91399367e04391b31b3e41caa2dc2db057518be27f862ea8a71f4c3eb8b3d0e122384a109352a89710a468954438dee510622f88caa8730c74427542188be505a90fd21f282e41d4384c70902ca44d2a0bc16329be0f1a90fc45d26fe117c00a921e878f024c37b940d078d504622e845f011550362b482be8e1320ec15a87090ad21f42a00c6f522ce159c41c8b770d0a235484d83e90f994fee46a909aa7f313cc29d53ed917622dc20f880b1d114fae6798b3ca7d3159ca828d44a7cb2d0c7418caca7a715a415b808ca79b12c418384aa8e5b1cb4592508181da42021abc33910664bc4258927b06ae38426d5ce2526e533e6a2b8b068edf0a243b78b5715f62b44996888f16922cac2fc8f77168229145408a0311763b0452f476f99f20a24568888f0edd359607588ef202d25664658d65118d1dbe5a493cd02cf236c0b392cd1b5625643b753cd9682440c5a9416791b6059c4654cf9851233e29e0c29705260c1413053bd9536343457053b5973a2e1298bd0c1262d4eb666187db0aa141c62299070a5a3203496849bf8022005400989bea7571fcc9bb45938b2617d29d4cbf116014e963018888a7430cec1188e8ea71b193c0f1873aa6f3139c03b4e438c9e17bc7214fed80463fb2892cfff224949fe45993789d5f4a44757513d813e44f28c5c5fb24fd103e207918aa6230dc407680eb2621498e8d692629f473b447d14fed9da23fb285cced1217105167a98144822b3fa408a5029814640a21d9c1650765417e050905e9d5f0eec75752e5910a4b9272bcfe91cad3b4e1d18ed2979f277c5e7432b81420caa85ac0252169493e223924ea42f024ca2e50a5802a429289ec02122791c9e3939216a477092491d4065856e01929aac74f26a9357e00a8d5ea5e31c9ca0649518dea25423b5c76b1d6948660489218a5df1d2c9785281874e4a02916c6f124590b161d382c48e1320ec38447338dda1cca4aac33b12a94abe9c691b698e719246394e8587963a122bac57528b5480637392eea21b025c90050eb8aea4432462c8c5255d06ce0d990eaa1e70ba4879539b921632cc5b2935511dd3a3e1df8e8ea6db3fc426f5369813e028424253658d864d5e0e78710a6ab20641258784a68720643868784a683205c5b2533f8986189c35f85548ef71dec67a533d985a2c1a990c6c11e094c26411824f17e94c163f98d8aa5e73b7c44449d589e62752968c7d519c94b26499815099b3181466c52bd8d3a222467b90170e9a1d3c95dc0c911dd4aa62ec8852a54f08541af4a87a8ee2a1c3e7529589e6172429d528d88420e3c1a48b90a50734ac5544fa986922b5c7d48a8ca4cb004400a91db0f4e01cc2c5951a971b2cec5c68b4281b303040c380d8a49b16642c88880a4672b2c3ea8acca45f3b6c45c522b912a2be290fc0111369483699493d6a40f2b3c5698517159546761888260a2c72d1c40a8b4aa13716644045091a8ea2d2a847c013273d17ce2d985870be5423626d8b1e9bbf0c8c6ef507580224932835c88d15a53e464468abe9da74a94a1c4ea19d4218e2033c28900cd3a8631a8fb902c13926570834915e938de58c881f163d376e76e8b4a9adf1aa42ac867c9acb20e44ac4cef86921d0c2fc875f09ba13543c187851bde14041278b9d028a2d9251bc8c7146e232a671c5ed24f528de2fb9066878752fc67181618cfa48ac342406780ce2efc033800b07863594095806719de20e441d90531692002c3d18b530fc628dc8db86810cfa05840ab85610f8227c403b833b1bc6527a51bc0671692002c51b4d6580ce2c345a4800b15f60a145a94cef80ce002c67783c396922d4c1e18b4e99df019c5a4800b16a61f8c57d812b11a233bc5bc8681037a43048298453161933be5a48a3783de2d4a4acc45308aa414a3d3c5bf0ad91db6584839115c51da667a8b008ecf02549d6467788c22342311c5011a850be623e847f05de06744ac42238b024b220f8c7431595019e0f8806700161d9c3d382230256223c17c867710164b7431191e911321a1c33e86810b7e050c83388411c2e1db41c487691f964e940c2864f0e72172451b87d7159d28de5a68ab51dde2c22435c3a70211188e40588dd0782188c9e093428edb22649ec91e127e63a841ed47698c821eec8ac940102060f242838fbd008119de46388dd0ced0be617c8af915522bdc1e0880d0fae342c57547678256002c033822303e21e5c447909126422afc2fb906720d619de9ec8573959a384c56744158fae3a021e0c8dd19050d1e32281068447019c0f88769001604ac11187a70ae61d9c3b6888f22c620ec33b883b10163e9443582c10e660d1c75b841505d61f1c9f2867d19de1a14343938d03760e248f083c129051cce46e90ae87832b3c7f188a70fd222ac75a93d9078115ce41c85671456399c33e42238256458c41d81f10ece238444787970016019c3b48fa510d601d42f98a370a2228bc67787c70ae61a048ce816111ba088a2b9d163025607c43b380670f2e223c470883b1f4a21ac3b48a370a2228bc677880b0d0e15cc46588dd0e6619e40e380dd292622ac6ed93d915dd33be342944b28c528de71b8c0f146e3ee4342867d0376338e3958c12946f18fc719909a91c3))) (q (q (ReplayFast.packedGroup 6 0x1ad4087883711b60ce40058b7f10f221fc3e985c924e62cf46e0870ea50b12a4257925b24f60ba40c7841aa4e717e45f98d0f1fb251ec77a8adf250a2ef277ac8a90e2a0fd477a410f8012114c23882ed0d6a043c5208b3f169a436c3a585f91b9a33dc5e092599a1e41b4388410f88e2496451e8b3d1b8233dc6878fd90e22043c280819f25a949666878fd928f6131e5f9918f28fd0026378800923f61bc400486b5206e343ca3d941509fe14045f980390bf20bb43a58889016e131c34e91730e2222acab48a4b1b9a33dc836c19f021e33b2525c69d1f624d9448a84011965131e5828af3117e4c5c1a78f750d4a131a288cb4f16822b4444791e71691002622e86f10cbe00245348b270e962b14447910f1649002600485110a2a211c35a865f1496223c22e85f91dbe0bb45f98fd9205a51ec280906d167a2c245a28dc11f62521c8499272a0db51ec8878b0716764ca47ba917311564d94ab4840129d9292e35a8009108e17e4288851505da3f64687902d28f62b2434e91730e1e1c44ab485a10bb6067c5bd45118a221bc435a888f14951446288867ba99a47b2288c6f1158a1ad4378958108ba1bc437a85110d3a45cc45584cd0cf60fd4a2350379fb247ea004c2892b0a223c00449dda64e3262491cd0d01da03ac5b289231302033c30b956909bd1f9627f880d0bf240b45f9888906a20d3c4778d13124225fc07280cf26da185a004c6f10d6a51ec00489eb16462c9c594925916022c9499192d11f62350c81b87e50faa13542e7884f0a060c8c95a40098d6a1bc4a3d8edf2b0a0bb437a89dd0bf22fcc7ec8d0f205a13cc06e8009169a2cf45848b451f622f047608d3715c611841c19291074e1e8c32b804f292534de27f80ed01d64e6c68987e704361d82004c009167e2ee68f38b4680131ad468780dd1fb22fcc2fc947b1dbe00245e084ff170a2e7411f956d15c1002637886b52b0a343c06e8fd909e62fcc2fc82ed13ba51ec76f865f0fb61f5466284cd09aa41b4004846107064b041d387a30cae013c2a04009a05a34dc4448351069e00244cb8bb91d0134de69b8ad4a0db3b7c32f845d221d34de5e093b493bb51ec76f947d270641b469b8bcb0bf23f646878fb10fb62f0499c84ff0faa20345c28d0b109e26345ce832313b956163788ac50d6a2fcc7ec8d0f28f603745668fa70c5e2fd4280823f173a55b455e547f81ba51fc28084ff047e2e741c48adea9e30c64a784b7d8bf2331426a87db1cca2f049d6903716fa1762ac1c4d50305560658a8d23164555fe08e8a4caafb179443d5149a2921a12abdc45f11a15206230948093d30ec402694c6866f0cdc4f4557988965392abbc7e3156d55d604a856723b55546aa888d0aae72d7456852c188c24b024e2c9c5151545262dd84c923bd39461df8e508f2b11743ca4c8999124522ab8c2d7094d55be0e68fe0aadb11841c4556b89923a1aab4c5810af61c3aab3c7a32a3f013c29f5447a88e547aab2c80d170a213c1658e26aac7114c41d88ccaac35084829555f9bd2231c22a88ecaabb46dc340850d03762f22aadcb231ad22cea9d2c74d274955661d38382a8eb13cc28c9474946f23b451b4e39867638e219ec33d045e0a5a683c5c91a0d555e46d88caa747125c83b537f87ea4e2a33dc0751ca61bd437b937f08ba50640b283ed07d619ec9d182baaaab0cf414b82e710f54dfe00982b126fe0faaaa9ca830c7d5546463845311d93c0e731938b1b762ea4781554f95660e545704d8583c236122f8c5f110f555365a787d9169115b60b0856d23be01cc7e5554b83ae2a3aaa4c00f0711551e37a86f700293bee3b3846501123beaaa2c56923b5550e57c8eb115c955060b1845f0126516aa9fc2d7057554f6594935f0c4d516ea2d83f2a60308a4980553b855e1fdc3e55533a34e54ca7dacb1b101e2c626acc1651ab22e5a729c0731ca535667da8d58aa7350641d95537802a54d600994e0aa673ccc58c5531964a2d2c9958fd8aa5f16d439f479b82c607043cd552daa525392a95cd832a1154a603a86a924ed4b9e9738e250f99549e58f950b96aa363c5a55457aa16515aa92d31316992dbe5b784e30121548e2f386df10fe0cfc2478e670e7953c614c83168f273a5ca78842d0f2554861a182d705c20faa11dc2e70475547e3ca8076aa3b1fcc52d4c89972e0ac41538c89011d546e0f58198aa330abc75287ceaa2b17e456d550f953e145c54d4f319e6222e2a86d16508fd542ea058c62a8b351645745509a81a058c88894df011950360498095281954165aa87e31695540e4fd8a3d14f22e1aa76c9f7147229d45c354e38b322012a70c041007a18faa67cc051695531e19b94c584ae0a526bcc69d065e075c6bc5419a8320fc2a5cc105236552d645588a91b821f6499454b1933e176aa56cacd0fb22b2aa53c063130a137aa50c30b06220faaa49c5430a82163c2fa548386e23b94a56547d96762cfc58a90311679477e34291df0d0151d69ed863ea143115c850438d871a2a92919d233159d51c65418684a8df1f4c656546b969636e458f4c7181fa31c2a33c03d007e0e1272cce59294951965a5916319d151862b38682878f505c1e3929c977315442ba8bb8a86752345a55303856e518498188310026058c1f8943322a1518641982b52605505e384801326fe) (ReplayFast.packedGroup 6 0x4204143947b012655440338a3720ce385c09792c5238e476c6d3827d012e15b4a40808e84fb461437886350cba14fc053804e825f4204004828728f6554418480970126385c4058a3700ce04bc5a68ae527ea1d2c5678bd51a562ada097d081001251fc143947b146e11c4aa8809710160bb47f192d3025e02b413e8bc909e61e243c18bed202e00dc3a68ec8825f4ed4004809721020a1ca3d80932aa2385c184880b20ce476c6d3812f23be290c3d3412f8012476c2a38a3700ce006c37884c7179218d432e8be3025a04bc09887d3094e0a543bc888f1e394ed61768009050e4204a3d9551101628dc238947f012e024c9698edf276a1e0c13e84f317914b4e7f189f315be2cf47ff8e1319324d849ae83ff25a551fe5798af7231e2be2a3dd273190a47ea9d1c0932a8a023a960caf315be1084582508180121174960845d0e120a1c0498097001249cc6f488cb1c2e0c3c47693a308ba0a1c38492731bd2202c0049081288f2d349fa9415911e2b3a9fad3f5168d4206840800908ba0a1c38492731bd2024c4059111276a463c9ebcdc11e3d4ed676f8e630f06213427985d724624d8c9e2508180121c2459f8b3d1cca4204999c88f15914b4e35288f4a1034fd459d44c78a0e48c2143c0090c3a0a1c3b7870908ba4b0499942878012131c1439081106e321433b92d327071a749b6c88f23d94cfe5f88b0925ab43e456b52d38bf22bcc56f8b05069210845de80a916790f5e7cc83d6a103002494b8009098e187417680972aa2202c8338ef70bf2187446588ed08e2410c59e94b715ee404c8368ff11ffe4b4a821c74b231e1f5c5de8e1320862bca143c009098e1874176865f2102211c41b8c850cee288c3d482871ed317e499c869d27ae3da45758ad70692433a7b4d17309aa137426d869d19ee17e481686c30d7e2fcc5f8909314ba2b5486888ff12320e4406589970413352c7b48208a10317e400484c705da2fcc81692d5107619dc99c869d267e2d1c57a844114ea2b84892908120621afc48a533f8c3a1d0c881922aa6732bcc59d8adf26471d0c66352d58bf23b7c73188892716229c86d8dc1295e4ca440683d317554a5e41d9550898f002422e92c1098d2df65f990e319660b541688760898f197c384845d16fa1d5417692970e3a131c6e08b4d114e22ac83687e90fd6438c969c6c30d7e540a263cbf30796131c53e90db25a322ac45390e30fbe492a263c5f90e962f044068e5d1a8618bc263471d967e514c59e8e6525a24c4c1fa871ca52f002422e8471252d131e2fc902d17e63f8c77c84c70c514b4659f945311512df65be92d1169a440c5a252d1a31e2ee25becb7d167d4b0641b88d0a1ef18ac81bc36b0f0d40c636190f69ed31b0c3a185f90c4a03ac3c38f6916d13fe61a492f296fb3b7c59d8b3d20622df277bcaf9169a1d2c0498097112a3bdc56747e58bf240b45f9874b101a39746a18bc10c5e3f8c77c86291f621f9277bc67708c23bda7b4c4d5267d043e2fc902d17e629c45798b3b021e1d0c313916f17823fe2435c38110d60e2277cc6c311fe2d944c2936d1a061c1ca488f0c9def385c77ac38907020e9c13e81088deb449c96943d787ee11f416183d68de313248ed400985121bdc37a80090026551c00893530de24a7435a94ff1dea41cc6cf92212036022c7698fa49deb004c008804112fa25dc018803b1dea34dc00e800b0bf2348c30989bf099a3be429f4d378bf234a43098f692ad233dc6878fd91a1a3e2c38880ed0a0205dc6768d3726aa3b3277ac013002201044be8977006217e401d861522e6343c6918fd91f163ec43879365099a3da4ab489bf0a02172429f800b003a34dc76684df26aa3bda76bcfa517b2285269bc0eb0a0213fc0768b690bf21d0c7608d371032295a6d0c5f91a2e18546e6917311563e2c38780cf0af6100476b400985120022491c0351b410026004883b0de2248c77a8b7f206e4c9c5948d49256b2c9492cc88f158940de4918ef508e20bb435a906d1a1e03746188ac89deb002438486f11246114c41d82ed0d6a40dc5918aef264e2b6c92c8ef5165149661a48a2d13d637344538fff0e1e1c443e98fe10f9610d40ce829907c140de49186b5206e420623882ed20db1a742fc8dcd19ee3f64687902d0e1e1c442d0906ca06f002438482ed0d6a27cc5388adf15e60d24525c5f911121d3c7ec90811a1d248e37880090e120bb435a8923160a1a745128b01206e3734280925919ed248e37880090e1247ec35a86f105da0024384876f14960a1c1b089231a1e0374a40846121821f4c960911d0711248e57994af1a2e297451090370a0233dc687936525690a1e8fd82ed0bf20a1c5828a61144a2bac56b83490d3a4e9481b90cf1b9a140427d89230c510a1e42382ed25a240dc01c850109fe2fcca3d8286a5a32bcc5108a5d295e40dc28084fb22e64d9438788ff2ad252c2525c2ed11da422481b803923f651ec2fc8d0f1a46140427f8a4b160a2bac56b83490d3a404c867892294972fcca3d8a4b050f0a1c7cfd34917e1292e5f98af315f252bc7d8917326ca1c3cab48fe114963e7a95acf8b1b41043e01c8adf0a0213fc143400985121bc400484530d6a043c59192b5106e3bd646d8339001621e443f87d30b923bd295ac6f1021e49ce59389dd1651043e004845305da)) (q (ReplayFast.packedGroup 6 0x2b549108af503361d0c68184dd212628dc104842916ca24544858b7d1f623dec7b440a995be0d2405442098bf22bcc4ef8a2114ba52bc56a8af5072218541049172821f2bcc58292c1021e0d241c8912e878f032c0978009078e215cab043c7819604bc004871d09d20f1c42bc8390ace2ddc34288d502ba517238ec36108b6459ca848d9e89d3032c00484e9107225446d144e989d2117c09780cb20e6004400a801326a653fc22f844b282245cc1c8841f21ca17e430a8011002600544be803112ee3e94800888f243d144642b86b289d3002488880cb2a1204bc8b388d1002a004c9a9882f003a46fc881921e853b05dc48540cb8a22032c0978009053a114464188d111b6202c42085bf24e613a438e80091906236c2fc845111a2202c9eb904328291c76458823f02c20e22274c0cb053a002464188db08a2234496e911109d208fc40588b10012444409788d1108208fc405871d16c62dbc4838df691633b7c3c244e988a24554529429d853a2c9c562888f231a2c9214ec009182a019c065865f09a617e4274829d0d7d1e9e747820d04c10a7642384711e7e2fcc8b9869d1f6600d467b88a711561f7c3f0817d1216018c4cd89970e9628dc64590eb16ca492c14e88230f7d13a676f888909d22b8c1a48af689d31e9c44491e71c91134ea3f85f911622b947d690db14fa2cfc5a68a4113fe4c745c288a70c261f4c26984e8916322c479f8b3c982b032c004844b182a555c9394c158012032c2258c15196e555c34e931d111e4f1265bc44b0012555c59f4c158196112c60a88b19162223c98d48b18d3a211c2fc8e63279233dc8c788b1146e2b8c5a2817d2062471460284dd05a2540a60ac8470e392e161a48cf50ea21d4c45588a7202640c41fe87df0f57243465988f7148603ac83140cb819614423b4c463257e0044a3343af88c62f8a065c0cb0cf6223c51140cb81960d8409780092516116c46588ed106a30546cf40cb8cbe032c8fd85f9075e370499f8af6875f47ec511874b075e2b5c57586db86921da2269c4cd04661de21d7c7e50bf22e141d7869d267e2882065c4d32102002c09788b30cbe032c4f58a69145a2c8c9938adb16022c9c1c8874b22b622ac7ba88a707ea10043e987df121a018c659892f13521eac94e859d106a32dc48a86db0852093c68b80f106e932de0e78cb720ba1c5a3d5c16308be0fb2065c4d301961eac3f2c88f15791eae26983cb0f562c14584869d14c2278c96847ab8196197c01a9333075e1afe4478acc875f0e4434e8fb30bf21854818917317e622ac7ba88a708021f7c6d0890d00c6242c35f8925132e2d948758429075e1d2c3d540cb8fca032c56f8ae323ce2b823f2cb051612479c58340cb9dbe197c01a839117e617e45e087e50d3a40c48b986151ebe29e45a28ec12126136c7f680cb0413439480040cb872245cc26a869d212617e47608a790c2a40c42148f932a0624644b280cb04113d7e34e8bbd2612479c455915b1eea0d2c53a84011ebd1f963f28b3ca3ab55040b1801b23bd420653e8a4113fe2cfc5948b0b169a2b9486d874b0722368467a86bf0d860d341a5909f1eea229c2008f510fbe2434127842910461e2a800c5f91d82424c26a88fd121a249c6a58371172203ac06747aba2b61efc06782ef20010ebe1c887ab05ea0d341d784828fcb0f2c5388adf16763dd43ec8ca51996469c3a287db1cea326c8ad958289a7197c42384d328fe47ec3f28bf314f22776584817515c5134e26989dd164d134e42388ed006a2fcc8408a79167a37045848ae30eda52dc51b936523aa107c87286672406206448c950309a6352c90e52038c5e3fc4912921ca3ab0024465508197e620346a18e5d231e1404582945320cf40a44264fad9dbe48aa645c6c31916348c2ed4ef99b364972678d0e9240532ee16c82ba970b4e54579478b8f1647541b74a378a0228da3f2c5f9006a2fcc79f880d0e9618bc5e08b8515ae2b544448351069e23dc4ca93ad19760a743f24b85901a3f8c2fc874b178218bc5c28e5d17e640c41278b9d16ca343c4a28ef90faa55946784f3f8e961e9a78ecfe317e6213c42690e719391eae3d58cf49d93093c52b4da78022021c4354d9b88c64dbc95f939e99171b0c687819f0e292f8e07c955896e30d3c5074a43922a23bc075885a946f1afc7ec47a796462bcc3238ade806b00e401a916f14591bc658e84db1691131e5b88b3a825f0a24004812f1682131c229816711a22d4c41d918f169d131e0978b0d16821a7400484c708ba53e2263c8cb11a220dc47642878032131a13ec3490ad904be0049081025e20ec33b827d190a0a1c8fd8de9083e019c1838093012e1bc498b87d3253e4f1c43d93a31f5a322c06e80c301ee1a049388687117e2fc47d4837115ad1bc6004883b190a37a403394af15d6366c57983070126025c94f93c710f64e8c7d685c919161c5c07b954a84fb002494b812fa1020024143947b025e321441b86771bd2107c033830705da09f43788f9f15ad1bc609790810012019c41b828728f637a41838c850cee107c176827d14460d242b69383160915b61fd8f3e84fb2bcc4ef8a2114ba52bc57b8aeb15aa3dd4453874b0722456c3e987df0fc221ec47e891119661724498895b0e2e1c3c0e781d7122a03c441085a9283e0dd2097c009012e) (q (ReplayFast.packedGroup 6 0x4bc00480a9020e17dc6f4818d0666043c033824b05022f2491692b901fa0df42ac85b30ac6233c5bb832f04260af416b87ff10f50cbe3bb82272a3d0a0600485f71bd211440338095025e14242dd850b0b6a476c33e868502c22354649815b100621ec3bc8343050209e41c2424b820e002406580a90bee37a40c684510666043c511418d801202a406581070bee0634115cbef16f255d40ad8510831b002406580a9020e17dc463822b11b6092c00480cb0152041c2fb88c70456236c0c6856716f2235484d87c8831b002406580a9020e17dc463822b11b6398c0c6922d0a8e4f146e08e8121b5063605480090b7613c2083c0a9019604bc00481070e3a116c94588cb106a16fc2e185b911da19f43428bc90c6a1a1c0ae80fd0d6619742ca818d111e0024097871d23d10636945880b2ace22c411f80a6820f02a40048107031a20e49828da2831b041c05480cb031a112c6f488350497223c98f418d8196002408380a9031a37a4465883511d9041e05480cb020e20e42b38bef22ce50045d6815d02ca0fa404881319c4a2e0a083c0a9012a032c004832f020e112c6f49111101620d491887e4820f032c004832f0c6a2f2486c80a9012a04bc4488b6d0496005c08392310262049c1f285590cfa16442e3880b106a1f921f2d15106be3964980432f9dbe02a4065812f001213cc2e185bb0a1616d46f48da30cfa1a14225800b11aa05741f4824b0d66166443d8343112208946cc8212849704bc0048091172e235415d83e51caa46a2115c5f70ece37a2054c0cb025e00241e3824b2842019c0548463020a232c1048c31179218e4448848d16ee14941c183890756128c12d81c7041a055c752877881530024065824b025e0f1ca1080a9091a2ddc28a832f08aa37a440583d70eaa08ac96d922d17c215a406e81bb007a1a040fc888f0d0e47845648fb30cf600e455f8acf17da2a2c55e9125072e3c241b9877f111108ae0658009025e0f1c125942101520cbc22a83d71bd2202c2468b770a2a1d5403384f3111e08ac343867b959e2b243c1878911061d343a780370c2618540138ff11d9a0324545422b8a0e44843408fc9008206ec0ab85610f8218e403b852504561de2246d42101f62dbc5e4955d091a1432197c24b0152002409780cb078e508410481bd0d02223c34391ec8153032c125800921b204bc1e39421015211541eb832f16ee53ac6f4880b230a19ec27992db245a2f84ab394e10ac206ec34086870d66065c0ca8a17148d19ee3c187890cf6220c3a1874d0e9e00dc5a389f714ea4ca454d8b63257618525bbc65d1d410cbea1080fb16de2f24aae850d11aa426c14540a98496002409780cb078e508410481c1179213cc054880b105e358a054c0cb001204bc1e3824b041206f434086850ac21acc0b69421255e07045e4850d16de145434384f32abe211c054832f0cf502a60658009025e0f1c1258209038250849578bc90a1a2dbc9388bd1037a1a0434386850ac21acc0ca816d083e02a47d98b7703f22fc45128b07262e3ea43a188890fde1fb46684b77a55e482ca70432f97a20cbc5798a2114ba2bac57a8d7929b6309c84985b105fe4342054c0a916092dbe07d90e08cf730a457a424b8196002409783c70ede37a4465884111b6092c33d8be103761a04343936d281d19ee00480cb025e0f1c3b788cb1bd2210446d824b101613cc5b7888f0cf52dbe76f87828fcb1f9459f8bb916991f96731947d231e3bb23b7c1c1037a45245e443c7802254da125c0cb025e00246ac91d52a6d032e1e380cb0edd043e2b388392aea1a140ad8e688197002406583c7021e20e48b38567012a28ac3e8921b002e476a087c3c7019604bc004810f0fca092c22883d711a2202c92c933314862dbc447869d0bf22fcc30a8acf14aa28648928e5b15164af4064862f21fd2dbe6d38fa4946b0eb46de47e5821e4964125810f0fca223c44547e581960f1c087824b001204bc1eb8a3514861f941eb869d0bf200d46818027111e40c47d98acf11a2405c40589509487223c55f4a358bf227cc51a8a7115e62b7c9a98b3f0692066c444874d0e9e2d8c4a8881914852d8e7ff9045224925461a48def0c5e336452188ef049e10cc07583768497032c0878009041206364478642821f0f1c065812f0012043c0c6845107ae2344405824b264e2ca444acd491649092e01a862f17e6218444a8a370d3a45cc8098fb31156229c1fe8d5f0b06242c0318cb303362d944c2824b1596137c5f280dd1409092e3a18a570496283a44ac5f917e629c459d9353167e1d0c0cd8fff1a92521c4448bc10d4e0d449cd418d801204bc065810f078e0824957936f08c60632104c8d12286232a087c3c701961ea409788b30cbe043c87d865f116604bc06587a9078e043c00483d704124c9c57788571649082600480cb0cbe22cc09787a9078e043c1eb80350bf22fcc99c8a370412429c34e91731156404c0cd8fb3114e0ff42c1890b16ca215c5a38ae11fe64d541a492f5049e18bc6b2837690af1d0c6a4889489d3206476443d791b65222104caf522062be2087d1fb0bf2043c1048ad7160e4c8c575420984120f5c1c88f9e87af17e45f98f9f006a28dc8188349084236d48a590e506e2093c1268b6501d624d41eb8f50821f043c56f420995e6277c5108a5d295e) (ReplayFast.packedGroup 6 0x4542ce92cd14fa29044ff8b2926be2b945de874b07220d1c6a584ff0cf618ac4d480ed06d223fc411822a822b4a746cf80150022004c3a585f912fa25dc0188cf5068e04546a543479eea0bdc45488a708021a9448642f78fbe1f84486422b8bf2352c3c584ff06d618aa0b3c65f00121b84a21822b02cd09f622d88ca845700243708c990d0e4c620bac0090dc20bda0b3c84710820d1c22588cc821f041c00488d911ba043c1f2827d001223645a6822b0dc205940b183c702ce05d42848b191b1e1afc5a243e58012237446c83e5091a0a04585448d801223641408af907f620421f2c10f00121b84083822b02c60f1c0b2816702ea16eca5f868711b20f94246416780121b840b343e5801205d42dd94bf0d0e3262087c00911ba236408783e504fb36ec13e4957802a004400989c087cb043c00488dd11b20f945778b0126ea2ca21f2c10f0012237446c83e516162bac3eb85f90e962034444931307a6384a467caab073e2a423d9c5d910990f96087810707ca1eca408cacf111e4e2a3d9c00911b22be41fd935f13fe290453e88dd0e0a22cc32f88a90fbe1f847ba8cb313421ecc408859d0cf61d2c5de84ff16e1204600486e11df11ece57c8ae5245651541a487b307b11bde4478ba087cb041c08783e50b3a1f5c004870511520fec4ef8a21101a1bda3ffd221157e2a3c1d78ad487cb1f5c45491d708060fec4ef8a2114ba48849ac819b0a2232cc1f288110fcb46ec6e2884c87cb327448a881326c1043e00488dd0dc20f9408787e507161db4529928b159a08fc4058a57111e2d123f2cb27001223645a688dd161229e451e89fb0b3a1b8438291d70a2213c4571928b101616fc37b8e631c163c7a3b3cd230c46281237bcf7520ce3c7469181ad140914463f490f089e33dd42fc890d025e352c442811589fe43da087c00911b2043c1408b28821f0f942ce800911ba236432f810f161629844f187d70e9620343c184ff1932384c74093130d4e1a942a882c71dd5043e00488d9021e1d2c4ff8a4114fa1c141f2859d0bf2025408386e11166197c67a8f7509e24cbc4b4811503f2123457286a508b64a2c887880b0a221f844868cb31306268433d84fb09fe473233dd53d0c56188e0d686d88a2322a4a9283f5053241da278c68709e1045600488d90e962b3c8ad8f750796123444786a513fe290453e8e63168e4e2c28d8bb109aa045464d410f8fae22a41fa810f101623041f582992625043e004870511b20f942ce8bf30fae1b84945810f0a22522a087c03523ae0f2c32f810e8a2314548148a0c821f2fcc406810f1a8513c664c848d914e5054731441da052361a20ac1db09050f9600488dd11b2041c370865f108255ec1a3c3cb253a004400a80131b3e022c00e8977006227043a5880d0f06475c08742f78b7e19f20b3c45b251616fc2e18e33297d043e3a5878509fe14042fc88891a96255c4ca82f6820f00243708107065e0af40878167169e2cac573939515f50cbe23088ca857b4f7c6074167821e0024370810700ce0af40b38b4d106e32144668dbb060e0cba0b3c0090dc2041c0878067057a059c6428ef682cf1c140b38837119a0c1c43c887f0fa617bc1a38b0121822bba1a3c34715ae430456a43478bf21d2c5de834915da13ec81b8a04865f30d443c42bd820e00243708705021e211c0b3845311950a063eb80090dc232648ec8e80821f041c00486e108ba232a083c00911b223740838b4f16a62c343eb818d0012041c46c8b53021e2d3a115c0090dc21a048a4872b0c69041e083800911ba236404986e10456118433b880b0626471c14091db0a8e511c781888f082a2b32140c22b00121b8433b880b11b2511c00488d904561b8433b830f20ee0fd4087827d8d7e4e2a115c1070012237446c822b049609f44fd8a7913ba2bda125caf928aa092a13ec7d70e96002420e94c10a8e1a1ca5f424b80121b8457c8b0b04fa2b92115c1070012024c370845d222237a4405817509e608ac3c186bf1dbd08ae00486e10126041c22e911102ea13cc6f4880b1a8105d600486e117920d1c31a41078012237446c810702ea08ac140824b15990a0600486e11ded092e3eb8f6a8457002437086770626118404980971de905d600486e1020e19dc189830f08c22364049911120ee21ac1fa8572820f002446e88d9020e2d3c5a98b0d0fae05d40c6d0c115f505d60838b4f001223640878b52820f002446e88d90e0a041c0b3c16713d629a45778b29160205d456d416782ce2b5c56a93f32181059e2fc8bf302ce29e45a68af702ea2c220b3c74b177a48ac72e83490fae2034575884d178240a2083c00911b21b840b3888f1d16041a0b3d37f244d04c66a5907a825f17e467a874d0e9e1eac04091b8820f002437088a9020e229a087c0090dc2326470981078d0e0fd464440cb909a188c81440a98dee36b2004c28901522efc065800902ce04bc05481070262414c0878bc9038237a44178b5316821a746a48b48826320e4115410f825e02a48298b410d3a041c57d810f026213cc05480cb0012557c4058c291691059e0548b410d3a041c57d8b4f231e2d4c098c1672369041e083810f8eaa02a492441078152032c09781072ac220e42b38bef22ce50045d6815d02ca0fa409889f0820f02a45a48b4f0152479c5a040a98196))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5143d488c7119641c41a387331016107c95785f924420044009907312fa25dc018834911121d343a78fff16c614444a9895111de01fc0a482a324d50ab684483e4850300243708c0f057a0f1c0e081bd0559020e080847100121b8432f8145211202a404188cb00264a7414085f9110a0d3c3b4838b075d0ab66098bc90d0a19047dc4101908e002437087090e3a05bca9495788187041c00488d911ba030c08082ad15f2123458542ad820e030c2b3810100120f0c2ce88dd0e0a22cc32f82ad16022bac53089e316c626843b38aff0bc6500c279916f0c463f621e1c0090dc20f0a156c10701860ab4246c48d21810ab608380c302020ab455f448d8fa623821e0c88f11d50ab644780090dc235bc41c88d911d504062b3883900121b845d6903d0d0a54447b240c38012237446c81070dc2030c0808161055a0f045948af914fa29045858d9b07f6234440585f70cf619dc44287850e1a123233dc39d159e2f8c54f467799ea1d0ca0a8b468bef005484743c1820e030c15680090dc2058408088dd0bee2c045758a61144a278c04592cb10162d8c317927d0bf222243a183c0855b00243708161055a04141e345f780121b8408380c302c2040432f808305022214443834f075e0e2c1cd84f12596118c4058381047e1e12278d1b3010e3b5a1d7c03507f60d843d490c11ffe14447ba87e3256a4da49a18bf3178224344888cb3129e256c48a842524c50a0601a80090dc205843d487051166197c278839d05024a7456283af15290a061fd85f911123dd43a1828114ea15b64478a5489e300d41fd80090f521c14459865f21823dd49b487e3256a0a067ff85f917e60a045b1448d80124b2c4058463033617e438288b30cbe2f043c28d3f047e00b4687424ba1ce08ac426408382c20d8438289df1442297457793592442020c0cd92cb10162d6424690e5049622142888bc118aa242c64e899b255112361ce87fe849718bc5ac90e52442066c52e8a2113be22cc288888919661d3c4d088ef1a5e03843ff4161907619da041ca5d13be22cc20f88d1101620ec910819b16b214447ba8cb31216258c4d0899b0886020c18e87672551040600486e10e121c72061c00911ba2364083816f0496002446c88dd02de1b8432f8145055a05842b4810115ae2b5424691b310762fc486086870fa61a04a2680c31421123600486e10376360434041018cbe002437088d911ba05bc0338145055a05842b480dd02022bac1a4848d236620ec6f4841f01120c1c9f38aab06e20e2c5ae9271052a0a3c07b82250075123600486e103761a043438d4907832b044478b068203197c00488d911ba05bc0a282ad01ba0e44673800911b223740b7865f028a0ab406e839113be2974080834b23c214447ba83c106ea199c12492a1180a223c22043c1910a107c1b38cdd1bd104061c880090dc205842b480dd06e20dcc20f823f049237a4554883b0f8e48848ff810128d25382156c0090dc2304c5e486410e5646dc28641458f521c14459814515b62b5c56a8a1d13b62964a8a83fb21823ffc5b18f750fc62b84140888f23c10a064d08953126622243a6874f11de523c7cc8f8302920ab20a2c28116022bac5308a2513c617e41a488891ffe2d8c288874d0e9e23bc075916f028a216c2b6428187820d2414043c187220a041fd84211ffe36d466b885107b20f6c10180b505f10a064ef8a2114ba043c577422b8b061614681418d9f320f820b7c709282e508400a91b30022022c839897d12ee00c400e80411792043c94e41678d4a242a087d1d702cd041e0b78107021e06349668b52831b043c1408b4e82eb256c150416f821e2d3c00488d905022d4a08ac19d02de3f12083c10f020e00243709053022a05d43b78c0e82eb043c0839053022a510c57d80a915ce0d245a79393165504560878b4f001223645a987d711ba2c340c68107021e414c22f800911b21b8492e410f80121b840878115045605d42fb88c682eb045400486e1021e08ac033859d091a2c9c57b817507822b8c27883490bf229e451e89fb169a22245b18fff0a221d343a788ef01d645bc0a2856d8efe4bd41bb448d822a0024370810f0456019c0ba848d09e320d4a9188cc891b04540ba874b00121b841e08281245505d608a80090dc2043c11588c7259a05d434394c08457043c08380090dc208ac607876f078d08ae08a810f020e08ac593895715ee02a424689570e660022246cae3069229e451e89fb16121db4210812f90a22fc47d786a5025d08ae083800904560d1c08a8107021e08ac00483e5091a1ccc910939520e512362fc92d515d50f9600486e1078202a40454347a53a1ccc580422b822a043c08380090dc208ac0549265118d08ae1158aef15b60d2421080090dc215b2115c0090dc2232c238841f213208ac56a85f908e2002437086810d0e4cfa115c5f907222fcc816914b068e002437091df0966352c5de4115821e041c00486e1288609f408a8c0f118e0f1c5d394050b7e2f243229470822b043c00486e1022a08ac87e8b088457045408781072886255c00486e104fa2b8c9668b4d23ae2d345938a79147a27ec0b3c3910a2213c208ac115020e043c0b380090dc208ac96690fd161508ae08780090dc20454083944321fa022a08ac107021e059c00486e104fa510c38288b30cbe) (ReplayFast.packedGroup 6 0xa0e30b85fb16722cc428b8b34825b019c72881e1009a0efc09e80d3190203d412993b9009a019c72881e1190204b2129c22504a6004a096c63b01eb1bf4004870080cf0a0c1e0806701f603dc07a879f057e04b4408816901fa0efc02686af0ed20cd4188828d12aa089403b803d09c2157c61e4769a36611bc284840707e20abc15b8077007a138472646af88a63f7c8d943c1850604b407a879f00ce1e5c07d80f7057e1e741df804d10021da401e83c1044a4e149a8841704a646cc7ef86af0b8e1b943e3486b8df218d23b4c12d1022019c07e80f50f3e0afc3cb804d0036141c3b4853d09c249ec03b822f12aa4d3c1304811877e035c0f38e3c8ed34e1426585870b6615ba141c06701f603dc09683bf009a0a0c1e085070a7a4b7c09683bf0ed238f40f386be8ed30efc06b81210ed10f0601e822504a646cc284853d0b6e3f1a141c06701f603f407b80f50f3a1e5c09683bf009a0a0c09081e7078246cc35f84e1007a089412943c1899a025c1e0801b09c20984396c95500ed0f0601e8a17080e3f7c7e394090d6a52a2141c06701ea1e5c9a884cd0f3e03ec15f879d025a0efc0268e3d018e035c3b484e1017e07e4112825323663f7c14188e7171a12ac203861710c2220c2fd85fd146229b44f78b35141e405a141c6e50781019e07a879f057e0efc03380f90506031c06b81211022228443584cd0e5922862f185e9236611343b4486b809a04b407a806710221e743cb80dd0a7a13cc33b88bd08a21bac75748118506031c07a879f0a570afc42b428381ea1e7c15f879d0f2e04b406e83bf050638f2033c0f50f3e0afc3ce8797025a03741df804d00ce31ec141c1ed0dc20a0c8818538857f0024095406781ea1e5c3ce812d01ba0efc0268095012607840e18e3d018e035c40884f30a56144c264886b00ce22f433b406780ce0afc35640678d0e019c38e861490d7070c39c886a902307043b480c7102202fc270853d0bd216442c3886a902307043b481c30f2e1e7400d83c1102214f4893859110d752ac42bc71d108346c430a48118036133420b8c9129561cb630b871d8bf617e459046e1967e2cec246d1b11a910f062f4853d19221ce207ac12d009a03d404a80fb111e0f0400d8f9c878304b41df80f503c238f407c804d06ba4f0207ac12d01ba0efc026871d1c7a1b8444781ed078246cc2848ea90a0a170c246801701ea4f041308215052a0d04252848f119a1cb21e0c12d0dc20efc02683351d1e0a541128257078203dc283863329c11c7609683bf009a034c06b81210ffe02fc38e85410a0a141c8d9810b066a53123ffc01b044a223c63a8013091a14247a7471d817e138493d807706761c723b4d27b0ffa01da33dc5df0a7d14e659a8b3f22ee2ca2141cb31167645dc592412d825a192409383bf0cf61da41af828308960fb42538d7f25f606ec13c886a850719ec1df864f024e1924096804d111e1da43b7835f001211c429c84a705060cd48d888610ffe00d48d98a3525c6215c0138a7515c22cc459d8b25168e1adc69b47ff80124f1494985b70b8223c4971478b8d120d4e35b83528a730024447878b0d5a1dbc1af822f142e230c460845308aa114424891b325f61c740cc85390a5e01dc2e3855b0f8d1e2e3b7835f045e285c00484b109560cd4225845508a246cc97d86ad033201dc2ef878b0f8f46c49e2478b997a20e42ad8e9d0b8d1dbe46d8bdc8ed30fd433d80090c9e1d9e8d888aa8e57157c265467b877e049c447864f0cf61cac1af83f5213e2e32395c0dd0c9e192433d821504661cb233dc12d077e01341a0879d16b63a3c106871d24f6089411982150c92193c06e872b007a1384396804d0f3a17ac33d853e8e5708cc10a86490c9e03741df804d01ea1cb43ce85eb0cf61caa396c623171a17e43148f47299e4cea395c225046614fc26684170b2e1654395834110f63c9414a472b8c464e3c68188a123611c763848295094e0df41304709812e024c19a82950112129a370c3bf009a38f42a1854103ce163c35fd27b25b201da33dc3bf009a19ec07b85090a0e03ec01e8c77236519ee1df804d0cf60a54747820d0782396c07a82572366141424643c184c2025c04983c08cf713cc06e8341111e19de8b786238e5a2cb2246c03d02160f96112825505250f0e26684170b2e488c440938e8783144c00c810a875f30145aa438f8c1222221a9cd03005e1c3c26689d4868f16e42e2873e855b02cc0be8b80850317ec59c416f80122bc20a4ca3114da406457841458c02447a097cf4b20622cb2083c1a1033e0dc2061c00915a502a615087bc810742345a54009851200243708107010602a441c8d6f118e23641e08ad08153020c05480090dc2041c1408b2b12b2231c4658b0d107620bc829845f08c62bec57380c315a102a6041800901522bec46e88d915a2223c58683fb16a637845a44101871e2a82061c19b16a6202c4478b491bbe2d4c5408a4514062d243f18cee8153020c08387092ac1020e08380090dc2030c84281070186020c00486e101520d4c00486e12ac61ccc2fb40a9820e030c041810100121b8484480a9118e20bc2fb410180121b84080828106a629f452089ff16162ca457c8ae528aa0d241c8812e8203002437087090e3a0d4c0b74083820e030c32f80090dc204041408083055a)) (q (ReplayFast.packedGroup 6 0x26d2119c013002a004410a8233180a26d211dc61f255a002453786012366021c088907311ba0054009801100760d0411d879d137e13ec7d283b7051a0a4465f89ba85230edc0f6951306b204da11dc3410c3e4ab40048a6f0c0246cc043811120e6237400980150022010401d829505220edc1df89bb01ce08ec66689be847717bc29f88810eea08ea30fc0150026004401d80870c3e0d044a88777137e0a2415f89688eef004c00a8011008200ec043861f068223942f7879d052214fc44087771399187e00a80130022007430f8957102a00540098011180222e435a86cb083e264c04c907316e6270230fc015002600443a58cfd19c232bc866861f083e222404c836720e527561a0879d1bb127362cb84ee938354b44d249698ca229ba4acc0150026004401d808712a30a541db8fa491e30dcc1ba834d0696512a470c6b51ce5230622883869143004c71648118bf61a4c68448018bde14f23a8c6030ea222223ffc0150026004445d8c030d6a538494e47c78e0a0044009801512fa25dc01894ff1176388421e8dcd195a22ac79a930c8f4f03ac5ce87890f0e206478b40f78c9201341dd80fb01ee1ffc020479f819a18522a6c54d10421eda3c6c2e513991da60048add16062cd4599882f16fd1c06536800915091bf62fd90d5114e184c16a817d0b0623f40318927130a26bc37e80cf000a02cc8e046fd8bf6184c2c184db0fe2033c05980b111121ec48c546f5800a02c48c590510dc316a42a946c38d821adc574800915b91abe591868d164119ee2fc8b228ca73d2c004871c8bbf462456b458f9e923a14a22455d9d624f841ba452b96621f6459945299cc22c82289cadd085a2c0a274c6e70e6d134e12484f9102e1e22264c257014d0b6e16d909507d90f0e45388ab0af205cc92542cb95f230ac57a4265945e34f4a88425389ee13e45b341b39762213c4c682cb04ca4a820a4cf01070a0e0c37486e5011104d63a98888825b070c07a4067a7424de201fc12d0ca6192437a864f00ce0efc02681350046031c44786bf1bf607240f0803f0366094c10a814906822d6c11f83c3018a13240b58c2329420f02264c5eb0032132435a90d90a7e144c2ae85c3047a21ea264c48916764ca4388448994ae2ec440589ec82930efc09a80c7111e04b432780671bf6072432481490012188c5c6869d114e519438887e3267505261df8135018e223c09686530c9e019c32486f5004637ec0e481e1007e06cc37091b102921c440b586b51d66112c2038c23244e232c25283c083671e7415f86e123620524388816b0d6a3acc225840707d60d7c4689227002220e472c403f80ce0efc09a80c71bf607244478023025a194c324864f007e1e7415f81b30dc205268d887110e2e3acc2d18c311d9e12245908add166a1b0c2748beb0291122635b8d4916510ed63f18df4850726d400e8dfd1a9100fe03383bf026a031c6fd81e10dea1afc026888f04a60854112803f052a0d0419a8283136a02446af8bb0850713841da8014807f019c1df8135018e37ec0f086f50d7e013401f84e1050602241dac5050cf50a0e01f812d0ca6193c03383bf026a031c6fd81e104a609e41e184890dea1afc3248be509520f044738313076a0a0c2f5887b09921f4c2cc867d093b46c44534489825a1924327806718620f0404b8313062203d446843c3826a031c1298279042a019c1df8dfb03c21bd435f888f025a19243278407091212745f283c1012e0c4c07a8e11119a188c5c6945910c231a41d78b4a84a7019c1df8dfb06be12647474135825a19243278067077e04d4279852f0a52223c269834116b608fc1298c3111b636c41e04253984e54c209ac88f025a0f0c09a80d30dea1abc12980970c92193c3298067077e0134295858f052a0f04747820d18620d6414188e719bd0f0e37a86af04a6025c09686490c9e194c03383bf009a223c35f8dfb0a56163c03a85df052a0f04747853f17ca4a1c106849307851bd603383bf01ae079c6fd46af911e019c02683bf03c204dc049812d0c92193c329852b0b1e3a3c1e08359089e36122c7c34109a7215c0048623171a17e434e861487830efc02687a70529094e09686490c9e194c03383bf009a094c0698011111e1afc19a8c1b0a56004407a82950112385c18583c10bd621ec2cb853e8783215c37a800922224e1c31184d3047a1f32129c04d077e094c09686530782163c00482bf05061abc0438c5b21491abe033804d077e04dc19a870906b23a3a2c7c12d0c92193c42b4283877e013419e828300ed0f0602683bf04a604b4324864f026a223c35f88570c9e192407a8653009a002415f82830dea4e74270867d0b2214fa141c3bf009a0d042f58b5b0a7e138401f412d80ce0efc026813d1902204472880c701a60784096828304a60f04357885705120afc8ca85412926163c19e80768d5f019c02683bf027a034c0968e5103c20a0c12983c1018e204464080410992215c14482bf0cfa45348ca43c18c7a141c3c64283825a019c636812d009a20441418289057e0f0419d80770bbe1564a1285448783019c02683bf027a0a2415f80d310220a54747820d007e08bc28292e100ed0a0e033804d077e04f40638c8110ad04b6033804d077e04f40638c81025a3aa42e085b70f2e1e743cf82bf0a7a133414186f910ad) (ReplayFast.packedGroup 6 0x11428f41678512414c442801d142a085c045839b08664ab43c380150022004c3ff9353117220ac5e985f7180e22ec020897d007625dc0188359253a43948bd84fb0daa264c4df8b65025617bc29f84cd1a0646f40b3435988660d6495643998512414c00e8a15042e022c1cd8433255a004c00a8011008225f44bb803123660924216925106ea434c4428887069a31743bb88b90f0e1ad431281ad10564a745b2890f0c7a23cc49884f7096a03c44df864126a6184c1cc831f1e19085e21992ad003a28541449053002a004c0088217134a3e94a278ed31421085e3d38013002a00441449053003a285421992ad12fa25dc0188217117222ec603882b11420e5412493e706ea13c4442834d0696352c75581ad096a344c47f861313521a4c46042178026005400891b3010e195421992ad0f8e22dc4158013002a00444be8977042e343c1b48a4a842f0a248298433255a007450a87c7186e22dc4158015002600444be8031087e2d94124839519e6255c60085f710160f2c3d3898b125e11c44bb929d11f21e1c8ad8637110e3d4c2fe83730a0603c4022827304ea085c1954637803a285421992ad00260054008915b04921e1c45b882b186e01044be8977006246cc4448d4b09ee12d425e89bf0c2619cca7f8637132523e64bb8031110622143a7874d2a760dcc47b80af229e18544c9868729fe1b7493b47c78f4e004c00a80110512414c00e8a1508664ab44be8977006222d40d78ffb0f8e22841ca824909e234ac0888777110a1d3447f837311ee26a4057914f0c2a230634e86d69143005400980112366021c32a47c788664ab420f8013002a0044238843d142248647d247a78f4e3e9232ac65514211e9e21992ad08e2004c00a801112fa00c43d38433255a007450a8015002600444be8031083e48648398249087a10fc3bb89188f4f22e445d8c0710561ad448c86d5078d1dde61b88290b5a1e2232ac445071113c644388831a5622d49f3443597ca3bf2219c00914de17ec2194099803a2854144905323660054009808700220e6c04c808a886700540098011086626d43a1800914de222400e8a151f5625f44bb80310d26453ca43861309aa10d410c875d055a22ba21ac00914de00540098011086626d43498d490bee007450a8743290e453c7d5897d12ee00c48d3876112ae1f4c41787c90f96151c2b5918b00ea05c415c890d1a96367a219c28920a6007450a8013002a00440048a6f0bf625f44bb80312366021c349914f21aa229c309817d05aa160c4858435134a284c219809920e6092475883d125ea462c2d4866c886b004c00a8011001229bc00e8a1521aa453c0be8693114e0b544bb897d0bf6184c2c18911135a32cc4c88933121a260c3aa80310796367c46f84b71a96137c5de87f109a6154a219c0150022004c8d98a1318623e920d2c39504923ac4219843506922eec9e88a3a822309241ca8785110a0dcc1b781ab0e9a1e247fd83cf01ce03ac68988ef20563e5a04cc38b072a2304508401d81324ab40048a6f0d26098c00a8013002213c40098111003a1952088c01d01160a24829839102220264956800914de17ec1318015002600444bb803107961ddc1a6834b0c2a184c8df866d0cd626d40b884b709b6352c47c88ef126e249c480814f019e012c0e581a502391dde00a8099255a00245378013002246fc4da861f8bf6433a278c4f11421044604c92ad001229bc2fd801d01160054009801112fa25dc018914f0c263dd45098bf1114e22ac6cf82d50b0632cc48689331322237c25b85a91a96154c3d88888813300740458015002600448d980870222026208ac6010d9619cc31384bd0aa502660098015002222e4a4c801d1166098c04c84f108d902661449053003a022c45c882b180e22ec04c8015002600444be897700621e9c83983910c3e26941a483fb24ce445423f83db123e1f1c08a461f802a004c0088fa511761ad43bb895701324d4c1ee861f22f640f44c947c79722039c443834d0696344c31547a7a366021c1c383a51f491dde866801d0116005400980112366021c088c41f085a39fa04cc01d0eee022c00a8013002246cc0438c5d1176238c508401d8f4e005400980111f4a223c4da801d26a6044495680990f8e41ca3d3c111255a00749a987778d6a1b041e3c3c72539187e94e835991760a4635a83c6813300749a98111255a005400980110132107c3ff42839e6a33b4388411182220024537801d002600540088fa5111e435414183f50edd044614889bf2366021c088801d03920d644dd803f1f490d66839800914de4d4c0098015002201040a2929d24621ad44fa4291801229bc00e935300d64a7434485fb0c26136c83a83c70d6a34a42fb83410c3d07360e690b8803b00540098011003a4a741ac80150522007494e80112a691c86455868720a9187e3c88958852322cc14885f711ca098c30f87211f4a13c484b8d1f18a5187e00e88a125390a4600e929d002a004c008829106b34804a7042919166211c00a8013002246fc9ce423b8bde1e742a1401d8c3e4ab411d801d1f4908ce5dd8601194e13ec66686cd0f4d00760098011002a00740048a6f0c0246cc043811120e625f401d897700620edc119829317760a443cb89bf194e13ec66686cd0f4e1d3475542918026004400a801d2302))) (q (q (ReplayFast.packedGroup 6 0x1b1481989a8879f0a24568424b9cbe35dc04641979cce2172009c01300121fcc0ca8ea502da1f4c0cb80371482092c4f58b2d14d22bbc40a88b7237614447ff922e84971f4c3f98ea502da00240ca8013032e00dc52087050cbe17e45f9824b15fa1c042888fff16c6242c4d0899b0f6646ec36c81ad0c5628141e747b39fb2348c28083cf8f021eca125c5f917fa2fcc01b881517a630047f1824b109a213c0d782fd122a24644cc8cb3129e176419083cf09f60fe41284a4193fe2f6a0cbc01300121fcc0ca8ea502da1f4c0cb89ff14822f6e53e8b5515f222a445383fd0d4a32cc3258b291eee3b6c6e4891480271fec7338ea5297e1b7400986810ad2056e0ad808c832f00240ca8ea502da1f4c0cb89df14ba2bf440a88b711521444427878911720b34894906e832f00244d1881511721f4c32f87051d4a05b421c843b102a22dc42691bb014614447ff878920de00e45f9891e80271fec7338ea50fe61f4ca5f86dd292e47fc3e28681002606140cb86dd0d02006c004888f0aae2a0c32287390b922b3c56988151099155e31c863f0c8214320cbc2590ee6084a0cac88f00122b4c0ca85571d4a05743fd8e670d061ad40cb45578012065435a8ea50fa6155c5ed88bb115a2d0a5edc15d07ea1f4c60681c51ac25184a0c80108aaf3a940ae841f181a30d20cbc7c517fe0fca0cacea502ba06544c181970d010656752815d17b61fec4d28557011a43cc0ca95388aaf26942b386850316059403b8557011931a60f6864f0e71316e3208c6e987b0e041828a24853b11f423f829d20bd182e44188a70c161d7a615c599095612a40c882e300ed305606390be98230af48364bf7872a044491d8cd301da220c44293c31ef2388c48c4bef82f206043884be19a122d1a0a4c0fd02912f2686a8b34977f112c2554bb9966a2cfc3468a7d13fe1bf442b4ba78826129a5d0cf5716852e76560842d15a51b0e56f86c315b5117e22f801084bf0c4412f4b9795822b4c7b88c6297231b9c4634b8baa1e2a8a5c2c7eb2161227e37c889e970720e441d8010970316f43e44b7d9bb64fda5bccdbf00212dde2fd8b3096e317ec5574b6d95b6180456e4b5d812a024c4224b5b9606109c57840c5818a023255acf73159503fe22a84ac807b03fc01e4a6d83da23942584a479fa22892522c33908a612ba1f7c8ab0cda0fd40a183ee893721ec24d887694772ad43ec8ab2935b166487989ac946b129c5c58a31a2320e02517c33925d1289664187331449108e0f6864f0e810fe63a78889040a1e1a1fbc423084a0fdc1fc4a2d8e2255bc3874a258dd60042511cac51d7a1b040614343868621ea06ac0d501191bb637586ec943b171407a4a15895612c418383448ddb1bb4008491b922a257466448af906220cc008485da3fe3f2242cc8171236213200ec6671eea0072233c82f0f8220cc4188011142a22bc0db81bd10ba21643e1841f222e2ba450e838b1446119c57e834915a62f745c78aba944720cc3e18831002206f43e08a1507e1287625883f108cd22be4578459222e2bf2457c7d3037a07142279117161e0fec3428b390d2622ba50ac1b7038a1f4c8799371001a1272509c7cb0b7e1f3a508c3ab184527d622b913e93e305e467649ed812a025c23547e7a1464a843b141b38fce06ca4eecb1b0a2e2c5a4e6cf71141127061f883eb037a11b24dfcb6914ad26ee22f845d002126d637d8010935b0fb49c0818b00ed26a63639018934b46dc5cb808c85b737fc16d49938bf6453c3098d27019a03247514695a20e22a445580a50fde1a524c1c2b707e10ece98287f32a3a54ec3e487cb00224c1c9e98b97032a0eca4becadf1ce62bca434c8e510d125de3a68efe842f1154229821692d31ba4608495985ce08e24abcfe913ed25463498b20926f112400848f995460e5c574409195ca0e5c54f408f838a36a2046c08d0122023c00848e3945a29a44f58b2d15de2ca41d48b20918306f425348a181064cd23ffc34b21451f1e92d844909591ec63498b388cb31cf439d85ef0cb11e9e1d68d8307051dee5b29107121519ce2be8d868cab0024590463785ae0d12310cae51a5a2ada2fbc01b00ea165c911443395de0d2456d43c7874e3bc21ccc8d90dce23321acce730c423b9211dc64f009a08ea07bc50701ed07ce4798f53096a185a0dcc04d1e0203f468881b903e50c7e3d8866a857b22dc18088ba85230efc5fb416780221bac842412b88c60042077d3bd1649022e7549492810f1b9c15e40418d4a00ee3ef88a6803b14444854011802a004c00891b3010e0e6450888e3003900c6ab48612803b10cc95688bb11720104148929d0ef610cc1448011002600549568bd3117622e460387ff00820a4494e917b132604ac415897d00621b545b293530bee00ec4bb801d137e17bc8ca864f19ea45bc4dd874f0e9a0384479401d88664ab41449053003a285410b808b117220ac603801500260044018897d11762f4c3ff8291253a1b54487893f122a25dc1ac839b21ca40bc0ed8cb3063e120a020c433255a22ec35a83c7002600540088289003a285421992ad1172059c3c08887110a0e643ff935310562f4c2fb8c0711764334020897d007625dc018917b0daa45bc4c98b65121e02dc095896512621fe40778359137e17bc29f84cd1a06130c352855486b3) (ReplayFast.packedGroup 6 0x2bc45778f9115f6277c52e86931a922be43d388d9021a347c9f0813084b305bc5778af304b22bf40048af10d6e067212ccaf30136317c6d1416f8a2a05bc57e825914862bd4579809b13be29745108517220e02947108f5b16ca23fc4cf85db0dfa242c6cdc6a311561f9e0bc87168dfb1fbc656425982de2bf44ef8a5d1442190412c83610dfa366c575858f14862bd43a184690d6a18d431c84f301ba309ca418249049a0d3450d8851220e1f9a6cdca431b350a460f688e50521366e0b7825918272bd43a1847126d623942f791070ee61f4c43b888110160d0494147739762229c45482d10d4e2f3a12ccad514862bd412c91071f2219041658a8f08e2277c52e88910ee62bc42fd919121aa209c92547738c82460c60981051b490b2e1d6814884b319040b782cb15f205bc57e8aeb04b21ad461b88bb057a10c45218af513be29745108f7514361dea12cc64102de2bf47e386350c7213cc28381050206488412c8caf15ee52744578215289a1f4c3b98bb115e90b2e57e8847102a22dc35a863509e6290c165416f9b5205bc37386350c723a7446e800915e2366c86a888f298505be6d4800915e2026c0b786fd9f222bec1c88da715d505be579809b0c3e17ec346836113be297451086150dfa06742888df5178e211c35a816f0d7a0b540be88610c72242c44780dd16ca47848314da980122bc4320864915e6026c547861f8d1217ec4ef8a5d144218540668abf111e184c57a8ec109aa229c30f8d4b0fde24326d3c3611f222bec1cb93b7157e00fc5474da38d8230426d0ca4315e91ffe7ba89df14ba28845788693229e352486792e321261e9c06487fe9b3f06ac45d4d9b801223645788d998d26269a6c2c1c1021135fe5c788851a5535e650d86c1200e1a4448a4d7795da01ac577477f910a1dfc1b94d6583da0eb42574d63842e232a6afc79d1b6135661118ebe82df1b1435c816f15f935062d882f5122934fe527902304ae3d820cec9df0bf61a2430a88ab02fa184c453858314ba0b5465989330cda02c40a7819d0e2134f62fd866d0cd61bd40a780810aa506d61a088db08a230c469b8c53036a4a6269bc451075612a2098caf10d260e5c2fc89df14ba2884687862b104e340c36484b521aa229c16a8583196624340988bce904f1a9c3cf41f79eee34dc0fb847114ba288441389789a6f06ac36a8d0e904f290c0528af480833dd40208cb31eda209c45c465b8cb634b20fbcaeb03ee2bf44ef8a5d14422afc4478af51eee34be50d8f750d2234b688394d48d2310c46e4432f903a10bc45c41f795aa07dc04b809308c20cbc7ed923e83ef0a2457d8aeb1a3e2be40048af10c3a026c56a89df14ba288437688cb118e107c0b38463244216742dc936729821a1c39e87370392193c0fb8a8f02da0e74348848306f6327268fc09b15aa3f4437688cb118e118c41a92208137026c688c28915f531961da8af896f71b1c8b2871093b31b1c8d7409b95e62974510869d0136276455f888f15ea1d0ca438ca5114e1f8c3f78c65073a22ac5e78dcd019a05e4796914f0e2e1da42d18afd0bb602943638b7a98cb2bcc56a809b13b22afc4478af50d3a229c3f787e30e86521c4ef8a5d18ca185430980cd09b6242c4cd8d1108e2501a4eccabf111e2bd4547869d13be297451088a70fc61fb43f787a715e2002457e8f35014a27645758f6d29a622ea4eccabf111e2bd434e8471007e2bb445584db122e32b416a8bcf058b05f430d409b95e62b5455482c5073e0e6c547809b15d50b16579869d15aa2afc68f8a8f0136229c547888f15ea2bcc34e89df14ba1f8c3d382c515e11e9e37e914e858b223c57a87ed23a61f4c579869d15d6424c6528af713be297451080091b162bf479a8d391eda2bbc45d83c701fa0b1435a92af13b1026e55f888f15ea1a744ef8a5d08e2026c57e88ab195a1f4c3f6924b1b9a438c35d8aef0f4e2bc268fcaf30d3a2afc4478af515aa277c52e8c650c2a3b0430980cd09b6229c3f187ef1216266c6888471220222aa688c10d15e61a745758d7903ae4422632c10d15e61a7455f888f15ea329457b89df14ba288444185fb0c162184455948715e21f4c3f78d8b00122bf479a8d1115d635e40eb8f6d29a6319445c4d1188e24a945f2910101ba033468847a780122bf41d680fd0f4e0e14405802b23de08443e5409b875a00242288af11de20e0c04d8aee814f2dfc72d929b014d06e61d88649037134460bc811899df059c8448cdd8dda232a66bc8dd084533460f2873c836701840d94cc9916648f265ec885278521663a18858855b008c156478d80121e3265bc009226d1e6e00484ea8a9b0a2415f41658e9615320acc1c30f3502360ac808c82bf057c046410382060232068c0d10119034e069808c81b7059404640c181820232056c0ad0119006600c80da82d300640b44017802e05a2084c0170211042e00b810a99371a4c5574c938d262c0a645c5090c9218f2644c227051a0a3c3cb80509903178c284853a98ef1a249ab4c758bf64092637c5fb0d2215ec3094c6d812e024c07a8160944b23748448a2497b722dc81093be831f063c0c289829483031c8a749a9973a2af242ec5fb1605059e844846302cd1ece4478012832b4c5ca57401380121fcc0098195159e2b4c5648abf1432275c52a86d99802)) (q (ReplayFast.packedGroup 6 0x3b7c741829d147600d454e88e511261f4c2608955147a069e45b81a7132528f644987d3035e1b4445c89938a56202c15f887692f71f8467990cd20de32ba4aacedf1ece319c6d0848b1a5e4bbc5a244c182da01dc06688270bf2453c651852b0c8225ea1c7c0991dbe3a0c14e8f67147600d454e8e6311ca1c14449847118ce36843e98515008a1e942608319067e0ce4749827503f60924123895510ee202c45b88b918aa1e0c0d7848b00aa094c48f897906a20e3a4aac2d30b9217b42f38f2100ee00443ae816d033653b2260cedf1cc623943e9888110f221142f6880b062a34ac74b94ad07462e8a0fbce6311ca1f4c1a081f703ca07ac260889712aa325a44bc5ef112d255620f8e6306823a0c01a87d30a2a014445c90cd10164dcc2f685e700ee02244aa8acc8983398c26086958bda279ca5644c19cc60d0474188e511261f4c9b9888110160afc3ce852b192e282465189930e6e1a1c45583f509520edca5641f79cc623940fb8c53295907de20f8e631d0623944498c670fa622ec45c880b1dba461c3ec82bf147a29e429586d103ee0fd45ee94ac806b00d435a810d1cc61f4c699852b1b6a17bc32786951d06069e2fd86931b4222dc45d82bd20a219ac0d385ab0982122a699c6b51cc6239444987d300120afc37186df1d06004419c8d3310f100d60f6810d1cc6239444987d3286236d40048e83057e00d403a833f108a21e4961880b062a369c6b28b731d2d00d60868db500123a0c6338e631cce1cf439d85ed0c8a01dc6518035269605b42fc8f771a3e34ba6dacc971dbe319c29590d50d2617ec8a788890c2605f405984db019e2d1453a892505ed36b62f38bfa9b5323646d988658dda231a3d6c329090519be0f288e510ca17b43e344c180aa1a6445581730cde19b426085ab0f5a154c51e8f5c982736847108c129b4f2bdc3ec8af49b431fb43ef8b4498270af424549fb8fb21fb451e8a7913f6297c57b49938a5635b42488645153a1a4c2fd861309b6264a5fdc8db1bc92dde37986ef0021211643c8e451089264e76f8b770a562d143ef87e114ea27dc51c88891326453c102834f019a1e1447e87ad1272237a5e7c6930f4d223644694ac943b0ee493d80d7218612aa2f0c34b026912466d38b3a8917122c5a287ef2a05122e3f087d929d90266a568a3b051255341ca8e9717f62f3c1c58e630fa602641e38a4f1846107c22890dd1d0608341088a1d091612441af82eb01ae31cc03b87a50bc235d443d4a1d949e0f1c86e820d184603f450e833f090e0d7c06b8c7300ee1e942f08e3b10ed2876722853519161e9204ccbcf14760a24aa683951d2e2fec1c58e5b1cc6368446d8451143a28bc60980989b4f1f6459e4a1d88a2236c0f692cf143a320a6d0cca31dbe2fec2388bcf1d062fcc01a85f91eee347c6d088a521c6340c6978583168a29d46ed924b1e4643326d0c03519462fcc73188ab296a1a1c35381ed1a5e4d2c6cec64f207134be3ec87ef14f234b268fc6d52341328e59387d91649325e58c87d9162d317e226844f0021308e95283c6982720d49674bfb94762fec583839b24912fee51d87d916120e6c5e24bcf953a28ec1cf8bc58512553254eca9d0fb22a6a5d1c8e524f612ac25481eb14c70cfc03b4a438dda2332510c34922091ffe20783a3088a308c5ba87738ee606ec00b4773a96606ec0b446fd91ba328a07fc1e501fd1a5697b865ba9fa1bb2165c70f0e2215fc53141158c0204547c180051f990a7661b882922750966052865a83ef416c34a409b81362afa08bc6450595026e0fb809b15da277c52e8a21111e2bd426d891704b21a1ca57869d0d262bc40048afd022e185c74f88830bfa4d642ff87e30fde1f643b194bf0dba060c0318af7254215a4340899f03f252cc7a1863f09e6367208bc2590d262bc40048afd0d3a52bc3438f9115f6026c576888f15ea245c26d81f713be2974510860d0dfa22a466587d30fc6474c3f78af705ca24346598063121613b44828925128e267c8f18f4322663674021811715d649ec14e80c91e4242cc3b1888903fe087a14ec8e5018e2a3c06783b903da02b4255813703824a7a08bc29d0736045c023429d853a3db42178ca117f51bf6063869315e2002457e809b15da223c57a84db03ee277c52e8a2107ea2294799875f042a0b4410088850e8e0d7c4868bcf071623dc23880af0192520c54783a715a9096604d8aed111e2bd448b84db03ee277c52e8a210c26325c30d88ab110e17ec2fe85ff0fde031c30783f5179e2bc448682150306002447b835f15522bf40fd838b074a434c56a41f781362bb455f888f15ea136c3539434826320a45e2409b9f2204c415f8af113be29745108abf111e2bd43a1869321aa521c45382d50fc6474c04d81f70dfa2bf412c8bcf0c3f05f48a74259a0b63db47ba88bb0da234b20fbcf9102620afc5788abf111e2bd434988a70fc6026c8e9879d1552329457b87d30e86521c86a85fb13be29741248d2b184e202c27987c90a8e19ac8c586b502e638fc3ff924a81371a4c4ef8a5d15e6026c30f87a682df1b445d1413182de2bbc4ef8a5d144204c457e8abf111e2bd47bb8d2f157e05bc577888f15ea04c457e910704b24dac2f78aeb0ee6304c47287d303ee35d443b41319b4205bc09882588dfb236468f41318012) (ReplayFast.packedGroup 6 0x21e05b80871d060964446954d039a4cc40fb843122ca22e486688bb1bb61b44363852b0922074c54e91590eda11fc26d84a1914a184a0e9c0871d062234aa681cd266207dc21888b91bb61fbc866839d10a2074a0fbc1cd2662021c74191c31dbe04c46d08f75091502de0438e8304b214540e693311dbe319c6d08ca309f640b44448f771e220fe4260934b195e1a446668e1916ca02dc4b288f30aaa1344261408784b22234aa681cd26623b7c6d08e63001214ac25f849111b2021c65184fb11123c4462a8bc10982333465381f710163aac05b86cd119a122c491841f080607441ce847e810f398c25f849111b22234aa681cd26623b7c6d086e709420e7492088c7010e227c20f880b002221443c187850336118c27c848b049e3a5a250c515094112fe004852b039a4cc476f8c671b42398c423868d034e328c4558fb308061e9c0e69331111a55343468edf1b420e740eb8d7b1a2e172c35a86bd0ba1096612c84be8ba351d424584c18f0e0bfc3c142599dbe073499882591ece319c6d081310cb6470c26088ab05aa100c2458079086225ec45d81d30d6a534c54e90230921130645284c10e0a52d2260c88d2a9a3b7c0e6933104b204c42e8852b114a470c32d8f670c3a12448ac8a9d073a13049b4891f0c0710c4a864259911a55340e693311dbe319c7318847194613ec30086030c0a14ac0048f111ece31543c38e8305fe376c09886910fde35e43fc8d2d1232147c20189051156011c1ce8258897f3a0c00484be8cb70734998888d2a9a3a5c1c888871dbe36843c981311972445486b8851235a540a2e8c1cd2662368434c8661057a22ec218848a8983073499888a526d23b7c7b38c671cc6211c09888b7103e3b7445d87ef0862074c12c81d102fe323225fc5fb0a55074e446954d1dbe0734998839d02623d9c6338da11cc6211c53c8b45121634b4052895f0862072c45d89bd090507365e280359dbe319c6d08e63006a12440e986b5039a202c25f800911b614ac46681a7042e227c65144bf83a607342d884bf006a124464b8da11d06376c05286c709161a8c455817d1e5907360e981cd1dbe12fc01a8491192e3d9c2388da10f0a1e0c27c84a11d06174405286c711721f643f7848b14f2404c6508979128a389c5d941d3839a12fc0e984a1801236d20e9c4bf192e3b7c7418131097e00d42488c971b9a3a0c2e88edf1ece319c69781cd153a12fc01a8491192e22ec710841f03563a5c6e783ad1de2328a0e6cedf097e00d42488c971ece224c6338e630fa607343ec865b09823a0c0e988b71b9a22ec4058d2f1826107c4fd916513b23a5c38a8e790b920afc24d887710f60fac19f8339094228cc15d41d3897e00d42488c97039a130474180a50fb2196c53c8edf1ece224c2388c671cc61f4c35d86c70a5634bc15f86a303a6404c455871702fa172434a880b10f60d0451d809919191a567b38783117214644bc8397023d130601a84bf192e12440e687d90cb61fbc6d08e630012236c29584c10d6a1af487e8da720261a54a818835119a107c2288e97131f0e5c3b7c24f1d61130601a8491001212fc73c88ab07ea398c46d88930fa61c4438781c90b92130456686950ede20d43d288768cb7124476f813109f2172c7418783001216c473c870e839b3b7c25f80350922325c7b38c67168a1f842e88e83001214ac34688ab0cb6073404086b92171196e5a284bf006a124464b85d11d060024295868d11560fd473188db25de4c2451d8e97068234da0e6cb45097e00d42488c970ba23a0c004852b0d1a22ac3f08edf1ece319c32d81cd0e21196e01a8491097e325c2e88e831b4200242958e6311b61ad435e90fd0916404c6d345d1968a1f8453a8edf18ce36840988edd19c232bc67990cd1ada0bf427b906f1942404c2e844bf8cb63a0c28a8035092211c476f8c671b423d9c7ad89b5168a29d43f08cf319c2433465786c705fa41bc47f9013131e25e425f836786ce22224dac0350922196c7418f5b0a2a319c6d08e63108e1f643f78a791326459469686a302f222aa4c9c0a51eb6264c3638d2d122a1a8c4cc8e409327373481387148cb700d42488edf18ce3684004852b0cb6328c0d3c6b70d1a069a32dce6311b6196c44f86959cc6236c6b1465b806a1244004852b0d1a13042e486b50e1d130635a803509220024295868d1cc63b7c6338da10fa653f41c78ca3034f22ac16a81a6871f1be44da41a78c0218a45f787111f662224336819f016e32cc1ea92c6806b398c3e98035071e17bc32d87d31cc623941c785ef006a1ad444981a71d050e3e01a8e63192e07dc1c78341006a1ad464b81f71d0622ec20f88b710160e3c73187d30d2a4dca0fbc6b500121b9c2958d71194500d673188e50fa607dc0048c850a5600d46d680111d2a03fa01ac4c1006a2a7464b8e6303ee239418c83411476026402282750492291c74b44c183ee00242958035153a398c47284711dbe319c6d087d30bde225c51d809913260c6419f90d50bf613044448a471d2e09241a48275013a492a4c9cc8511ca36b400881e5219203fa44bc8e50682225a0fbce6311ca224c2388edf0fa63a0c0fb8a3b1ece0a741c78c970bde264c19f904f1102202c15f88b711721e14695852b147a091c4aa80550d3240444bc49939cc607dc1c78c970bde)))) (q (q (q (ReplayFast.packedGroup 6 0x25ec06c465b98be1ecc40480731f962f92233c3a30f66525c3418681173e317c2b0841105c637c494243e98f1a1f4c1f482b5088e378c1f543e98f1a1f041f489ad29ca26942b087f50d0628ec46980da87d31f043c687d308924ab42b384670fa20f8c1f48d610cb5119e2b3878d08ce231451d8685207a372406d47c18f1a0adc3e08bad147a4ab44578a3b17de525a51ec44902c60fca3e0c7c10ace24dc744478d8f1a53ec8ba8a3d0892159c956478d8f1a2dac51d88ab07ea2e5445787c90ace296c008478d996e371473380db0f1a413432d4dc98ad254449c088c517de19f265bc409196d37162b482e5268a399a6dfcdbf0d321a5c4884dbf9156229c20187ed12211e368ba878c9b6b179c97b4dad8dd200426d3c1370276193c0294d7983da29b4006c5e71c8a21fc72390f3001900f601e80108e672374838873290731b9c46e95631b4d1cce46e8d790e6620e40084da791ba421c39980109b4329143764d958e961d0c47887f30d262cc26c6c743164935e646488c708a61bb26b8c8d91ac535963008bbc9ac71ccc457907110c912e625c8f389a670ce447281ed14da12bc87992b09a5f1a4c5428a071476211c3d34d2180ea01c43584cc7921615e42c18ca391be186264bc68719620a0463386871a4131de52790dd1de1319e1af8c55911e08e2609d06b16ae2aec1c5839b09622c3a5f7c00903df2d5400489a303de2d2a41fc6ab1cce546415786790ace20fc1f949a38012268a5ebc0511c712e9e574839515752e560b18b94973b173c35c870e973309041b94b9781be0dca5b3c649057e151254ec215150a2924063835f076e0ee455d92a3154528f622394770ac253920acc15903c2058c2248e2f038d28ee51d8b5516d6352251dc9a3169528ce4478b4a94631af463b45a78a06169c2d6866a93f71d2475d49bd91fa243449c88f7096e237a4dac17902fa047a4bdcc5f1da925563ef897a923720cc3e582a9260d23c63498b32911b17a42738544907f27d422c80108f5b26442a9918a8edb07943e346a38f961f3c2df856a8b970fac22c84570021039604b80930e05038607280e116cd0ef63468b0284cb00243a1875504c62d0c57e8a85140e292434e9487114e404c4558bf10fde32cc48683f5161e251c1de81f921b209921dec21f141e0ae626a876284cb0edc014807500e2235413286bf01821a02014c03f06820edc449800b051600a415c85cb10f6202c457878328c613cc342853b0ac2195c03b83bd0d2b035406245cb8b9217ac2f2871700ee00440e4815b174e03542e542b990661f2a014c3410572486c9448029094d196e32d94190d021a0c2de80108cb7058c5cc42e188a20eb40f68d6509560b8451845cb838203121c6c8c7119211741c740e3954a0a2455e824915162b041c68a5513ae286450f8abf0d2a2b1c0048ad31352196c2e58777238647ac42891bd06ea202c62e80e30d6a1dec1d98aca8d2b2b041248a5513ae1a5456280e70c0218ac1bd88f08d2b2b0435186b50d2a4812351c6a301c6037c06e82490eda0dbc442879397ae1e1a3b6cac114aa275c50c841f173a10a4468880b0f1237bc5fa84f304a62b3431e8ac30c820822351cac104920dd41b9841f173a221434a8df31a551a5635a86e720822b22330c6ed04b1196e45989a91171172e45985ca8ba331c469f45cb972e2af2268c6e70c6a54bc91b44bf90324d02248c69315b9122e4638f290dd912060f2801088bf331c56c435389b613ec6b4851d10921d7a12cc45f119507de5e28087810e07349988edf18ce3684731884703ee3a0c004852b04b20d4c51d80991ece122c34985fb21aa2fc4309861511120b546598063126626c44c288df096e0ab426f81ff1ff61f6424085ab1059122e6d0807900f601f4245435383ee3a0c004852b097e1244346825918ce3684731884709a20d4c2e586bd0d72122c03d87a686a707340fb8e83001214ac25f84910d1a0d4c22d940e86a707340fb8e83001214ac25f8491295a134454e83bb06a6021c64b804d1b1a398c3ce8edf18ce368477d845d034e004465185e50a12150a2e5c1cd03ee3a0c004852b097e124434688ab281e0fd41f6814320a10d4e0fb8e83001214ac25f84910d1a134454e8087192e0134731879d0c920d4c65144d183ee3a0c004852b0d1a07349988d170d7a07dc74180090a561a3412c81cd2662021c6338da11cc6211c1ce81d71a2e1ae4245807b0e2e365481344bf9cc6021c64b879d03ee3a0c004852b039a1f4c2f788d91b6221dc376883500221a4ca20940e83ef07349988893010e325c76f8e6303ee0afc3ce829d0a5628ec0b7916d12a907de0438c971cc612fc24885ef039a4cc476f87d303ee28ec04c8259053a255421891651172120c4058df884b307347ba933083ef12fc24881cd266209641ce81f7153912fe0e69331238636847ad8ee729a2122a12cc263039a4cc48e18edf1b42398c4238f67053a12fc218825909162a7402e80550806074448d44bf839a4cc48e18c671b42398c423914b10a246b4485848b12be0f968b287ac84b30964a5681cd26623b7c14e91c3010e325c6d08e630f2610c40e9848b29a2124212cc3bb295907de0438c97039a4cc4731838b07223a5ca5681d3809a0f942f7864f1c86151426280d3121204f205bc6e9107d) (ReplayFast.packedGroup 6 0x28405188550fae29e441c8d1886130e2c1848a4d073a295453083af07d23f8c53e43e9875e00b452888e5148e2a141f484a391ca0d0445c841f18a62e8c25481e507ea22bc45481cd08871e4461943e991ca00b45288a47150a0d041d788b9083e2e8c25485ed07ea30d443e43af805a29441d78a7d10162754532807d00f601e402c805500ae3e1444784db29d90ebe0168a5110160ebc40a8a84875f237422884c914850c261c58a5505c700b452885d11a3200b4528807d00f601e402c805500ae223ca7683090f3a0b8a184c05700b201e403d807d00aa00b4528888f29da074c171c18d14f900b61718a690612027c051802d14e21b0438a402d85122a04016839f149a0b8c1cd8a611a32193c0f683e914fa40e434388e507160ebc20f8cb109550fa68248308875f0c241ab82e305122a04016839f149a0e6c530830911ca346445d86b528610b8e1448a81005a0e7c526839b14c20e5452c8a5506120f1c611841f117622e435a881529b229f43228db4805b028404e809f04ea08fc1248a5905c629341d78a610906107c01643af85c62934050809d04ea092452c823f013e047406e8a5507460e12171c0a1013a09d41248a59047e0b8c2218a6885c70c241d782e311761ad404f80a10906298430e86c1094629c2171c0a1013a0c2413a82e30f02092452c823f116a110c7ec8a6885c7028404e830904ea092452c823f11720b8c1f48a4c89472394a188d1887d3107c9be8a5485c7015c1448a8106120fa431788b70142027413a82431e82282c04f89c705c60474057862511de1e0c4a1874304410fa618488b9083e028404e82750492296411f8a6908860fa45264443949e29521f4c0a1013a09d41248a59047e027c016c02d02390ebe1848357a09229f2184c30914fa2a141448a8114aa0d5c1ca839b073e29645308a4d1862236c07e8c8301ba3454534435794aa2a14050809d013e09d411f824914b229cc5308483083e0e041c483a701ba55fa184c701150a0d5c530830914e20c9e3468fb28613211c1448a8104c623741848395073e29641708a4c8613028404e830914f22894193435785122a0403c807b00ae028404e809f01460e6c7a08d8704ea4da424187e3048609241fd82210886258c4a1432784ea092452c43098142028c3eb885485c7027404f839f023d09969b48a60832f1a747d9418d8142028c8254157813a028c290412da2520c9a060c8a91762182c1ff83fd13f64a82014cad30182063401482e507d2055c096822f150e158493d807701aa056c34081990d6a07240f58b4316d61c42096c029031a055c8b580c1076e0b940968a3b06ae4ab4a3b856124f60d7ca5180d500ed04b6014818d02ae45ac06083b705ca41ac15f8341051e04b420894a305d60994130412d831a03040ab83b707d2488c2b0927b025a0d7a0abc0c1076e0634014906b044a055c15f8341051e08443e7856124f6285ca4f812c82af089451d8197292e055a0cbc2e30822065a171c19706764c920abd44d1d224ab2060c18d00520b940608a3b15a6055c3e487cb0ac2159c171927b0945055e060818d005228ec569949710860c2418782e50f36158493d83af05d63a440ab43af95a628cc10a80c1075d128e1ab92ad0552055a1abd46322d10b8e7958197056509961d192a517ca0d7c1c08211017d055e03b80d502b6546a060c0c1031a00a4172906b07d22b4c15f812d04ca15842b3807724f6055c956929f115e0ce40ad8c6710f2128c0cc42659f924a7c911415780ee49ec0ab81df033104b60c6802907d2031c172943f0ac2159c03b883d01aa1a0494f809304c9030683583e915a60afc0c6802905ca01d4038833f24f64c9409680c7287e03042b386810d6a0994419887910f623942e48b4316d61c3a132c01116ee1b8c5968b6b19ed04b60c6802905ca362c48d801128c61a0406286e30de604b2014c9a3169641ac5ab81ef108e1a1c0c683e915fa281c5248a85114e22ac56987ed0fde0fd41ff890b196626244cd82e3168623541458c9106ae1d5c3ae808309aa136c50781f913f617e41bf81c908ce2aec0148c51118a0992233cffb0486309c2d7850284cb2bf41a781f913462d2c8358b5724461f2c33a829904ca082c1218aba86ff442438843578c26186c2fe8a9d0c1d0b8e4d18b4b0d0e281c5248e6711ca0cfc16e909719be12b455d8c1315d2107c1a48eb12196090478442dd83ca1cc44579372847b0ee4536418d8fa63584569823d1c4a1ecc5a587f70fa60fa457e87a90cbe0b742b3818d255a065c5b588a6831b0ce4176841302da281c542860b114e22a44fd86a516d60ff448888fd11ca07ac84b895b1272337c2568c1305462ba420f8349031a0dc216ec23d1c4a104c3e986831f9219f40c286b5114e2dac4729497297e004419c835719be0ee4293423d87d22bf451d846715d20d2411e94970d021ad437186dd00220bb45968ae9140e2a14525423d87d22bf42338ae906921ecc51d8a07150a525c16e8809032e158411e8011297e1ad41768a4b16590b761f48afd08ce2ba41a48ad30f662d2c5aa8a3b0fa6281c5248a8500e20b9c16e82e3076e196c0a9837f015a182c5b190b31111196e04981bf236e4cdca3142e385c6104491a939903ca2302233cad314760fa41d1949708ce196c20882e3246a)) (q (ReplayFast.packedGroup 6 0x21c1ca864f03da1ceca18868707d32b94193c88f1a922b8213dc64f03da00fc1dc800911ba0c9c1ab88bd04f61cea1abc8dd077207b4376845309560fd493d85e91aa6335a193c8dd03da3684a1843098c9e07b4472903925ee34cc25582790dda4f540e2870285cb348450a403983da0ee439d803908461b942f4801124f64f32145c8dd0dce1cea13dcd210bd249ec50a42798bde4bdc69981598dca36b2043c159111e00fc559810d0e8609ec0048abb0a2e0a7455b8279006e00b455980091576145c55b89d31156229c16a87d3010e4a7c981819b15520ffc696427b805a274c1454159805a00fc4478ab304f62a9c4e983b902b20d7c6338215294a256416f82e500122aec3a185170ec2456c3b18ab7010e135411e829d0f962ac44058e21137d0b96016803f1566274c086828b955e326c6a48bce82b3223c01f827b018e035c0698159229e2aba0acc03f1566002455d815905160b8628b8ab68517193c11e85ef25ee0ce4469415995662ac434e8d49156e229c04387d31a8a246c172801111aa0564145427b84f649ec01f83f51126139c45488ab0fa61a1c34e8c9b15620afc0f685e90c9e45f439c853b0dba55aa13dc03f07ea2acc45488ab2aee09e6343869d156209960f68d9c84c33214008419791ba291c170418d9192231c9bb838e830f0ec463840398dd24e3201bc0370072309c51c888f1431055e25b898112ca137c3ec8552823f00b436786d12322435416a869316ca055c201811e82af00b449a85fb198d047e01682d50bf6184c30a858302fa242c880811f0da21b3c5b2411f8cda03ce1e888ba814700b468780eb1eee22ec15e83692075028686a8af080fb2c9454d8cbf15c101ee5118ac880f30adc157815f02aa157c03b40598fc62cea02bc6a51d7d015601680211fea012a019c02d004200cc5c3402d805a0a2454040358d1236ba016c035047e015c02c807900f601f402a802d2a0633840508a7d005a028c08f8a61031a107c01a830926d20fd407990c707d5047e542805700b201e403d807d00aa15b4a768035047e236c2258d3b14ad028e02b805900f201ec03e80550ada53b4a818745006a08fc0798a59061229741a48a67111217ec380402d814229f4184805700b201e403d807d00aa15b4a768035047e03cc52c8a571016028c530802d14ba299c7588a85083e4b3a016c0a314c2015c02c807900f601f402a856d29da00d411f8a57101603cc86380a114fa00b4528811f233a3a342058a5507e2061c50b411f80ae016403c807b00fa01542b694ed006a08fc52b880b01e63a246ea826081470c2401a823f01e6431c52c8db726d2063452e83f51955028602b805900f201ec03e80550ada53b405080a310aa1f4c3ea8a791fc6202c01a80f3218e1f2a04fcd911151027646e84d0806b065c53880f314b2027c53e8265023e2a141718a5d006a107c210827914c100d60798a59032e29c404f8a7d023e2a141718a5d0692055c53486e7006a2994051809d061214842798d9306e1047e04f8a7d032e29c40168a5100fa01ec03c805900aa015c13d8a6111ca09e420f90cd14f222e440591870fe6047ca764279806a065c538802d14a20a441a08051052a0edc52a426580f201ec02b807d00aa016404f8a7d006a29940168a510f22099204fc30902ae29a40cb8a710142027c7f19049101620345428a790dce20e44688d7d14c1055e01a8156823f00d408f40ff8f3a17bc6d886ed13aa225c1a088350022079407f90f30e7900d601a8a6104f229c413d83270e0109ee0798a59085a063213cca6104f609e2171c8d91b5236cc41a866084f703cc52c83090142027c2418ea7083e10b452e8a8511b236cc66e42798142028c13c8a7c806b028404f80a3006a297413d8a7d10a6202c40a8a850e02112c46488d111ba1ad4538868d0e2509ee52a802d14a20d043ce807d00f601e402c805500ae223c1db94ed051e08545d887d3112e536201ac02d14a2027c051827b14fa1e7401a88e529ad00d60168a51068203cc52c807d00f601e402c805500ae29541db8bd5051e53b410a8bb10fa600d48c3880b105e2dcc542427b8142028c13cca5510aa1f8c1ab418d8612452a046c08d00ed055e53284fb02ad03ce52a802d14a201f403d807900b2015402b80f3031a298401f8a65111e099613c94ec831b00b452883a501e60b8c53883090142027c05187150906107c1e38a691a020992079c35701e6047e13c8a6481e714540c68a71149a0c2404e809f023e047406480f314d23b4435b82658d821c02079c07900ae01f40168a5101ba0d8450589c70c3a03cc5ec892d126208fc4a28f5912ce309c2818007096a087c3b1418d80fa01ec03c805900aa015c132888f29da09e45328641031a041470d865a84f3027405184db0a4509961ab8d19149a0c2404e809f27b60636526802d14a20e94184809d013e1d0c08f80c7031a0d7c10a8bd925d608fc13c827b14fa17bc244418d861200b452883a507ea063453e83e904c9196e184802d14a20044948841f18be39aa1abc88f14e90c26a6c838b005a29441848a59072e0e4452a8a4d14c207b41ab834111ca0a4411e841f24f617b41d78a8509921896620873c899316646ad88b8875f17b44728a4508aa1bb4008873d0b322fea1abc02d14a200fc53e8357150a) (ReplayFast.packedGroup 6 0x229ca42930a834b00b401b90d7222a3cd448a891916ca25fc49781a513d62ab465682830bfe3d4c0788b988507184c86784b90b06137a0d2c02d006e435c88a8f35122a25fc67a89f90bf22fcc68186c10976439c05184de825f043428a802d165a2d0c503847114762dac68188471156229ca42812f05aa160c4858ec513360dfa085c02901e6043408581a5040f34bc59c41a5908e04342388eb3236222ec21f802d033a2cbc4f98bce833b00dc15e8dcd05050456578819d15e5042e01480f3022a10441dc871d02160b7c1af80c71081045601480f3007e04540858407068a111c18183ea82173acc1dc810a822b00b401b8eb3022a281c55d8b39165a069457e4115806e00b473988bb116e0af44be8af915e22bbc21f881b101e23fc7dd89970229042e44988e7147639cc45d841f09520fd420380a0805303cc043803f0a2a07b4327802906b201d42b885e9021623941ab8c690d6a03941a283b908e2081c1e58407094e0c2420f88bb0f61126e3498b3486af042c47283590ae200a432781ed01e6021c1dc85150d0e0d5c10343e9805a2fcc1f44357879611c4184c309114e00b401b88ab064e27ac5908b29249647440b9811f20a10c260168a07165a229c1f488aa82170d6403a80290c9e07b40798087007e0ee428a810b142a101c103410b877200a41ac85e906ae0c24211858b0b32193c0f692ed0e7e01d4085849b0a760d1c3818b5d1d0e006c911410b86ae0ee401483590bd2108c0f6864f0e7e1ad42c585990d0e01d40798087007e134433a80c7027603740e1810b192e3b9404d44d18f9222bc43181c5095d0d5e1dc835706b217a40f6864f0e7e1ad4211858b0b321a1c01f84070956112400885c510ee1e3c26880c70f9219d667b91fd16590d66327927b005207b438280f3007e0ee428a83590bde40e418486b1111e035c26843598772223c2ed835916422ca48c08b248bb72ce45aa918116950d6601b802d1b962fcc7bb8359155e2cd4598942f290a47443f18915133232cc2ec900886b327f406e8a410275081e471820703de037409d80c717e63ddc1ac914f15e10d6601b802d1b960d2473990d70d9624545b18b34840f00b45038b3916aa2bf434990d50a22340c7ff8d4906920ffc25c94a683df3b944fe8af08053193c0f685db0ada50dc38280f3010e00fc28a8359040e00442f187390cea00a40f78dcb0866445233ac1ed0bb6193c1ac8515007e021c07987050ada50dc93d82070022178c39c86870772223c26880c719ee188a268c35f0276529497d83f0840f49ec0cd8b95005300dc016802915fa2bbc4ef8aa915f247447bb942f11fe2d944cf85d9290a1342014c02d006e197c1dc834900523b9486b843714ce081c5b94029805a00dc1a48a0700522cb43298b5527622d442888cf51ffe229c45487510ea606043d543598c9e07b42ed80f3010e0ee40498c7b00860ee40f6864f0ada49ec33094370e0a00fc28a83590052194c57e8b51144228ca1acc02d006e0ee493d866105da197c33a871306923b94533843716e64454103c0dd180e448c09d890f010a0d6406b893912b6222403b820705821ed4397c3d907c205cc7cc4713805a00dc1768aef15f2372c7bb942f11fe267c2ec8bd30e03107c45a8f0f094d19d673986751175176e1dc86df0dc6004432781ed18f6010c35a80f3010e00fc2ed8e73117619d4203809a8ceb107c33084a715de2aa418c8d0f06da09d2330c44707d60c0c25345db87721b7c371801106ae00fc55d802916aa4d745a843578c9e07b42f78d3320710c9e0168bf3285e0fa2079c02d006e021c01f83b908e22a9c19385db01e6002457486610d6a1b7445b88bb057a2b6ca8a83571ef2347c4bc466181e6002419394370abd0fa6871924a86af00b401b88ab07fe229c16a83f513b62b6ca8a8cf71eee50bc68f80c71db6242c1af88b916ca085479d40f395ba0fa401683270bb622ac2fd89db08e21ad41ab866b0cda2ba407983c287d30c9c32783b90bb622ac1fa81ed007e1984690867525ee0fa233ac5ef0e5e2852330c5db064e193c0f6903907d1176e24883270c9e07b434390390012157a268d00b12150c9e01f8aa708e24d24193802d15be276c0868847179e2b740048ae9195a22ac79a888f15c21fb438044898bf63ba2043c471010e0e542448adf0bb6192456d86c309a22b740048c1115d1176e0438395091200fc1dc86610bb6134456e8327072a2b7c9a4867519591c06016803705aa211c4ed851515c253244c9916513e119d63e9800915d2223c74b867506ba529409d87cb01ba22bc7a380fb15b519d66c5835f0ed6031c48d861520e654543798b6e864f0c9c57244d1810e0e542448adf0cea13445724675908e00b4043839513b604345e745db83c20724043839509122b7c08693490e221b0c2ed867515c913461da84d08ceb021c1ca8489064f4d2419345db806e00b438887170b4617244ed85151126211c5e78add0012002c57486c7195a22ac6ae82d50bb626644cd891512160bb40be90730c36142453f4661810e0e5424483f50cb74d24455456d8bd21aa439c4489810e0e5424488e504f6157e447945889a3223c5704489810e0e54327827b15d20ee40f684890d6a134457290392236148e5ff84aa89a3021c24486b5072a09ec6008ae88913))) (q (q (ReplayFast.packedGroup 6 0x224c30e83b9021a223c11a863901f6004422384ab094e0ce447341b187721bfc31981e1038a04ec25584a701ae298c473416b8c920ee40d886f9071e1bec229828303ce01dc19884a911b617d409485070c661e540b5828702661bda143c35f04520312094c6490c7604a40454283871e114c37c8649007e0ee425584a711b60cc42fa807701ae04ec1af86330a7608e64478207987608e20d8c649007e0ee431a8b6f050e18e42848011111e321422984ef0bea151409484a7066243b446841158052192401f8893022a079c0f08077040e0a0c31a81b10a120982141c1e700ee00fc1dc8893071e0cc422984a911b606c2103c03f112606c40f0800b005218740798087007e0ee4086878f067e081c25482830dfe004413d844709e608d2141c6490a1209ec12e82e70a69081e19f878f010e00a400581e10c9203cc01f83b9021a219c249885f040e09ec35a86ff0b7a097416c87cd1dbe0a0c1f5917885070d24739828111110976141835e840f217c3c7861d09e6142411a801105560a9c12e8316822b00a432483b91126045428385090a660c2409f814101f6035c0088077066208a425384b1269e114c43388e6822b002c0148649007e18d41dc810d11261ad408a838f08a604bc0d84115822a04bc20f88bb040d04be2558873094d04564498a3b11ce148a005c893057e0ee408a800b24f600a432481a508220d6418483c5002200fc31a86b5025e0ce4253841f062a0fa425cc07701ae319a1f4c0092a22223c45d93e4878b1924377863486b300a43248009022a002c93d81a5082218740798087007e0ee4086801b03f2223c277853b06b20da41f483c4882303ec379863c87d317942dc88ea878b17d4008929f067221b42584369a2f202e49f24359972a19845bb80110bca46120d2c009005218740798087007e0434279888f046a2e540d2400b822a224c00480290c9218740798087007e0ee408680750016239c0978a15080e0da431a430981a618c409d400b80ea00a432483b91126002c2f58309080e2e5433081a516ee14ec2ca94f4861317ac449800b001200a4324861d01e6021c01f83b9021a0c2409d83590a760da6279888f04690d660398fcb0b12165434143098bd6224c00580090c921874086888f046a13cc2a181230c7508d601680371ce207cc1a48b731ce610dc05c91150b62000c76341f395ea351c55440b9805a00dc1a48b731ce610dc77290d7222a16c47638085017202d44ad88891ba60f8416387b4822b224c00480290c9203cc01f8115001607cc18484f3046a04844478e710c72238404d423583c200a428480110672141c2798893001607cc0f380090c9203cc01f83b906b249ec03b835f246a08a411a809b0c6204f4296887b10162dcc7384359805213cc449800b03e6079c32480f3007e17ac1ac86b50c7204a45b385890b2a4be21acc009111e026c7398e708613002c0f98649061217ac2a18357825218ea184c1e70c920ee493d86b300ee0c241af82290c7604a47e586311d321502184c6490507048431d427b8c9218d20f9c1e1034a09ec5bb80110bca07ca13dc407007e0ee4223941907d60a9c15a82b1078a319c06d813325c1069620385070a120044223941907d60ac406d411583c200a400483b91126239c097918503e614240d28115002107ce324863d057e04a42a141a58052078400480f303920434238850900220bb4447802d006e28eca548b8d26d61b1c1a48437195a35745f690131f5e3e1a097c02916ee1ad4004889311ce0ee408a8009295228ea08ac407249d00a604380f30052002401f83b9021a145413d91b1025e042c3b381a5083e114c22a801103e62bc45798aef0d6e04520f9c037005a1674423871d0a2a0d24758837124723e6c81880eb049e24544cc81f300be05e41bf41f3805a00dc48a89211fa50696016810d00121d9c1fa88db108e46c425584a90392078419c8011106a233435a8711165e27cc3d3410b91b600241dc840717d6112c0858e350952078419f8169002e034c633412f80122ee409781a4839b0c0c31b41a5805a00248d8871d08e206944f58b211646185486a8cad02fa144492541a5801246c423888ab114e14441f4412f805a1d9c1a491b10e3a229c7ff83ff0fd206944f5812e834b2fcc01687e9025f018c4c282828217101c5df4029821600a40798087007e0ee4086812f034a07349938dc127264c9c4438bfd005a00dc1a6834b110e372c0868bf30d3a1a9c184843d06d224545b2862b1242033c0f94309974222e20e6c88f039a229a0d2c1a507ea49ec203856111561a1ca578349086e39cc1ed86b5028619fa0d2c515061206949938f771b962fcc2fc888f06ae185c2c08359069252bc5ca841105da0af400886b51c9d10460168037069a0d2c48c8b651a9607cc26a953086b300b401b8f771b96435c67a84b9122a25fc3a184de86af00b401b888f264e3ddc6e580c702fe0d7ca52835721ae33d448a8921019e3e2c3a1932a86af00dc016817f069a0d2406794af12422e541f58915083e111c1ab82bc834b223c0d288870692185404d80c7172a0d7ca5283eb083e111c45d83579172004435a880b145649da184c68711aa223c0d288870692185404d80c706be319ca52930327f654020d2c037005a445486b81a5164627cc7bb942f1156) (ReplayFast.packedGroup 6 0x73c29a4001800220548dd88b6800333f44218bd3035e08d44cb825f102a3a0498988a9114e060416385770cc6069400085509087205442782f119c1210640a9129109d20f68a89418901307dc45347f994ae2d2a3eac03911111f063f087df03291ed65a08b2b265a1adc0048b368f673ad456847ab83aa073c96481948f4f286c7ba8194862f22141ca8111062e388c12e47a39d5618aa3cdc27904b91e566538b128f1b2b143008ac68ef70924073839301460dcc21f843d06960d34170862a878719b43358e7307851dae13081948ea3136c5d9875f05a6176a398c23903291c6e28b8ab28183496c25440a381ce0e4c1ba4037806e028a016c02d01811c660168dbe8e2700b47ee4703805a3b12380c037005a26f237fc02d179d038601b802d01c11bee01689548def00dc0169122859700dc01682ca897f00dc01684be8db300dc01686d88d8300b401b8d408ceb00dc01689788ccb00b401b8d2c8cc300dc0168bf68c6f00b43d34041806e00b402041b3805a06ca1fbc03707ed188601b8a2c803b00b400e4253806e00b412945f5806e00b43bd4111806e00b40884233805a00dc11942ad806e00b415645eb806e00b485143c3805a0f0a2f4c02d1495176e01692a08b7300dc67845b7805a2d8a17bc02d05ed043e0168037021d165e01693108adb00b4491454b806e336229dc02d11e914d601b802d193914ce01b8a0e8a5b00b401b8a5e8a4700dc0168ff28a3f00b4880432b806e0caa287c037216913460168037123d12ee01b802d1ed91296016803729a5124e01680370a3d1046016803724d50fbe016803725e90fa601b90b287a300dc0168f18875300b401b83a8878b00b49254369805a491a14dc037005a0a6a1aec0371e0d0d6601b8d4a86af00dc82f4183806e00b40c14345805a00dc3324331806e280218bc03719790c36016803720f50b9e0168ca085cb00b480b42e1805a344a16fc0371e110b6601680371db50afe01b802d1f0d0aae01b8cec850f00dc7f04283806e3e8a140c037005a3b1a13dc03711e509e601b88f684c300dc477425f806e00b45b2425d806e00b448c4239805a00dc48a4235806e00b447f422d806e00b44874085806e00b40424213805a23f20f9c02d1221018e0168062836300b448641a5805a242a0cac02d196504ee01687f8826700b45b4412f85c22aca094c02d006e3ddc3658cf3057a05bc47f89971fb21d0c365869309fe521c2a9866a823f065445340f3870a36141c040a1905e42240b38a42810f00b401b854a80734c5457d40298f3a14ea005c029001607b432480390dba15b493d81a5230500e61dc80290016022c0f68649007e224c04384070072237405086871a42223c3d185db21364f147018345094e107c22488b90022202ca1e8c808143002c01483b90116021c203803911ba07b4324803f01e617a44b487390d6a1b9400884470142129c59c82810f6207341f740f3801600a41dc808b010e101c01c88dd079607b401f888f0bb6028463485c901e604a45e9803713fe2adc59a8b472992047a094c701116a04863108b4681e7101c1dc945f11764fb420f84b92ae20faa050c6b50dd21b94a2f88bb00220ad4655408b83da192413c9038810f00a400586490c3a03cc043803f021a022c93d80a10242223c01c88dd0bb64dac11a8e071dc900e60f68649007e0ee417280388243192438d87230071028604380f30052002c0f68bb5011649ec30e803f0772043405081210d6a31a469084b9111e07e404d80b90bb502864558bc901423c2c3d8408b801600a40f6864901e600fc2f48bb501161ce435a8121115652a43d84121a9522aec59c8afd05021ec4336834907a24f9a045c08701e600a400581ed0bd22ed444986490c3a00fc0868595111e1e8c9fc82348017002c04583f50ecd04561a491528117002c01486490c3a03cc043803f0772043408a808b06be048427985070a12034c447812f0266048c31c8129027638bc37d82348277004437f88db148904a603a8893142a239c37d8128825f13cc09481e101f604fa094c073002e0044a0c8e9101360d2411c92f305661f442c6944c82430ee4045835f022a00a4324803f1126097431a863b0d6a048c0908309111e3d3c094853d099a165c2c487a3025e107c12f92ab04261f24186838f269904a62f587a28243138496f853c8117045403a803f18aa0854116820f041a06c41ae811500e6002c01486490c3a03cc043803f077204340f9801702420fc41c784530a1e026c1a4813b0c66224c32487a30252022c2538043063209dc55b8c05156504ee2298649027618ec279823925e620ec83884a5062d08e64418cd316e107ce0f080fb027506c6107822d022a01cc00580290c9218740798087007e043431a8b6f1f8e13cc00b801107e208d4279845303622344441871916e106c622988d103e620ec7fc416b91b6227c130412183f2005c1f886ff0b7a17143e88368822b002c0148649022a05ac09081b10472078437f83571d5108e609080290c9218ec0d881210052002c08a816b0c9200fc1dc80fb0dfe3aa42db81230a760d7c11c83b906be002c03882df05b21dcc25383f127a906c6090827b00510486014800b022a05ac32480f3010e00fc1dc889309e6141c28481b10506079c03b8639024218c4114835e8507)) (q (ReplayFast.packedGroup 6 0xa2459b8403072211c459a82d10eaa27bc0ca892b0eb6221c2fc85ff0e3a0b7c0fd836f06e6434c20f842b1672490407891b1165e202468b86b504111d6e3ad84a18eba12823adc9ef05a2100c0d8851b0e8f13543ad8359111108061448b3713de1f8c3a3860b162625d456e800b1606100c1008021114d080602b82d103e625242ed8e57040222224bac7e30c16015c3a38b1305a20fd410a89ef074e0d7c06386170c2a13543ad91b10d4e22243278195042607fc0a489750a6626142024995958e2c0c1688289166e1d1c58987e30c160d844f7800b152e209c02b81950a3e0d24444875b07d2032430b47478fc60a2459b860b042a27bc69388a909b63a7c14f83f505a2184ca2480c70e921d1c56385db03060d7c01080c916060ee454b498585122cdc4c280211a9126163f18b2121822bc44ca871d00ae27bc5578a6b032a229c56391b1130a2ce4197869113473ddc11c49958d4e438c7bd47e59ef21f924c2c8b308b60e9485083810dda08fc468880b14ae26124c9c00911660a145638985911e25fa4c0c3fb05122cdc01088aa92ff2cc40048b4a92f706bc68749798c2e5124067496397fa50bc39849478f9e1f2c73785bf1c2d06765bd819c927b021496b431f8d1a37d418f81a6919f1a3469447b18e86309c26088d28507373438788a711560a0c2bf83c48e5b220c53b46739512233a333caaf00122aea316c8a711563dd416a85830e25173634989ef0d4a0692297c52f1151041e215810708fd14be3f18519966212464478ac68487179c2f688e513ce49ec5ee81b703d6022439641a19c4a22bc43b904f0a5e01dc2ad85c6833f12ec0ca81a511721b0449e84148103092464f402187361a748d88325004219cc121808108fa199c241897f114a0fec0d284911a16361c49e899b101616942ec897b22ca067c0d187b10d26343c5788b210dce4a2a040c39b064a090c33980210d3a46c434380811fce3bbc6858195034a1724452893d133612140e481a103b618b445b87b10d2614642d085cd1fb22c4c59086e70c821ce228cc519047118b64cd83310b46146617e89690bb1090e20194ba8103107c1cd8673064a008434e8979010206ac0d081af0856121424888a50802361c20e81b1128e090c022851912c618b43498ac7078e2c82121c39b064a346c13b82431b1e0882339c7e90ce50086010802504ed25e618089791b0e1fac0d284be92ff1a741cd832508fa22946858d870b4a15f424190e90cce1a4c4f7841d034a06c449e892512f6072c0838887069a0d64067915c92f70c940ed897905fe25a24bcc8490b4a22a411c840103290a2e32281ed051525a61cf8f2692cf07b41d38407088a12ac4728a3492c71a4c54b4959952e2bc41cb94bd086e0d2485b86f6890f20ec1c7445588a61154008848721e62fea4aac08512c1253e98189a492470e8c2f685e718be2e8a48fc3412a2521be253886f09551a868d69147176100ee350803a923705bc82d8238923309e44ca432386462e12057c0af06e124560f180f9027d1b9600885e70dca380200cc0190c61227e26d8e7491271a4c40444df804e008c30c4259800e154c46f41719b66227c1c78258829f224c26f40b1816205c40a749118a662662487c3ff05b124360af83ec9217095429b48ff8192098247ecc170472464a47bc5d900c6267a106c20d04b523d60c4877291e725dc2cb48ef96160e4457247afaab62c5232ac50b1bb90ed60f98960854b2c945948623076a1952137c92f04b9082e40a8d7e80c3018459c8289166e0e6c21888bb035a082c124837484170a2459b839b167210c48de89ef1eea1a44040820b0d4a084c49381a51312459423f83fb03e6120c18c88b9101622ec0d686b5158e22945908add054a1ebc54b8c4302320114137861111e62c4c3b288890bde2cc43c78d9510f51ebe32283a702910a96306902302322a5a105c289166e0e6c21891bd13de3dd45908ac7117606b48b2847f07f617d41098927032a254c35a8483117201fc45388ef15ba23d4441888705be408c54b8c4304de09a410587af054923d64f78213124e018c4d781a5131207cc423861511e6433c82c888891e70a2459b88850166244c0678007040a07fc139949491df0e6c241925106ea0dc416f8269069a185408e80ce8beb1a9445387ed03dd01863828b3900c2470c26840619eea2ce44f782bd04722b1c47780610bea07ba477c9ef0f4e07be4478b3083a71e740e94037960607b41dc8aaf05122cdc59c88ef15ba002c589805309b6245c01b86450282031c30d86170d4e220c2fe85ff03062eca01bc289166e2c4c26d8aaf072a07b41dc89ef16421c749718dcb0c2e1a1c01b80c70d6a369c72580dd0bce17b40f7927b17461ca449b48ef85122c0c0f68361145e23bc589805309b634949718b210e3a1a1c30b80c71b4e037407c862900221ad42f38e4a91df2c0c0f6808b18fe193c81c8b210e3a1ad43438f771a3e433c45d82bd11560f3433a476da6e6179c2f6876d0021206e40d825e91d7152c0ca48e39b1e2cd2470c1a5066103d604b809301e9234e12e88c5929e09421c9c393171d230636081949127018c4c2402b820600aa439d4a50fa1217e42f855290db025c41a834290cf0eec96c486388b65524610485f92ca097a095c4610255210e8018ad28aef) (q (ReplayFast.packedGroup 6 0x1dee54b824912d11d4e3f681a48c1f123459a8341155e0ce419f88e50bde183c0ac86410e7e07ac0f28d9700ee0044599855b0a12171a307c289166e00b42468b350e0a0d8400583af07962a5c2f78341155e23944f78b210c1e21dc3c78b3123ba1dea307c289166e0d840058a971642123459a8341155e0cfc23889ef0fa6229c45486870302183c03b8e25100615c45998b310fba147a307c5ef10d21ad438e8d0c8c1b123459a843f117606b445c880b033600b4772837515e208fc307860d0022111c15a8ef28c1f4334599460d891a2cd421f88bb012e06b40168ee515e2101c1ba88b9101623941248aaf0682425c3b681eb1c4912362468b390a2e07ba2e8c2490eee1342246c1ef08e212345998a2515ba30143f18995115112364f78e13198a1d148d38ca503020b4411181950ea6147c26a834f0a650c1630e8705074617443ff830515e22cd45e9843909191746320844d18be15ee0ac8fc6860b248c1d1838117ca1ffc5d1823f020a01d45db83051666207c52b81ee860b01cc45787f525ce4dcc2ad8305002112365e98815083e10ec45b838108f3134411f8776875f2bc41448b3712b20d2486b435b93de2cbc8d8828284e70a2459b827306b6114459c435b883e0114016835b188622ea139c3a307022f9411f80dd04e64a3c10a80c70c1a32c41af435b808a0a2459b85ff0bfa221c238802d13de107c2228c0711722bc410090051f5e097419582791d2607ec4b44037806e220c38e8a4f01fa0f1c11f8c31083e2ce445d86b50f2500de01b8b1306b6184c26d81ee86b70d6c01b805305120e8c4f78687236207b40cb89671a4a2ce45788b211eee347c1008b3511ca248ca7391f509550d6e14480371626014c4f783f5080e241c57888ab165e1a1c0cb8d2516722c847bb8d1f04022cd4491835b29cd00de23c803719620eba23cc71d18e6308a1d7c3a3006e1854063835f111e396c10a8b31294a469c4538b330fa61f8c3e588af166900de4f786872362065c4b3928104ca2ce45788b21166a3ddc68f8200805b11e4563838b05122cdc01b8add07220e5c1ca8b03152e2abc0f6848d166a0a441a09097111e49ec59885ed075e00b2246c48d05122cdc01b8add072e2a5c1c88b030a222bc47ff8395155e11e41c589ef1e162ce43998b330af64c243eb880d0d4e14ec4274037958e00dc0f74201a06608e42db40378c1e12345788479158e0a2459b8037073e080459a88e51246291c016cb39155e0d0423c88e5091a2bc4563838b13de128c4ea887d16261f4c48b802c8947202c251420193de1f8c6a486a5005900de307848d15e211e456389ef152e17440cb8b39006e2cd43f190330b6e182c45482011e662c4c9408b211eee347c11c403788e2239401b45d1952e183c2388361091a2bc423c8ac70716098c2e8803f07422c8438e8b1312da136c681944900d217323f3c3fd1151183e2468af108f22b1c1c58289166e27bc581839b073a2abc54b897516421c744478b31130a2cd40e98b1309b6340ca2486a513f61d0c3a8448d958e07bc5638479091a0f2c1c58289166e27bc3078a97073a0e5c5818add080e11143f38b3511ca31e23f3c743290e1f8c6a48c0511521a9c168851e8c1f2b1c23c848d05122cdc4718add07221f9c3078b0291c704345638479091a098c382838b13de1744590871d11c62c0c4c28b3503a62c4c26d8d0328921a9450d81a523ed238e5638479091a00fc307c1ed080e2c4c84b88e2891b0a2459b8aaf073e0e6c1ca8a971606259c56e4479958e0e2c1448b37165e11e4557839f07360e5454b8b0315ba1244598848d166a183c085915f16723acc6088b208c1f12445988ac708f20a2459b8aaf073e0e5456e838b23622cbc483860f114e1d5c26a87ed0fde2a5c4f78af12026065429981f913f631dc38e4479958e11e40f747e785122cdc1c88397160600fc54b4479965e46c456389ef0fce424c45387e30fda22ac1c583f5080611e4307806309b6267c1bf47e7a3622c0c45387e3166a1fb43f78b2f05122cdc8d88ac7071627bc45583f50c1e1d5c26d8b13007e2a5c1cb8add036a2ce4052829d16f623f43f386648c1f184c30d80c7254e183a4dfcde7233126363a1829d0cc91d660ac90228af732644558b3507ea14be1a08a6c82e32ce446c817088e703ac170421b85122cdc1c889ef0fc61d64126834b0a362ec46f7821b06de10ac25f852f080611cc0d2857b10a9252637688ec8eb335243ac874304451d664f78289166e1f8c45484011a9206043ac8bb08fb326341a5836e8eb300842ed47538fc61d14393c60b11111556940800a8a5732b459744fd82fa147a261c8f507d512864f782d30426249c0d2899b032a26443ae87550a561d643ec8b35158e08542ed82df04c6184c250861711121a1c34e91b1018e02cc3a9897904c22c84086801f0966013c58986410bde130c27984fd0a86200427780730aaa239481c9397285a16ac45787268b57126424f835e8aab2c0c83c88d900c1130e2618c290b5615523a9c8a905a627bc0ca89910bf21d4c4df87d90eb2185c44481ff01662794130475385a607cc4a48713044207fc3a98cf4937f27bc45482d30eba07cc3898949044204d60ff8134937b1d3c13c497585122cdc1c5839b07222abc2e88adc8beb17d4563475ba20e) (ReplayFast.packedGroup 6 0x54065888f1662086c142851715ba2bc459c83a5251632a45294061802a00dc58184911662261410d8adc808f06ac4bd40158a3200dc58189ef1eea00540238b39143601567bb8054808f00dc59a804715ba1d540658b0311b20b8c0308af101cb07dc860406182ce232a02ac6910cc900565908037160617d40238add1eea2b1c3aa80cb0e8601842798055162607745d9829f02e21f4c2508a5703f208644058aaf0c7e041408187c90aca00549bb929080ab1d0c59080e5152e00dc58185f5166a00b47ba89ef0a2a09044598a1b0f4e0a748e1805480c31d0c59080e5152e00dc58185f5166a00b47ba89ef184e13040b88b13048222cc50d87a7053a015625d823900c222ec02a8c4282e32ecc14f81fb09410396563804715ba032c52780fd0c8a08fc6c4863c816b3d5431f4047806e2c0c59a8047085a0a2459b83910e0a27bc7ba88b918ba301c05a840102e218746e5942f01ca067c17f915682e300dc5818289166e0e4459a8047085a3dd405a8401180e3174459870513de01842fa8195034a26844af86d700fe0f9205ac47f115211f445591ad0b9a0d5a023c289166e00dc581839113de3dd41948b13063617240238b2102e217d457883fb08420d246738faf07b6041c0ca80b52591011e1448b3713de17e427d8a050cc20fe465f851d0a4203ac267804704f6240a18dcb3911b20a2459b803716060e44065831a86532ce446c8289166e00dc5818391019617bc18dc47307f62fc4210847f0d0e0c6a120c5ef1672236401b8b030c8205c42748d8115e1076e27d8177847245c424940e5964227bc38e8f7512c5032e24681db006e2c0c2308b3904820394590817701961ad42518f050d2233cc61b8af1057a2ccc19482632a4213d4598878f0fe6117227ac6b5006e2c0c2308b39048230dc5908691057a08e44f791070f4d128e28988ba865302144b08ac7091a076c557802d006e2c0c2308b39108e27bc1d281d3152e223c5988a1b065241f4332448d958e118459c86b5006e2c0c1208b2118ba2b743488177162613d44f787951b9e13ec61b88830c0a03743c3823f02760e1c1d28aae88e70b8c578446188c22b7437682ed04822c8435a89ef1fb2343c07685e9069611ca221c421088511860ed88d90dda032c79441db88c22ce43768b3504822c840bb80cb03b62bc46ea803716061c144f78b330fae283472e8e810b3e40a2230c6b508c1090635a86e716720904230cc011669117643c872310f5110e1a483fb1b6e3a9c1ec823f29e10fa62e5824591ea0fca120c17702b21b9c59c80370d6a22dc45d8b5b11f63b820bbc6b5083e05dc45d8b3882ef05dc59a824508ba2bc40edc03713262c0a0bbc245083e0a2459b81771186118422e8add15e20d240ed8b130bde357c9f38aae83b70a2459b80cb048a05dc46186e716420fa4598845d15e2118456e8349006e2c0c1c8841f0d6a27bc28a8db7251a13d40ed87951ad213ec2cb824d0a9616947db41db806e2c0c1448b3707222bc467380eb01da4a346db870513de0904130893b07f621440ed847e87d300dc581846115ba11745788307143e2abc3c88ba510f1032e405803716061c144f78f1b16721b9c3768b21106e20ec59a8b330fae397406543d7923a1a8a1d7c34108850cae77290b701be04ca18cc5ef0f1e21da182d2ef0e960a746cb90cd19e606bc33a408d8f9201e615a82af00f200442ad910d011900de01b8ac6859f111c49b42458dda05de8fa8b38806f123459a88e5005a00dc59c8a4715ba05dc5578249059e0c1435a86e70dda2c8441b8339048a08f454b85291c3a3432182c8cd07ae202c5fa8b32859f107c2258eb115e105de2468b3511ca00dc59c80ff1626223c598874302ee077659881f7053d05de2468b3511ca00dc6b18b38806f123459a88e502ee2b74491803706820c649b98245064e425c20f81eb219a3894599403783de05dc56e8037152e2abc24687051f565324167830503ba2c4a167c9ef16421c748e78273a90a258a0eec037152e2abc4f784db04e6245c30b9449003e03244cc899b07d2069414f82d30ec505de2468b3511ca077440588b9083e2dcc5788407064e2abc45b86b502ee0b3c45381e50cde3412193c341076e12a20bbc1dd10162dcc5788407091a2cd445c841f11ca0c6455782cf02ee079454b83b909550c661db84a282ef00b42468b3503ba202c45c843d116e1ad45b9860d11ca11c43828177162617bc16781e50e7a1cfc343864111560c9c59042cf915e1dea0bbc045201e11c42688177059e0caa0eec361091a2cd4472802d05122cdc238870513de0774122823d152e0ebc1e5860f0b9217bc589805104862abc0228f210a4213cc18c87d30eda1ca40e487350e4a047406e863d0a510c6645388a90b02060428f82d10631183e016848d166a1c14122823d075e0f2c23893730fa6229c454860f03dd1dee6cb8b328c1f06044f78bb105a21a9428f4319859a3a4a122c3f524f622a42f687d326e507761448b37091a2cd44f78341155e183c18c879316421c743ca92530cc105de1448b3708e201144b480e7048a0474947817703ba268c49d4319891a2cd41a0860f00a62c4c5578339067e0c641448b3711ca179c2f6801100ee079450e877a8f27123459a833902b2183c5898341155e0c641448b371c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ac3bc84cd048a194c3094303911e070a15dc2bb07ea00244558bc91c2623c215dc2e307ea00243b34245871e18e4945863f0a4a20d461f410988b60024084824507d50426144810908b600241588097061e0c2c181928b22fe294c15d83ed092e126c6d480f50206223c31980fd1ca60f242b787910996138c3b885f089370a24004845b02120ac4187917f06160aec1f6849707ea4a2c35a80dd116623b43738653115618a44a842bb8012116c08482b1061e4a2c04b801529661dcc039856f057603d431984cb236213347f742bb821200240a1845b05620c2c529830f22fe4a2c35a801511660b8c37388dd242e003c32983a7079e19b4010c49b1936008464942b1a8b60aec03887728213116c00484e905620422274d2ff006d0426447829902120b8c0e1c009002a1a4c8f4410985120024084928b04fa070c0828011106a23b43ff8009236247a20e1c109251600242748b270d5e070a274c80b01ba002400a8eb922ee2cf40e186630e961efa0e1c0dd001222ac64c83f50a72308441a81bb00210426004845b06ea294c06e86b503860e3c08483a70012005475c8ac4896b002400a91b120a100de1f5803707e5023604687ca8947034406244a188b63754248c28911922524468448d838a070434290ad018911ee1ce8aa288e72ddc9f44337856a115c19b4191809a1e7400485ef0c9e1bb439f87370a8a06442ca86b088c3184c30a80cd0bd511767988b0e8853002400a442183aa15da107c20f19750f962cc858b0f990dd610882451bed0dc68358b5686b7153c2a4876a86af380c3e787cb138216fc2e54329902650e218dc1a5233507e68d281b080f31c3c31385a10595005600a8ac6805b098c1e4942319c1005603c8b03002a2cbc0fc8a9703ae0a2459b839d005a27bc773831b085e30646a6830984720c246e68fc303290c6e01681f9152e22ec45c80791606005459781d705122cdc1ce802d13de4194200848305ea0c2625282ff9aba383a161c2c3124202bc067817d228902be05980ae858724ac11c8feb05fe0dd2140c6151ec617fc14041f9802a223c59891b103f222aa0f7c42706ae11ec49a81a505863e82083cc07069202e40018280805b2b1c01681ee808f0f1c09580fd0df2322a016c289166e00545978079160600b454b81d7073a1d5459c89ef23623dd46a68bf11a9222ac68b88a710122bc459a86b50fda20bc031928b133e2b741bf875b1e7900b600a8b2f03f222b43f68743167207e400a8b2f00f22c0c01680470e3a0c242fe85f90bfe221c0868ac713de041c23f91ad039e1eac0d883db125e2bc4078837115ba116c1e34107821a01e458189ef083e0f1c56e81070fde06c4497827901e209341b9430980f23dd45814047805a00545978079160607e40868ac7167227bc7608889008e2b748ad834b061210a43f782a303aa3ec434f94490e2e135413d833086133b0423f91ad03aa0a8e0d885eb124a25e2023c015165e3b0403c8b0313de0e9c0238b21149e0f1c11f841f0256295c23f847d235a16740e781d505ea1cc2023c015165e3b0403c8b0313de2f0402382a3083e0e0c1c080dd047e343c52b86b51be50a8e23e91ad21ca065411c870d05ea295a023c1cf008e11fa13fc2a30e5d0906284801083f3043400a8079160627bc8d884010806229c3f681b1124a07e43098cd50c3507e6563810d1a92005459780791606229c1208aaf077610044f784030fda018c4cf81b1124a065459a84cd09b61354589837f009a1e740e4827f03f2000c06788570c920c24283854084ff229c3f682df219e0ab430a424180f22c0c20089ef08061fb4031899f036224140168015165e086c10c84a084373cf41bf804908f609da10bc77f0c5501e603c8ac683bb0da4444419f8f0a1e243a6850283130bf433a4155902e148a0a7c5d51fc9037e06f83d0819710f460f405f85aa25c44cc89ab080a017c0be817904361fc203cc079166a07bc00a80ca80f3053c56e81891666005459781dd167238847ad8217033e2bc42038079101620c445782cf1c5e2dd40dd888f0c7e3d14598407983ba2ce40a78add002a2cbc7108f5b033e2bc403c8189166611c45788015165e27bc4478b312362441c65688ab0fa60f143e4816d0ab615941eb4079880e062459982cf1bd643d45ba82b500f229bc0aa8e68833f005459789ef2026067a10dc61b09b60dfa10bcb3908e2005410d41dd805a053c56e8189166627bc647882f11b605ac57888c916420d2420f8217274a16742cb414f88e200540ee814f1672086e759835a829f07745908361031211c400a8b2f0ed230c43ff80dd15e2404c7ff8015165e27bc8d891730a2245bc5028d49096a053a0eec361051206245998471002a2cbc4f781dd16721da42288c3102d60f1c3ff8105152e2bc45c190131ffe0ccc35a838f05da46c431041dd802a2cbc7ad89ef0ffe2bc48098e1f033f01840f74189802a1ea4447816682e31f843f3416b91b605ac13f838e82d7236c857816a82cf46c440440cb8fc614aa030c0690cc900de0c48016802b2b1c03080371606005456e821b03dd01860b38289166e005401b8b03155e008464c8b3313022bc403080cb13de05c459c928b17062744658845b20ee1f0c6f5911c82e30c8c40a85111eea22e445b832f11c23bba0b3c0371606) (ReplayFast.packedGroup 6 0xa245688bff282501fe144869d006e0dc45f88d111176107c504880b27da17e40948b490fe622ac0468c0c806f211c41781bf006e01fc077808f037509160138d0313d507d618d8d7a8377002400a88b3188e46c43d481bb236222ac2008403188e2fc445386530fda1d0c0ca888912663efc05dc66b0ce206a405d41a7834e37d209dc1d50e2103563f68df4814313fc09d862e811f20bc0778245006e028404788d70ca902865cd89bb0022234489a86b5028612d2047c82f006e01fc23880ef048a0ac404783dd00121ab437c88d1173602ac3e587c9011a0f8c2ad80a100ee07d406a81988563091416b808f04c600dc03f81bf108e0a242389573157a002400a8f7d05720ac21a1c68d15910ae6004801511661ea456584030802275c0f887ed0e3206c44db834306960d642ed82b886872224898835d066f09346f78c270b5e20b216bc08f105e4a2c19b838e811f20bc04782d71baa01fc01b836b206a0b5c0048015105e06fc01b807f011e234435a834306d60dd41e38d1717e22a3a1bacbf1157d0dae01b800923610d0e14482ed08e20d0c756868d113a2bcc2218ade86872fc445389df15e62bd45548ad50fde09246138a570b5e0b2a16bc08f01de4dda047c289037e20bc1c788d1011e0b5c00881c106861eec3d24343905e023c077807f08e200241b5921300ea161c1a1436b905e03bc3e442d7851203bc03f8471037e20bc28485bb0b6a1e943e6887b05ae21b2047c82f071e23440478245137603bc03f8471105e1f24a9d836a848b00dc03f800904890dae2d9886c86ab0c6c38b408f905e0e3c46380ef006e01fc0df800910e2023c0558245a3622fc404d408f85121e941c788d108e200243dd8635011e19240fa801123621ab42e38565020652cc05f84650aca156c45583f504890c3e0698dfa8577002400a94c305632f1c56441678a1204ac1c44113a18237d457940ef8fa600dc004849c80ff00dc004807f01de1f4c1448ead114d03be144807f161a05ac41780371f7e059a03fc0ef022606fc583807f00120ef44538009002a0f2c1de89e30fda1fbc455827d8c3e147a089cc8f00fd03be03f8037191e2c1203fc1bf006e20bc004801501de2dfc0b5807f15be2c8c59d811315e501fe077816b037e002400a807f13be2bbc57a86b71bea37345e387ed078901fe0b5882f16fe06fc004801511661ea4423827d110e1804304860716da27ac5928df520262f1c3f682d5032a069449589b104c209346f78c270b5e0fbc41683771d6201fc1cb80f084fb00dc0b5882f16fe06fc004801505621b0c35b834904f90ac64178009002a1a3400480150cda1cb45e383d5111103be0df803700122c141de8b0710ba2bac4f180ef160904ee260882c81df1d0c309909f1112137426a83d307aa0f342084037905e23644648289105e23645c88037037e002400a82b1137604ec423882f037e00dc46c8d71083e0ac44dd80ef0bde2e4400480150576277c5778ad515d62bd430083910e862144444834b069a0c3c45390930fa61fb40ca887704c21e7427f8aa91d560202187c0090d26005215dc82f11b235c45c88009057625449d442bb837e00dc6b882b11376002400a86010d260aec1a48bf126790aee2ef88aa83471e74026864f232903be5c88009002a22cc18780ef0576194c0d142bb910a36343a189f7177623ca0d1c2bb0346117c57642bb886622220d1c4fb0f4503be077810d15c22b5c2ef8b6d15aa2b6456d874308fe13ec77182bb199a309c0d183510d921c342b6430f80120054077810d061e276c37f430f80120054187839115d62c1c58081138692044a187c2890012005409dc03916562d24089c601185903be0778101851249c45738101161903be1aa830f01de2b844ed8ad70bbe2b545468ad90e8611fc27d82bb1dc633340d18113184e27ec36483510f62336c09d430f95b60c3c5924355910e18045778b0107f622ac33483da81df0c3c4fb80ef15ea2c94364834911e50c3e3a188890aba10cc1a4836b199a2bb2181c2890fa90aee444845f194e10ca158c82f11b21bac463427d9b1a22220d0c5e70e6e21a40d041bf837e2364417827d2756219213ec1bf11b21062122c19907ad06fe0df882f2259083e30980270c6d06fe41787f30f92151c35a8009002a46c47fb40a1973602ac15a8011071e02820ddc62d25c5059e1448009002a2cac30087b51d5a19aa050c5650b76024e318863e806f236405040218512042444882890012116c01b8093048a0dd4529810902ce398c3ff83a7074a0d542488c2110c606ec1c780111dbe09f42e1886b11da19040108b4916a61bc46ab40218042229a049c03708b6002404b83e90616294c04981bf074e0d5443140938512002401b845b012e0fa4187928b0532024c08481671cc6005437388ed0ffe2b3c15888a70d1a39920b3c10900120b8c0b341bf85120424448403788b60e2411f81090012083c10883f3006e06fc945880b1161083e15d810908b60e0c1c4823f04b6284410783a50922202c52b8aca85770a24084845b07060e2418583eb06aa2242049c093012e116c004917f247e0c3c1f442b19dbe1ee45664245a8b60ac4261420f85c6116c1c183a50212002400a81f71ef9042615d907708b604241c4830b041e37dc714800911660c0c171825b2362)) (q (ReplayFast.packedGroup 6 0x168456640ff81fe05ac56240ff81fe2b0c55e84290c020bc4148908b15150bc6214803706822374225888b23c220d42f38ee310fe1e4455a42ef88ca237422983350b3105560aa8ac908e2275c2148ac500f618041a1866b005e37346fa8e0511562e7425e8579078a154c4c882e482ab10a41a188ab0c3e2b244238429068647a44558df505aa275c0aa80fd020a2a2c5c183330d6a0e3c176862082ab275c56484291bea1fa41a188ab05aa06544c381a50c3a0bbc2288b9d02aa30740cf42ef95921144423847113ae10a42eb83430e2e37d446788ab23d22e740e482d50fd21ad435e8a2302f205844689293032a0f14008880b047204147eb82f105e6071c1778785028622141f045a1a32e10a22cfc8dd062f0c5c6078ac4862f237418b859f11950c5e5528abd26ba1ccc56640ed81da0c5a2cfcabd0dda10a430086b5066a167c1df91e48b3f1bb422988dd0852180435a84af03da47922ccc38b218a271218fc601063e1f7c6fa4597909e15fc429432d892e0042188ca4f06220f1a096c6d51b3e373a001c7870982234c001856c80bb04b4196405b80ba016a2c8c3a3187902ee44380ba811b02ac04640018fae00022c4c0712a3115de32f86b0802f197c00b41698cbe05a22b5c65f0ad5005634180148adf1a0400a4569a8c6005206dc0db0029056e0ad80148ac7158c00a45678cf200520aec15d0029058e0b180148ac31bcc00a455d8dc600522adc6df0029156636e80148a9b1aac00a454b8d5200522a4c5670029150637780148a73156400a452d8ad20052295c561002914a6011870089931a4c69e41b38b22132202dc05b0365119e00384668a4b1a4c37a4523a34614b228cc3fd121d144e4728d78875b0eb45bc4441888204a2282c39f1919055e2c181568a070e9c63b40e197a203820e9c3a703a506d625a81b480cf1e5c03344f5804e17aa012c0250bb513be226921481ff236c07f44e987464982273d0f3185513760c38d3e898716242fb44b591b6291a251c797274112761db86be829319140a4449b8f3a27a224bc6411c351246477837488c74edc6884387a4da0eca061c67d0029004e33f801480132b041ce8a8b070e01ec0618ac300122b4c009900c80130e1c004878d08e62b14231807b07163542061c387158a118c06143879d6e11cc560839d1516190c92140c3959211cc1c5861d00f618746e780dd070e329c20f878d1806030a231c61d00f608fc2318ac309f639da231cac1073a2a2c30e807b00262b3c2318c0115a5118e00480151d6e2b041ce8a8b009a2b241c5917701ba1a2467b8c1518d50e0e342801484df13ec80f8f8d105220ac13742bb84aa0e1a09ec4590705004e5608021006e2b4c009864f0c9204f45644013804200dc5698ac108e6004c55f82bb1086109c00a86b522f62fa456290231591004e010803715a62b0475b847300262b240dc813d9a722b12009c021006e2b4c2398eb70f3a27a4026838b030a24542f78e4300262b147d295550a0a170409e841f22f60b6e81e80148577008400484731d6e1e744f4804d0716210c35a8f0100f624542f78e431f4a15142828d6f260a13ba0c8c01308e62b0400480150dda4a2c85e8abe827b11cc1c58e8912120b6c09e401380260084560839d151611cc1c58b8308c636f2009c80b08e63adc560839d151600840c28ac515a622e445b8d6b1412107c35a8abf002a54247d288af0ace481c009883f22ea2692010cac1073a2a2c75b8473004206440c2d02302b2095c2484021830a00545648acd08e600846f68ad28043008415d4191830a1e345628015159a1d2c560839d15163adc131847306c2126c8fc8fa7104620840108abf03222b0c27d8889069e1e1c65386cd11a506165668009030a125c569449b958a2b0475b8473002a2824569802129860e745458a0915a62b3462b8ac30ae606463ce89e911b2064224bcacf1d1600020c2cacd15820e745458eb708e60e2c0048ad323f2125c562849b030a315c56141858a9a013472185ef0c9e46542a286df0b76170c26695551cce19fc39c818500ee139c9a3449b958a5374564449781fa3824657449181fa0ec41c242f984060be21c0c63109450a261c083a307563bf2016c289005912361448f8888e70a24ab9446585121eca22fc2890f6900e6144803888870a2492f443585121962219c2890de10826144820888330a24a3c433385120cca1f9c28929cd0fa6144938687930a241e443e3851223a21ebc28915710f4e1448b40879b0a2458643bd8512195a1d9c289169d0e261448ae686eb0a245a9436b8512239a16bc28911d90ae61448b1c85630a2459541bf851219720ddc289154104ee14487a082530a245a440ef85121e9206ac22528d9023e60d844d086901fe144807f16821a7401b837108e2023c35a86bb002a035440588af2a56497a06ac289168201fc0478289168200dc1b886bb002a1ad403f869d14062fc44558ad11a2210044a79303076623545a491a3094a0bb423980112a12058ca06848c811f0a2434e803706e211c45f88d1118ba22ec573841f1eb603bc0478571213e0fd45689245078e223c00a80d51b8d023e144813b1406065420088aa80ff0a245a0869d006e0dc45018b2b0f6a04ec5f88d1100fe005484f8401011e15c40ca8f7701df3b9c15e8238811f) (ReplayFast.packedGroup 6 0x7ee67a82b083e33aec299407180ea01c42bb41c39a120ae20d5c54b0a9a01da0c8c5390185063647283ae82eb152c2a68a6311ca391444082cf10e905ae0b1855d0add059e2f3855b0e7905962f78d6682c31e44472834103ca30cc3e3415fa4f617b47004155820a13a20a2c791108a21e418a8c388287093490841098976433207fc6bb0505016e02d924881d3151c06140e3888a0fac92b924f095237dca9f401782d2005c06940cd9b2e0e2205ec1bf0c6902be2b08541002101e66f7850e80df1a7c3cf406b8186506c00a405b8eaa2f12021c4ff1fb100ce06484f4805f42f4585402187f622945858d49160d007600e8acb004200dc56791810851008600e8acb013a2b042148021008600cc0fb802e80872b3456581f113ae2b3c7d3923314ae1d840fd91c500b6330c5d581651a16087c2a789431296254c11c826104a20a840a584250c120d3405780e9017900861e7809d004100ce56694c31995007600e809d15822afc85e8428803b007401b8acd013a2b041e789d708520f2c010810900662af43ef87e105c62b241a188ab08061f0417b81a51266010c443835d226209341b7842b08ea097c35c8710808717845de834d06b602ea019c01d085200be45382e30685007604e8ac113ae2b3c00e8033157e00bc56681091d161d2c7098a0d157a229c20184010afa07cc3dc83291bde05d2017c033157e00740178ac9079e02745608acf13ae10a43d48043157a2d646f7810f21aa3dd42888ac507ea0654373899100d6190c4688b83121a12cc1308525229d01ae3218dea808700cc55f801d013a2b0456789d709422e0c5ac845b0f5210a42fd869321aa3dd428883f5032a30846f589910286057c336867109661b82019c09d08524f6486a401d80661ad47d38acf1032205c405802f15920f3c04e8ac111a2107c00e84a102c22afca61819120d2226200ec80b0d6a234420f809d1582275c21484730d260074453825f10964ffa019cfa7101610a434985fb14ed00be04e8ac1159e275c2148705005e2b0c0358ac50066202c7d38cff02d500ce2eb8eef109a214c18e803309f2010c35e825d120a01bc21081d71fe2545a037c7171aba1a3c29a40338bae214c18e94911dde148428e8ff1227a313438b86bd0d721a3c01940438bae1c543458420805f02741e7870500122b0456789d708520334021806f01c62a9419280ff158a01ec300827504ee00bc8bb82470f023bbc68582d300f216e434781ab050d03fe06683cf013a2b04567806f01c6013c55280430e0a002468d823f04922af407e81670c75038e0218429028a02741e7870500122b0402687971516075c08e80dd01c61a245f38d1681c71c14562807b005e4a5438a406f819a010c1e7809d15821c14004853100de013454581d7023a03741de809d158210a43448c451a2d033621483cf013a2b0456781450e0a00244eb80ff00de1e5c07186491516075c34484891462345c5ce8717019a1ad42e485d50a7e14d42798507090612146a1841f07ee0fd456688d1157e2e0c6f5890c81c71e2c562406f813a2b0428a8755085201bc562802f09fe2b14300870500f60ef434484891a02184c7d88c6f021a3e2c494406f813a2b045678aa5064a1c1421489d7116619240e180e315160f242e7836124d2289c518841f07ee0fd455f893d14a637dc03740ff8852051438280ff02aa2b3c21481c30b9214f427985091a862b3467f809d08520d0c16b88ab29860634104c9bb090e08220e1caa5013a2b045678d871dde1f4c4058fa702d70b5c0c64155885205143828ac500f600bc279853d0b920d0c38740ff813a2b0421487970a8a1724344878b158a1c5c07f8f6e828b133465a40ff8f2e1c148308fd514f6151428380730b261de411386310912031c8a0409d81fe05ac567809d159210a46fa87e9068622ac16a80ff0c3a055455e847113ae2e740a286bd038609940d287031312097c38b88490bae093c0cf426583862a2c0a286b5159e02745648429068622ac8f480ff202605e455f87170896175c4688ac316de2e0a0e1c09d079e10a41a188ab02aa2af41cb861f013a2b2421481450d7a2b3c1a18b9d1bea1fa445582d502aa2af423889d7078a06941f7876f04bd0516214809d159e0d0c56483cf173a37d43f488ab05aa1f4c8f48155157a11c44eb8dcd0e220f140d2819507de051411c898f0e050516214819b02962e0c7e040ff82aa2af404e8ac908e2275c2148ac500f605148bb80ff159e0d0c6fa8dcd11560b546a740ff813a10a401b80ff15990556214809d02aa2b3c01b8acd02d603fe56489d7158a01ec18f409d813a03fc51281c281ff12d404ec3cf013a099407f82ef938a0a442324265813a237418b8ace813b0f3c04e89c501fd027622986ed111623740f6809d0bce1cf422a891f08ca03fa04ec88b08a61bb413281ed159e0bbc322809c85df167c2148ac50c0203fc1e782ef0dda271455e89d70896222c8f08265158622243a6823284cb178c32788bc81ff03fc17882f281ff2af446e83cf13ae10a407f8aa5071e4784225816b158a0444972880b0bde290c46694fd0d6a26b46aa826515150e3e2148037159a2a945c7841f071e3594562438f806e2b341cc880b26b50bce2148ac5157a275c567859f083e112c44591e10b3a23ca178cacf1072))) (q (q (ReplayFast.packedGroup 6 0xaf6037803280631a2435d85fb16f600c4309866b057a416c25b885e81e324c407845479e0a0dc2233c46704322eca29fc88719820d62018c69b006102c62fd80b08a7b2c14a6e8b008a6b10bc8664531816a0c4405743f78bfe17f40ca8183130e0b7c5d9846681631854058905086cf0da41b340b5949e03f405a4329865224f418083f68a4306b40bb4513958a47e4504450f8bf20c0a25fc80b063238da25ec39115d112d62ac90228967439c47b41858792061475b4189835e0622251c5590c69120e2ac863883bb2be44ff8ae52a860d2488a81dc88ff120c79b847e894307c40ca448b8022121e35a831c88ab165c22a448589aa1e6a1a9c74306a511d64fa801088e71574008446582b615ba22ac8f710a5114e1cd839d07222acc54d818515c110ae38286f6884b22141a582230ea110860d784d0880b43bc06c907e87ef0bf43fc439987322c121f7c52b011a00521e4cac1073a2a2a1e0c459038d0ef656989cd15890ebe1a8827a87332d0c2138af283df07fc01241d597a211f423f81d5256e2a8a0eac8bb1172301c8b282f509a2075c0ea81ef151d074623e847f039607421c7cb43160a2e846318ade86df1adc35d8b2c86c7146c5a5435b8a362cea1a1ca93073a2bfa19ac39b15622ab49908aa886632c3c1cd8aba81e709540794329835e467a0e8c1d10a690c7e32682b0863b1524061431781ce27f20c7c5e71d1a2eb415b818f081616f4841873c85f7006c7468bad00e615aa178c1eb091e36aa177c54b035649ec19f87f705ba12c2147c7bd0f7220942a8428d851a0a3c3ce805085d701ac1af42e78a561f3a099c13304ba484449780f085c714b43e4427983c20c5a129c2af14260b3a0a6c2af268a0b3c2b38798829737bc0a5874d04f1052e6f787850f06093c12941478296051c0a681a5036212fc6f782790e9a13dc3c142a18d4e0692118d1d1116e0cc445c419983da0504167819908121ff20ccc1ed03560664295925b007601da0ccd4770022157406141418a921624150401980320f3a056c81d1035006655e801d15a605045678f7100322b2c1718c2480332af42398019015a01dc0b6801d15a605045678f710332275c23885111e160f148e4851e815b2af400e8ad302823dc405682e7159902b655e801d15a605045678f7103320fd44eb8def1e16032c45c8abf083e0d8c21f8deb0f0a1e243bb825d0e9a13cc13c80ad09ca1caa00cc465157a007456981411ee206641fa801908e60cec11882eb05de2b34157889a85df2af400e8ad302823dc41734141957a00745698141159a47e4173c2e317e905062328abd003a2b4c0cc83f507160504239834114da2b24423810d08e21ea41738f5b1c42032c174c235135e08e434e8cad05aa017c3f8901305563572173c7a908ca2af400e8ad303320fd41c5814108e60d045368ac9108e275c23891070d3a32b40528f5b1c421fbc11c819507fe017a171c36311710b363e4953b0a5601da046c163115e02320cccabd003a2b4c0cc8acf13ae22ac35286a7059a2b142fc8bfd115247446e587eb0e610b3645586930d0e0504239909f159207b432285590e72172445586a70d4a119455e801d15a6066456789d704c611cc23888a923a21fac29d8f7110a506660cc909f1591079e45b8d070e1d066655e89d7003a2b4c0a0847305de23940f6841f1152435445586870b0a1a9c0b382cf23c22afc45d8dd307b23ebc45c8c0703520bec398401982821194239838b0fa600641a0946f1592378c53641938ebe1d943a482d1004905064e283ce81a310cc3af4067923243aa00cc019003a481a01dc15d13060664068852d0029006600e8ad3003200ec3f98f708077006400e91f880332af44eb8465003a2b4c3e9826308e611c400c87f31d4a2b3c0b682e880330c74232803b15861e5c00c403b879e2af400e8ad3071611cc4e2841f086e2afc0338acf087a0d943e9847100762b1445b916f05ce25cc2b9884f21c60b3420240679006079c205886e80770f3c00e8acd15a627143e98473159e339456481ed0c8a0b8c42688b70b921ad4a71873880332af41e78465003a2b4c21b8abf138a00ec239838b03260504562801903c2079c0334193809a0d0440183c103ce102c3844141879e11cc23289c50946013400e8ad3159a2b3c6758ac90c9e223440240198c92013417883170282004400c81930e110c7600e93ba862f03ec178c6491ca104e60268797027100ee00e946f08e6119455e8ad300762b3c4eb87d304c611c41788acd1d4a05b47b882e885e701343cb85e30c9e38f47548e1485d322a428882e9109d0bc655e83cf08e6119456489c503da2b4c01d8acf13ae098c23887a9101e42a417180770ae232643538e1326c20ba68e882cd0a750b8e569880f08ca11cc1c5833b05d2360c253403b8fa611943c888030fe6007401d83cf08ca11cc1a0838b138a144c564403b95a62b340b68473157a11c41e7839713ae47ac01d88a926264c2471082c7057d0a860d582958a92156c06142878d8e1b1445a8853292244a44aa805c84ef1aec346819c84eb14ac0614067938a1924232804d08e60e2c3cb806720c229ec2798011066a316414a40199ae6006203dc07b1801099616783ec84a33bbc128426184f22672123c48d1ad5089e06d856e843f232c24588350255) (ReplayFast.packedGroup 6 0x211c4eb8ad3157e0ebe56188a711560bdc1fe83ff18ea1c4a1d5cad3008205d434391ed1f9e2afc4eb878f0d0e139456682f7914e22ac1ff864b0df508d6577865115d9080e1d590c082eb05d40168fcf0eaa211c4eb8ad3157e2b0c3258c75232243541fe83ff0df61c4a0bacfcf0eaa211c101823515a62afc56094c302e908d610180411f9e1e3c01684e50a262b4a101c0411f9e00b48f881658c8217bc47290390e6e07ac0ac8803067205920bac427158a275ca1788a910a205d48d6871282eb05c456289d70ac250bc7bb94851a3e258c16c8f1481d3229c3db868701d100b6569823500823f3c4eb802d158a1584a428d1f028a2b048e18963058210040d588a90fc246b4566838d135105161e58144805b08d40208fcf02ea0ebc8f58acd0e962b042ac861d13ae1c147ba91c3117222dc65c841f135210c481184d1005a16a42d687b70f7e302c17b8203118905d61e580411f9e05162388175159a05141828aa483c7180c26840f993ea00442ae81e301f20f020d1c5ef03450ebe3f98141011a15642b783830a9a06ac29682cd055e22bc97f855682eb1fcc0a082cf07c222bc0b5854b029a06aa0a2c18d0f22051492d854d100605d211acad3046a0f3a16ec8e50f220d0422784e485931a1c2fa423580820b742e58705108e275c55f8ac50ac22b0ca42864b285e13ec7bb8d1f199a08b412f82350b9e0fe449c899f07fa3e642ee88a90a3a0b2426783af07bd172e16e80410b96530c4eb8ac1157e2b142b0842710a222a432591ad0b9d13e6472878f0bde1fcc272816503ca157419f84f88b9723947e7878f0bde275c55f8ac50ac2521468f864b12c60b040b881ab159a13940f2855d0e7913e60d5873c85bb3f3c3aa884705ba530c4eb8ac1157e109c4288bf111521a941d5d1ad219a1c4a16ec61d00821c147e782dd07562afc56191eb159a1d2c3c184f9116e22e4325843b09a10eae47285592852172c2a6880285bb01044728fcf0fe6172c55f83ab154a513c55e86430bea1a1c0d588ab067e0fd416e45f58ab20a540618fb90a5a18fc0828f8102050eae55f87f311ca1e441a0918709ca202c0f2864316e612bc1d58abc8b9723942ac942902ca0cfc0d54279a4b601dc15385ca828b0d040c688e524b6051440181eb02ce09e229ec8e502ce317c25744e58fe6179a0a8cda3160101065698ac900822b4c56481511dfa11c434e8bed11560fd49078aa505060c1435a86bb04ca2b320a8cad315920544020cfcf0eaa211c34e8cad17da2dec4558f3505aa2b047ba91c3008208e438989210b063574309861b03ae33520a8cac902a20a66238829883cf1ad4132415182a2079c56443e1811a537c3e587c9059a0b8c15a85490816183a0f3cfcf0f22079a1b3c65907c2099c92d85630a16139426541e78682185c656869d17da1f4c5bd88ab1e6a079c1fa86b504ca0f845668abd0e9643341b38ce087c311148b085f484cb02341c1854904c905460a88ac88533368c562427f9b462bba0a8c47102a2275c55f8acd0d3a32b414181710fbe1b1480982d9219905461a08fcf0f221d5442387a90fe6275c55f869d195a185c5bd901311563d6c32583f507fa0214116871312b624e42c18d5d04fe184c0e488870bfe46640a8841f18be0f8414c8a1288eb14f4584427f957a2afc8f093e3086e299c77287a91f5e09fa0c4d0cd19e60624670438d82d6023414a8474812f025c418876c8413421c104838c8cbb11148b092b307d6379c0e684ac8cb3284427794b88caf1fbc3a946178d76185a127ce23049e1fe2326c6b50705192604683ed28320b3c31ec0af0c7715241c1427f849a09fa31bc45b242e44d21dac0a5220e1d0c3be863722ca10c442883b508fd18de3a1829d014a2634042840312c249d445546338bfa18c61ff91388bfb01a43a1829d220e199416c8cfa8bcf2394457887710f2179c2fe462d8ab22d7c0614629923645b40ca437b86f645ea170c88706a2347c170823504be38644cb89c304f518863f48697114d187e29687d08c2f37d434687d303cd183e48680108c1b2394a7781588c13107c706460783d609e20bcc179078917f619c80108bef097c0568c17208d15462fd855084a312ec0d2829d182e1ddc4a6874f04a117d64df92b28be323940f68a2f0eb115ee1a089d511ca0eac227828d04ae15ec70b42fd995e338486682fd05c117ae34982450dfd02360ae8e25011917a62ac86410bde50a439c856f11ca50aa2f1c80b26e5176e32085ef28521d049788158884b342444488270849077e4728897068227543e98e25101622bc0ef809e8bab3e5445d42d38ec6146c16981ee8b9f347c4b145cd818614b41134279881609e216ec2dd09591706167801103ca12aa2dfcd97076516ee76f8b7c8b43168457045b9990e0e0a2c4c45f1a4500d601a8b1e889f079422784ae84f30b3c256414d829a15242c4424181fa16e413c8c1b048116e63248b608b4b1b14099c3490e86192c444915b0bfa04ca2d0d32b1ce5167e2eb82868b2f165c5524593815e164a2ccc81527ed165e7b88d2a86f70dec33a4593863a15bc0b180108b0b2bd414f8aec86b7131c1ad457da79e2a922b9d0ab158915c617e89688ad72a0c2ab456789de00422b0c5f9158915464bb89bd111104ae37586ed02564a422a7d15b09e9)) (q (ReplayFast.packedGroup 6 0x6438284b50afa300445c864b083e10ec13384d10a5a16748dd87d309d5017632082f3094500ee2858565099617ec3498f4c805b42840604005823a00343828471001200b44eb801d15a63dc40008bd3116e06bc01d83bd0c42415c0758abd019637bc12f825d06ba25948e58005034a34ac34c874d1156154c0b98670800b032c11c899912ba097c4b2825d1bde0d7431080010272017434c8853115617640b9814b0ce200142a940eba0ae18845e983cb08e20d848b0867515164d5442085fb0d26453c3f588270c260324294403b823a003400e8ad317a600247b888b7035e000456689d7005a3f3c01d86d30c5e027455e80cb1bde097c12e827b06b2181407582171111027620f83cb08e20d8404e867510821f4c0a7403b97a622dc0d7841f00022b347e78705158a00ec552808f157a032c2e8408f823606ac2a589ad029900ee5e98001159a22dc5628511035e275c7e7870508e2098c01d8a8b02822af406584d1182e0a74a488883104e023a0a0c1410cb1053e0a084eb002214ac0b193ae828b030415781aa827b1904241411b8ab215bc0ae859304ea0a5413c402d823a00244eb801d15a62afc7b88bd3116e10ec0168ac50da60802016c11d001a00745698001159a00247b888b70d6a275c55f83a917a610e421d841f005a1c1430e84d12046167460b91bb053a1ddc54588530fa61d343a784eb0a5a099c2ab8aa501ba09a42db88ff023504e640a91d1011d04760048ace818305ac14a8010813b0f2c1768dd50cea35d201dc3bf03da06643fd8ea50356102c01d407b8daa10ec45d400d95920274006807b138a00244eb801d157a2a2c5678ad3154a30042cb82490d8e1b144418885172e0f4204ec09d04c6003403d89c5001211c451d8f7115922af45458acf19d222dc5e9843f087a1b1411c825d1202262c2cf82870096067c385836d023901ee04e807a817b312c8bb8ecb18d501ee006800914760dac4eb92071ee22b245678d6d0002300436c8acd0d6a288c55f807b0cba0fd492d88ab0d0e09d203dc4450cb2099c2a085630a1605d405e400d80f6003404e80c0825b043437f40c1801228ec564800913ae3dc455e8acf154a33a445b8bd304921b1c362843d04ba097c4c58fe7029e067c0d285d71b3501ee04e8471001a01ec1e5800914763f3c13189d71ee22b245678ce9116e2f4c562814f050e167c2e48707158604e445388ab099a0b141e2408f834a14ec118885280f7002451d802d801234c2006c09d001900a657a8c6515e500360048a3b15922b3c03d8009159e275c8b086d9157d002600e83cf001200b400c838b15a600342be83c9068223947e782dd031a1e4456680c1219a107c25784a9250a07ac20d889717ad00365698029158a0024382802d00320d84423810d001a2b0475b839b1f9e04f456184fb025a023c36991c302ed00360868ad300522b144eb80090e0a00b400c8361108e00345528fcf0ac21bfc7bb9485028a347c55f864b04be24d411b86b5286e2b0c27d8d27140a124c0d2856d1f3209ac1fe835129ee0f6a11bcad3001200a445b93dd09f247aa060c445018100364728341005a0064148891f03da317c00687911f9d00261e7802915a62b2401682990011061672d88ae813f2bbca4d8aed011f04b41374029879e023c01680190716061447285f10afa0d045698fcf0f220b740c6802923f20144a638e39108a01dc3e981eb013d00a62f78641112e0bcc2bd8775005106160c28018811f0f3c01680091f9e08dc2be87910682023c56986171591023e016838b00323f3c11b857d00120d0412a8791011e01440df94c7015e18d431c8105274d023e0168019001215f4182838b06820954179808f020a040c0ba85630acd095612a8c88811f023c057863e860b11141b342f38a0e142462f8266846f3f3c016800900320e2c07e9161011e2b4c564920f0f220d0430b818706821e4407e80af0c7e3bc462f85c30a1616d443d880302b60e020e3d0131c3e2632047c0090032023c55f402d803a00b20bac5071c6105966bb8af282c322bc3e4413d8f1e17bc32781a3047601341d885c3111a555403b81e905e50106082813c805b2b4c0208175079600b44eb8ac10d2617ec45588a70802100c8e1905b02de022e314825f0b0615e449a8ca280832b4c0ba802d00823f3c0458ac50ca20584561408b93ae11c41e580411f9e022c56181650892071c11b41659f9e01040458ac313ae11c41e58165046f2a2c2fd90d5232231d441383c4838f1ba40f288e50c8a03ec700873b038e17b40c5857682cb239432281ed0dca0ce439492c307ea1c82045c3ab011505860b2804108923f3c0b081e50f1e239486a919107ea1f4c2568319067e2d746f5890d046e138c3bc416581161e3c272851511ca11c41e5816523221f4c25f8a09164e0c14556416591ca063444b834113aa496c401880b0c1222e2045c78f11ca05941a383df009e022c1d7925b092a49321efc1650c821e3c2f788e50a862234284857700220ce430343af91ca50dc0f6872902b10d1e0b2864111ca06341a089d50aee07ac1a3860682eb05d48f8802c82eb2b4c0ba802d00823f3c3aa884713ae2afc34983c1158a0ebc1d5c1e511ca17bc1d543c18d2650bc8bd8f770a3222aa1d5c6e90c821cfa0bac3ab02ea1a1c0168fcf0eaa) (ReplayFast.packedGroup 6 0x7e3a18ad909b62ecc55382192176244400f4203800a23940fb83b70682090c1778cd100b902e654680b9049a299a03cc7430efa311c06f847100424dac56a915b03c601e445388a90d4e147a0f1c27d21a901e600281f70fa61d0c38281cb15da136c5d981d5151e01440ef8aa9084a0d0412185e300f1077e10c90bb04c2007a0eac0050ab223940f683b90c8a0bbc39d41cb800a15640fb88e50c8217bc1d585db0e7e017424f82ee81bf11c401081cb16962cec57a89f715c24244994864b1c421b647ad834914ce3b9440f88ab05d20da406f41cb8042072c51d8b43140e2bf4574874323ce211c80991a306921df40318195049e22244dc833705bd072e010861d0e862f2c052877d053a058c31981c715be25f41a481c9a22a13420b6c00503120e8c0b64045896a07242f4854d1c4900860228021169604665838af513ee509c018cbd317e221443528202804301140188021140e2bf4587819917e21f4c0fb87e30d0e1a4c5aa84b50bd217d2075c3fb17e2214435280691e0a35ac30188c108f9008602280310e0a18743a19107188e029414e80eb0c6606340fb811919f22f6c01081e2823318cc883818d0fa61d0c3be861d023207242fa868717e222ac5558aff07fe0fdc68441c98c8202dc2518483115e1424283944d0205046600285170e86098c1d283b502322bfc2fa84db17661a1c30d8215189222aa08cc6410f3a17bc05b9289065903ae0228743053a02943be8c47220e00c438283610c3a2bac0a0862909763dd425a88bb0dee06c40f983f7151e072c0d6898b1112046423380b31225011600280310e0a18740228b4b15ea27dc32580eb168e458c1d48bd3116e107c21d8479287503ae00281d51566192c4fb83a30e0a211c2f888e512462a6c07588a7232222a434386a50d4e15640c483fd0e7a018c58b81c9133e1414308801e81d7055486a905b0bf603ac34983ff07fa184c2c194ec83ab192c4fb87050c3a07545a383a917a6300420f843b08f232520eac00509de27dc1d188e50682113c0cf8011114e4644454859d0d0e1a9428c829526f506be2fd8693229e27ec0648460808b00141d180310e86311c3be804515fa06643f18b5502aa17c42fd8693154627ec444835108c1067e002892311ca0e8c227805c83331d0ca43818c80bb1f4c0fb88af10f90116623874300621c1428b910700ba026c31984b5031a0554abb8b8b0312277402284db176644cc85d8219122106260028641016e36942514155800a07dc1d188e503120bbc2ed405d800a441c6238743074600c426e81550c660174028818d0fa607dc0c4813b13ba2ecc10a829705260cec5db8946831b1d0c3be88a90a360ffc26a81950c1607c20c4c00511ca0e8c3e981f702db0bbc2fa4155800a1d0c14e83a308e20d849b5818911ca248c1a08af7089e077c4578d3515d900c66238031241a4ecc0028743023e1fb43f7861d014a0a740a681c70c662c141cc853107f607520a6c11f15e652bc57584a5059500c60028031188e11c40a68b4b16762bd49948cad05061b6440487d30d762d1c0bf88af106205520a6c031188e18740a68b4315fa2aec5b58fab0e86521c809821307ee249c4fd88890c2a184c1a882bd019d05362388031188e058c03491070e8605340e3863310162e84789817f0fa6389428d860b02da1354250417f800a0e8c171802b0f921f2c2a4821118be0a22018c2630062047c90687e3188e4ecc3f783b515d6071c582403189de311c0188a3b16862bf45a58b6b108e0d0480991e70e86229c404877d0fa6195c4d9817f031a17ec24486ff13f60af4309418d800a14c405786350c7e06fc082879d115e55f4008417f8e8613cc179878309822c7c514882c8063311c238816300622e3465690131c3e3d6c32586d904be05d632b8b46806300142388163188e0e940ba8b3b2652192c65690131c3e3d6c17b88ab10121f4c018825f07ea0ff40d2858305fe186c0e480c718a20d7c62f8549150d05d62388163188e0014034834109de053431981c710162e8429880af02ea18d431f81bf020a00442f2817b8a92171a0bac0050e860e9427982f30f0e014458a823f2a0d058e9b58af3295e2bd442380a5195a3d6c4558ca500be2dec11c410781d618cc82d8ae121220d2421b8a67020e25dc195414f80d2071c558944f15bd053652b88b9047e107c144414b96962cec07fc68d01fd05069b589df15fa2bd442383b4803b278c5838aeb161e2c14004c069038d001600e8ad302822b4c1b08009000a275c5608acf1ee20c8c5e9842f0a223dd41284141800a00244d4910a815b02b483e8454823b1024715411b8ab20b6a076c6b501d1001600283ce81d710ec67d40ad81da011405689b5115605ec0bf8504815b2fe402280eb02360694056825f117244a42b8411b8daa1752088d4850b9d03b63f5832111520b4474940eb8fd2174c45385811e41027637084c8811f368c56d403ba1be097c80a81a48033415c3108730801b09240888889102e03b41b94005801a001408e801d0012481c5698001159a03ac01d8ac51ee2006460085730daa1b4c04e88b8807700642229161011e15f4133803b0cb103ae00e811d15a62afc0758ac513ae3ddc60086d5040103ae08e801d15a6275c1d4861d001a0074004811d15a600045668f71000a)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac31a863f24f6049c50b415b81260e0c06188d50316389491140938a5a3ee404940d38706034c061414b833a39cc9a4412d8a8215241c1831d01a7062c73440bf8d8a148a01ac005013611c4423801f006a02fc4478c47025a311c0a5810504de03fc1cf8aba817f001401a809b003e0e2c05f8105111e0014069854104f220c42a4817f063a0e0c0c58e24820b2ac41cf8a9881a7317c13d943b06163ef4189802b0c3e09e205fc005006a0c4452780fd1846140c0c680af047e084431f84f31f72170c3e8888f035d00d6002809b08e2007c44780bf188e034c0a58631020603fc01a41038bfa2d0a069c005111e007c04d80bf09de09ec1a0838b015e03140df86350c72142c125810306fa089414640c5800a13bc057827b149e03f40c3823f0c7e13cc28585c301a603140ad849d00ea2edc08281af9dbe1e1a082c3e504e902fe00284ef04f61674447834104c60d84238879d048202fc3498273020a2cec4f98069035d04164048baf020909ee00294b909d104162f2883110f502fe002824105e61e7444784ef015e18fc08280110b3a17940bd80bf1016187413c8b3b16864fac0528421117102fe002817b068221ec2e388070b1a158c24e90ef017d09e634e880882f720c40bd427395462a6c54c83a112d61a745bd80a5047109be4e78aa31532404c2fe426b8bf2173a10bcbdf042d09a620f88bb0a4d098645584fd0c35093e0fb8f2f1f6a245c127416783ee22a46dd816707f62bfc44f8b0682cf2bd43a28584826f001447283b9047a07b419c833f02ce12ac00881c10aba04dc1f980d723e50956576881115e909465e68956849f136c0c9423781b21272119c7e321b508764fd835109e9085e51d80ff15e60ea459f418d8a823ff208ac8e503ca157421a4113843a147a047c1131bea2c1203ecae9011e2b7a00fc005111e007a017c02f15f1007e0c6801f085236640c68217003e10a4459807d022a063410b801f085222cc10f8231188e08dc32986931a92184c44a8ae1162e133c119423790720a2c343880884632d1c4088b1a843f00140f683b911ba11442c886fc822b063410b801f085222cc118807d843e045411b86530d26352454d8ae103322c9403e80e70efd08de2148839112504560c6801f08522d1c57c811515c908c6002800b007e065a10fc00511ba0e8c2288cef0b224dfc2544217800a223c0c6801f085200a60148c47232207dc3d480590d1a404c5e382d50bf6453c3098583032a06c44c885250aa20d3c15683d5096e462a0f8c7170d7a1c0a0efc9ff0dfd011e00284290016396c02391910fa607dc6368b83075a2e0419941dd934e00a43468b3f160a0a1459d405980b22cfa0e5c8d90bde1e74327823b009a357c2a284c50dda50720e4c8d90256087a023c04700090636018818c83372f7c37f419995ea228c570418d803e05c601b816383ee054e8c8842882831df428f411998b60222088c5590c3a1c146e88469180e202c41582e30f961f24268852b0a92066c00882b3055206ac2328076803f0014447801e820f1f9425940b9812a156c0a980128143001447283a300e607ac2a68ba302ce317a040c815239500c64478004803f00c400f8081140e2cb457e8b4b161e1d0c1fd8bf104460a148608ccb0efa194c4fd86a71782195c0ca89b3014214ca040c031023200c400f8743188e1df405280b90c66071c04080eb80f653a44c640b995de2bac9ac8f750d22258a040cb0116460fec2138603085501e644489fb0e863e3c1a88d1f1ab2192c17e848505c100c6002801f010200c45a58af5164a27dc57085a1069210dc9f38bd315662d1c1a088e5297a2a6c005951324f60f04739854b0bda1ad41f940318102007c0188b2d15fa30bc57440318062020400f8743188e1df40528633017100c60408471003e1d0c623877d014a0a740188705017201e406fc07b29d2199205ccaef15aa4d646e58272806302943a1877d188e007c0b181c7006101e603c8ada81030014238801f074602045a58af5164a27dc6d183c10bf22cec7bb94e90c9601ec2e7820105820ff40b88b47035622a45a289230fa602e45d1807718be156c43440b991ca06ac29587c90b3622bc26184ed0aba07949c684348103026c00f8743188e1df40408b2d0ca627ec444948729d20d440ca84f517820a8c4c881f11cf606bc4e540818e861df4623809b003e145c05280810c464d7ca7485ce810300143a1877d014a071c01891070c6606340fb83a3033e239419c82ef29d21d0c14e91070efa0b644c688bb0336122a018cb230cf60442010c41f18be121c45d401f8042007c2c7808116962c1c57a89f700610206010801f0b1e020457e8b0f15d21d0c1fd834921aa21448ad877d19960f641ed82f91d610206010801f0102163c30e8c4700d2041c0e3807901d62b5a040c58f13be2bac56a81411f56020442891131319007e010861d01be1c1400f8b4b15ea27dc570810700f310dc1a480791ce5007e06f87050042007c5038afd15d21d0c0cc834903ee1f8c3f68b5522b622242fd85590396075458f8083154601445d9820303be2aea03cd0d7180e072200fc0df00421d0c28b9107053a01e400f81dd086e516200fc705188e441c319818d03ee1f4c2ac80a50a2e18740e581d500a202e410180ef0bce066c00f84370ded) (ReplayFast.packedGroup 6 0x239400f838b033e113c45388a90d0e06041fa84a90c161a9420f844d18be22e403081a11dbe026ca28877d111227ec1cf8351054503ee002892311ca07b451780610e7a152c0d5927b067e08f2030c55b08e5014600280350012007c447806100a203ec47c93cb020644ac44b4103846a311c31940fb80a2027e01a884700bb04342f54051800a018444783410012239400f838b013e23e402e80510bde1e7407a4089800a49ec4f3909727aa0c542404051800a0024447809f00ba007c03088f9068200d4472838b00a2090c45483f5212e0c9c0f293d508de022418a828d05e2085476f876126950176002834111ca1f4c44b80510486080c2ae805c813f001403080350012239400f838b00160a44297841f082649ec2a585ed07e61ad42ae846f2562389445d8afd15d2194c87c8b5080c30014030888f00120d040cf919080c3001444780090682067c01a809f28d6001400f838b001203ec1a080a111ca1e7444b80610a9643cc273849d212e317c06c871f0b7101860028009006a027c1a0801f0716239422789d5115e2d4444b888f033e03ec030858d000a2d2c00f838b1762332c10a83f505d5027e002801f0716223c1a0819f1246239404f88a711521a1c1fa83f302060c9a04fc8e513aa225c405809f1b06139a04fc00501f623946f1832718be156c04f40f591520fd407a4061800a02844f380610207156c62f40fb800a0d040f6852f0a7a152c93d4035800a0024472801f071600d40818e9b174e002c32281ed00a604fc07d86e5067212c4257927b083e06cc82a4103800a00d400488e5003e0e2c4918117024e040c018813d01de46443e98099033e21dc19c883104f504f60028117009e19041d58da5100204f4038859524f615dc103930e827b001432083ab1b4a045c027880111ca50a463e815918be3ef45d184e10055049e55d839f1545040e002803102aa062407785590142248c472801f0716229c454868707ea1cf407a8339067e123c13d8077287614e405c825a81eb21fc88b84a8806b00140048847003e0e2c447803501ea03cc47c85fb0d26040c12a8613004e1bfc1cb86310bfa2b82081c8e513aa225c40588b711721ad420f84e7285103ce002864503da0a4429780f3038a11bc93d85ed1a66415207ac005006a223c004801f0716156407980f500a2080c47c800500120144121888f0682239400f838b114e22a434383f50e7a0c9c0f2841f27aa11bc45c8089062a0a3417882151dbe376c5d98e3681eb00142ac80f311ca04f41d59429112e48a491a81aa81e700140af852e806b001444783410012239400f838b033e113c277832d006a51aa04fc0a103220186002849d01b215ba01ec00511ca0bbc14a4035800a00241a0888f033e464400284ef04f6223c1a0819f11ca062445388a90d0e0fd414a83271dbe107c45c8ddb053e38da004c847006a00240308031003e2e9c74d8463007a311c1ca814f15c101860028009006a211c131888f00c2002c01e8b1f188e2bf45a18ae9165a2d2c27d901306921d0c3c388890efa136412688ea807b0014005810d007a2cec56f897d16462c543d780a51b9616c40ed4061803e0184547839715a900f60028f5b08e2007c086800b188e0084809864b1c3e08e4155896b05fe0e8415f8349086e3eba010c01f29362bbc04f8aed11760d946e74009806a11c40048031188e00841b7868d1bea03fc3878b2d169615fc3a181a680432cec5798631020500260028035007a00244478b4315fa2aec8098b4b0e863eac3299335043a2222004c005111e00f401a8471003e311c010810504fe056c1cf80091565008601a8c47004219ec59d8af3164603ae68f94e900d701a44c64021807a00d4623801f071609e4010852b0fea396c0b04021804214b42a4800518be0eb42748fbd12110086002927b08e205fc035802101860d7ca1d80f5041900f60028035111e00f459d8b4315e627cc591807580d203aa01ec005111e0d8401a801f007a2d2c57e8b2d0e86404c3be80751546194c5b5933513f600cc67b4075800a281c1318471021a00fc1d08b1f12da13640d2403d800a223c01a801f0716024c13c803d00ea1fd429580f2807b049c2968549007903ce0799222807b001427780f3007a13a2093cc6108e2049c0bfc6870d66062c3268282824f00140108015001e2f92049c26306c211c400f810d074225ac4b7894104fe387c80981d91832192c11c403588e2007c01a81271d3604345d380d304ee024a069cab1072a2b7a049c031024e00d404d8c4701262cec0a78b42812700140938035003e3a6c0058c47021a026c23890130106052c35a8279017e202c04940bfa12202fc45c4093825a024c00d850d0c7e03eca37944c8127024c0694127800a00d404d8847003e223c030810d024e311c37f406191f2018456f8397153101868098e1f02b60e5c4ed806115c1056e70f9013139e2a6c030cf5b00c1049e002888f04c600d404d861d021a002c62381271676131c5a18b1515be25f43a1829d220e53a409982d30ea210dc0d6824d06ed049e002888f04f2001404d8035021a223c0059013024e020e6238b4b16d62ba404187430efa456c30d948703f1049e002888f006a002c623810d013611c40a586b50d8a056c093880b2122148c45c4127800a006c09680d30a1a)) (q (ReplayFast.packedGroup 6 0x3524aa7402980120434238807b008e00a203dc0090036007c01b80990043054c004401b800a223c00f802100364f2c00484290d263524048803711250086002888f004100a6004842910c21a4c0ef91911a921fa43f5805913ee2c5c2eb88cf29d207c2010c005007e00a400d8009085200843498733278900860048429046209543498021232235243d487e90fd6016457089f7162e06640a382e50e9a2e743d64029800a002401b888f02c6002200dc005111e001400d8009036a1144214802911ba28942c8938b07ea34da010c6932789006e0028009003e30c41b0826308e210a4086803f01fa0e844b680a7043e31840b281df0d2646447ff88ab0fd20ffc0d24009803e008403d8009010a0cc440a801b24aa30045f986d50da608042888081117212ec575401b803e008403d801b11390216585839b156d01ee002888f003e008403d800900f301e467c839d171501ee002801f004201ec2c7800908ba0e442af407b800a223c002826300124dac03d84dd01d501ee004936b004228ec67c842711761ad4042927e80d72b941ca8ab68027152c2ad85390025008601880210012007c035807b024d02fe54f839f156d01ae00280bf0e0a0084004801f26d601ac31181170aaa2e9ca2c89dd072a0392035cbf30bf201ac55d8b4b16aa53a41a98c050e863eac3f1826d1782034e259885480d753a403540bf8012008400f8a3b00f6002423880bf013728ec04d8b8c817f0434004886114760084238801f01de034c0a58bed017e28ec0a7916281df002451d801f07163bc420f88bb0d6a021600280091476007c1c58ef1083e22e405a916280f7543c1cf812e804300c4002808500421c141318009003e4daca2c80c5007e025403d80e5988e542c0728b731ce610dca74864b22c61bdc3a19107035a050c3a8409593ba2c7a042c005111e00841318009003e4dac042809501d7188c03dc5f9290a01ac5a58b55180a1d0c02b877d13f60092035cc471eee01ec100806b168d0256277815904f6025419695270b3a311c4ee80e501be4f149c8938b0d4a1462072c6930bf60ea45f040df800a0a542a4854d0a9608dc1c14085800a0d841318471021a00fc08b83a10c4625bc042809396962c7c1a98b54810b3ddc03d864b010900860028009003e0084049888f018b51641cb8b8a812700144478009147611c45c680930137368c3114093801228ec5c68c4726d6387c277827b0b3a192c12f8e1f202632b41008174804300140048a3b08e2043401f8093013601f493f84370041026e002888f0c3a024c004810d14764dac5c69459086e22ec36286c7188e22e4099916281270014447809b001228ec0498b8c813700140048471042e223c062401d8d2a0012004c005003e002400e858f00ea026c447801f01be0e4456a89db15b62b84a8a80ea81bf2bac5838ad70e861b6a04dc005111e007c04d926f108e037c1c88ad513b61bfc86080e50fa6044206fc005003e026c44e81010c8a098c937884713c61bfc08f823b0f3a03dc241409b8c3a00c400f809b0722177c32d409b803e49bc57589e3160e2c1456b869d11762dec2d24075897a2c3a00ec009003e0e2c00e80750ce60cc40a4925500622fcc00f8f7701360e6c34891c315522acc12f90c1290a195a04dcf7715d62c1c03480de80eb002400f80ef013601e4002888f18c2007c098839d15d62c1c03a8b00826331845478a9515222a6c0348130813700140778263003a0024423810d03a600c42f5870501362cb45a58b1f0ca613ec5028743194e2f0426085208137318408f91c301362c9458b8f770299026e8e18743220e0a7404d842707f63c1409b814d08563dd426d81a905a60f6a0a6c7050d22076a09bca1b18c22c44098d48500a9047e09b8afe81df00144478005003e002400e84dd00f2211c08f8c4701de1bfa08fc005003e137430e82630e0a311c08f8343026e0e7422991c3151e1d0c26d89171e0a109c1fd8f7502620b4c7bf84d0826f2bac58387431766245c03494e9026226343a882d9000e07f445d81a90821047e0228641070e4824251410395360e7458340ef873a2bac3198b0680f311ec587401d803e002400e8331003601e204fcaab1a722ac203cc01f24aa0cd46d18b048037001400f86730a060c441e3801b13da370c4f0401d800a0074004888f0d26311c8c893b3241a22fc3f787ed20b602940e3814c803b00740028009276601e4447920c80f3047c63087430fde1fb4052829d029a071c591867b00f10076004801f013e00c400e839d151e406c54c409f800a00240dc8311078e03f4057846b0c7e06f47dc838280cf22bc712887c80a3019c3698b9300a1019e3a186270a0213fc028c8890ebe1edc1a8834f00cd002600f8051013e049c00488470062311c37f839f156618cc554409f813e002201ac00524f62e8c2bb8c5f01ae284ca52835e8013001402880350012239400f838b01de3a6c5d3800b03da014c07a8a6d095e49ec20f81b30bda189207ac00506720cfc03081ab026e338c1f940ef800a014401a8009003e0e2c07d8127020602e4447800512462394077819f01e9040e00f80510716002407d8127006a00c405c8103027f2acc1cf8a9a8173001407d80a111ca0ce419f8061035601dc21a81150932004429c8013017203646334103988e) (ReplayFast.packedGroup 6 0x18ea02acb4b1f561d0c00483cb03ee2d4473e876125de43ac10c80a88043002402a88ab10120fd404689f50041015662380090d0e0e340fb88a903021a9402a80999dbe2c1c5a28401012901560fb88a91dbe311c00483cb0efa147c02a8b27012b0a74084409390120fd403dc08d283205141f84015811a005200fc847021a066c009800b108e024c0298847002601ec00f809380160434049407b8026002c423810d00f6024e5a58abb161e0cc45a191a3140e2dac453909311563dd432b81951206266c10d875d04320b7c309407b80f6002c009809300a7014c0fb8cad071d024e01f8809296a0024994800b188e024c04a8f750132100499385f92992173a04cc09f155902560a88b04812700141d38ef10a0606341f34091940e1bfa009c01300f7211c014c693021a17ec1074013801200a4009808127120024040826300f6191440486870c59020600283dd011a06ac00ac015018214ac41e4013800a002401483bb009a1e7432785ef04760cf42a284f3098a06ac20b801301063a1c1138225052608fc0408c27169502060fb80808107156406140819dbe1e74026864f0bde1514266823b09e61d7c76e8782802700143ce83bb009a0cf473680770236023400981a280f707dc454880903023b7c9a594870ec21df414f860b004a04d458c402984c6002c0868029010201ec5878b43213e100c041407b80a607dc00483cb115201ec404840308024ca49a48dc1072210b43ec8745234e088c01240538012005c00ec005011a014a00bc009011a005c1f8941907da107c604846d11720e0c0e0880b003902060028029003e2d2c29888a0803f00fc00f4075800a0894485403f801202344fa8017004100a6004800b108e043428a8029007e281c5a58b6b15d22c3c5a18075114e3dd484988ab10121fb432b81b107ea0234496899b0a7e0fb41bf90cf083e073c2fc85ff207d007629687c5003a0b3201fc0290016098c01f81f7101232b499486a70d4a4d246e08b0514360e4421687d9004a469a01fc0050012023401f8053856e260c8a887f505cd00fe0028009011a002c01483bb002e50641f68c0908da06dc1c181c10a5a0c3a014c00b0372126c005810d188e00a45968b4b16d6194c45394850fde433c67b8057036202cc8d24029988e005c010847510123b7c6e093290d4a4c9c3be8f8f02110086004808d07da107c22c88bb00221ad431d4017800a00241fa9151115652d43fa868707dd002e002888f0012008401f800b000a0ee4203842917d6112c87a94a5039a0d7c25380d703c2005a005c005007e00240298967004211c41e5808500522d2c5a38511001622ac45383c502fa27242cc400b800a11c40048021007e014c4b386a700522b840058b4b168e47442888ab3072a2c5c04283cb012222a4040851e81231fac10584d3087e53b2014c005004200fc004805312ce002c04280290129021612889fe805311c401486a7122e136c2388009079602143f188a91e66044c0c94085922e2adc572805f89b609243a18bc3184e456c27b818280a70014010803f001211c41b580530016017c042808f80120f2c4fb8b3b26522d1c65685d7115614440bc8716810b11c45c68c470d3a00a202fcb1b162e4d8c6a44053800a0ee42038445095207349fe403f804211c4086803f08521a4c00483cb2322077c6a487e90fd627dc0f1403f800a008401f8471021a014c0ef86930bf600241e58d490c2627dc58b84d703c61fac8c84053800a008401f800904c611c41e58053271207dc404938b12ae1a9c352851f049e0b448e59533168d014e002803f00420024029870504c611c4086813b012a311c02f86230bf2024c5fe94851a3e349c27d8a0501ba2844a2c80cb02ee020409c405f800a0ee420386450ab2046c117833b10ce0a5c091863880a7001400483cb08e200fc010807b0f5228ec1318095171a026c623869d195a0a0c5bd916111565164023859f17a5011e34e8f3500120f2c02f80cb047100a645588a705aa00241e587ed09b60982010c005001200a408588470772101c086804700a600840f688e5047a1ca425584490dca318437f80f48043211c23880090796008403dc1f7101252d44ab932926c606046e087450efa136428f4047800a002401483b9080e11c40058445081e259c023811d1bd63894633911d0249011e6238009079607dc4048edf11524ca4017c22303020502014c00500120ee4203810d007e14bc01480050682101c5f5844b11b651ca014c263108e00a4010c19b004100a6a5a81f7101232b499486a70d4a131c0c94021800a0024203808d00362dd4450841f03ce22ea00fc1f7195a0d6a00dc005080e1922004c005111e007c00d8047001210a40818029004200ba035cbf30dfd011e002888f003600242148d99003e011c00480370132054a023c07b00d6007c00d8047010a124422080218fc60082042c009006e072c00d8009085207dc0474047808e01ee00d807b0011011e00280470392002203dcd99085101ae00d8009006e059a023c01b001210a40ee802982e2002200dc005111e0014004801b003e00a474d84510716011c46e8a250b2202646f184a8808f007c00d8029027e002421481050d1a011c6a480be808f10a43468037101100a6002888f00360024214801f0052065c349807b00d6))) (q (q (ReplayFast.packedGroup 6 0x240068263000a0234040801d188e0124080801716962a8c5878b6b16862ba48498743290e3dd445581d7036207cc1fa853f12c20fb4898841f08fd0126048804113ea18f4008400d88e200a40048019000a003423880130092026c06080610356037c167811c80271a4c00988a68093002400280e5011a099495980f10d6a09a2006c471001a00a676f81f700120f2c45386a70d4a311c454851f0efa0b1c5a58b451dba4c4a011c0f7068217040f58e25012d00360069191001200646b085928033111c15a8118801b11c400680138bf61a4c00483cb1156184c16a80270b06078a006c0090fa6006400687a908e2098c00283cb003654145c59459018a311c08d8059017a004c4ec90df1a9222ac3f491d104ba023c1e28905009626d200cc0e5017e0cec9f8401380b202f44ec80471155003604f80e50082042432c844501f2099c95990a10caa05a42ca859280032d1c5a580011689002e0028b0f15222c0418b800500120f2c5878a91160e2c0482d80a506f50016018806b0052003400c80050e0a002c00984290c462fcc02f804912fe2c3c33383530045017e006800b0026006431188a921c617e45f98b5516162d1c7bb8d1f08021992014c00d232200c400c800b002610a402f80290c462fcc024810f161d01ae006919080bf10a4014800504c6003400c87050016004c3118bf31152438c02f804912fe2c3c1a98859080211dc069405f8016004c21480190c46144400688a921c617e400483cb0fca01244bf8b0f06521d0c60286a103de33d2024c00d0016004c45490e30bf233e468f832f0802258a014c00d0032002c0098b55161627fc59488a90802100c0188691131a2d1a006c0310fa6004c0048e630052017c006808b14a6116c0858b8301564472006c05f116601ac01480190016004c086889d010a029c3f187eb17122c1c5928ae1156618040438d1d0492003402482710696240c4a28220814f021473187a9168e2c2c55b8ae5165204843f787ed0e3228fc3a18249136e1e1c2d784ff105a0d6417a830121d206c202fc05f00d7006400580130852188ca828bf30bf233e47bb8f750d2200b43f5832f12c500b65a387ef0cc900a600c800b005a01ac2148693048a00a43f18b07164a043c570406b805a004c00280190e0a002c086862328b254145f98cf9085a0e4442888bb285e372c45c91ad032a084c360893f082900b600980050012398c00c802d00be116c31b812b252602d4008405f8026006408686232a0a1b2c600806a805b017c00c8005002600242148623005a1a1c2a581ab19ee03f4063811e803300c400c9191014d006605380130d2617ec73187a9021a077c3f187e90fd627dc00c88aa814f00240058013000a033c4538013000a12d4214945900160f8c2ac80090c8a1a1c353808302d61cec39b81e90be6161c2d980fd00ee004415383eb25fa0c1c08180dd0b76515c053866681bb173406e85368207017c05f8ec2819f10a43e98e6302360abc0758356817b08cc99440b588b2042a00cc10d0c2a05f403181b1132e249429280ce800b00c405a8693000a004c12291910032016205ac4290062004c0058a3b000a2e343118d3919f1008e42c841c8033004c00483cb0d1a0a946fa8c4b017a22ac35b860102e624e416a866b0af2084a002c0310016004c16b8009000a0064104889280331a4c009800b021a28ec5c68cf90d76122445d8fb103be2dec8c88023085e1fac00c4005802618740058009085228ec5c68cf90d3a4f144558b7b07ea229c79a87d3016a51640818133000a096c1088356816b04341c8842d11720b0c140400580be004c2148a3b1de204cc20f80af1172458c05a8004825704ac002413585de0012099c3110009035606a8004826316ac002412f864e0012093d43b0009049649180048247259c002411f90ce001208cd0f50009045e25c80048227074c0024111893a0012085cbe30009042676c8004820b425c0024103949e001207ed151000903e6207800481ef2f7400240f58746001206bc0d7000903c65ba800481df0d7c00240eb881a0012072c407000903761148004817f08bc00240a9844a001204fc3b7000902461d2800481170e9c002405f8776001202ec3b90009004e002888f02e2004a02acf7502de464486a82d50bf61a4c26f8009079610bc82d808a803f06ac00a40138062004c005809100aa007c5a58abb161e2c7c5748f75122e017a00fc055003e211c014809e80ab007c4238055000a0e9c0a4805c8123004c423810d015202fc0488515108e0014005889d021a1a4c02e88a70c3a311c06e8b0715662b8493c816f0196416c21690d3193e08b41a680f081bb002c45582d50fda03740b784031319037616a800907962b5c28f85fb0196416c1e1817d02e61b4430c867102ae097a05fc0a9003e211c004805d000a0e9c5278ef101fa010408c40a9800a007c009800b0012015404f8abb161e2ba47ba80a7011a00542a581ab22a253ca053cb4b03ee2d4473e860b0e8a1f742f0854e813f002c049c009013e024c455409f988e00241e58687002a52340fb8edf0c16088c45487610ebe1df4353851f03621d1c04a8ae2802b005400240558012007c009800b096a311c0108b4b15762c3c3298b2d1eea015c3a18fab00c607cc5e0899712b6015404680f90ab6) (ReplayFast.packedGroup 6 0x30c2a58110802b00040948497086639ea009c00901ca239407a80e2801b000400581290e860dc4688800d071200e400983d703f600042df8001086e07541c981ba8027000400681290e860054000801300b6003400581290e8603442ac88e513aa50a42a5808880270004006800b02521d0c00980158a1e0ac2009c8e5013e04d40798559010600f42b7852d0ad500365e880011a22002c094874306e200341d9805b091a004c15885f900a1004e00081290312227c15c400d81ea03ec09280a111ca04d4712816d022a019c1a080b8801700041b883d300161a740008809011a006c0788c4f0561002e00083d306e234440058389000204a43a194870196387c7ad823900022f4409494e900d20652005cbd100020f4c23883710d3a0034000800b07a61a7440480f5002609ec62f8833024e3ef4185861f0055002e000812900160ae46dc8bc5002a1624158401589de09ec009c8310259002e0008bd107a61a7423883710016003622f828280170bcc27780af04f617940bd8808800300c40004009803e03ac03d400791ca0064072809f004500160c782fa800300140b18000800b0034000c00700120f2c00581f71dbe0014000938b114e0604623877d0ebe088c0d2851f032a264400a940b28be4e440098575086210bc5d485f71699005655d8b5527de2d42002c00b03ee46440058edf03ee001c002801d0ce6005445388a908020604623801700422aec551836316a2194c59686a525de18445e081a506f2097a010c017003a00940108092804b002c0fb88a71b824ca43ed8024802f002c0fb801d114e3b7c00b8223004e00945b54027801607dc0028017114e1a1c76f85590bd20a7c58c8e3701d1009662381f71152005420088a71dbe02546e0401d801611c401440179dbe07dc5a58b451dba03b46794015960e311c76f81f700120f2c453802f1151002e3d4800b000a00545c58007004a188c62385f9290a005c339801d004e1c140168abb169654145aa8fab00da041c6c3402d800a2e2c0038c47290a470c0168a1b04d5005e00a80250c4611c404d80090032005c34380c0805b3ddc5598b4722c60c9419180ac804b001400a8009000e311c0128673004e046c2ac80cf01d60abc453868706ae164c04180650b99009600a8007188e00243d480190b261a1c45588a70fa600b4012811a805b0014453950505aa0024072847117160dac5c6865d13b20a0ca2c804723a21c6c01d84f1104d009e00e800517162e3451d81d71dce353460c91c306110096129811c802b1ea40058009011a009400a802d035500960198007000a19cc6238025004e2aec5a58aa316862c3c5968b6b266a33dc7ba8743146e4d94a6d8cf509aa02cc1a24033801202340028025000e11c4072801904ca4acc07886b500c2107c45d807d15762a8c5968249014500963d4800b00120234012811b005b03aca794025804a001c0028c470c3a211c0138abb16962a8c5a18b0f16d6424c3a18d1703ae536c7ba83f70e2e34242d1831a804f00fc029402580121ea4005801a802705bc4c64007800e10a44498007001b10a43d4800b8bf61a4c00483cb002622ac30984030802009c8a788a70b06018c10989971272237c25b809c800f098c006800703ee3b7c0058847000200749c588a70ec2100c20086a5004a07fc393400b800e3b7c0fb800d04c60014019800b1152311c404818100521a4c352840100c6265c016809900821d7c26a8761070e0a3c0fe8024805b194c0168b4a8083003400381f71152098c623802910121a941da80988067001c76f81f7001a098c45388a92866060430580570efa00b63b081ef1111002e00381f7000a002404880412142004445483f510121a1c34980af018615bc2b180d901b602a40774007801a00140248c47000e2e2c31180790bf2521400b86930d4a002ca2c80e70cee216c00e802d115210040d88195061a13fc1ac402d800a2e2ca8288a50d2210b40e8802c803b33e45874017a90a17e462380090796229c455950504560f1416a869117fa12ec135901d0059002e004807501221a1c34e85cd171a1ad40608d0f08ae095c6eb4007801a00140248c470f5200244238007010200740198017168622843298b4b15462cb45878b6b15d2075c667806f0a2a424c02b8354800f311c00483cb001617ec349914f21aa1bfc7ba84010c26229c06485830a521c4c0318213000e0fe48678997127213242d68058806700340028049188e211c0048081007e194c5a58aa3165a2c3c5b58b43266a1854413909300ae34240198749178207d2024c7a9000a00241e5804b1716311c02486930bf6453c00990d5114e3fbc41380c9080254142c180630426015429489971272301c12c4049809200340258c470012017c45386870d3a164c5c682b50ab203542e6405fa8b200145c580092a0a033c67c8cc9085a2e3405e8f750d8e1b1445c81d7005a212438b4049801a00140258c47171600240488041214200442ce80490d2617ec00990d5114e3fbc41382d52a0a160c0b78195005a0cbc11c404981224284020801100ea01242c9815d01b61a1c32a88a70b2a033c359404b8c3a1ea4423804b188e1a4c2fd90d5114e0b5437f8013229e3fbc7ba80c90b061c4c23081b11a12433c3ab84d5040a262c2d3878680b3154c05d404b908e)) (q (ReplayFast.packedGroup 5 0x2f447ba8656800f00041e98005079a04a403f869d0019000e000800b00060f5c00280070251002e000800307ae00141e68d11002a1062003c001079a3444221800117a21d0c1b89487056253247d586a7034a006436a86d304bd000e0008d1102521d0c00383890006191c15840038002001400180070026002c00780170ab2020c2b78fb92aa5003e00080170bd1001e00080050006004c00583cd1a22001c00a80190d6a000400b8091052a030c2b7852d001e007400882570709007604881bd057615a200cc0010a8d0056000800b000a004c1e68d11000e01148608bf10fa60b22009c001079a42f468840038002002c1b88005079a3444094874300260ac42fc8303000217e4086826306c2044c15c84fb1eee3c1436a800102521d0c001862a802700040058005079a34441fd864521aa15640098015002f1a1c22140158c8a18b2009c5ef0f3a08ec0268545098a105c64880c28017000400283cd1a2201fc003c001048e0dc2002c00102520dc4005801311ca005c00383d7002a00141d9801d0199001600082b10d96348c15c88e5003a0e24002909d0375001600c85ef01ca239402e8423286e170403885c50b7a00147348073022d007607280f5088a048c9fe92b3095212aca5280d902610056000800b0252004c00b800706e2005400dc0010bf61a4c00e8128802b00041eb80e5075e013c00a83b3019a03d409e40158c820eac2f780e511ca006430685db00221cfc038850903d601dc2ca8800800f000407288e506e2001c097805b091a107c1678015092e0c7a00ac0010029005e0008013001604a43a183711a2217ec00b83d700360ac43658d2305720084011801f0605008e000837105621b2c09485fb0376010c01186270a0253244fe8ffb01c1008e00082b106e21b2c09480430bf61d0c414882b11120d3c07089fc803f17bc4728423003e50da010c00117a204a42fd86930e860dc41d9805b091a0a6a00fc18501ea239400f8e2509ce43cc06b8c5f01de16f4439401f81ea00d42c587c88037000400b800b0bf6004c09487430606000409485fb0d2603d409e801c802f00045e8800b0bf61a4c688801311ca04a43a18371013e0d0400b82b10d96348c00d82b9033e113c4ea880b115e0a6c1d94017802e006a00ec0010385006e00085fb02521d0c181401780020d0404f88e50252067c22784ef065a00566dc82b8802700040058bd106e211c407f83d2801b000465283b2801700041b8800b001a00241d98013071200546cb83d6802b0004004848d076603944728129013e0d04082891f025e493c0f582cf00c200541588d6905721e7444b8c87080a) (q (ReplayFast.packedGroup 3 0xfa4214918102510016001800106e9000e0018037000210a4349805b114d000e0188001000e0ac41b8800914120004002800705620dc400486cb0d26000c1e583cd105220ac348822d127202c2004c00106e2001400383cd000600241d982b10d223ddc005853504bd002e005880917a21a94150400b80020f3450d812880130004004807e800f000400283cd02520dc4006800707ae2f443a18693290e53247d594cb12360652003c00d000e000c0028001079a04a41b8801b001e0e2462e86d10d9e032c005400f8c82024405b90a1065900360008007000604a43a183710ab200241d9805b091a03a2005c25f2322) (ReplayFast.packedGroup 0 0xc40018001000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464240 : (runProg 6 (evenMask 217) (s2464240,get4 s2464240 0) p2464240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h44 h51 h52 h58 h59 h61 h62 h64 h115 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464240 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2800 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3932,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u62 Z1496 62),(R u57 Z2076 57)⟩,⟨⟨(R u7 Z296 7),Z2911,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z4009,Z988,Z988⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z513,Z3351,Z513,Z513⟩,⟨(R u7 Z1130 7),Z4092,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u51 Z1763 51),Z2433⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1923 6),(R u51 Z2613 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u51 Z2818 51),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z870 u26 26),Z3951,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1535,Z2183⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3096,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4029,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1631,(R u62 Z2343 62)⟩,⟨⟨Z554,Z3412,Z554,Z554⟩,⟨Z1176,Z4123,Z1176,Z1176⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2468⟩,⟨⟨(R u7 Z694 7),Z3750,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1396 u26 26),(R u7 Z1965 7),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2855 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3971,Z900,Z900⟩,Z1555,Z2254⟩,⟨⟨(R u65 Z399 65),Z3246,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,(R Z4050 u26 26),Z1057,Z1057⟩,(R u1 Z1658 1),Z2388⟩,⟨⟨Z579,Z3473,Z579,Z579⟩,⟨Z1207,Z4144,Z1207,Z1207⟩,Z1849,Z2487⟩,⟨⟨(R u71 Z729 71),Z3896,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,(R u71 Z2002 71),Z2729⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2891,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u115 115),Z3989,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1578,Z2277⟩,⟨⟨Z478,Z3308,Z478,Z478⟩,⟨(R u70 Z1097 70),Z4070,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2411⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,Z1322,Z1886,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z771,Z3912,Z771,Z771⟩,(R (R Z1454 u61 61) u157 157),Z2040,(R u62 Z2762 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2805 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z3938,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1509,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z994,Z4015,Z994,Z994⟩,Z1616,(R u42 Z2330 42)⟩,⟨⟨Z522,Z3372,Z522,Z522⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1777,Z2439⟩,⟨⟨(R u70 Z667 70),Z3644,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1938 70),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u51 Z2823 51),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3955,Z876,Z876⟩,Z1539,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4034,Z1034,Z1034⟩,Z1635,Z2357⟩,⟨⟨Z558,Z3420,Z558,Z558⟩,⟨Z1186,Z4128,Z1186,Z1186⟩,Z1830,Z2472⟩,⟨⟨(R u7 Z701 7),Z3757,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,(R u7 Z1973 7),Z2700⟩⟩,⟨⟨⟨Z163,Z2862,Z163,Z163⟩,⟨(R u51 Z907 51),Z3977,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1563,Z2258⟩,⟨⟨(R u42 Z425 42),(R (R Z3259 u123 123) u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1067 6),(R Z4055 u26 26),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2393⟩,⟨⟨Z592,Z3495,Z592,Z592⟩,⟨(R u57 Z1229 57),Z4150,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R u57 Z2497 57)⟩,⟨⟨Z739,Z3900,Z739,Z739⟩,Z1427,Z2011,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2897,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3995,Z957,Z957⟩,Z1583,Z2283⟩,⟨⟨Z486,(R Z3312 u126 126),Z486,Z486⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1741 u106 106),Z2415⟩,⟨⟨(R Z628 u69 69),Z3560,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1334,Z1895,Z2579⟩,⟨⟨Z778,Z3916,Z778,Z778⟩,Z1468,Z2048,(R u62 Z2767 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,(R u42 Z2135 42)⟩,⟨⟨(R u71 Z310 71),(R (R u122 (R Z2998 u106 106) 122) u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4019,Z1000,Z1000⟩,Z1622,(R u42 Z2334 42)⟩,⟨⟨Z529,Z3378,Z529,Z529⟩,⟨(R u71 Z1153 71),Z4103,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1797 u115 115),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1382,(R u70 Z1946 70),Z2686⟩⟩,⟨⟨⟨Z88,Z2835,Z88,Z88⟩,⟨Z884,Z3961,Z884,Z884⟩,Z1544,Z2205⟩,⟨⟨(R u1 Z373 1),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4040,Z1041,Z1041⟩,Z1639,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z563,Z3427,Z563,Z563⟩,⟨Z1191,Z4133,Z1191,Z1191⟩,Z1834,Z2476⟩,⟨⟨(R Z709 u143 143),Z3818,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1409,(R u7 Z1978 7),Z2706⟩⟩,⟨⟨⟨Z189,(R (R Z2883 u64 64) u184 184),Z189,Z189⟩,⟨Z919,Z3981,Z919,Z919⟩,Z1567,Z2268⟩,⟨⟨Z448,(R (R Z3263 u123 123) u125 125),Z448,Z448⟩,⟨(R u6 Z1074 6),(R Z4060 u26 26),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2398⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z751,Z3904,Z751,Z751⟩,Z1431,Z2022,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2902,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z3999,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1587,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1745 u106 106),Z2420⟩,⟨⟨(R u6 Z638 6),Z3598,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1345 u59 59) u155 155),Z1905,(R u122 Z2584 122)⟩,⟨⟨Z787,Z3922,Z787,Z787⟩,(R (R Z1479 u89 89) u125 125),Z2059,Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u51 Z2813 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,(R Z3947 u26 26),Z849,Z849⟩,(R Z1531 u126 126),(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 Z3091 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4024,Z1004,Z1004⟩,Z1627,(R u62 Z2339 62)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3385,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1163,Z4108,Z1163,Z1163⟩,Z1806,Z2462⟩,⟨⟨Z682,Z3689,Z682,Z682⟩,Z1392,(R u70 Z1951 70),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2846,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3965,Z894,Z894⟩,Z1549,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z383 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),Z2384⟩,⟨⟨Z575,Z3446,Z575,Z575⟩,⟨Z1198,Z4139,Z1198,Z1198⟩,Z1842,Z2483⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,(R u71 Z1994 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2887,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3985,Z935,Z935⟩,Z1572,(R Z2273 u106 106)⟩,⟨⟨(R Z469 u106 106),Z3298,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2406⟩,⟨⟨Z612,Z3522,Z612,Z612⟩,Z1312,Z1880,Z2548⟩,⟨⟨Z760,(R Z3908 u26 26),Z760,Z760⟩,(R (R Z1450 u61 61) u157 157),Z2033,(R u62 Z2758 62)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2907,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z4005,Z978,Z978⟩,Z1599,Z2311⟩,⟨⟨Z506,Z3323,Z506,Z506⟩,⟨(R u7 Z1124 7),Z4086,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u51 Z1752 51),Z2425⟩,⟨⟨(R u6 Z647 6),Z3610,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1354,(R u6 Z1915 6),(R Z2590 u113 113)⟩,⟨⟨Z792,Z3926,Z792,Z792⟩,Z1484,(R u57 (R u42 Z2067 42) 57),Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2801 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3933,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u62 Z1497 62),(R u57 Z2078 57)⟩,⟨⟨(R u7 Z297 7),(R u57 Z2926 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4010,Z990,Z990⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z516,Z3352,Z516,Z516⟩,⟨(R u71 Z1139 71),Z4093,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,Z2434⟩,⟨⟨(R Z656 u142 142),Z3635,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1924 6),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u51 Z2819 51),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3952,Z872,Z872⟩,Z1536,Z2185⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3103 u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z4031,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1632,(R u62 Z2345 62)⟩,⟨⟨Z555,Z3413,Z555,Z555⟩,⟨Z1178,Z4124,Z1178,Z1178⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2469⟩,⟨⟨(R u7 Z695 7),Z3754,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R u7 Z1967 7),(R Z2695 u115 115)⟩⟩,⟨⟨⟨Z141,(R Z2857 u115 115),Z141,Z141⟩,⟨(R u51 Z902 51),Z3972,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1560,Z2255⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),(R Z4051 u26 26),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1661 u161 161),Z2389⟩,⟨⟨Z580,Z3488,Z580,Z580⟩,⟨Z1210,Z4146,Z1210,Z1210⟩,Z1850,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z730 71),Z3897,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R u71 Z2003 71),Z2730⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2892,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3990,Z951,Z951⟩,Z1579,Z2278⟩,⟨⟨Z480,Z3309,Z480,Z480⟩,⟨(R u70 Z1099 70),Z4072,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,Z2412⟩,⟨⟨Z622,Z3553,Z622,Z622⟩,Z1327,Z1889,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z772,Z3913,Z772,Z772⟩,Z1456,Z2042,(R u62 Z2764 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z814 u145 145),Z3939,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1510,(R u42 Z2122 42)⟩,⟨⟨(R u71 Z303 71),(R u122 (R u121 Z2974 121) 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,(R Z4016 u26 26),Z995,Z995⟩,Z1617,Z2331⟩,⟨⟨Z526,Z3373,Z526,Z526⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2444⟩,⟨⟨(R u70 Z668 70),Z3645,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u70 Z1940 70),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u51 Z2824 51),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3956,Z878,Z878⟩,Z1540,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4035,Z1035,Z1035⟩,Z1636,Z2359⟩,⟨⟨Z559,Z3422,Z559,Z559⟩,⟨Z1187,Z4129,Z1187,Z1187⟩,Z1831,Z2473⟩,⟨⟨(R u7 Z703 7),Z3810,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R u7 Z1974 7),Z2701⟩⟩,⟨⟨⟨Z164,Z2863,Z164,Z164⟩,⟨(R u51 Z911 51),Z3978,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1564,Z2259⟩,⟨⟨(R u42 Z428 42),(R (R Z3260 u123 123) u125 125),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1069 6),(R Z4056 u26 26),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2394⟩,⟨⟨Z596,Z3498,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4152,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1863,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z745,Z3901,Z745,Z745⟩,Z1428,Z2016,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2898,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z959,Z3996,Z959,Z959⟩,Z1584,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z490,(R Z3313 u126 126),Z490,Z490⟩,⟨Z1105,Z4077,Z1105,Z1105⟩,Z1742,Z2416⟩,⟨⟨(R Z630 u69 69),Z3581,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1336,(R Z1900 u69 69),(R u122 Z2581 122)⟩,⟨⟨Z781,Z3919,Z781,Z781⟩,(R (R Z1476 u89 89) u125 125),Z2049,(R u62 Z2768 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3944,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1519,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z3052,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4020,Z1001,Z1001⟩,Z1623,(R u62 (R u42 Z2335 42) 62)⟩,⟨⟨Z532,Z3380,Z532,Z532⟩,⟨(R u71 Z1155 71),Z4104,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1798 u115 115),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,(R u70 Z1947 70),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2836,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3962,Z886,Z886⟩,Z1545,Z2214⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4041,Z1043,Z1043⟩,Z1640,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z564,Z3441,Z564,Z564⟩,⟨Z1193,Z4135,Z1193,Z1193⟩,Z1835,Z2477⟩,⟨⟨(R u71 Z714 71),Z3820,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,(R u71 Z1988 71),Z2707⟩⟩,⟨⟨⟨Z190,(R (R (R Z2884 u52 52) u64 64) u184 184),Z190,Z190⟩,⟨Z925,Z3982,Z925,Z925⟩,Z1569,Z2269⟩,⟨⟨Z450,Z3295,Z450,Z450⟩,⟨(R u6 Z1076 6),(R Z4062 u26 26),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u42 Z1698 42),Z2399⟩,⟨⟨(R Z605 u5 5),Z3517,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R Z1237 u26 26),Z4162,(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R Z1875 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z752,Z3905,Z752,Z752⟩,Z1433,Z2023,Z2753⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2903,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4000,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1589,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z500,Z3319,Z500,Z500⟩,⟨(R u7 Z1118 7),Z4082,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,Z2421⟩,⟨⟨(R u6 Z641 6),Z3599,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1909 6),(R u122 Z2585 122)⟩,⟨⟨Z789,Z3923,Z789,Z789⟩,(R (R Z1480 u89 89) u125 125),Z2060,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2814,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z852,(R Z3948 u26 26),Z852,Z852⟩,(R Z1532 u126 126),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨Z315,(R u122 Z3092 122),Z315,Z315⟩,⟨Z1013,Z4025,Z1013,Z1013⟩,Z1628,(R u42 Z2340 42)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3386,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1168,Z4109,Z1168,Z1168⟩,Z1812,Z2463⟩,⟨⟨Z686,Z3690,Z686,Z686⟩,Z1393,Z1952,Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2847,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3966,Z896,Z896⟩,Z1550,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z385 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨Z576,Z3469,Z576,Z576⟩,⟨Z1200,Z4140,Z1200,Z1200⟩,Z1846,Z2484⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,(R u71 Z1997 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2888,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z947 u115 115),Z3986,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1573,Z2274⟩,⟨⟨(R Z472 u106 106),Z3299,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1091 70),Z4067,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u42 Z1707 42),Z2408⟩,⟨⟨Z613,Z3524,Z613,Z613⟩,(R u122 Z1313 122),Z1881,Z2551⟩,⟨⟨Z761,Z3909,Z761,Z761⟩,(R (R Z1451 u61 61) u157 157),Z2034,Z2759⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2908,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z4006,Z981,Z981⟩,Z1601,Z2317⟩,⟨⟨Z507,Z3325,Z507,Z507⟩,⟨(R u7 Z1126 7),Z4087,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u51 Z1754 51),Z2427⟩,⟨⟨(R u6 Z648 6),Z3611,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1356,(R u6 Z1918 6),(R u51 Z2606 51)⟩,⟨⟨(R u1 Z795 1),Z3929,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1485 62),(R u57 (R u42 Z2070 42) 57),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2803 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3934,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1502 u26 26),(R u57 Z2080 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2927 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4013,Z992,Z992⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z519,Z3353,Z519,Z519⟩,⟨(R u71 Z1142 71),Z4094,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,Z2435⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1925 6),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2820,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3953,Z873,Z873⟩,Z1537,Z2188⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u62 Z3178 62),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1028 u5 5),(R Z4032 u26 26),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1633,(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨Z556,Z3415,Z556,Z556⟩,⟨Z1181,Z4125,Z1181,Z1181⟩,Z1827,Z2470⟩,⟨⟨(R u7 Z697 7),Z3755,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R u7 Z1968 7),(R Z2697 u115 115)⟩⟩,⟨⟨⟨Z161,(R Z2858 u115 115),Z161,Z161⟩,⟨Z903,Z3973,Z903,Z903⟩,Z1561,Z2256⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3257,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),(R Z4053 u26 26),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨Z586,Z3489,Z586,Z586⟩,⟨Z1212,Z4148,Z1212,Z1212⟩,Z1851,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z732 71),Z3898,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1425,(R u71 Z2004 71),Z2736⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2895,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3991,Z952,Z952⟩,Z1581,Z2280⟩,⟨⟨Z481,Z3310,Z481,Z481⟩,⟨(R u70 Z1100 70),Z4073,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2413⟩,⟨⟨Z625,Z3555,Z625,Z625⟩,Z1328,Z1890,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z775,Z3914,Z775,Z775⟩,Z1457,Z2043,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 Z2807 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3940,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R u42 Z2124 42)⟩,⟨⟨(R u71 Z308 71),(R u122 (R u121 Z2976 121) 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4017,Z998,Z998⟩,Z1620,(R u62 Z2332 62)⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨(R u71 Z1150 71),Z4099,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u115 115),Z2450⟩,⟨⟨(R u70 Z670 70),Z3647,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u70 Z1941 70),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3959,Z880,Z880⟩,Z1541,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z368,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190),Z368,Z368⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,Z1637,(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z560,Z3424,Z560,Z560⟩,⟨Z1189,Z4131,Z1189,Z1189⟩,Z1832,Z2474⟩,⟨⟨(R u7 Z704 7),Z3816,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,(R u7 Z1976 7),Z2703⟩⟩,⟨⟨⟨Z187,(R (R (R Z2880 u52 52) u64 64) u184 184),Z187,Z187⟩,⟨(R u51 Z913 51),Z3979,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1565,Z2266⟩,⟨⟨(R u42 Z434 42),(R Z3261 u125 125),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u6 Z1071 6),(R Z4058 u26 26),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,Z2395⟩,⟨⟨Z599,Z3500,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4158,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1866,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z746,Z3902,Z746,Z746⟩,Z1429,Z2017,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2899,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z962,Z3997,Z962,Z962⟩,Z1585,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z493,(R Z3316 u126 126),Z493,Z493⟩,⟨Z1110,Z4078,Z1110,Z1110⟩,(R Z1743 u106 106),Z2418⟩,⟨⟨Z633,Z3582,Z633,Z633⟩,Z1339,(R Z1901 u69 69),(R u122 Z2582 122)⟩,⟨⟨Z784,Z3920,Z784,Z784⟩,(R (R Z1477 u89 89) u125 125),Z2051,(R u62 Z2770 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u51 Z2811 51),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3945,Z845,Z845⟩,(R Z1529 u126 126),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R u122 Z3089 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4022,Z1002,Z1002⟩,Z1624,(R u42 Z2336 42)⟩,⟨⟨Z538,Z3382,Z538,Z538⟩,⟨(R u71 Z1156 71),Z4105,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z677 70),Z3665,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,(R u70 Z1949 70),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3963,Z889,Z889⟩,Z1546,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3231,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z566,Z3443,Z566,Z566⟩,⟨Z1194,Z4136,Z1194,Z1194⟩,Z1837,Z2479⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,(R u71 Z1991 71),Z2713⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,(R Z3983 u26 26),Z926,Z926⟩,Z1570,(R Z2270 u106 106)⟩,⟨⟨Z453,Z3296,Z453,Z453⟩,⟨(R u6 Z1077 6),Z4063,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u42 Z1701 42),Z2401⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,⟨(R u122 Z1308 122),Z4164,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1876 u5 5),Z2541⟩,⟨⟨Z755,Z3906,Z755,Z755⟩,Z1434,Z2025,Z2754⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2904,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4001,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1590,Z2304⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1748,Z2422⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1912 6),Z2586⟩,⟨⟨Z790,Z3924,Z790,Z790⟩,Z1481,Z2061,Z2782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2815,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3949,Z858,Z858⟩,(R Z1533 u126 126),Z2170⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3093 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,Z1629,(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3388,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1172,Z4110,Z1172,Z1172⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2464⟩,⟨⟨(R u7 Z688 7),Z3691,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,Z1958,Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2853 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3969,Z897,Z897⟩,Z1552,(R Z2221 u123 123)⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3237 u59 59) u61 61) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1054 u69 69),(R Z4048 u26 26),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨Z577,Z3470,Z577,Z577⟩,⟨Z1202,Z4142,Z1202,Z1202⟩,Z1847,Z2485⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,(R u71 Z1999 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2889,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u115 115),Z3987,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1575,(R Z2275 u106 106)⟩,⟨⟨Z474,Z3300,Z474,Z474⟩,⟨(R u70 Z1093 70),Z4068,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u42 Z1710 42),Z2409⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,(R u122 Z1315 122),Z1883,Z2560⟩,⟨⟨Z763,Z3910,Z763,Z763⟩,(R (R Z1452 u61 61) u157 157),Z2035,Z2760⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2909,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z4007,Z984,Z984⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z510,Z3327,Z510,Z510⟩,⟨(R u7 Z1127 7),Z4089,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u51 Z1758 51),Z2430⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R u6 Z1920 6),(R u51 Z2607 51)⟩,⟨⟨(R u1 Z798 1),Z3930,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u62 Z1490 62),(R u57 (R u42 Z2072 42) 57),Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2804 u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z3937,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z301 71),(R u57 Z2928 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z4014,Z993,Z993⟩,Z1615,Z2329⟩,⟨⟨Z521,Z3359,Z521,Z521⟩,⟨(R u71 Z1144 71),Z4095,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,Z2437⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u70 Z1935 70),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2821,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3954,Z875,Z875⟩,Z1538,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4033,Z1032,Z1032⟩,Z1634,(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨Z557,Z3417,Z557,Z557⟩,⟨Z1184,Z4127,Z1184,Z1184⟩,Z1828,Z2471⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,(R u7 Z1971 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨Z162,Z2859,Z162,Z162⟩,⟨(R u51 Z905 51),Z3974,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1562,Z2257⟩,⟨⟨Z421,(R (R Z3258 u123 123) u125 125),Z421,Z421⟩,⟨(R u6 Z1065 6),(R Z4054 u26 26),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨Z1214,Z4149,Z1214,Z1214⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨Z735,Z3899,Z735,Z735⟩,Z1426,Z2005,Z2742⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2896,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3992,Z954,Z954⟩,Z1582,Z2281⟩,⟨⟨Z484,(R Z3311 u126 126),Z484,Z484⟩,⟨(R u70 Z1102 70),Z4074,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,Z2414⟩,⟨⟨(R Z627 u69 69),Z3559,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1333,Z1892,(R u122 Z2578 122)⟩,⟨⟨Z777,Z3915,Z777,Z777⟩,Z1462,Z2045,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3941,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,(R u42 Z2126 42)⟩,⟨⟨(R u71 Z309 71),(R u122 (R u121 Z2981 121) 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4018,Z999,Z999⟩,Z1621,Z2333⟩,⟨⟨Z528,Z3376,Z528,Z528⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1796 u115 115),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u70 Z1944 70),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2834,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3960,Z882,Z882⟩,Z1543,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,Z1638,(R (R Z2378 u106 106) u126 126)⟩,⟨⟨Z562,Z3425,Z562,Z562⟩,⟨Z1190,Z4132,Z1190,Z1190⟩,Z1833,Z2475⟩,⟨⟨(R u7 Z706 7),Z3817,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1408,(R u7 Z1977 7),Z2704⟩⟩,⟨⟨⟨Z188,(R (R (R Z2881 u52 52) u64 64) u184 184),Z188,Z188⟩,⟨(R u51 Z916 51),Z3980,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1566,Z2267⟩,⟨⟨(R Z442 u26 26),(R Z3262 u123 123),(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u6 Z1073 6),(R Z4059 u26 26),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1695 42),Z2396⟩,⟨⟨(R Z601 u5 5),Z3501,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4159,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z749,Z3903,Z749,Z749⟩,Z1430,Z2019,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2900,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3998,Z963,Z963⟩,Z1586,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z495,Z3317,Z495,Z495⟩,⟨(R u7 Z1113 7),Z4080,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1744 u106 106),Z2419⟩,⟨⟨(R u6 Z635 6),Z3586,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1344 u59 59) u155 155),(R Z1902 u69 69),Z2583⟩,⟨⟨Z786,Z3921,Z786,Z786⟩,(R Z1478 u125 125),Z2054,(R u62 Z2771 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u51 Z2812 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z846,Z3946,Z846,Z846⟩,(R Z1530 u126 126),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),(R u122 Z3090 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,Z1626,(R u62 Z2337 62)⟩,⟨⟨Z541,Z3384,Z541,Z541⟩,⟨Z1158,Z4106,Z1158,Z1158⟩,Z1800,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z679 70),Z3670,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,(R u70 Z1950 70),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3964,Z892,Z892⟩,Z1547,(R Z2218 u105 105)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z4044,Z1048,Z1048⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z574,Z3445,Z574,Z574⟩,⟨Z1196,Z4137,Z1196,Z1196⟩,Z1839,Z2482⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u71 Z1993 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2886,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,(R Z3984 u26 26),Z929,Z929⟩,Z1571,(R Z2272 u106 106)⟩,⟨⟨Z459,Z3297,Z459,Z459⟩,⟨(R u70 Z1086 70),Z4064,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u42 Z1704 42),Z2404⟩,⟨⟨Z610,Z3521,Z610,Z610⟩,⟨(R u122 Z1310 122),Z4166,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1879,Z2547⟩,⟨⟨Z758,(R Z3907 u26 26),Z758,Z758⟩,(R Z1449 u157 157),Z2028,(R u62 Z2755 62)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4002,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1598,Z2306⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨(R u7 Z1122 7),Z4085,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u51 Z1749 51),Z2424⟩,⟨⟨(R u6 Z644 6),Z3606,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1914 6),(R u122 Z2587 122)⟩,⟨⟨Z791,Z3925,Z791,Z791⟩,Z1483,Z2062,Z2783⟩⟩⟩,⟨⟨⟨⟨Z35,(R u51 Z2817 51),Z35,Z35⟩,⟨(R Z866 u26 26),Z3950,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1534,Z2181⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3094 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z4028,Z1022,Z1022⟩,Z1630,(R u42 Z2342 42)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3390,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1174,Z4112,Z1174,Z1174⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2465⟩,⟨⟨(R u7 Z691 7),Z3696,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u7 Z1962 7),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2854 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3970,Z898,Z898⟩,Z1553,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3245,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),(R Z4049 u26 26),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1655 1),Z2387⟩,⟨⟨Z578,Z3472,Z578,Z578⟩,⟨Z1204,Z4143,Z1204,Z1204⟩,Z1848,Z2486⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u71 Z2000 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2890,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u115 115),Z3988,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1576,Z2276⟩,⟨⟨Z477,Z3307,Z477,Z477⟩,⟨(R u70 Z1095 70),Z4069,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1716,Z2410⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,(R Z1316 u89 89),Z1884,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z768,Z3911,Z768,Z768⟩,(R (R Z1453 u61 61) u157 157),Z2038,(R u62 Z2761 62)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2910,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4008,Z986,Z986⟩,(R (R Z1610 u64 64) u160 160),(R Z2324 u105 105)⟩,⟨⟨Z512,Z3328,Z512,Z512⟩,⟨(R u7 Z1129 7),Z4090,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u51 Z1760 51),Z2432⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1369 u89 89),(R u6 Z1921 6),(R u51 Z2610 51)⟩,⟨⟨(R u1 Z800 1),Z3931,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u62 Z1491 62),(R u57 (R u42 Z2074 42) 57),Z2792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464240 ok2464240)
