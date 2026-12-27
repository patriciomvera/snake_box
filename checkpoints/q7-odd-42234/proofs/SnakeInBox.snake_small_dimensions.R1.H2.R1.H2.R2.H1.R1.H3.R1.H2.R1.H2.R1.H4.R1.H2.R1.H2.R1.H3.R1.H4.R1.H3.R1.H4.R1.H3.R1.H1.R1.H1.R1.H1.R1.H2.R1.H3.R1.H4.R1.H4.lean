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
private def s2185203 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1957999) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 15704342533) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105016045559979) (lf 62127843418185)) (node (node (lf 1679533) (lf 679987) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 16644186232) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372703) (lf 1117015867454570696)) (node (node (lf 47832447049751) (lf 141304224686273) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 131954818023496) (lf 11879702699) (lf 11879702699)) (lf 4899512387) (lf 52232909938719)) (node (node (lf 6241361947) (lf 3277113) (lf 6241361947) (lf 6241361947)) (lf 279253966913945622) (lf 12175328513094859710530) (lf 7248314404))) (node (node (node (lf 1597587) (lf 8523735087) (lf 1597587) (lf 1597587)) (node (lf 3020202019) (lf 11275395112) (lf 3020202019) (lf 3020202019)) (lf 68723570860077) (lf 8855378520966094717072)) (node (node (lf 1695879) (lf 8389492828) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 138548666662936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446953) (lf 139652607492186) (lf 62126769446953) (lf 62126769446953)) (lf 4899528771) (lf 140202833862863)) (node (node (lf 14832607389) (lf 3342667) (lf 14832607389) (lf 14832607389)) (lf 8120639543) (lf 5167996997) (lf 1925227))) (node (node (node (lf 581639) (lf 62129856946257) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 15704580202) (lf 3154436131) (lf 3154436131)) (lf 139101174472861) (lf 6174687300)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 109963377180726) (lf 3020251173) (lf 3020251173)) (lf 106115691389089) (lf 68725718605901)) (node (node (lf 101715094446217) (lf 3211535) (lf 101715094446217) (lf 101715094446217)) (lf 8855234388183685070992) (lf 1646665) (lf 53332689952801)) (node (node (lf 14966595743) (lf 3162479) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 15906480325) (lf 129758144315562))) (node (node (node (lf 630801) (lf 132507192074417) (lf 630801) (lf 630801)) (node (lf 2066251531580122365960) (lf 12483436602) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 34638576148527) (lf 122609976533143)) (node (node (lf 172051) (lf 1153061708313116862) (lf 172051) (lf 172051)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595480224) (lf 139103322218653)) (node (node (lf 10404369013426501156891) (lf 3277089) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094107685) (lf 128107132035269) (lf 123709890961569)) (node (node (lf 53330676293657) (lf 11274616837) (lf 53330676293657) (lf 53330676293657)) (lf 1116998273120665752) (lf 14027448519) (lf 68727060930605)))) (node (node (node (node (lf 286727) (lf 62129856929839) (lf 286727) (lf 286727)) (node (lf 3422855203) (lf 16643981317) (lf 3422855203) (lf 3422855203)) (lf 104466222637226) (lf 101553901283135817486237712)) (node (node (lf 647185) (lf 2039929) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 17046839422) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 1117015867454455960)) (node (node (lf 84023517546408279781031942) (lf 141303956119745) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (lf 565315) (lf 69825364418591)) (node (node (lf 4093878293) (lf 3277119) (lf 4093878293) (lf 4093878293)) (lf 105015777091735) (lf 129206509478091) (lf 901158))) (node (node (node (lf 73733) (lf 132507192090799) (lf 73733) (lf 73733)) (node (lf 335909) (lf 12483354682) (lf 335909) (lf 335909)) (lf 8389140541) (lf 745555)) (node (node (lf 927837191354318982) (lf 68726725247036) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 105564391079976) (lf 129204227498147) (lf 129204227498147)) (lf 35738356162593) (lf 122060556427466)) (node (node (lf 31338296188951) (lf 3326211) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494649641645356941328) (lf 138553498501216) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5302181955) (lf 122610245099679)) (node (node (lf 2214846487) (lf 3342673) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 7315529805) (lf 60480388161610))) (node (node (node (lf 1630343) (lf 62129789829200) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 16644104312) (lf 96218610196643) (lf 96218610196643)) (lf 1135011022429847708) (lf 6174572564)) (node (node (lf 3422740499) (lf 8523726910) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 128655075131446) (lf 7315267629) (lf 7315267629)) (lf 141300197744801) (lf 6510321693)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417827) (lf 44535120437257) (lf 53332622835744)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 5436465227) (lf 68727060930667))) (node (node (node (lf 368669) (lf 132507057856689) (lf 368669) (lf 368669)) (node (lf 252227970163572744) (lf 13422960712) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823216705567) (lf 999917878962077846)) (node (node (lf 237589) (lf 141304359002337) (lf 237589) (lf 237589)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 4765294659) (lf 1826911)) (node (node (lf 120407060603027) (lf 3309863) (lf 120407060603027) (lf 120407060603027)) (lf 270246767323545620) (lf 128107668906121) (lf 123709622460577)) (node (node (lf 123705863954589) (lf 12482723845) (lf 123705863954589) (lf 123705863954589)) (lf 33539064487979) (lf 14966972619) (lf 139104396091627)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826572574799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 17046683653) (lf 11208532131) (lf 11208532131)) (lf 104466155389082) (lf 123709085573321)) (node (node (lf 647199) (lf 16712016089) (lf 647199) (lf 647199)) (node (lf 25841543503907) (lf 105563317338136) (lf 25841543503907) (lf 25841543503907)) (lf 140200551866527) (lf 51133398278171)) (node (node (lf 118208171548823) (lf 9482770506746634698944) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (lf 630853) (lf 105785658223678075989245982)) (node (node (lf 10537361557) (lf 3211591) (lf 10537361557) (lf 10537361557)) (lf 104465954168982) (lf 120410416439491) (lf 136905372803273))) (node (node (node (lf 1122437) (lf 140203773485231) (lf 1122437) (lf 1122437)) (node (lf 92370051022980) (lf 13422878792) (lf 92370051022980) (lf 92370051022980)) (lf 8389107741) (lf 5839151171)) (node (node (lf 401425) (lf 17249050813) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 123156577386536) (lf 129205167055019) (lf 129205167055019)) (lf 292768064666468384) (lf 120960977551514)) (node (node (lf 252219172996677640) (lf 3227913) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 106114751783081) (lf 138554169589866) (lf 106114751783081) (lf 106114751783081)) (lf 113812943986883) (lf 140202699579551)) (node (node (lf 4228112411) (lf 3162463) (lf 4228112411) (lf 4228112411)) (lf 4362543129) (lf 14027432139) (lf 59380809154602))) (node (node (node (lf 79791760533807327459983364) (lf 62129789599792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 17046757502) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356244527) (lf 47834326425623)) (node (node (lf 10134659219) (lf 141304358887647) (lf 10134659219) (lf 10134659219)) (node (lf 3984766962290204688420) (lf 139650191573046) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 106115557105825) (lf 8389369885)) (node (node (lf 7969822190145161560200) (lf 3277079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 43985364615176) (lf 141302345490653)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 5302214727) (lf 7315742797))) (node (node (node (lf 1286289) (lf 132506789224625) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 14630920282) (lf 128104984289447) (lf 128104984289447)) (lf 96114251527134608856825886) (lf 123709622509721)) (node (node (lf 1237015) (lf 141304358969537) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (lf 5570617411) (lf 53332690034719)) (node (node (lf 120409073901723) (lf 3244331) (lf 120409073901723) (lf 120409073901723)) (lf 32988704571412) (lf 8560262138234951729288) (lf 9445746397716005191840)) (node (node (lf 106113677893785) (lf 13422362629) (lf 106113677893785) (lf 106113677893785)) (lf 34638576050203) (lf 16040845519) (lf 139104127639725)))) (node (node (node (node (lf 1204359) (lf 7449960495) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1187975) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 132505178579145)) (node (node (lf 1433745) (lf 141303956185273) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 123155503644696) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751548590) (lf 423388948615282714)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 128657491050586) (lf 35737416622121) (lf 35737416622121)) (lf 112163408068740) (lf 123710025195679)) (node (node (lf 12684894365) (lf 3195211) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 981897982156300482) (lf 136355549880520))) (node (node (node (lf 1105927) (lf 9372026984762365821102) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 14630838362) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472891) (lf 6241804357)) (node (node (lf 1450129) (lf 16980484317) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 138549740404776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421873) (lf 68725987057755)) (node (node (lf 119307817394327) (lf 3260685) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 139654083887216) (lf 132503030833321) (lf 132503030833321)) (lf 927851487757353094) (lf 9371950412022486253726)) (node (node (lf 6375858207) (lf 3178861) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 14027432133) (lf 131407411765419))) (node (node (node (lf 7379382255801213173892) (lf 132507192107217) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 11275477032) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 47834259308566)) (node (node (lf 1220629) (lf 140754603065566) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 141300197630113) (lf 123709890977949)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (lf 3825623061) (lf 114912455614601) (lf 141302345490641)) (node (node (lf 53330676293663) (lf 1089553) (lf 53330676293663) (lf 53330676293663)) (lf 864792845495894168) (lf 7449731143) (lf 8389533805))) (node (node (node (lf 1417349) (lf 8892402629997261095088) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 15704662122) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405487) (lf 136904298930377)) (node (node (lf 47830836387863) (lf 141304224751857) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (lf 34638307680279) (lf 58829979623499) (lf 7315431461)) (node (node (lf 7084274890716363292816) (lf 14630469637) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 279256166205636634) (lf 53331750412361) (lf 1135039063399415980))))) (node (node (node (node (node (lf 286725) (lf 7584211051) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 15704563818) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 62128917192781)) (node (node (lf 918828892453732484) (lf 671794) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 16912449553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117047) (lf 1117015867454570648)) (node (node (lf 84022336846697872777953286) (lf 141304224555201) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (lf 4899512387) (lf 69825364451407)) (node (node (lf 2214830101) (lf 3178813) (lf 2214830101) (lf 2214830101)) (lf 252231819058266134) (lf 12175328519692063703115) (lf 7248314404))) (node (node (node (lf 1597603) (lf 110621361578709332567638062) (lf 1597603) (lf 1597603)) (node (lf 303139) (lf 12214255623) (lf 303139) (lf 303139)) (lf 68723570860061) (lf 8855446076609906966672)) (node (node (lf 1433759) (lf 8389492796) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 139648178307096) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 122610379350171)) (node (node (lf 1253401) (lf 3260675) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 128657893703776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 47834058006599) (lf 140202833862815)) (node (node (lf 8117414157133615939732) (lf 3178833) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558569) (lf 7315497035) (lf 61030211084363))) (node (node (node (lf 1122439) (lf 62129856946225) (lf 1122439) (lf 1122439)) (node (lf 3691307043) (lf 16107044871) (lf 3691307043) (lf 3691307043)) (lf 864795044787617948) (lf 6174687252)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 117659958689846) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 68725718605853)) (node (node (lf 101715631349897) (lf 3244303) (lf 101715631349897) (lf 101715631349897)) (lf 8855301943827497320592) (lf 44535120453701) (lf 53332622934096)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 94300641436780481776779288) (lf 15906611405) (lf 130857655943338))) (node (node (node (lf 237573) (lf 141303419363537) (lf 237573) (lf 237573)) (node (lf 252227970163589156) (lf 12885426193) (lf 252227970163589156) (lf 252227970163589156)) (lf 34638576148511) (lf 122060287959238)) (node (node (lf 1946361877) (lf 140203706269886) (lf 1946361877) (lf 1946361877)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 9445602264933327044768) (lf 1008927827197264028)) (node (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (lf 4094107669) (lf 128107668906181) (lf 123709890896033)) (node (node (lf 87045020344130017658339344) (lf 11275378728) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1531963) (lf 14966989007) (lf 8389501005)))) (node (node (node (node (lf 286739) (lf 8523751535) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 104466222637210) (lf 101553901350691461298487312)) (node (node (lf 253959) (lf 17249018089) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 1794139)) (node (node (lf 100615582834835) (lf 141303419248833) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 5167980613) (lf 105784551419033653416149022)) (node (node (lf 6241361941) (lf 3309887) (lf 6241361941) (lf 6241361941)) (lf 101717107859607) (lf 120410282221763) (lf 573478))) (node (node (node (lf 172037) (lf 140203907735759) (lf 172037) (lf 172037)) (node (lf 368677) (lf 12885426183) (lf 368677) (lf 368677)) (lf 68723839311917) (lf 680003)) (node (node (lf 1187857) (lf 68726725247036) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (lf 35738221944865) (lf 999920078253801626)) (node (node (lf 252219172996694036) (lf 3350935) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 97318524526761) (lf 139653010145376) (lf 97318524526761) (lf 97318524526761)) (lf 5839052867) (lf 140202699612367)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 6241755205) (lf 60480388161578))) (node (node (node (lf 1122313) (lf 62129789829168) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 16912449543) (lf 100616656707747) (lf 100616656707747)) (lf 1135012671898615964) (lf 1761367)) (node (node (lf 5570224147) (lf 8523595838) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (lf 106115557171377) (lf 68725987057741)) (node (node (lf 7969822190145161576596) (lf 3162391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417811) (lf 43985364631620) (lf 53332488618016)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 5436465223) (lf 62129722712141))) (node (node (node (lf 630813) (lf 132507057660081) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 14362001425) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672815) (lf 122060220711062)) (node (node (lf 86321931657363) (lf 141304359002305) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 120409073885339) (lf 3326247) (lf 120409073885339) (lf 120409073885339)) (lf 32989107339300) (lf 8560262142083443769540) (lf 141302345375905)) (node (node (lf 106113677910169) (lf 12483338298) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487963) (lf 16040714443) (lf 132507057873101)))) (node (node (node (node (lf 1204357) (lf 69826572574767) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 17046741118) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 132505178595529)) (node (node (lf 647215) (lf 16712016057) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 109961363914776) (lf 58827026571307) (lf 58827026571307)) (lf 140200551833775) (lf 51133398212635)) (node (node (lf 118209782161559) (lf 9482770504547611443392) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 138552827412566) (lf 16040583343) (lf 16040583343)) (lf 112713432342723) (lf 123710025195735)) (node (node (lf 12684861595) (lf 3227975) (lf 12684861595) (lf 12684861595)) (lf 101167352037526) (lf 129206509461699) (lf 136905372803241))) (node (node (node (lf 1220741) (lf 1144046262788374734) (lf 1220741) (lf 1220741)) (node (lf 94569074278532) (lf 14362001415) (lf 94569074278532) (lf 94569074278532)) (lf 95509714830349899919622172) (lf 5839151123)) (node (node (lf 663569) (lf 141304224653533) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 292768064398032928) (lf 122060489179290)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 139653681234026) (lf 132503030849705) (lf 132503030849705)) (lf 118210990497987) (lf 8265145767599913156766)) (node (node (lf 6375596059) (lf 3277151) (lf 6375596059) (lf 6375596059)) (lf 8120705081) (lf 13758980293) (lf 60480320782378))) (node (node (node (lf 79791760605864921497911300) (lf 62129655382064) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819747502366670982) (lf 10200743953) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356244511) (lf 52232641372183)) (node (node (lf 10403094675) (lf 141304358887615) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 141300197728433) (lf 105181121531399715726917660)) (node (node (lf 1269787) (lf 3162395) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 128106595147973) (lf 123710025212065)) (node (node (lf 53328528793629) (lf 1106053) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184553) (lf 6375989323) (lf 7315742765))) (node (node (node (lf 1417361) (lf 141303419117745) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 15033171985) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608588390430) (lf 136903762043081)) (node (node (lf 30238247673875) (lf 141304358904033) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (lf 5570650179) (lf 53332690001999)) (node (node (lf 120409073868947) (lf 3260715) (lf 120409073868947) (lf 120409073868947)) (lf 32989107224596) (lf 8560262142083443769480) (lf 9445746397716005126304)) (node (node (lf 123705863938201) (lf 13422862408) (lf 123705863938201) (lf 123705863938201)) (lf 32439015923739) (lf 8781650092566125297862) (lf 139104396091597)))) (node (node (node (node (lf 1335431) (lf 69826438324303) (lf 1335431) (lf 1335431)) (node (lf 2751766563) (lf 10200743943) (lf 2751766563) (lf 2751766563)) (lf 4094124077) (lf 132506252353741)) (node (node (lf 1695889) (lf 1153058409375531192) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 128653061865496) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751548574) (lf 423388948615217178)) (node (node (lf 118209782210711) (lf 3195139) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (lf 112163609419908) (lf 123710025162959)) (node (node (lf 14832378013) (lf 3244363) (lf 14832378013) (lf 14832378013)) (lf 4362543159) (lf 1053955576194228418) (lf 136355549880488))) (node (node (node (lf 73735) (lf 1144046262788145326) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 15033171975) (lf 2751782947) (lf 2751782947)) (lf 139100906021037) (lf 6241804309)) (node (node (lf 1712273) (lf 16980484285) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 139649252048936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421857) (lf 6241869901)) (node (node (lf 101715094462601) (lf 3293453) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 138555109113976) (lf 132504104607917) (lf 132504104607917)) (lf 963880284776317062) (lf 1843297)) (node (node (lf 10805829787) (lf 3195245) (lf 10805829787) (lf 10805829787)) (lf 35737953443865) (lf 14832771277) (lf 130857723322570))) (node (node (node (lf 7379454313395251101828) (lf 132507192107185) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 12214255633) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956087) (lf 51682885550102)) (node (node (lf 1677893651) (lf 140754603065534) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 7121298999747529801888) (lf 139103053766861)) (node (node (lf 50031738707987) (lf 3178785) (lf 50031738707987) (lf 50031738707987)) (lf 4094058533) (lf 128107668906183) (lf 123710025113761)) (node (node (lf 35736342732825) (lf 1187973) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120780456) (lf 7449862223) (lf 7584194637))) (node (node (node (lf 1679493) (lf 9445818464107209818288) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 16107044881) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405471) (lf 123709622395033)) (node (node (lf 47832447000599) (lf 141304224751841) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 2214830107) (lf 3260721) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 58829979639883) (lf 884804)) (node (node (lf 8264866511433774596240) (lf 14630821978) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205571098) (lf 62127843434569) (lf 1080994218401956012))))) (node (node (node (node (node (lf 548869) (lf 69826572574827) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 16107044869) (lf 2617548835) (lf 2617548835)) (lf 103916399583387) (lf 62128917192777)) (node (node (lf 253969) (lf 2072825) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 16912621692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117039) (lf 1117012018962432152)) (node (node (lf 84023517438318590189256710) (lf 141303956250849) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (lf 5167947843) (lf 69825364451359)) (node (node (lf 4093911069) (lf 3277117) (lf 4093911069) (lf 4093911069)) (lf 279253966913847318) (lf 12175328519691929477186) (lf 7449665575))) (node (node (node (lf 873787397950718084) (lf 140203907735787) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020234789) (lf 12214919222) (lf 3020234789) (lf 3020234789)) (lf 4362575917) (lf 8855446076609906933904)) (node (node (lf 1695903) (lf 8389361724) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 100066832859176) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260913) (lf 121510733373595)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 131956428636256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5302198343) (lf 122610245099727)) (node (node (lf 1302559) (lf 3211601) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 5436448837) (lf 61030211084331))) (node (node (node (lf 1237127) (lf 62129856716849) (lf 1237127) (lf 1237127)) (node (lf 3691372583) (lf 16107233392) (lf 3691372583) (lf 3691372583)) (lf 1135012671898730668) (lf 5503483924)) (node (node (lf 5570207763) (lf 69826438225983) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 119858981978166) (lf 3288703013) (lf 3288703013)) (lf 106115691323553) (lf 6510321741)) (node (node (lf 119309428072601) (lf 3260687) (lf 119309428072601) (lf 119309428072601)) (lf 450611) (lf 40136939708425) (lf 53332622934048)) (node (node (lf 12819095707) (lf 3342703) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 8707854109071898132676) (lf 1941613))) (node (node (node (lf 368645) (lf 141303419347177) (lf 368645) (lf 368645)) (node (lf 252224121671548936) (lf 12886089792) (lf 252224121671548936) (lf 252224121671548936)) (lf 69823216705591) (lf 122060287959190)) (node (node (lf 1946361877) (lf 141304359002361) (lf 1946361877) (lf 1946361877)) (node (lf 15906349229) (lf 139650460008506) (lf 15906349229) (lf 15906349229)) (lf 9445602263833815416992) (lf 1135028616763637916)) (node (node (lf 120407194837147) (lf 3211559) (lf 120407194837147) (lf 120407194837147)) (lf 3825508373) (lf 128106595131529) (lf 141302345474209)) (node (node (lf 87046200935750735069642768) (lf 12214255621) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638710399019) (lf 16040730831) (lf 8389500973)))) (node (node (node (node (lf 548883) (lf 7584211023) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 114912858317001)) (node (node (lf 385031) (lf 17249018073) (lf 385031) (lf 385031)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 52233044189267)) (node (node (lf 118207768879251) (lf 9482770506747171700960) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 128657222615126) (lf 16040452267) (lf 16040452267)) (lf 5167980613) (lf 105785658228184424664121374)) (node (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (lf 105015642742935) (lf 129206375243971) (lf 7382548518))) (node (node (node (lf 303109) (lf 140203907735727) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 12886007872) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 679955)) (node (node (lf 139273) (lf 17249050861) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 117659019165736) (lf 102816082649251) (lf 102816082649251)) (lf 292768064666533936) (lf 122060556427418)) (node (node (lf 252215324504653832) (lf 3178761) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 106114751783085) (lf 131957099724906) (lf 106114751783085) (lf 106114751783085)) (lf 5839118407) (lf 140202699612319)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 7315497029) (lf 495455339819909162))) (node (node (node (lf 40134926082057) (lf 508967238280806448) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 16912539772) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 52232641470535)) (node (node (lf 5570256915) (lf 69826371108926) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 136351656640566) (lf 7315234853) (lf 7315234853)) (lf 106115557171361) (lf 68725987057693)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959873587) (lf 40136872591368) (lf 123710025212121)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 6376005711) (lf 62129722712109))) (node (node (node (lf 630829) (lf 141303419314385) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 14362484822) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672799) (lf 123709622509769)) (node (node (lf 85771907383428) (lf 141304358969585) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (lf 5570601027) (lf 53332690034767)) (node (node (lf 102815008776339) (lf 3162411) (lf 102815008776339) (lf 102815008776339)) (lf 32989107339284) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 123705863954585) (lf 12885426181) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115755) (lf 14966972615) (lf 132507057873069)))) (node (node (node (node (lf 1335429) (lf 8523735147) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1187847) (lf 11476983971) (lf 11476983971)) (lf 4362575931) (lf 132506252353743)) (node (node (lf 9961593105864873607174) (lf 16711884985) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 117657945423896) (lf 32438613270563) (lf 32438613270563)) (lf 140200551833759) (lf 52232909905947)) (node (node (lf 100615985488019) (lf 9482761497348356702400) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 918844288368394372) (lf 123710025195727)) (node (node (lf 14832345243) (lf 3342663) (lf 14832345243) (lf 14832345243)) (lf 855785096552431766) (lf 129207314800843) (lf 132506789159081))) (node (node (node (lf 1351813) (lf 1144046262788374702) (lf 1351813) (lf 1351813)) (node (lf 94569275629700) (lf 14362402902) (lf 94569275629700) (lf 94569275629700)) (lf 106115557187757) (lf 6107586627)) (node (node (lf 1187977) (lf 141304224653501) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 292766964886405152) (lf 1810525)) (node (node (lf 88520954929289) (lf 3195149) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 136355548954736) (lf 132504104607919) (lf 132504104607919)) (lf 118211393167559) (lf 9371954918371161129118)) (node (node (lf 4228112407) (lf 3318163) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 14832738507) (lf 131407546245323))) (node (node (node (lf 110512261243017) (lf 132507192107241) (lf 110512261243017) (lf 110512261243017)) (node (lf 819750800968704134) (lf 10201735192) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823350956091) (lf 51682885648454)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (lf 141300197728417) (lf 123709890977997)) (node (node (lf 32437539397651) (lf 3195163) (lf 32437539397651) (lf 32437539397651)) (lf 3959840787) (lf 119311039013063) (lf 141302345490649)) (node (node (lf 35736342749209) (lf 139269) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 7449731147) (lf 68726792478797))) (node (node (node (lf 1679505) (lf 9445818464107210014928) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 15033573472) (lf 128104447402121) (lf 128104447402121)) (lf 96114251522628260181950494) (lf 119311441666201)) (node (node (lf 47830433718291) (lf 141304358904001) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 138551351017536) (lf 4228243499) (lf 4228243499)) (lf 369335856072785987) (lf 69825498701911)) (node (node (lf 837756402579759250) (lf 3309867) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 8560262142083443753096) (lf 9445746397715736690848)) (node (node (lf 123708011454621) (lf 14362001413) (lf 123708011454621) (lf 123708011454621)) (lf 2287666513556575436826) (lf 1712209) (lf 139104396091565)))) (node (node (node (node (lf 1597575) (lf 69826438324271) (lf 1597575) (lf 1597575)) (node (lf 2751766563) (lf 10201653272) (lf 2751766563) (lf 2751766563)) (lf 4094124061) (lf 132506252353737)) (node (node (lf 1302663) (lf 2072701) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 131951596797976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 414381199000682522)) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416605737) (lf 136354072559706) (lf 35737416605737) (lf 35737416605737)) (lf 1630279) (lf 140202833862871)) (node (node (lf 12684861589) (lf 3260747) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 1053962173398221003) (lf 131957033337000))) (node (node (node (lf 188423) (lf 1144045712696787118) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 15033491552) (lf 3154452519) (lf 3154452519)) (lf 139100906021021) (lf 5570600981)) (node (node (lf 1204243) (lf 16980353213) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 141300197744829) (lf 8389369947)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607913) (lf 139654620758136) (lf 132504104607913) (lf 132504104607913)) (lf 963883583378350214) (lf 53332690051153)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (lf 66524816023593) (lf 15906513101) (lf 130857723322538))) (node (node (node (lf 237585) (lf 141303419363561) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 12215001142) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956079) (lf 122610110881991)) (node (node (lf 1677893651) (lf 140754602934462) (lf 1677893651) (lf 1677893651)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595545776) (lf 139103053766813)) (node (node (lf 10404224882845128286226) (lf 3211553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094058517) (lf 119310502125705) (lf 123709890961617)) (node (node (lf 53328528777241) (lf 10200743941) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120780440) (lf 4058707078566841499718) (lf 7584194605))) (node (node (node (lf 1417373) (lf 9445818464106941382832) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 16107315312) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117051) (lf 136904298930329)) (node (node (lf 47830836371475) (lf 141304224751809) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 123158724870216) (lf 7449600047) (lf 7449600047)) (lf 111063963566275) (lf 52232909938767)) (node (node (lf 1946378261) (lf 3309873) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 58829979607107) (lf 884772)) (node (node (lf 8265006124671624773776) (lf 15033171973) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 270248416591036442) (lf 62128917192783) (lf 1135037413930401964))))) (node (node (node (node (node (lf 155655) (lf 62129856929871) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 16107217008) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 101553310987325458780586000)) (node (node (lf 385041) (lf 2064632) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 17046683665) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117023) (lf 9150593986187843141784)) (node (node (lf 84023517546408279848181766) (lf 141303956250817) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040468655) (lf 139651399532616) (lf 16040468655) (lf 16040468655)) (lf 5167947843) (lf 69825364418639)) (node (node (lf 6241394717) (lf 3162431) (lf 6241394717) (lf 6241394717)) (lf 279253416822489110) (lf 120410416455883) (lf 901190))) (node (node (node (lf 1089541) (lf 132507192090831) (lf 1089541) (lf 1089541)) (node (lf 3020234789) (lf 12482723847) (lf 3020234789) (lf 3020234789)) (lf 4362575901) (lf 712787)) (node (node (lf 1695919) (lf 68726725247036) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 102265856147496) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260897) (lf 122610245001371)) (node (node (lf 18143619768329) (lf 3293443) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645491191824) (lf 136354475212896) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5839069255) (lf 140202699612375)) (node (node (lf 2214846491) (lf 3244369) (lf 2214846491) (lf 2214846491)) (lf 66524816023607) (lf 6241787981) (lf 59930564976683))) (node (node (node (lf 1368199) (lf 62129722499121) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 16643981319) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135012671898730652) (lf 50583038361620)) (node (node (lf 1812127763) (lf 8523726942) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 123157516910646) (lf 4094042157) (lf 4094042157)) (lf 141300197744817) (lf 8389402717)) (node (node (lf 6789122479188201341064) (lf 3293455) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 483379) (lf 44535120453641) (lf 436900847076114464)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 1695823) (lf 7584194667))) (node (node (node (lf 630789) (lf 132507057856721) (lf 630789) (lf 630789)) (node (lf 252227970163589128) (lf 13422362641) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823216705583) (lf 118761685827734)) (node (node (lf 204821) (lf 141304359002353) (lf 204821) (lf 204821)) (node (lf 8707709976289488486564) (lf 109964048269376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1597507) (lf 1135030266232406172)) (node (node (lf 102814874558611) (lf 3227943) (lf 102814874558611) (lf 102814874558611)) (lf 4093943829) (lf 128107668971721) (lf 141302345441489)) (node (node (lf 87046201075363972919820304) (lf 12214902838) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399003) (lf 13893198023) (lf 110016824881924623630434348)))) (node (node (node (node (lf 548899) (lf 7584210991) (lf 548899) (lf 548899)) (node (lf 225203073663139875) (lf 16912523388) (lf 225203073663139875) (lf 225203073663139875)) (lf 103366643761306) (lf 123709085573325)) (node (node (lf 385055) (lf 17249018041) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 52233044189211)) (node (node (lf 100615985504407) (lf 9482770506747171569856) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 131955757547606) (lf 12819226791) (lf 12819226791)) (lf 598085) (lf 105785658228184424395685918)) (node (node (lf 10805813403) (lf 3162439) (lf 10805813403) (lf 10805813403)) (lf 104465954168998) (lf 129207314784459) (lf 7382548518))) (node (node (node (lf 565253) (lf 140203773485263) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 13422362631) (lf 774711505958748292) (lf 774711505958748292)) (lf 8389107757) (lf 6107619411)) (node (node (lf 270353) (lf 17249050845) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 119858042454056) (lf 129204361715875) (lf 129204361715875)) (lf 292768064666533920) (lf 999920078253801626)) (node (node (lf 252219172996694024) (lf 3211529) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 132503030849709) (lf 136355146301546) (lf 132503030849709) (lf 132503030849709)) (lf 98530627489893313900199942) (lf 140202699579599)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (lf 4362543145) (lf 7315628109) (lf 495455339819909162))) (node (node (node (lf 79790579942186610048679940) (lf 508967238280806448) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 17046683655) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244535) (lf 52232641470487)) (node (node (lf 3025491222364862709779) (lf 69826371108926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315365933) (lf 138550679928886) (lf 7315365933) (lf 7315365933)) (lf 141300197728441) (lf 8389369933)) (node (node (lf 7969822190145161576584) (lf 3227927) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405347) (lf 43985364631560) (lf 123710025212113)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 7449747535) (lf 8389501035))) (node (node (node (lf 9887797121271134814212) (lf 141303419314353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 14630469649) (lf 97318121824393) (lf 97318121824393)) (lf 96111964126363120197550110) (lf 136904298930391)) (node (node (lf 85772108734596) (lf 141304358969569) (lf 85772108734596) (lf 85772108734596)) (node (lf 4228259887) (lf 128655746220096) (lf 4228259887) (lf 4228259887)) (lf 5033746499) (lf 69825498701915)) (node (node (lf 120407194820755) (lf 3195179) (lf 120407194820755) (lf 120407194820755)) (lf 30789681315860) (lf 8560226109437932765320) (lf 8302034753247350751392)) (node (node (lf 123708011454623) (lf 12885991488) (lf 123708011454623) (lf 123708011454623)) (lf 34638576115739) (lf 16040714439) (lf 139104127639757)))) (node (node (node (node (lf 1597573) (lf 7449960527) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 1105937) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026797) (lf 123709085556937)) (node (node (lf 1302673) (lf 141303956185305) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 119856968712216) (lf 58827831877675) (lf 58827831877675)) (lf 7084410014100092207262) (lf 423388948615282762)) (node (node (lf 118208171532435) (lf 3162371) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (lf 109964384813188) (lf 140202833862875)) (node (node (lf 10805813397) (lf 3162443) (lf 10805813397) (lf 10805813397)) (lf 104465886920854) (lf 129207314768067) (lf 136904835670185))) (node (node (node (lf 1613957) (lf 1080995317913600174) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 6107586579)) (node (node (lf 1319057) (lf 141304224522429) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 136350717116456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421881) (lf 6510321755)) (node (node (lf 101715631349911) (lf 3244301) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751766697) (lf 138554572243056) (lf 106114751766697) (lf 106114751766697)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 6375596055) (lf 3342687) (lf 6375596055) (lf 6375596055)) (lf 8120639529) (lf 15906480331) (lf 130307900137643))) (node (node (node (lf 6198790635083801870468) (lf 141303419363565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819750800901554310) (lf 11274616849) (lf 819750800901554310) (lf 819750800901554310)) (lf 35738356211759) (lf 51682885648406)) (node (node (lf 84672462880915) (lf 140203773386943) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 141300197695665) (lf 139103322218715)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (lf 3825623077) (lf 128107132035271) (lf 123710025179297)) (node (node (lf 53328528793625) (lf 1187845) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 6375989319) (lf 68726792478765))) (node (node (node (lf 1286277) (lf 9445818464107210014896) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 15704342545) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 136903762043033)) (node (node (lf 30238650343447) (lf 141304358772929) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 139650862661696) (lf 7449468971) (lf 7449468971)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680295) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 123708011454617) (lf 14362386518) (lf 123708011454617) (lf 123708011454617)) (lf 279256166205636650) (lf 62127843434573) (lf 1135039063399416012)))) (node (node (node (node (lf 1335443) (lf 8523735119) (lf 1335443) (lf 1335443)) (node (lf 3020202019) (lf 11274616839) (lf 3020202019) (lf 3020202019)) (lf 8389107771) (lf 8265082710607389065360)) (node (node (lf 1433735) (lf 68726792364093) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 136349643374616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588483047582) (lf 423388398255423514)) (node (node (lf 7895918115861830975622) (lf 3227907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 138553095848026) (lf 62126769446957) (lf 62126769446957)) (lf 47833655337027) (lf 123710025162911)) (node (node (lf 14832345237) (lf 3293515) (lf 14832345237) (lf 14832345237)) (lf 3825655833) (lf 1679437) (lf 136355079848104))) (node (node (node (lf 319495) (lf 1974385) (lf 319495) (lf 319495)) (node (lf 3691323431) (lf 15704342535) (lf 3691323431) (lf 3691323431)) (lf 139101174472877) (lf 6241689621)) (node (node (lf 1543675923) (lf 139104127525053) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 106115691389105) (lf 6241869853)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 139654889193596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 963883583311200390) (lf 53332690051105)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 66524816023577) (lf 14832738501) (lf 1071986469458493610))) (node (node (node (lf 368657) (lf 132507192074449) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 12482723857) (lf 26940786647049) (lf 26940786647049)) (lf 69823350956063) (lf 122610110881943)) (node (node (lf 1946329107) (lf 1153061708313116862) (lf 1946329107) (lf 1946329107)) (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545760) (lf 139103322218701)) (node (node (lf 10404368998033204142098) (lf 3244321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3422855189) (lf 128106595147913) (lf 141302345474265)) (node (node (lf 53330676293661) (lf 10201636888) (lf 53330676293661) (lf 53330676293661)) (lf 1116994424628641944) (lf 14027448523) (lf 68727060930637))) (node (node (node (lf 1679517) (lf 9445818463007429755056) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 16643981329) (lf 128105521225897) (lf 128105521225897)) (lf 106115691372719) (lf 136903761928345)) (node (node (lf 47832446984211) (lf 141304224686305) (lf 47832446984211) (lf 47832446984211)) (node (lf 4058562945784431853606) (lf 128656283091016) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1613893) (lf 69825364451415)) (node (node (lf 4093878299) (lf 3326257) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 12175256455500821782594) (lf 557092)) (node (node (lf 8265006124671624741008) (lf 15033475168) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 279255615845777434) (lf 53331750395977) (lf 1135039063399170220))))))
set_option maxRecDepth 524288 in
private def p2185203 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x11341c84bdf93ea03c46068bdf0732306c1cf89e4981b27d46068bdf8cde2f7c4fe4c0d93ea03c460689ed1856279461ac345178d30ce1a2836e981b27d40788c0c98631ba43a44c0d986230344fe4c31805600a40f08130985f1ba44654c2d82e61042615c3c9183530a640f88c698131be44664c058fe621fa001c7f3181100060788003000203ec4f28c0507320ec44f68c1f13d2309e1a38c258c4e220a611c80b0f0d30864058788983f11dc1c84c1d891a102a000c00300020ee46024c07904223224e6c3990721255611b83968003282403181af0002273460383750212253448e895502be27d400180f1005e00ac6028399183619bc4fe86b70c91306e4eb89cf0cca199c1c98391039a17b460cc30f0151305e381881b119d301e60389e4982b1be43a48c138b9e231a608c6e9118d303e3368664981b2f6c4fc8c0b8e261992604c7f50105301e001839f180b00ac014813097d30c342084be38e3a23724a9c9c912a52f6646585db1191275604a815f128204a64e58954800706bc078812900062f6407d8be313da27940e889d513fa2fa4226848317ea2842601c7d90ef92fd637a88ca97d327b44f2802d005600a45f483730826137c27083c5062e2fd25f4c9e513da300c0a98be913d20e44267840a9807054c5e3834713d2300621c840a97a3202c46349d580c62754000873b03ce256c48c895317a12ffe22688ca97d32fa45064bfd8caa17644634bfb9022231a5fcc33d09c52fae38a85950d5d2f8e0948be317d52fd613089e097df00bc0158bf097d72fac0f089fd17b203ec4f280030252275c4e7802d00562fbc508848d092612544f480a917ea283420c837297ef185443d4bf58e4223a446c88010f112fae5ec80f102a604a407d89e503c227f45f58bef14212fce4428a0d08520dca5f8c6270c892fbe5ec802f0056232c327864497db10644524beb97d6275c4e788dd11b61c8439180a906220e5a5f5c02d005623a45068be913d2102c209837297d300b45d74be78e4a2f962ca86b297bf00bc0158885141a1b1c3244bd997be1134001812901e22f8c4f68bd913c22f944f283c507212f960948379178d2f8e016802b094e0dca5f0c821119d2f7e0018129035e018c00089cd07ce04244a6891d12aa2f6c0af4bdd8dde232a5edc62900092f66016802904c92f3e394866a87cf0d141bf4005805e00ac3224003825206bc0788005179e03ec0014369879a0e4a001cbd900c6000c00089cd05f2091c4b2891d12aa05741f783e706d12f664f28237178e22045da806313aa00044e68397068e27a40ae848d12aa284448e88c917af2504410809497ab0f4c19e828a97a710fc0414bcf825206bc0318001139a2f3c084894d123a25545e8cbc902b92f3e094837b178d2f363028550979714743354bc5901623225dbc02f005a1dfa4cec7270cd5249635c88a48bbb14943c343f3938e259a033c34706dd0016094802d005209a45e280fb13ca07440d7815301e2275c4e7806313aa00044e682ed00ce27a40ae8955123a25044a680950b8e00145e08bb703c227e450089fd07e6104415880a90e32073a1f9c9d7139e122c24480a880cf0bb45e280fb07e606bc03189d5005e00ac00089cd00ce02544a0891d12aa057c31786448b0b120c1cb4067800a12a425583f711022ed2002c2ed035e019c032806313aa00140008bc102be254c4aa895912322474492895b12ee25344ce81e7064e2edc40685850bb92f161f98129035e018c00089cd047e04244a5894d129e246448e892112aa250c0ae8bc502bd2f261a38bc7805a00ac1b74bc593aa00b401489cd047a0254134897712b62f1c2548bc4978f019403189d503ce0c9c37685fd0d6e1d0a5e2c02f005612ac1fb8bbb910219125dac52d0caa264e2ed878692e7271c4c943f3835e0bcc5da83f307e2018c000897302be08fc5dd89f5178718bc4414bc18c5e1bf45dfc52d0ca92eee4f282f3046e03c403289d5000600044e6864b021225344a7891d124225bc4a1829f012a171c40b8bba977b14743c34bbb93ae273c1cb88c91422125424980a8977323dc336871d0ee925ce179806513aa000c4e6895512b224744928941129a25cc04a829f047e2eda1b4c02d00560da25dbc001139a042429688170f0d2ed60328063000600040ae829d176725645d8c9c312e52ebe1a3841f06d52eb61a2839d06dd2eae287877e975318a44414b9f8bde2e7a5d3c2b30f852e963e387aa97471f3c3d44ba18f9e2d425cfc31301512e7647688d89737165c1598024973316dc3584b97854610325cac82b1727239c46c4b91820203fc5a64b8f81ce2a625c6c4910e62238a5c5c1730d592e2623d840a970f14742f94b8581f60e025c1c23f06fd2e0646b840a96ff246c0084b63802208ac5b14b7d8db6020a5bdc43d16b52de63de87c305ca16dc0414b77861e085a5bac94116e701bc5b8c91d12692dbe401878896db24640708b6b922e00425b4c5970f812d9e0748b6580222d8e037891716c327244994b5d96ba24fa5afc99716bb27244d14b5b8fe21fbc0414b598b2a2d5e39586a896ab11944644b538fb22d4621488a2969f143c57e4b4d848609145a5c011012a246c4e589409693250404a4b4789f21eea5a2c3cb029d2d0e08986668bbb14b437985fd0bb92d061d083b3157d) (ReplayFast.packedGroup 6 0xb1425a4ccf868a0e02665c7b30f56168c2bf4cc9902a3122663c1d908b212ca64bc0b9016e0ecc1d08c9714c9330e071836c997b039c5f84caf882a12ba64eca1513ae02ac07980f71699259e53c8c9d110a2a046578a651986259c5448cc7197a2962663c0bb0172025c03882290efa1f143e38a7d11ce21ec46088010f1208dc11f8a5d19822984246840b11ba0e5c06a86a302ed33061d98347082a0daa65ec9671512327453c80bb017232f4400880314fa239c43d887d0f8a1e546414cbd9992259c5448c9d110a2a046578a650766330c53c8a1513ae02e405a80ab00ea01cc03887890f0e08dc28e8ccb04320a1c1418ccf198e1ba446a8cbd14d21e5453e87fb0f8e230442586b50e9a29d43718745174a1a8c255828f1982103c1a38a60998f02e411b80b514f232746578a65110a2a041d9851d199608641418287198e259c5448a1513ae02ac04d80990cd629b43138bb50a4e14ac5348795106e23644748683079629741a28b910701333e09f838907b9332e05d80b50efa1dfc5d587c709fe29a453e87950add33264b38a89193a29e405d80b9016a33243c48787046e333c4738ccb050e21fc669c21919a31f143be4ccf993a32bc5328cc3110a2a041d98a7912ce2a246648a1513ae02ac53e8ba5051e10245308347082a3302666cb9114b9331e4b38a89193a29e42268cc9198d332e3ca88e714d232f446e4cc99002200c46d88e714f9331e2268caf14ca330c53c8a1513ae02ac3c48787046e331c52e8345089e11644418a610c5a18ac2048b4d051e17443d94cc7889a259c5448c9d110a2a046578a650766330c05c80b5013602641cb838f01e204fc52a80e7025607842538a7506e623a410c88dd11b60a1c3a68837198b21544604967993a22146578a65198629e450a80ab013201cc40a87890f0e231c464823705f2175c0dc844d08b6115404a8a5d14c2250c1cb838f0812248409f82b712ce0f841018259048d330e64e80ab13ae285453c88851502104c6578a65076622c445d8cc3151233041a28a5d017602e404d8099107a205443d8789119229f411b844d0f8e212c1c783970efa12a4078813f06be04ac52a4cc3993a22145408caf14ca0ecc209807300e2110c53c8a1513ae02ac661848d14ba0d146604cc3993a22145408caf14ca0ecc20988b1117602ec05c809b0132237446d8801106e1e243c3887f046e32f4534879514b208a411f837314ba039c1c78397027e295265ec50f0a4e29b4393871d14e229d431486b70c8132be64e8a79142a275c05c80b7015632bc20988bd116210e45308347197a33041cc84e3089a2a241a383f91752054c53888cb0dd21ab2660c88306da0dac316862b0c7a03a4111822b00221dec48b87d1123232fe499806e997b32fc65e88da997f0d1c05c80b7197e11346604cbf868e02e405b83f902a632fc660c4e307320db41b580e7045229541e88a58997f235c3568ba914e132be53c8caf193932ee3748772995f32bc44280b9016e32ec65f84e511d62404544880514f932fe40084c3197a20545444cbd88fa236453083471752220c53886270e4e29b265dc44d15022324544847d0906298452e83471106189c5368ba914e21c9c1d0838101e232e65de866a995f02e405b84e1115e240c475890114ea2a2453e87c7100a1ea446385770dd21bbc6574cb78826229265ac41f114932765428a790f9e3274659ca7519631b1c4504caf8d5229c264ecc9d111a221a656c34b16d532ae226840896d724645b54ca7889a104c2704c9d993a02ec05b87730dd229e454280b900ea01cc65386bd14e21c5c54488c71002201453e87fd10f5329e3748ca714da1c4c3388a7114aa32a63148c94994f189c652cc9914aa19ec651ca691943149c32a4c9f8f9e228264eca8500ea01c435a86e7191a29a4336867b14da326e52a8c998c4e325264bcc9114b932560738642992721fc53e4c918906138a647c429114932366438a7899170d1c644c0e706d9321e3e78c80990b1f244504c8394d23206287877a98ff0a5c14d86990d2e055c0ad857d0af22d924cbc9c9132d111e27c85b30a311116223807d08892f4e2208bd298fb0f141c74c7b83ea1b843b84c7991b223742438b9e98ef170c04186e10ff931d663a8afd0cde2be263ac6730cf22c2a639c5bf0a3131c605b80bb14da29d4337877498df01cc03a80bb0ffa21fa636c3b518d701340984c698d661aa433580d50dba05d2633c6650aaa19aa632c1bd039213825bec6dd16f9318e2f585df10f92386242882d11c13186415861310f9317e24188dc98bb0f440fb814e98b719ec3ba4c598dd230f262bc33d09b930d61d08c3498ab21fc183887498a7092c1c94c518e3614d43344c4f8dd61d12626c46517e9312e3e78a009893116c4644c47846e0e4a622cbef13e9310e4128b9c98831bd461e4c3f8852249261ec45b119530ee04a846f131325144e18988986f08dc3c64c138bea1dca002c5270f0d00060008a09077200b4015836f110200125f9c5cd182526c64e489b097bf0cc426d4949936e24ae04a892b12910006078800117be03ec4f28bf307320ec44f68c1f186e27a261cc44d17e930de4428347072228342268c2b883e0fe260dc6050e912fce5ef80fb01e227945f989ed0792307c5e489e897e700b40158bf2981b)) (q (ReplayFast.packedGroup 6 0x10a453284e1089a11f45e28a889b1302e405b8cb514c22294647841314ca11dc2704d4f8fb232025cdc37d0e9a1ad46c48dc70cca044c52a86630a3a04640788a8513b628646a78c85196a29e45308dcb05662e6c01286b30a66101c53480e7025a0134647878b14b229946e6c23718f9372e54288a10f0e1f146e4c8010f79371e52e8dc701e23624542874d0d6a198c6e48a891b962ef440088e3089a333a6e5c74d017602dc0388075074e1b9c53288f70ee9372628e8a5d017202dc40588a50f1a23245aa8413047e113422d8a6114b236c453283d109b5371e3a686649b133624544874d1b8b198c6e1c51d1845370622688c89b63025c50c811d01aa102a6c4c74d06fa1b5c53a86630cca03c46d8811314ba362453283a7068a0e042268dbf915e23726c4c8eb11ba325c226847d1b1136c6078851d14aa36c452e83ad1b7629944758dbd9a4623626ddc1e107dd36c60788da114ca36ae0f083bf07df039c095437d8e9a02ec05b807100ea1ad4538837d0dc61b943ba88ff1b56240c45b8a7d151229941f78a6d1b622f126dcc66314d935be05d80b91002205443d87e914f1356605d80b90132026c6b78d5910fd340e05c80b71a0536de40088c89b6b116c5e24d11889a11546884db38c5e32821f7c6ff0c5e0fba6d8c44d012e01c422a8a61081605dc06a866487df220c34c88cb02a611341f78d109b5f149c6d6c6050a9536ae47487749b471bbc463437d94e21ad46d1837d14da19b45348cdf8c5234aa652c4551191250e3e3877c86fb01d4038837d15022214372437d94e218bc6d1875f0e9a01c403a86b5194a1bfc37e870115121b941be8a5d11b223746d0844d091a325c5308a651002285405589d71a3a190428785110a12220c679878914d20d4c33d801114aa247c66f89c7082e250c25682ed01290df653886ff15121c0437e862f1a3a190464b8dab089a237c4008dad0ca60df43c64dad942a02ac4eb86590a4e14ac534867b14aa03745a687889b57285405589d71b5619641c283810a560d445a64dab942a02ac4eb865301f6295433d8a690a022e443c54da987022e441bf4c978732325a6d3c943012936960788146994b368c538862f0d6a32926d1c07100ea1b8a6d0c8eb18bd367e05c80b7089a113c2718a649b3b00840b98d149b3703c41c04d998fb21dea6cbc7b90b353656078865a9b2718bc69a4d918d6a22926c7c3c909c5363607886569b17323c5324d899a1229826c3ca79104a21ea6c2c215056d360e45088010f8a21ea6c0c7d9114135fe20984da9afb10645304d7b88ee29826bcc3cf029d324605c80b711d632426bbc8030f0d35ce1a2836a9ae314746914d699002236a69cc4a70e892466114877c8e9b01d403889190e9a1c7439386e28e9b34e4374807500e22a243a686e30d4235a453e8d710fd202ec05c8d731aeb35ac43d4d739ae61fa442e87ba9ae735ac6b74d7194f2345c5444d6f817602e443e88b310f135b63dd8d6b9002231a6b4ca891acf1ba45e84d6590761eea6b1c7c50ef5358610c8d5f81ce0dba6aec23f0f11355e30287429aa308a41b5474d951224643898a710c521d346a88a651aae29746adc345110535663f4883c9aaf1ad46aa8c9514a9355605b80b51aa7044c1e3814e9a9f02dc05a83990772353a6a8c9190e2629c431487511a721ba435a80bb01721a6446388cb02a62004226845514c2102c45f887b101629f26a7ca551a93044c0a74d39923201d403886e70e261b9248cc09b012e24646a487369a23102c530491980ea01c448c86e70e2e1b92490c1830e89246604b809b1a921ccc35186a10d1629b453a8d390dd21ad405c80b5013201cc4b38885115e22e445e8d310d021a0c3dd87c102462e0453082b5068e008c1018213042a34443cd8283079629743138a1513ae02ac32b86550c82347405f810109d203a40088917123e2464490895b12ae057c6a784a303c61d126a7ca5d14ca113c6a6c41507f1352e3138ca09a2302ec05a809b143201d44ed8d109a9329b431386e90d6a02ec05a874d0caa190428e84ff1a8f15b42938a689a8b02dc05a8399077e053c52a4d3994da34e435a8c9b016e02d40a480d91a39350e11483729a8308a43bf4d3f83c21d1269ec885150134ee53686270dd2195a69cc6e901e229b469bc6270cad34d607d86569a6715cc5344d31817602e441287e910f534be190884a9a5b02ec05b88ef0cf21dcc53486b51a57143c3204d298e2e1dca693c6270c81349637587429a4720043c34d21900a231a68fc80111b1347631386429a37075c3a44d1998fe2e9268bc815118d34562cd86b29a2711545ee4d118a3214fc2b74d0f902a1e1a686c8051a171bd44634bcd8a1e2f32684c34d0701341e30288489a0b149c3c54d03889a1194270843914c1340640a878899ff14343bd4cfd8a06147c2a64cfb8c622daa67cc6e90d5133de3e788a899eb113c1c04cf38c6633c61aa888299df08fc3c54ced8c8a33ae3648ce98c5618b45b24ce78fa23396288877a84bf097c0984c93817602e43e287c71925338e293865899c31f3c4514cdf942a275c05580dd01ca2d9266ec34d1105336e3e3877a8a8b15140964cd983b6038c0954b7f8022259448dc9cb1235247648e850916fd2dd65ba809496c301bc5b0896299af03ec32c4cd58596) (ReplayFast.packedGroup 6 0x396637f8e578c5e195272ac7c911451da63b4887e9ca721dc2de887c9ca307042714e4f83ea138248dc91b0021393635a86a896e30c8c0378b7112f1392e17782ed06fd392615884089c8f104c2044e45882603641b64e438f2e19fc44d4e4181a606440764e3f842608ca71ec055028d38ee10a84089c73015433f814e9c6f1ae44504e358d6a1d12719c0550ae92626121878888e320344078095131211c2718c7970ce6226a717c60916bb2d7404a4e2d85661022715c5330ccd38a637486629c4f1c9c4714e25846e0a0a711c1bb031e07ea710c28f1749387e0c7840a9c3b212c10c83170505386e20988a29c331f644514e178fb2212a70ac7971135384e3f488869c23242c30e887c8ff31044204819316f11fde3fb80810ff1383e4bb898f9392263a706c34d08ca0fe2705cb551192382622a8abe893701fc03e87fa8933126c05184989c0f149c32d4e058d9a22940c287449c0711b4700c709119537fe5588b2516562b6c1908455095937f636f86e1010509e613d82790ae937ee2e58654897b133c25e838e9bf301fc04084429bef181440187c9109137d6240810f072137ce56e841915dd37c62de861e9bdf0d346f6c44f06fd37ae2a187429bd3143c57d4c19808e30626f3c82d091e236a6f2c333105a21f26f1c49511b9377e1a383451579375e24a873111b9340e52480a8999b0724335493f939224fa4e0c4f90b3525063758654926b0e9c1c0493391c6236423e8914922f27244e0429197360df4313864b18e21b5c53a874d142a02ac4eb86b51bae1a0c09182910c8214243218787176a1e2c32c865505f62e4405f86f7108b0254081894513862542148cb9b0a3a0df4638864b0dae1ad43a68a751bae1a043418627017602d46818a650c8213fc288856f0c860a44544884511ce377a422c6b5173631c41be86d714ea192c313874d1502375c34186810a3a340c53286410a2202d405d84ff0ade190c1488a890a5614b450a80b90156275c53e879b122e195c37b88450f1208dc0748941050608643be87dd00de24cc4e4893f012a0c6c42887411269250650a80ab13ae0f2c52e80e1169924d611b8a15017202d405589d7050608643be87dd108e01bc49989c9127e025417c83b30965211650a80ab13ae200440780951282272c49a8ccd0e962104422877d1bc603a40374de3859612c46f0c44d11c5333605589d70e82077c03787dd063e214a48bc0d906fa1b5c53a8b9b0a5614b43a68a15016e02d405589d70d6a03c432980bf028e1d141cc83cb03b229741a28b4d0f120dfc400844d115e237a148c0d90a5614b450a80b7016a02ac4eb86f50cae1d0c3a280f1017e07640ef8147052229f43cd880b079633343c442918a82285405589d7107e1e543048a59134626944e489cb122e24fc49a8011012a01bc11d822306920a441074d0386fa31c45cd864b0dae1ad43a68a751bae1a043418627017602dc05a8de115121bd4320865709fe03c42b7864301b2051c1e383d114ba340c3cd4de1950202ec05c80b7016a23ac6ed86431bc2190406c84ff0ade1e6c1e884e3028e324422680f1199e29726f0c8eb1bbf34c44b34ddd868e0daa6edc8eb192d375e6eb8a890c4e192c50a80bb016a02ac04b80711432275c04d864109fe143c2848d2d14d215b45da878b0cb214fc11b80f11722008427d8a5d0d6605d46ecc48d072d375e31386f50c8213fc69686549bab143c2a54dc78fba1df26c4c41f115135663e288a09a8f08dc3c54d338d6a2fb2696c0bb016a14746a34c7197361d3405d80b500e201d435a88850dce31c45448d2d0ebe222c4828a7d184614742938d329a5b02ec05b87750cfa326a638c627017602dc4778d2d0ee92e6e5cd8a81110a31c2646c321096531c65428b9b15021d3435a8dc70e7631c44848d8a973729b46ac8a851b1232345448a85173629f405d80b9016e1ad445088a50f8a104c43d8801119211342708d8a9ba711346cd4dcf902a35726c4c6b51b162e6c53e807100ea242c3734d03951224046818dd29ab329b46ac8c8d151229743a68dcf0cc619ac0788d891ba1374e5448d6f119137461a283a107013566536874d1ab219ac6e7c51d191a2a245cd8dcf14f935665368c8d15122e6c53e8d590a3a373e4578d6f0f0d35665368d59191a2a245cd8a7d115e35ba6acca6d191a2a246e08789046e044c444837d0dae1d343318689191a2e6c53e80b9016e0e3c45788bd1ab213843ca83e0991b2e6c53e874d191a239c69888d910021e1c28e89670cc532365428dc7173629f43a680bb016e23cc3ba88d90cda20946468a689b8f01c403a86e69b7b008406a8d149b6329540898a5c9b13113452e80b9016e119422d8a6114ca10e426d813f1b612e6e5cd8a5d1b121d3405c80b71b7a19ac07888af117a0e841a28381089a23742708a8908b629926cfc4651b3e113c54488eb14c936f628e8d890e9a36f25cdcd890e9a2e6c28e8dbd915e308c6de8a8897371ad43a6837d1736362436b883f111219ac078811314aa1a246e389670cd6044c52a859709fa13fc6e5c0e70c91371e1be86d714ea222405d80b9016e02d44ed8075115e22f428c83b90ade039c3cd812b03c229941e284e49b132e6c0388075150a1b9c3af867114aa1ad46c48a5d075a02e405b834501ce32d41b68a610826))) (q (q (ReplayFast.packedGroup 6 0x138279cc32109593cde1e38f3582260e42799c41b1e6308941b54f2f86422142796c997197d05ee32180e702f531fe63f83f69e571adc3214f2986420ebc2564f2788ca0e02792c81516313c8e234846716e90b461138417063a0a5c1684f2181e20e4278fc15b16c93c76302854e9e3702cc05787489e2b3c5434c4a7194e2007400c801b13693c666138f0b16113c5e4428ab89dfb3bf40ae4f158cae06bc441815d0692247c4ab42d18fa60b42789c7d314513c464a78da69e1f078c786c92912c13c2e3148f069e13221458f4f07868e220a782c6c51e0714443204f01869a194277fc91f133505ee31486b70e861d145f9893912c2078c0bd86989dfb04a45a44efb8c52195a60ac745182a1b145ba4ef987660edc5544ef7876e0e845524ef5882a2912779cef31dea2c5c37f8b0a9deb1bbc37a8b089de72cac58a86eb16413bc61a6837e9ddf1cbc398801c9ddb178c2f685729dd7113c20c84ac9dd30acc3fc4ee794122c9c5238a7f166a2a7c3a2874303ba075c772c6030bfa2dd21e0cee5154a0f045464ee5875a0eac5454ee38f9e2b22770c1c702ed3b7e1e0804d04d13b760e081fa9db70c3418882169db32b345708eb716793b5e73687ba9dab029c2f487c3147a0ad2769c5ed0bd213f2768c049008a199a312c5e30c493b3e2f6853e9d9b2c8c35c8b189d9704743334ebb9c123aea764c45508ca2afa704c8cb1d6e3822763c77b1d8b1f3c5994ec39d6e2b2c6908ac89d83200c3d44ebf838e05d275ec7cf0ef53aee5698c3d15793ae63ec87cf16593ade23288ca9d6b11941fb4eb3957633bc5684eb18be220ec757c0a30e6d3ab6050809d0e6d3aae42e88650f753aa60e5811e9d4f200c5914ea5816a016a751ca9701f62b12750c11907213a7e20f88a29d2f0d0416f82d30f7938fe4da86b9142d300603f81748ca308fc441878b0ca20e0a528c7bb147a1ffa526c215071d08be109822e949308a45d74a45868e0ebc6a84a418b2e13f251ec7bb05b21f0a117c2d5045d28e61a6844f07462e0a51ac3a3047e099c69a80509453089c3be4025940e0092512c9f7145128864f78a24943b279c5104a19941e287250bc9ff143127ee5058a16939f284c4e749cb9406272a4e4c9f31391271e4ef89c69387278c4e149bb93d626ea4dac9fb136928c623b8c008153276c05449ab93b626aa4cfc9d9133d010e01880428073274401c498d804e2632516c0351c7d274e1808e9680b700c402d40578062015a02cc03100b101460568050809f02b40274053815a014a028c03b00a1013e01d804e80a700ec02940a993a602a200ec01d0151006e00d80a8803300640544025948a0092514ca35004928965168024944328940124a1d949a009250cca3d0049285e5248024939f294401249cb948200924e4ca310049271e50e80249387288401249bb945200924daca39004926ae50c8024933f285c012409f813e009204ec09d004901260248024808f011c01240438086009201cc039004926364e78024814302840124045808a0092037c98d00dd00464c6801092ff26344bf496b931a25aa04ac9b50129249e4da8926933326d44cf4939938624e2494c9c31251248e4e1892292f7270c4bd491f938e247a4a7c9c7129d24c64e38930930f272c4dd496f939626aa4b6c9cb1331258e4e5896e929727244c34947939225b24a2c9c912c524f64e4894a812b251c04a4939928a0252037c93d00dd24de49b806e925324e4037401192520042493c9270021248e4918010923f247c0084471901611c25c8c03d17212d3601f8b4c98f3012463c4cd987623362637c0b918dd3a7640180049c870f5c7214e3987ae38e274dc3c71be9238647a88e098f7240c63d4105807a0412193c0b1064d0c960588324865302c419441e3815e078a0f3c0af03cd079605781e4864702c41914109807a0422081c03d0205041e01e8106848f00fc123452f808214ba303c0b30c0d01460148050809f00a4027460b8166182a304c0b30c11014e01480529c7f0b5471f4e9781723a5a6f8c0bb1be134c64738d3098e700dc63946258176189229fc0490a7d14ee024853a8a7b012429e4539809214e228bc0370a2d016e021805a8c3f02ec30f46238176188a310c0bb0c4103b601980ec868302e41a0433f81720cfa0fcc0b703f107fe05b81fe80af010c02b4201816e080202cc04300b107ee05b81fa973f01245cf411d808a047208fc045023d095602382548243011409040ef806603ba1a1c0b9068508d601a823483fb02dc0fe4253808e094a12bc04704ad094602382508a3300dc28c4515806e145228dc0370a3508ce01a8232846300d4118422f806a08ba711c0b71c4539060198e40938316cc4e04447806e111a74cc66f0cc53a5e16983429d2b07841d884ae9d2706843738e918102112a747c055029d3a362ca86a89d171dcc3b681f70d093a260fa84e49d0f16543dd4e8583e21392741c5f10bc621f2740c8770bca21fa73fc0550ae539f62ca85f29cf70e7c5c24e798cda198a73bc05502a139d63db86b09ce7063c26f4e71838e102a737c61b0ee539b63f587ed010539ae1558408927f24fc04a4e6983a21d2a733c2cd06d5399636684311149398e17e82fb06fd39862368e5f8df6232a72ec0e308620db272dc18b06d924ee03789b51275) (ReplayFast.packedGroup 6 0x1f945918cbf127e171c1c8838f1d36042c39b86a90b2e0114127801aa0431e4444d501f94922ac25fec70717f940762ec8654a0371c1c6145019a03240345585019a01a2c9c80bc3b7202b0d1c20f8cb520270db4808c63b1105403e14f83fca01b1b1c65a4fb18df23ec2800c93f20022d22805c51d0a95402649f8b491eea3fac32186410a22142465f80df1235401e287854ca00b143c7f58640a00724fc5a48f7520063fac321500381ca0374800ccbf0a0a246a7ffc96d16913ff637c8c289edb220c3bf835312390f961f28f6d16513fee40a8b229ff316ac3224f6d96562ac47b68ff79dea2bb27b6c885045229cc51d8347164e0edc7c3841306de03840738a991eda232c46486e90bb630945858ff7158e3c440db83809fef0f1c7fac1130cd60e4c7f9c51d1a8d3ed6592880516453db62268465158e0f1c26e831704c608dc1ca81131eb7309458543e59eb63db455c8b3f07ca3ed45504ff188aa3f5a7f7cf751fdb32547f5c62b0c5a246a033c22901ce0ed40334fe9927e2d246d3891f197e3dd42824fb581ce0ed45068a8314960d1c3458f951e660dbc10d8fb49fcf085415a4fe5923e06bc4ab815e87cb2ae41f283b716760e7456783af15ea0e645428f9716263f8e5fa86270dea11346c6839087cb2ae41f28fe19dea2bd21f2cab9045237741a383e511053e5e1ea86771fc50f963458ab907ca2cec20e83d5150a28345418a4b068e189c315862d162619dc7f08fe3159e0dfc46588c91cc208e437c8f969fc73a6c089866507220e4c392847f003609427f0c44d08ca3cd456743e59506292c1f28af508aa3f7e5eb8cc087cb048c5068a831496128c7e18ddd141a2a0c2518a4b02463f0c1a383e511053f0e7998f9504362f5c7e1846908ce231460a43e58c4e2c4c2518f331f2a048c5068a8314960d1c130844d08d2119423383e5182a2b3c37c83c702263f041ca8237041d3db67b68f5a9fbb03a40708cbf126e2dac7edc9311fb308ec02882649fa71ad427f86409edb3db47e94fd7882a3a527eac62716293f4e55d8f71110a2cf27b7caf7089e2b427b6c8851eda3dbc55b8ef71fa6232c1dc8a8b0dd21bd455681130cd6199428e86751556143c2a5873d0c920d945d54fd387722a2c1cc844d072203c40898aad1f671bd469b4f6f9eda0e64442839d076e0ebc1da8af31f662b3454f88cb15021ba437a8f6f162211fc24081130cd62e7c464839304a2205400d8215165e16543e14fb3953e2b342268f6f072203c40898d3716213eae28786449edf1bd479a8b109edb3eac7b78f6c982b3ecc0f18c1484c30d1c1b780e701c23ccc7ca8bc71192232c37d86f91f963f0449f8b49125a256c4bb8cbf02523dd40f1815f0e960ffc2ff86030416014419382609fa302b40588268852b0a541fe4fcf90162cd27e6c1530d593f2e17882fb04c53ed67e18bd7118a11a42338c291f812f5e46586f90df623247ca821b005a0d1c7da8225005a3dd45eb4fb59f7a3e5c31588829f2f248c48f89591b4e057c7e54f6d868e3db450f89e114ae0d1c345822b04463f0c7cb86e90df61be44628fb50d6a3dd43568b4902a63f2e17b83fe9f6b088c7ca83471f7a3f241b38fb49f93190c3248f5f0a2232fa7e2c8c10d5a3eee2098fba9f2f295c4f08a1f0456088c7e18f9509460d1c465844d08d2119c60a8fb303a2078c073836d082613847e288c11f8e204440d8f969f8f24fc5a48cbf1eea14443244fc5943e278c4f08a5914ae1ad45be874306763b9455a4fc39f2a231c46486fb0df2119c7e0c93f1b4e2d2465f8f750a0a3ef448f4fab9ede3eaa7dfcf331f2a27b45158a63068e23247058467127e369c5a4895b197e3dd42828fbd123e086c1b780e71522078c089874b0cca17fc33a8ae69f7b18b407086428a0b18ac28286409f77054c1fc4fb9868e0db40708a4714fe3c461c08e631e2204127dbca5314363ed61fc89d507ed3ece4ad895d127e3dd47d8cbf30e853ebe0738fad84520dba7d5c3470d16295c50f8aa908aa105446488cb0df61be47ca836d07f20fdc07089d49f5303843224fa78a1e1e0a7d2c80b15e12ece0af8bb3053d3e8e577880515e13e8628786489f3f340414f4f9d85521ef27cdc4151f3307642574f9795661fa455a4f95868e10747c9c0e906d93e460e084e09f1f007400c80469f1b1eac2d187b29f1701342a84f898fb6180c4244f4d845224644108f4c9f0f08a46ee4f8584521e0a7c1c80b166d275617b89d49f0317a44e04f5b9eb63df27bfc80118213df67858b169ef720145aa4f7990162c927adcf5b1e162c827bbc5a50e953d8618b88509eb73c647ad8f609eeb1b243628b729ee70edc799c3471e653d6e7ad8f71876e3dbe1a382291edb3c1c7b5c36f1ed318f43bf4f619ec22c7c59d86ef11963adc226845519522b3c57a8aa107923cd27b0cf610dde3d8a7b3c80b16a93d9610d822519d13d867b08f63910a2c727b0c8cb08aa11341f188851db22bcc6548f37153d32a635b8ca89ebf18ac3168b6a9ebb1b1479e4f5b868e3d665d48aae9eaf044c0a54f558c6e247a7a9c45511953d4611f8ef09e9f17545ba4f4d8efe2d242d68b729e971f9c03789be9e9317b474d87349e8f044c3324f458c6a220a7a1c1e30e953d0611e823b16953cfe2fa87429e7b17fc3a14f3b83a2)) (q (ReplayFast.packedGroup 6 0x3c6c61490689793107472d4bb1918e232c22a86c91f86232c22a846708d2231c1db8f7317923c6c60a8a4b145624044058a42852b1ad41a386e90df61be414a8a5713c2287c55b86ad02a62ec454583b901ce0db420d8f7520b23d0a5d8ca1f13c2295c37c86fb17623d0e4648f1d87fe0fe416182f71eea2d225d8c46520c22a9214acbb105293b9e462905910922f5e2d78b7297630ed439f80e7176202b40984bb1876a1be437d868b011a2cec5048a4717ae23247eb8af312022cd44098bb116912f5e0468a4714120ed437c905917633ccc7ba42958d160a545d88a7f14b60edc2328f5097631bd437c86fb17622cec5048a47159a11941ce8b551f72105420d8af31eea24045a4881316692ec637c8347076e3dcc5e48f751e8611945119058852b1cf437a86e90d6a2ec414a80ad14a629ac08986650cd619d428e854f14cd2ec654f8b1102262ec4354431989f6179c29c42958d8a1b2437a86f90df61ba43458347076e3dcc5e48f75197e254c14a82610082001c50d8a3302be044c1fc8665082a19d478e4295889a115482c8a2b14363cdc519406587ca0f8c03282951d6e3b645528a5b1dce0c6214ac3470df61be437a829514ae278450f8ab7154a3bdc2328b551f7a3c447788e6301ce32545a4836f040a3faa14acbd705293efe14f83fe97af1a2c7cf808d16762b342328bd716a9023637c86fb20d2119c04642959f3e1bd437c86fb0d160a5459d8acd08ca0e745aa8fb9082a3efa14ac34720ba0a547a1c261007a00fc1c38a2284c30edc5e48fdf04c10a561db8bc90df21bec232846708aa3b245678a23120224fc8168acb12b6180c7a14065868e0f940328295119611a423384551dce2ae452b89e1143e2adc55483b901ce240455a8f9506da1d0c20d8ee49dcf0ed4465845508ce11a48358b3b15e6240479981231dcd41b610d836ea0d73e7c7d89068852b0d1c14a8ab914ae278450f8ab70772039c3248f9506da105420d8aa912022ad45e286f90df6119c4629059127e3b945b989770b5a0c8c4274cc3868e107466142958d163e7c14a88c9011a2cec5ebcfd71f7d023607383b50df21bec1a39069011a2f5c1b7429588aa119c37c86fb20d22cec5798901166a0ed47ca86e90df61be423390691412282c5408a4720b20a54462906a852b0d1c15e841b16fa32543568feb02a60a52835ca091f122dca834c0e7076a0d1c7b98bc906de086c801803d007604b2032c3e500ca2ae455b90691196231c22a8aa91202202c55a50699516287c4f08a57068e1ba437d86f90dea2ab408986650cd619d428e8aab20c223248348ab512022aa477c84151f7a33047ca83f7040e0b0417b9000a0d31814409893f20cf24b4027854ea0c31bd455686e9022619ac28e844d08aa231455483c720bf30dc1ca406587ca01947e7cf1b118e232c22a83191f872cec7dfcaf312023f3a7dbc28f0f790c66465845508ce11a41db8f7320ba2f2460a87450e86292c51581e312022574521860316e501961f2806511923e7c18c406580ca3e7e05980af0e950c6637a86e9068e0c6420e905d07f22a7c588815302261acc5d8c6650cd613ec2f386750a710c6637c86fb0d160d1c18c8a9f13ba286c7de8261082a3eda18cc6f90df60d1c7df8415075e12b41fb83f906320c743458fbd02be25645d88939001200fc7cf4fbf8dea1a2c7df8b1113ea28cc1304fbf8df21bec374868b0226199433586750a3a3c7459d8a4715e62c0c4808b351026181449f905e9e3b0edc5e482610076292c5158a2f12023c745214261876e3f0c130406580ca1bd482e8a9f1f7e2c4282ec3b71f293efe2268f3507320f1c7df40658dea4174032806d20c22c445199065876e40b2830c6e91ee6291c54f81130cca19d422a84670df21bec49f895b03c61d2c79983b716762c0c3028b3512022bca82ec45508ce1bd437c86fb20ba2c4c4fa8a3315d2240449f9061161d418e3328113153d417682e802f0056192282ec45508ce1be437d905d07323efc1e38a1b20b624fc830cee520bf256c7a14fbf918a115437c86fb0dd23efa82ec8c520ba010401f878ca0bb1154233844d0df21bec49f895b03c61d2c7728f3520b72a845488901153941662348467169141563f28a289e4f0d3479350538b62187a80cc41903c212ba1f2d01907ca414c82a8b16a0af0fe434788caa0ab1af465a5053a01a0f92828c6b9196906be0d780c702bd413e0da81ab025d41360dc86f3169140be0d8902ea09704a40af50498036270a823c01b13f530d661a89e49e7b1b2c79e50458cb619540658102a0873cd45565041817e18cc32b503996e640e45a4503f867621fa81ec815165d40ee2fc8748a0731be47d88bf30d963c3c3a44001805600a4000812ca06f044c0a650358aa2299a816c45508ce11a481650339bba3ccc818c21b16c940b67998b7316921be4816502f868e3ccc1b68929018225640af502d92ba2d245f981e30e9140661f2901920574034595502783561d1280cc3e5203240348135029927e32d436786d11e6632fa813c347083e228c1fb88c90f8a1e9414788010f7a2c8a812c0e906e1408e33b8f46a0330f94226846908ca119c22a9019201a29d45588ac715da407c1da8a991f2e2b1c20f8cb50d6a1b3c3688a9915da0f2453a89ff14e627f451d88a319c2) (q (ReplayFast.packedGroup 6 0x2c4c58287090e0e438c49c896101ce0ed47ca81e718d943de0738faa92932524385507d910a2cdc57a83af20f943d60338bd11eb1437e114894297e3039c2878bf09eb3221459b406780ce2ad47ac8aa9218f11545e24f5980ce2ad44f18a5915720d1c84d890321be2aac7a186e90a1e336c55990c71eb1437e033909b156a3d0c3748c2721be2ab2879c9a30c0d019e0338f7117622c0a877d0ef21e32d2482c90b8a1df3ccc7ca90ed9f062dca863c6d7218e1aa43b9858f03ea2f4c5ad88c0a1d71f1c42450c7a18e1aa2874cbf30bae3752873c7c51f09423e059908ea1cb02dc05d8b9b0ee5438e23390b8a1c3143c66d4fd184523f42869c1f7078e137a3a6d0d3016e02ec3a68776a1bb2c045d8c229175509960fb86711aa505ee6a58b0080cf426c0bd80671fd905ee0bd834721362ec437482651ee22cec86e8b1121bf19b46e250dd8dd21bfc58e86d70452437c33d90dca1bf08a43b881f721bb2a7c86dc3b51abd436611490d786de3da444150d598f61b5c86686ad03de05d406a8c0aa1a702dc05d8774a1a3010401e8658a19f20144644f6d8b4a3c8a132cb35076e281452184a30a820d1c7b9822906de039c7b480e11eda24bc4bc805104d209941768326976305ec84d8bd11761433636b87130ee14316303902580de26a27fcc347083a40927dfc3471e663e541b78b6d96da32fa7c1c5110fb63e125d8cb35166e232c5038a7d089a11945658bb1153a07dc33d83c709be10fc5e98dfd0c2e1dda5d8c8c7076e330c7998a7b140a290c1a3881f20b23c8c073836f04363fac7fc864282f7426c5d88fbf1fda43147c1817b1789432e28590c98d7619020bdc6e908aa3b24548817b15d2430e3388f469f07431485e83471e662f1c6618bc508aa298c5158ae7009a430c7c150c5a17a0d1c59a8a43140a29ec5788455082a33041b683f907ee2f64464821b036603040be82f712722d2448d895921833d140af4fed97a23fb283ec45521813fb67a98af09f7f3a941a3890314962a0c59d8b37160a0edc799907d218a2a840fb8fed162619c46a98acf08ca0e047788b5504722f640db82fb100a02547888975018e3efa7f6cb371fda2f12863c5950b1e1882862c3b71e6628345418a4b009a330c8618f831789430e5f985d70a9d3e0e4628f230c0221242d68f8a9763426c7c18bb100cd42f61db83af15e5019e85e8067178a1ba422a8ec9152219ec0bd8f4715d105ee22a8a2b14c605ea860c4151e7142fe1a38faea17b2cd41db8af1082a3e1a5d8c90316762cdc5e286e908ca2b3c5d88aa10cf63fb47a38b129fdb2a0c525817b8e761bfc383834702f52ec64628f73076e28345418a4b068e330c85390bd20b22ec47f650bd97e6175c428878d04b6357a7c1c8cb08aa231c7d288c712063e0a85dc6c717d942e640988c8a16f1b3485ac42311493cf67028f3d197d42ce21090b18fc2228a1ddc3bb215f07842594f1d869a0e04788862d017e031c78e8642a15b147461b50ab8cea3d1a854c7dd1095429e11d8788a14b13e42d98514a13701948158065167e221484d50a38a4e152a850c7db0fba427e4988936a13b11442298b4aa137019455d8f71167941963a181ad0e953fde30185ad109123f628f909287cb077c0c5874480cb0f940329065156223f44838ff69f733ee40f25099883e425e1a3908a91fb4194592906500ca0f9447e8b29205f107c70c4dff927625d420f8347205d23f655883e311fa23e45768415075e37fa84ac97d06462142832d00d20c9422e1da8c88a05f2ebc817908aa12718c432a5091805600b41b8508f81622142846c0b31dc9422e1fe821b053d422620f8cb51cca228c36587e5197d421e0a6814f032e07f2832c0651e2e01941f2888520ca3f82842c2371841420e0788d36a0ff189c32a5065920e2cdc83f806715424194840cf67159d41fe483907d97a22cda83dcfeb20f326442974d79822619dc6bc50779fd6220a83ac60510a141ce3dd907191661aa2837c4151e51419637486f520462c4a7e7cfcf0d510196032906520d74034593506992364162832c06520ca405c5585065a01a0192830c6c901d2347282fc947053d3c363a287430352078c3018f0ca0bb18146ab81870e9140b630087cb10913f7e026854c9f9f071c3584fc383c63ee649c89609efb1d242d387449dcf03c40964c15849e0e3a5e4c80b163509865738901160102361a38bc880cb0f940328b29164e023446588c708aa0982046cab1076e0d1c7d783e51efa2ac41db8347011a08a4808836e93ab0d1c1b683f907ee03840d989d49763416477385a716e5098657689011ef102365588a7313fa28ec1a3808d15da24045928bc50d162a645398a3b089a11944628ac7078e05ec38385d71616044c82f417b88ce11a449c89b3184a1c2a046cfbd1ee641741a38455082a33044648bd907ee0fe410d82f703664002032c3e500ca0234465846908ce11541308a57143e2abc31486b702f509861308ca9182a2c7214ac41d06d909864658fcf0d6e1b2436289f9146e29bc8328b1c811b1bbc37d86f913f228dc5378aaf163e2c740468f7320ba0984233845520b224e45758f7512c224040f18b1b1dca1d2a032c3e500ca0a54465845517622ae455489011e872f4455a4bb19762232c22a88c71f863056465846708d2) (ReplayFast.packedGroup 6 0x10328cfc22b084a0daa8cecb7323372d248ccc46b1cc623228c3cfb1118e232c4ec89d1004e231417e8e05230e1d128cbc9d9004e200446488c708d644543c3519588b60dfa8c9c639110546461cc89d913a2005c00a802700260f444e3911b01ce32fc1b78223231f3d7c441518d8c7e0dba8c5c36f0ef219228c4c60903ba1d2a8c3c1ab16e946160fb84e2a2f700c401a917aa3071c845ca51818e4602a28bfc1d1028d45f60e884aea2f70cf414651799a6e27da8bbc82d105602a28bac079006200d4144828d06060d0a8b9c62d0c562d8a8b8c6e91b42284a8b7c017002a004c3c9916d9a82270a8b5c80b109545a646d87310e5e12140545037806600c481b51678d8e27fa8b2c6cf16c9458e3f487baa2c311f447888dca2bf0bf45ba515d8f1603e47a0515b8fb200928acd1130049455e00b801500261e4c6a889c2a2ab3ef4115822322a703a48a8c511229f14245b2514d8d8e22928a5c6271a694526019803103d6451e0878146a28b071424b47578a7219aa100c20103f21d5c0df88dca28707040fe51418fca10ac455513f84561df289ec07f00fa1ff289dc52719ad44e63c88574a26f14ac2968b4aa26b1adc64a513381ce1912898c61d0ae544be27b853ea25b18743bb512b88160b5c208512985e6082c14e51278702435422c893ea24b228c450842d0856169c8625123838207e2890c48d0811447e53a801b0032285a88ec6ad0d6606842da808296c7088c5b1511b885e44663f288a2a22f0d2444151139016444c3c3511580824452889c80b118e175c8898041119244440dc87d9211e212449f892b134626543bd85d709d2169429786f50c0d44565b99106a227202c3ec88490a861dea888c2f91841443e07b8b4ca21b107c1b6510b91ee2f8a884c1c30239441e2eb910583722d2286ac38105f20e0a28fc6310a3e1962834c0db04bb0d2c1b6405b84ba019c84d906900b60f8c44e8445121611942269017159a426454f867b0ce207dc1e38ea509c60b74224819d028e03c486a50f58036007402250d59622189c6718b0280b7019c84d83e304ba227483484451216107c232844d0e9a43f456690f500b64352880c1f702a143ee3818c28a0d3097420f845508ca1134033909b213243f4579890b20d143d684c825ca1ab43f454f50d38c62246a834cacd21a62a7a12ec45508ca019c1a3909b04ba22145678af520d2104c86a867d21162a8286ac9050792226c3c88bb1160941a6442890508ca2b3c22a8af50792113486a84df03a2039c834867921e941a607383c911361e4487a425d88aa119403383472136441c12e841321f6292c5418a0d159e2bd459d83b706d60db410d80d919120384550867b0ce207dc1e38ea5160a2c4c0a3862701e234dc32c87070a3e41a287dc41308aa1194226834711fe44045058a81159a2bcc5e986df0c36422c54f867b0ce20f1c5888e8b072243e63749082a06b02cc05690349edb1c0c463425d88aa1194234844d068e1cec8828a4b1506283459d90d5076e3dcc66180e706de086c87c90fb141a2a0c5258c29103e1c1c2eb8b130f1a19b412e8b050a9e15345f98f6ca20b1154232844d068e23fc7b88acd220a2bca883c45508ca1134033834721363dc45058a8116762bcc47f910708262f4c36f861b0eee07dc814510791fe2b34882d0d3153e440e1da8fae80b707dc1e384e305ba11240d0819d0eee054430e805aa2030edc2098f86a1ff186c3bb50fb9e4641642d58feb0c8943e60738fbd1932190c7f581e6a1eb31b458250f18c521a6286acacf15ea2a8448590d2a1230cec43d4dff8e2643520f3c94d12ba04240f3812a80cf019c3478dfea0c70fdc807c20705820a7a6ffc41f1c322ad2347c067213637fc3474f579016423a6ffd02f1bfd3c5e070891e9bff37fc78b867d21322a7278bc6e914920ebc1da8af1153a24240fb90ef0ee137fe81788cb089a119422a8acb15e20f24484838f14920ed454e81f709c6137c18182dd06811a3e033909b21f243d43478a09148e29fc6ff8f17076a2a7c3388b110e121c1c8074f178d1e3c5c53f8a471412107c1a38f570e0e43ea814d08b153d37fe6ff90f50d1e0e7456683b5153e1ba47a38b110e121c1c53f8a471412403e20f8cb5114642cc3ef86d116e643c26ffcdff21ea1a3c78bca7f148e282420f834707f2438c5ec81b3205137fe87a868f1bfe0ed454f8cb5216611945668a7f148e28243748f170e0e3d1c5884dffa1ea1a3c6ff46018c0221226ffcf3308ca2b3453f8a4714121ba420f8347196a228c04687df1e461c1c588908b20c51a3e20f8347076e32d445190b306d6438c3ef87c904362f140468347083e4244462908f197e37fc4a3868f201d43f61db8f86a1f7422c5888671153d43e60338bd121e9283e0fb8a0ea1eb405c59a50ef8d6a32d27abccb521663c5e36886cf1e45283e1e38f5680cf019c5078f16a0fb0ec46444a0f80ce426c87a8a0f20f9436e2ef8620941f1ba41a384a3110a2cdc87c8229141e2c4c33190ef21b62a82877c90903ee0f543b88775113616ec2ab85e10c4143b62a984f70a29283e48484a321f208a45428a0d141e2a0c52586e90e121c1c37f8b1f21de0ed455081f70ee21b6436a8083057a43c47fc90eca1df28345418a4b21dd43e65418a4b0e7619f433786791542))))) (q (q (q (ReplayFast.packedGroup 6 0x8a45d652099fd62d2278ecebd14050bfe4f38017002a004c17f8f1d1385481e2098d90a40b206c49f520197e6181a8fdc2cf1231467649680e700a1465e2368381036e232a8c8c7e31f0a16ac4504f1d84523c728b3c0c102b93c761d08e5d868a435a17fc2ff1e3a459c4f391ad14260bfc78e8e5d0742465c4f98259068a27644e880330062009c88d86cf0da2143c8c88b7323f624bc4ef804f03ee19c42a8814713ee2fcc0788e0321aa2d2272ed19713e60e841a28017002a004c8ce89c71cba446c8fdc9d913a2009c36780e706de143c65f82231ebe19128fcc42f216146ae23680f70701465e00b80150026465c8ac519d87a244028cbc3a1068a00c400b8015002600d419e879522f60a1c1e88237138e0e0c07d8a2522ce415e01b80310c3a19b42ba4f1d85fe3c741f191ad1426279c0188017002a004c01a9197067a46744ff890b20ae27243ca82871c220c4412b519d87420d144ec89d1004e22944508e651cc23ec421787e32339465e1a289d913a2005c00a80270026009445288a1086210bc3ef8cbf101626248c7505787420d144ec8027114a228488d84310f8a1f8c3e78cbf16e6465c43d85f51106415c1b782230ef2152c4ec89d1004e14942908b6b01960e0486a91aaa0af251c1a289d1004e03141b3877f0a062dac121820f06fe0bd415042ff84b2279c1d083451e3a0f8c8d68a130946005c00a8013143210e482b89c723f6281c48080e7240247e435a86d713fe3224321864906de39847d882cb05fe260c4d1843300d606143a592038262152430451f981ce27644e8802711821f143f48a031106320489f877d19ce0db41118feb1ebe24bc8fc8cbea403005c00a8013175226d28fec013002e00544da86290d6a32528fdc013002a005c50c843907420d141f184a323f647f44ff51ff8dde232c34c844d02a6102a8fec3a1068a276401380e719120dbc16591f723fa1b243629076a3fb39841658fb105fe24b44c191fd03ba10ca8fec74b0262181402942ff93b227440138f5f127e0814103846b1c96398c17f51fb8026005400b8a19094627644e880271206039c644836f23960b2c11188c10f8a47dc315862d1fd632043bd891f125e144449b91f980a6061409851f781ce27640138c950c8a06342d59077886624a44c25057802e005400983d123ee00948d68a1320ae27fc4f383a1068a22244ec80330062009c01a9077028e05340f591f9066202a42e391fb05121e644058c210f0e19d44fb86f50a562e4469b51fb802a095a8fcc0151e3a10e44f38031006a0a0c11b837f089a10241848256a3ef3c7421c8031002a00d419e8c57050611e412b4c579202315a83bc3d120ae27fc78e843913ce0e841a2807900ee00dc0188017002a004c01a80f107020e0c22682370816102414181c306020cf40908177056e02a401287250b2a1aa435a907703a204e43a585f50c0a272429a856ca0ef10e445784dea0af3c7421c80330062004c48181f72202137c0a3867108f6048278ec9e7235a284c0198031002e005400989eb069a119482b89fb20ee0e844ef8f1d13fe07dc8fb89e307a2366c0a351f78026005400b89fb07420d3486c4f1d88ca27644e8802717ea397c4648bd91e3941de00b8015002627ec50980e7075a11941a689d913a2009c1b78eb711922f641c0837f040a06dc73190771691415e0098015002e415c8fac8851431468e14191a2a3e70f5488051eb802e0054009866f0cfa19e44fb89c717e227ca82bc9eb235a279c82b91eaa3e31f8c8f7c6cf1141415e50991ef083e11941a689d913a232d44648eb717b2415c04689d4a20300cc0189100a3df00cc0188399073e0e844ef8a0b23db19f488051eb93d640344ff51e98baa4746275857ea35b279c8e88345235a220a8f1c033006212ec25b8146a2d323ac8b451d1a3a2478a8f3c4c10ee1409e37b9026a3cb040432b51e3802a004c00b88e311b211f447b88eb13d627fc8068a18a3c31b1c6c051d582e2475435951df8e5a1aa28eec1710d5947563dc8410a3a3279c8e88d5aa3a7104c460510d81ce44328e8c9e7100247440d291d5090e005c00a801311ba23d48e98024a3ab005c00a80130e5a1cc48ea51d39102274400b8015004e004c47b88eb11e227fc50c89fb0fb20e846c088490d9a446c4258e4b211947464f391d1105a121400b883100f6029c2cd8d5b002e004c00a802523a646b600b8015002618a431391aca3a3279c054882b0be217ac41791d11ab5476e23e91d9887210228e8ca03002e0054009802523a223dc4758a191c7e32128e8c077002647428ebc47d11b947564da862f13ed474646e91d108fa05d28e9c017002a004c46e88f711d628646c08e3f802e005400986b50d5238fa8e8c017002a004c35986291369473e18383409f37114c7cd517981e2044c8bc4e5f88d2397a8e6c3b91911472e00b801500261ad436b91c9936a471e3148642a38b23ac63c4c09902230228e1c4b3030a12b28e0c8e911b146fe18d8e6310a146f62d285a71a4d46ee8dc84af030e060c68e51b9831a062468e51b78cea19928dac85109521d2a8d9c81123631be446351af84463faa8d6ca250e4e26d28d5c46d16912fee3838bfaa3530cc418a50db83ee1dc43b9867b21b5469e38b88dca34b093423f8394a34708fc4e151a18f6e) (ReplayFast.packedGroup 6 0x149c3045245908e12d265dc1d11975490e2848640a4831a9c3df51818e42460291fc6bd114948f660589b4a46318a435e8642a3931e1432a4f31884a3cc28dfc48f081146b6212836b13cf0b1425640f381e6279c1a2909f984a27da772c0e1019d276e21381df095d0bfe7e086f3177d03ce17f89ef13ce03cc4f5844f082a32bc0e8923081e7005c00a801301e6277c8e489db13fe427c33a89f31dca05c44da91778d6e337a802c82512293b9684f8ee5092245da772d09f05fe27bc4f3807900ee102c209844b200a116c50987311dca2372802c2ff01e6276c84f89ef13ce0e6c1a289ff06da03841b581a50c96276401391ad070212b40e88105058a40147ba894c9dcb0bfc07989df13b6427c08889ef13ce0e6c1a28017002a004c8e489ff1f2619d44f981a50e62238c47381cf100200940e88605235a12d44c491bf1dc9472617f80f313be276c84f811100ee00cc01891c8a35b0bfc4f789e70736005c00a8013095e32bc20991aca39305248a18664a13f427c8bbca1305fe27bc4f3845b13b627fc32580f3073639844648bd922ee0bfc4f789e707360d14731845b13b627fc07989d913a2009c7888b4901c23dd4212836ca2ef192c1a289d913a23ef473088c917b23c4284fc2ff13de276c4ff8013002e005484f8727136a1ba403b81fd01e6277c35b87430bea47244f98d57140e45dc6478a18a4770d1491cc39b19e948d61588410a39300dc01980310cea05248bec6610ad945de17f89ef13b6427c39780a900ee07f447391771bce236c4f5844d082a48c284fd17d05fe276c03b81fd2472104c8e4923505fe27bc213842501e6277c4ed89ff13ce0d141cd89d9006600c40138889070203c40a481470cea0f6c4f982590cd61474287854b0a9a17fc84f804ea473279c8be82ff13b601dc0fe89ff068a27bc1cd89d1002e005401380132462113422b845911ba238c4738801004a0dac4c48f931dca212c42882cd21193b964ec89d1004e12a418f8ee51f821d2491bc5d70f0d48c632589db13fe03cc4f3834505fe27bc1cd89d9004e0e041b5836d095e12b480282c5017e07647ba894d020940164ed89ff05fe27bc4f3839b095e076432580f313be0d144e880330062009c07881490cea27cc7de8105129a0dac1bf8205200945f617f89db13fe27bc00b8015002628648a7c6c7191d276e03c807705fe276c22592311426004c00b8015229e289438e80f313be48dc8be91c985fe27bc4f38079002e0054009844d089e26ec20491c911c548de3388033006207b40888148a2fb279c1a282ff13de0e6c0098015002e276c50c80f313be453c5128d9b085219c4019803122f948c617f89ef0026005400b89db143210a407989df229e289433889e7068a0e6c019803108b60e04078917da2fa05224edc9db142648c437482ff13de30f44f35235910a282a918c2ff13de279c4ed8a1308b60d141cd8d9b246148ce18487bca46303cc4ef8013002e00548a78a250ce219926cbc2b10f852fa6189849e93b703cc4ef8013002e00548a78a250ce21c7447488d911ba2fa4189923113b604dc0888d970ee9276e33889db006600c40a4866903da2e7a918c9e701e6277c0098017002a453c5128671068a0bfc4f7839b006600c46cd814c97d30bfc4f789e700ee005c00a8013089a113c46e88db13761c84391871717d148be158848f082148b635e8c8ea45710a4256522988ae489e122837ea44b0d141cd8459244704041c0521f844a40c27c9c4271f25485647988d88a471c1c2918654995f0e6c2278caea3930c34054882f056d46b620589baa29f279c803c3451849129e37488d881e7279c1a282ff13de0e6c00b8015002603cc90a43ef8a3e246a079c2ff13de279c1cd8017002a004c1f789ff243e039c079844d08b6129c509812b11d203ec5f18a2481e7279c1a280e705fe27bc1cd8017002a004c8d683ef13fe47241b7822913c6088c90f8427084a048c1ee89d913a200c4013803507020dfc07880fb01e608dc5128283062e12cc0939007136a18a435d914f0c89401e3898c0b0cd619b428e900713e548864658bd91291487e1a28c88a43b246c88351c9802e005400980e723920fbc4ff8013002a005c17f89ef13ce0e6c1a2921314321b5c07381230c86189c51287130d5a44247d089c90cda302a8d1c44b0815365e2f280a887df005c00a8013235a279c17f812307ba0d144f7839b006200d40f083ef06fe12cc11b831723450fbe17f89ef13ce115c4ec89d108b2365c69f81e10e96173449c89b308b60fbc64a86290e21365e0098015002e279c17f89ef089e26ec22d8a1308b2115c2268345073627644e8802700f61ad41f78c890d6e1b143648a25082610944da8b730e4e10245a486a911c6171c6cb521b8dd634d290cc3450736484a5f4cee117d202a21f7c9e701f60bfc4f781e107360fba90bc12b03a21dc290aca19242710a464451ad85fe27bc0098015002e221450c842913ce0d141cd8c8885ff005c00a801305fe282c8d691f4a41f005c00a80130f2245628f9c66f0cc946b600a8013002e0bfc50591ad1426483c4ef83d5242227cc5d889e3241a00946c086c713fe19f48f9521187aa005c00a80130cfe4564810c9072041483e4f382ff141646b45099113140e482c4f183d3241b1e4c8bd520b81ce)) (q (ReplayFast.packedGroup 6 0xd2c3b3c34916d512c63b384b113e51d9e4f78017002a004c8b78c4722ea270c8ab8a131a8e27dc31392ad002e00540098025064200dc018807b0ade15c42fa88531e5e1f143e388011396378482b86230ece236a6f0c0f300f2005405385e30bbe238c3df848d0569351e00b8015002600941908037006201ec6a3856f0ae217d433686751e5e27fc31189c710020eec2f18de09a8f03cc28e853520ae351c1c7515793de005c00a801322de311c01291751386370c01b80310ade17d44058f2e9b7717d42b74c479b7627ac4f780150026005c20a8347141603cc25889c9188e455c1c8838f1dea0db44f180e7049a483c4ef515793d627bc00a8013002e10548b7915713f6282c0188035089a43f44f1828d213f0c5c2565057a4e203ca623d16f006e00c4309856f0a3a14d44fb8627188d36ee8b780370062005c00a801324b6289425889c920ae27fc6dd909f0c2614d42b74dbb93de282c0798dbb0721427e079848b091202a2258d16f13de282c01880350a1e2ec44f18289051a0c5c6408bab044608ac8ce80e706ce277c258909ea4b7189c92d89f30a4e311a92dd1570c4e45bc92d92ad8a3a311a92dc64b01e600dc01980310ade15c430e86130d06496c4ff814701e2043c8bc8fb301521ba4509882d0912238a623c0f30cb21e2c0788c46a5571bfc32b52a99f6627da6ddc0f3002e005400980f1022636ec4e352a583c204aa948cbf30c15483e08780a8a2df282c4f789d1004e45bc5038fdd13c61e544f9850f0ef62eac1668223233a038407380e9241e16a42d785050aa22dac93fc92d009d483e4ec89d1004e2dcc65f892f23d72dac02785210a9946764ec89d1004e191432488811ebe16bc7c98cbe9fbb27644e8802704522ec448c877f0a2214248f5834b06922dac48f8fdd06e6109421389369fbb1424288822913b2274401380e7233a3f741648268a3d708a44ec89d1004e0dbc79880e71fb945be8ab883f0f3620fc505915701e61e648b79181a5220e3c0798013046e09343c48c211002284c47186e9039645e4054872f1d5145be41f89ef01e601e40198031006a113493f8283046e0e346108a13091a27ac1a38415191212bc4ef81d11c79455e00b8015002647d495289ff002a004c00b89ef1416455c509916f120a45628b7ca0b13de4a944ff91571426005c00a801322de272433c920f113545be50589ef254a27fc8ab8a1323d6143c44d911322de281a8abc0150026005c21488ef230227ac1a391eb1136455c5a98024a30303cc24688db071e23741889180a54b00540098017254a47d2953c31b21194a968a789eea547220464a4c0d81e23032950c48d11b54a7e22f8b74a53b1bfc465529b91ce237294ac62f0dd6195a92dc0f300ee04e40fe81bf0721280e50189fea13f03cc1c880f1022627dc5f5c62719c5282e00a8013002e0e6484f8a0b01e62fac509925b1442120c47883912536271c1da89e3252a072c46e529b81e60e6400a80170026496c5108483071e23c48a492952533236c94bc01524d54a560798399002a005c009925b1442120c1c788f1049a237446d92698be202a292dc0150026005c1cc83af0762278c4ef925b24d2226c72188850cfa19dc4f98a1913fe27dc28792118d8e349a5f5c399213e282c0798077006600c401a921117d627bc1d783b113c6277c92d8289071a051c0a681bf0cfa07f25f5d211002a004c00b909f141603cc03b847708fe12044f581750152221450c841f196a338435a86c70d7a272c4ff8beb1369484600a8013002e427c505929513860ebc1da82291442277c8fa9211175627ca94ac0f3213e282c1cc838f0722005c00a801324b6093494a8025222647d294ac0150026005c1cc80f322f627bc1d889df110a043c50c80a916a2323c3e287cf0d7a272c4da92938b2a209c3dd526991da49a2946c6e911b949560188035051208dc0798017002a004c01291751842495292dc017002600543c98797004a27cc8f1cd4f23e9427e946925b13fe0ee44ef91e3213d4a461c880f2a13f0e6400a8013002e0edc4f189d913a2009c501909f11020d2c1a4835706b21df43bf86430b5e142436386c9123e286449b8c570fba0092501c0f3229201dc00b801500261134241847708fe284c0ba80a911962fd446486ef144a26d45f388151405478e1dc89df0732005c00a8013076e278c9488a19087227ac1a3909f01e600c401a84b923c60e34141509f81e60e44089909ea523104c8a6517f822619c433344b181e600cc018844d071a45fc258528f8c4e196292dd25b251b0ecc4f7525b91120e6400b8015002644041dc89c6a20303cc0188265220219ec92d528b8cf64402944c6a9250f17c43dd5285a20e231a941c82f0e56238a940c1ab035a232a93fc305068549f6471885d11b949ee0739230a4f30f1c93bc113183d49d60898671181549ce3e28b50a4e3124c24a80a8a4df0e5c1e3811ea4db0c3c128526b86220942934c8f122e9499e1e381f709b549961a58882a4c709441cb526182260f8292fc8f524ad497635a88a0a4b727cc019803113ee1a1434086270a4e07dc6d28658a4b307bc3b752578906236a92ac4831425494e4b28246a49f0be49275251841a08141b54b6196c2091a927c2ed095949361a8924b8c5a220a924c1e11a7e1d2c2e68608a48f) (q (ReplayFast.packedGroup 6 0x26ec23b80a902ee28c42058a190717104c91f40a981e60054051811b24c500ce50990fb002e005400989c300b600cc03cc705119500d62518017002a004c01880f3078e271c1e289c30452282c48c8079006a039c1b7837311020d1c8fb40358026005c00a807b144a282c01880f3078a270c48c84b114261f148898a490f9e281c4dd89cb08ee00d405482b110520e2c9208410815303cc0098017002a00c41e289c3141629244dd847700f6289412880a9099f046c1cb438b81e611dc1e283c9056220a419a831510ee21ec1c58c670f3d02a60798013002e005401883c51386282c48c87cf139601ec51284b11426444c50387c5252602a201ac0f30026005c00a8031078a270c1e48a0b149226ec23b89190f9e272c03d8a250962284c8898a07078e271c11484a300f21dfc2d6890b099e27fc204840b056205c405485c70e4a165401a8e3f0df6461a258c0f3002e0054009848309621c9c4f944b181e6120c114877f0b5a005c00a8013096228643ec87cf140e272c47a882511b512c6114877f01e627644e88077004e004c6d091691dc220045188787214e27ac2748fbe80f7005c00a8013006203cc50583c51386246411483c7138e192c03d8a1313be12c44da49df81e6120c00b80150026277c39689f39b42237450c88f522b5277e0798483002e005400989c3023e0e5c11b92970f12098c46d884311ea281a258c0f3090618bc88b88830696277c32b80f90961277e07984830dd21bac46e88f713fd12c607989d913a2005401386570caa03c489b839705d2094203dc017002a004c01880f30792128c1e389c7078a282c80d807b006a03e469b407b802e0054009803101e60f2450583c5078e271c25187070e1200d600b80150026270c48c822901e60dd44ec89d1006601e401a8789119208f461d4035901600d203cc2cf006f039c1b9403593b227444108b49130e2054114877f0b5a009c7a687e70862038c1b940339186005c00a801313f6270c4ec89d1004e016c6618f731e9a2322018c4b101e600cc01a8a1309060e3c03c89df253208dc01b8031002a01ec47a88f704a21e2c053851d0c4615ba4efc4b1006a284c03c89df13e623d43cd49f3896203cc01a8a130906005403c917493bf00540798483071e23c4128831111b501e600b8013002a12c407980351426120c01980792302009203cc79522f500d603c80330962005c00a801313be00d43ca915893bf01e400b80150026456400b80150026270c03c80330962128c50580f3107e292448c89bb0f8a11dc1c7823704a2277c188830313fe242c30e887a93c748cc12849df93b2009c114919122363994131893b12fa0c9c17882ef1191079e3638c9880f312c45058017002a004c50c89df142601e40f389c713c627ac1a380351f5e270a01ac031002e00540098035051245ec11b89f293c7005c00a80130962277c50981e701e611dc60f8a3108720e3c0e1823713c6388c26f890113e7308401240798962277c50980150026005c0198a0b01e6079c4f989ff13ee01e4226847713d6426c3ca8a03978a009203cc07703f6277c00b8013002a271c079838f00f2280c4f5407980f210e420484df09b60c2448082710681280e1a3909b191209c46bf49f78962277c50980f309020e44078811b2551277e07984831b42277c0e5839093e712c44818a0b03ce0054009801701e6278c24081ef071e137c2718413087209c44f58f871385278e00984b1006603cc4f1866d13ee047c3138c1f1e0e27aa4f1c4b11206005c0098015138e00cc50580f313c627cc1c880f101ce472c90b49f3920603cc23f80a90c221db436b91fc93c71ba45ff80f3006e00c40098391071e047c330871b0ada02a43ad830309c5079e01984b101e645244ef928b03cd277e07984831b4223ac1c788db062249a20f3c9ff096203cc5098a03072203c408992a8806712c407980330062005c00a801313e645bc28781e713ee349c4f189ff0d0245cc36389df1432053407891791f6645c24f1d16f096244044f9850f002e005400991e303cf27cc4f18017002a004c25884a301e63c7481b89c724b6284c8b981e6a017402c33141e793fe192c2878017002a004c07381e70c8a03c4314923ca2e7143c4ec89d1004e039c64086490c8a16bc36491731755496e00b8013002a271c079807709060e441c7811b24b627fc0fd9271143223ac46d84e304e24a5a938c6c724d7039c7d0525b81e64956241910a9e3b27cc00b8015002645bc25880f31e3a0e440788113138e1a2439d92552216284a92ac64b0962128c0f35233862248ca0f3c50f141603cc1ba89d9004e039c64086490c8a04ac2d7862d2502061c5d581e704562dca78ec9f30a1e005c00a8013096203cc03b844d08ee11fc240848302ea02a450988cb0dd23c7450c9255136a1ab436b8a030d11495631486ef0c8a27fc073867113bd3c7600b801500263c745f389b50c52483e35e8640a41b18bc955516f93e612c400a8013002e45bc5d889c2a3c7271c65e89f6a2eb236c935838ea2df005c00a8013241a478c01249e393e612c40798031002e0054009803522de278c144824d22f608dc0128c210f16495450985270f120e445128801023602a439788e2a2df2ec44f95157902a232282bc5f51bc30c5c43c4d478a061dfa623c9d1004e) (ReplayFast.packedGroup 6 0x4c0e544837d017602dc3b986e9017235d4964c0bb016e0df43b986e925914bfe1be8099012e026c97f8a7126061ba446088ff25f54c0e1be8a89017602dc3b7877311fe4bec37f8a6d0ce219b452a8a69260318a487b52ff86fa2a2404c809b1b6223043aa88ff1206259c53e8a6510161ab43548597194a29840b989ab05664bf641d87bc9f73285405584ad095e46ec18d8fb89b6302ec05b8db10edd0df636b837ca5f74b245444db18e26409c5364d45874e35141df8db0a48b49143a452f987724bde64480e717754bd60eb8744a5e7091480152f1859212b2977c39704e60e42712ce2511b54bb60b9840ea5d71f3c3be52e98fc62282973c7d914f94b965328bed14c14b8e0c19025a04a1822970c099012e026c36386bd14ea1c5c53852d18dd21bac96852df8d7a228296ec6c719094b6e47d88ef150a444c54452d982e61ac26c3c0bb01721f143e78d86a5af19bc3a650e594da1c748724d7b868a0d1c6bd8a5ca0db0d2483652d588d6204c46652d382a2053c0688120a5932f4453e5027a5a64b2435a829114ea409c54252d3a59229d437a92c914ea192c461809b012e4b4a964d2c90e994b4e39b8099012e026c31386551a5a13fc22386410d6e4b463548a70a04f1bd450a80ab13ae38144508d0b20362fd43f287e31042409c5ba52c991124b22967c573225e15d2966c53f09f61eea964d2cd14ca192c05d80b7016a4b3c542829111fe1dbc53e86e91016308c466851d0a4e34b422d8a6909fe15cc3bf822325914b3e53288c3017602dc04b807300e2026c44e842916a2323c670844b0f8a1ad453c876f0dd21ce446388cb1002344435387baa59b240c4858a852597444c53e52c9942a02ec05b80ab052223fc3b78a7d0f361ba44058c211846096446691490a5a1174963c09512d2091a962c41915794b0e19e8876a58311045ad52bf8f8e1ea2079c0f307254af615987c0938b24ac4e24b778f6a0b8c5bb87f8a577123c41888e2a1730bbc85c52b9914222943ef8423197d45763c386550cb6207c318863322b94ade280863f06e60db4166820906962d9295ac5c30342020a7aac6351ea94ace0c78176a5631a5c87888cb0baa06c4060817d05fa24e46d38959123e0574957c35311054ab63778da30c82144428790f111963ec43a181b105fa38ba77ec69f0d2e06c40c08efc99ff1f8c67f52ab883e10bc237894b197d4aa63989299890e237294bc48511b54a2e52e801b0032007450e527192020cf443f526d914a1cfc257526991922f6494082f11691498e57a8ae31bda2b3a92dc61d12161dda920c02f005a1e0a91ed24d069e247a919ca550036007400c89c6a42f0d141cd837ea42b180c3629100a3fb077c3648744a3ef3d4456b4e258826113405c80b5087212dc2418a6114ba377c6ee837f043208a411b828314b1100622680b9016a01cc03887c50f8e230453c8413192e10045308443068e377425b8483043208a452e8a591c4a0dfa200c40308021ab446b87bc9a5323a469451e3863e2dd2849c4e9212544761cc82590a82472c52a8675079629b48038a5c8027004c88e50f5802643d27c7c0131f1d3ba60098ee8813f004c04f4ead80263ab276bc0131dad0276009809c808b004c02240a180260282023c013008d3b460098ed08093004c0244dfd802637f23fcc0130ff139b60098e6c98ef004c63b40038026000a5e9c01317a52df60098b7c8107004c0414b7980262de25adc01316b52dee0098b7aa397285405589d7233b039c0f089ef140e04c47f7892f00a5461e3a68627192e02ec04c8097013619ec52a80e719321ad46948d7f14e203d48c3517b8d8e2a143648627192e285405589d70c8a45ec8c8c62724c934a605d80b71a51461e073862f192e285405589d7192a1afc322917ba2f6104c46087c523032d8c3be517b942a02ac4eb8b6306e545e60d08195081945568aa8d1ca2eb064c0ba42d585aa0ad28b9c6ff118d45c60cb84e0a2df066c0fd5169874235ca882c5cd22094526384845f1199440637a8742a06f10a44554b638a2214245b150318186231c46487870f1213a41068fdf85f248727eecbb50a56160c27a4f1da43e3e1c7708f1c9f9719642eb86569f0f1df451490309e3b3d045a4826305922dca770c23d1f961e2271fc0f90cae06b40954d7f8cae32ec0954c478c4e191411489ef0a120dbc1b9834b23721df448f82cf126d284e5038cbe9417004c0238045068a0d1c50e8dd9137527be111834906dd276624189d1878a0e52079d26d072101de33c902080671e4c44d403191ce236a013c1c3023d005e37f8d20802b21643b940138062282c0798017002a004c01989ef00ee09641e589c701ce281c509836f0026005c00a80f3006201dc01989ef0796271c505825901ce281c5098f93242627644e8802704463f24623919d0ef5311e4ec80270a22143c5b98929125e26b4029813103c22ea43694a1381ce276401388810c8a14442878509188e24b465f805303b604c2503c42504560dca4ffc52713ef18bc4a049f381e20e5a4f5c5f51cd1277e07c87011a6d12c638b921481530c74113826280f7149c2878fde80ef00540098017138600cc4f78a0b1fb900d621686c3114900ce0188a0b01e601dc00b801500260f241e383c5138e270c48c807b144a12c401a89b50066)))) (q (q (ReplayFast.packedGroup 6 0x457c1e78c3d14b9457e05b80b500e205440a780d101d943960488a8900f6026404b809b0e121c145368b9b14e219c46d85067874e0e12696ca150156275c2fdc31b23c514063f0831f10950246048837d150a01ec2fd88f314fa02dc28086b501764b843b7867b14d21af431388c30e76149c6508659036e1e1c50a80ab203a203c255450180f617ec69386270a0117ee53686711a59140603d84ff0a0217ec696c0bb016e29b45cd871d0edd17ee05b80b51a5a347432c80d901e20522280c07b142a02dc05a80ab13ae19c433d8a6d14d2149c28086550cb2190c07881b7017e03640a38bb50f163d045a68a5907962972048c07b02460df45428a150156275c3a690e50cf6189c534931322be29f432085010c86149c65086590dd206dc05f809114ba129c400878d131208fc5a68b6b0bf6419a972c697114215dc96b515f80f61d3433d8a6922be4b92989c37d150a02ec05b86b525c21dca972c0b901763ee443d515f80f61d3433d8a6921ca326e4008004812323742418c9a80f702448af8a55017602dc03d877320631ad464c4c9b891a4b9203dc07b151229548af837d150a4b8464c407b81221d348af864b017602e405b8c9b14fa40c43b986e9118e200443d887d0f8a01ec34293078f2a4b2e48c8a5880f7457c52a86790f2629a403d8a58a06302448af8c9b14fa189c1be9031150948062268db6a0631ad450a80bb017202ac4eb86430c8222843e2887b100240c44414c9b94aa457c313837d150a4c2c5fe8091142a02ec05b80ab13ae32648fc86b50da21b3c5b9877316921ba440988c6991b0854208484f874a0d14983409186fa2a140488a8111de2a2448292ca8123295404883bf24022992048c88906fa2a1464d86cf0d7a1b4435a915f0c4e29543258a15017602dc05589d70122297407d8d350cb23f2c374876f0d0a1504646889f109e10ac65f8937224e4c46295923c909f03ec7e5873b142a02ac532890b11ee29f4544930b109e0b1c97f892b1352181c42952ff902611ac464484f942a02ac4eb806f16e626a45a48607102642e44274c8d81f63f2c32c8d3506fa2a1439d80ab13ae228c6468a6512160d1453e90d5170a1f8488a4c8d8156275c64682c900de2dcc4db92ff0e1a0754987c459095d4bfe50a80ab08b64bee93484ae991b285405584ad08ae116c22c84ab925626dc3864091a2be0df45428a551112025c04c809b19361af453886cf0da21ad4313864b017602dc05589d72402299497f8c8d0122024c5fe8a8911e61c5c53e876f261a1a1449d8b73131624bc255930f25f612b2987d01d113e213c29685cd0ca94bee1ba834708e912ae2a0832100a638642558d7d81ce04c2646d15f06fa2a1452a920114ca222404b80990136326c35e8a710d9e1b4435a86270c9602ec05b80ab13ae4bec479871714fa1dbc3428541261a2dcc4978d7d01f2075432b812f03723234029530d885642c26bec0970132026c538871706fa2a1439d8a15015626945a486070636214440082fd11c612b42468d7ca5f7457c52a920114ca189c544930b25f60df4542920114ca326c36786d10156275c5b9930988564462900c88906fa2a1464d86cf0da2457c3138a550c961cec50a80ab13ae242c47b8a7d1512409c5fe86850a824c24409930b169224fc5b989a30fc2480445182c710a54c2e07c87090cad4c261be8a850e76231c38493090fc2228c163884aa613285405589d700de2dcc4d48b49240242e4428501d8bb64072982ca150156117422f8b48a5ff0df4542921314a94bee50a80ab20362d2496dc45d180d326e64d915ea56f1bfc5e8515f94da457c95b8a80a5af1f143dd52b7a5ae4ac648292db14f9457e52a915f077e299495b92b115114ade47b90e4a563457c1df8a6517360df454280bb017202dc9588a6919021f143ec8a7d12161dcc7bf887aa5630df45428b9b14da02dc04c8097013619b492d8db114fa29c43ec92dea2bf29b41be8a85142a02ac04c809713ae026c8af86e90e3a1c4c5448a710d7a18a43218641118e1424958515fa2be2e6c536837d150a02ec05b876f0cda29a464087d914fa242c5328a150156275c21492f9191e2d4428586d1256d457e5cd8a6d06fa2a1450a80bb016e02ac04c809713ae026c3a6877321ca19b43748713151229a453886bd0c52190c0728641247e22848788697118e232c28582cf036217548af52c98832228a651c5cd0bb621221f7c80519490df665188ff11f62a0447480b706fa02ec97d86e90ede0fbc536867114aa19b4534850f1f724bfc20992f89f731f1464043ef994602dc1be80bb11f62a0447488ff25f61ba43b78a8914fa1c1c384890314ca1cec50a80ab13ae189c98292ff08260ecc96481230cf63ee4534845d08b6143c88b8b491b4e19144a780e102060fba964cca31206299447d8a8111fe23a497d930525fe02dc1be80bb0dd21dbc1d984130c96285405589d714aa1a1483480e725f215041b992c916c54c1e22d8b84a60b22b465152c9a5923362981c5970d514b263138a150156275c534867b14aa03d40738c990c8a0dcc4f7850916c608a448d8187125e34a602981309947328c5448d290e9a259c3f492c8994722146518a80a30f0c8425a4d299a7a4c0c651c0bb016e0df43b986e90132025c04d8d2921ca29c431791871945) (ReplayFast.packedGroup 6 0x29721bec07b14ea02a437a86271a6e2fd44638bfd184a0de40da82fd068e0df26e9c345017202dc05a916906de104c06c84db1ba6051a73dc421223136ae1a28e7a91f323e4641c885150923e647c80a914ca444c53e890719060e641e483d307aa297452c8a55068a3eba641c0b9016e370427148f98152299405d80b91002202c53e890710f621f43e286878f22320a054c68714da02a46d580bb016a01d44058a7d11f229a4339879122723dde2b98d4589ee146247cc0a91b56202c53e8801017602e464087c510f6222c43c468780f629d43438a5503c21bd46d580a900f629d447c8a850d8e1d125cdc11f01e51a1e054807b14ea1bd43258dab017602d404d880b14fa352c534867f0f22097e89c912f0ae502a603d8a751502230c2518dab1002205453c880b14fa4394410881f17360dd450a80ab04be29b437a90271a8a02a43a48f7702461a1c2a086091346480c49f4f7780f629d412f8a6d0dea2a045cd83751b56207c410880b14fa230c2518801102a29e48728d4501521d247bb920388be2fd27bbca150156369c495894f1352491c82240a980f629d450a80ab13ae077c0f081d91b4e24fc4a78cbf208a1e142938a690f2a29641de80a89a8b01ec53a86271e09097e03d8a751a8a29540f0931f0ef6097c2d58f7684bf01ec53a8a811a8a29541df81e1263e1df466a8dab1042207c4058a150156275c90186fb118a025449f84b3095e25f465f83250312097a901c07b14ea2a046a28a55077e078498f877d19aa36ac410881f142a02ac4eb9203263a32fa901c07b14ea2a0498f877b1a8a29541df8dab1042207c4058a1501564c5c5ae81e10e920f94901531f80f629d45408d4514aa07841df8dab101629f4410881f102a200425188c3142a02ec05c80ab0f8a4c1443d890f113a4c6c3f389b9263b4c5c49f531b85920b3c25a53058b5e16a43a54d459b5620544058a811736044c9828d4526394c165cd811300f629d46d58821103e02ac4eb867514d22eac640931b059a231498291fd1eba2dca98ec0b7016a02ac4eb8149029e03641e58a0714b208a448c877f06e616b421384291e954c6e287807b14ea285405589d72636320432486c911962f645d586fb059a3f1a98dc50f173602dc05a80d9028e0f2c98ccd4114b140ee37c903aa62f01ec53a93138df64b8622f88ca9b5701ec53a8d0b118e01ec53a8b9b11924b84540844d14da1ba498980f1022636ac52a5315846e1e22989c66b215b42b41cb52e180f629d4442914f150949b635b87449e9f1f7465f48f9901629f447c8d6e973729745cd8a5908b636c611f9216973702ec05c8f4f14fa36c44008b9b15021e4c43e887911f21f145a88a8498b30a34145821104652e6e52e807b14ea310403d8a7514ba3d3c53e8db110020e9c444845b0946230c50a80ab13ae2e6c40f8821102a29e4872879514d231645428cff1cc230f449f926d085610b465f4c59812e026404d807b14ea29749708a710fd21eec3de85971356316435649ab812e01c44d5801f056605d24d5c09900e626ac0b982b4a5c31bbc61e52b189f614e2872c07b017602e443e88790fd2243a7a7cdb514b936c66248a5c9a2303543564ca7889a0e5a3f0c187095d1d36214834506d9142e31786ff19410df650a80ab1875024600f817480f7024403d80bb016e026404b809b0c4e18a45368b9b14e219c4389876e812343940488a8900f61d343388a6d06fa2a142858a650cf629a45fe87e10156275c65386b50da2344453e8f4f1b6247e465f893d19c6048c05b80b500e203c40818147017a03b2872c07b0e9a19f45408091151219c453690e52523232c900c1b50cad36c65fe8a150156275c6d84f4f942a02ac4eb83c714ba36c670192ff23f22dd2688c50b14ca01ec3a6867d0cf629a43388a6d0176242c74586e91941329e0488a8900f61d343388a6d0a1629941be8a85194e1c1c3848d1114fa242c05d80b9016e228445287c5082621ec90084e09a230244544807b0ce229b43f0850b14ca0df45428a15017202ac4eb88a1114a0b3c20991b9197e24fc97f90e314ba298423b9266994f0df4542807b0e9a19c4536809115121f8450a80ab13ae329c53e8bfb1142229446388cb0cae0b3c8dc8813036a2dd2653c0911512142c532837d150a242c05c80b7114a329c465474d8fc2142c5328091151201ec1be8a85017602dc05a8099012e026c3a6890912162a0453e902714da2e6c132876f1b6229743748a710d7a190c06c8151142a02ac4eb8399068a465c45291f90d2e231c96a84311e9d1f861be8a850d9e22841be8a850d9e142c532807b0fbe16b453e890b0e9a19c46938a6c8a170df4542807b1a2219c433d8a6d14d2189c8f1850b0fc1478e2168c718da222923f0c07b1a2219c4536862701222a2495887e1142a02ac5fe92db127d1f8603d8d110cf629a43388a6d01222a246388a8125620df454281230e7602ac4eb892d12b6268c65f81e50856478c1de804f0a4e228c2a787e12521478e21588a3059212d2285c6cf0a161902688c091151231c4540837d094601ec05d80b7016a01cc038902714da2e6c3b786e9187a232c52e81130292112c7208d1098e30244544807b017602dc638867d0ede1ba48f152b181222a2422f92b11502439446552b180f619f4958874ca3c7)) (q (ReplayFast.packedGroup 6 0x29d48af867514da45ec68e4d11803e03b2200c09b0132025c03d8a7505221a1c52a80b7016a38f40a880f10cea29b43138fcb1a6e4a5437486f714e210046888120880302a45448c9700f629d403a8a7d0522324446c88dd14ca200422684011f12212c4ed8d2c9a13113c6844d31950201ec53a807514fa18143438a150156275c287855119021f745d582290446013c496892f1ebe02ee7ba864080eb361c53480a9151234c414880bb017202d403a89671b7214746b085330f0e1464400857510f61e543e292ca9b7302ec05a85730ada1e5427f93189b0f02a45448d3105221a1c52a807b14ea285405d80b90156275c4b3915f19022eac1148c970456088c3e28a59118221ec1e883cb082620046918a6514ba1e24292924f201207649874d3d81522a243ec8d8714f934a63ec891899db1a9c2054c93895e12d4177832494f3209447a8a3588fa236a343c687052228d453e80a915121a1c4428a81077234c405d80b519da29a453c877b12ce13fc983857494f302a45448d3114f2239c3e28c9311821e542098a59045200da676ca3514fa02a4544868711ce221454083b91902143c3e288c108264bda343ca3514fa02a45448a8519da23b46c3868718df02a454480bb017221f44128c6e99db01ec53a86c7146a29f409180a9151202ac4eb809b193e29e44128cb30f8a1f943f18d870f7623d45328d3f0dd2478c5b989a52492150428792b10d12349c6dc4cb380f632ca64eca8516ff01ec8f08a74946b01ec53a8a3523c22a1251acd3d01522a2451a83bf1bb6299251acb7f100232743e28a34993b01ec53a87891902212442585fd05da34a251ac07b14ea039c4f788010f0e14743c482371f1202a45448291142a02ac4eb87dd1fde24bc4b28ced0826230446988d111d629940f08427025604c465f80f1193a3f247af866b072e1814423873d14da297451a8052993b01ec53a80e703c204ac4f787870f1221441768f2f0e92472c12385d70a423272676c0e725f21de41b94b7f80f629d450a80ab13ae039c4f78b7f14d232042878fa10fb61f746764b7f80f629d407389ef16fe22240548a890246285405d80b50156026404b89d7013615046e989190efa1dec8e5822b09fe29947f7856d11d624bc34188d900a61c9c0988a7103ba1adc7e44dd38a8201ec53a888901522a24148883f017602d43e287c714f21eec223856f0f3609648e58a6511d638944604b7f81522a24148809b00ea14743c5878705f620344018a791ac2374c2a085331a521f143de87bb0b321c9c5bf4d2980f629d407389ef142a02ac4eb89190efa08ac7f79003125e075c6944dd3813629a49588d6fa5ae32026b0ca6d0c4e147403d8a750132025c04d8a6d0a7e195427d92d09aab0d141c14d4791d6125a5bfc9ab0d592436102877c91f32dfc12344ed890631f21becb6b0d9232fa054c8f9150201ec53a88c309da426c5308a5904520df452a83b90152299450a80ab13ae246477087c5121a351c5428291087223044808a7d192a202c61187dd1eea4a144644d47921a13b452c891904521dfc2d6837d14aa01ec53a8a150156275c732911b2226445c4418cbf00de0d2c5b589a909d2351c3c3881f1e9a18240eb86fb0e9124362768a59045223e4540837d14aa0ee44408d5e89db01ec53a80a914ca285405589d7121a0f8c72f8d5509da29746b08a85211235ec49f4d61878a02e405b8d611196231c226880b09c6240453e4d61852201ec53a80b9016a026404b807300e2026c37486f50dde29b453886ad0d5205d400f811904661994335828d0ab64ac2276c8f9150224341a3888300f629d46aa837d14aa0ee46618e5f142a02ac2328eb716aa0e0477886ef1cc6205464e8b4909da04a44b1877f035e403c1ff4d5580f63ff453a490d80f629d45308ffd11f22a0403d8a7506fa29541dc8d61150a446c73282590152299450a80ab13ae24346aa87e300de24ec5b989a912d235bc6bd8b4903ae1bec3a488cb0c12413c2a485470efe1e2c11182469af7208446482f90f1135be1dc8a15015635ba6aac07b14ea39941dc8a150156275c45188a108261b2c6aa8b7314ba35be1a291ab2335243647c8a8100f629d41dc8a85223639940548a651186285405c80b70156275c41f87d91b02243445186cb08262dcc6aa84e114ba35ec8d592ff1691358612c88f915020df452a83b90152299405c80b70872355452e8d611ade13844808a7d01ce0d1447c8a8106fa29541dc836f045627bc8d5807b14ea02a450a80ab13ae3fbc4bc8dd320060c8c2fe881110a1374e1a292d51026392c42588510e7a462a6b7c34511f22a041dc91ab052201ec53a80a914ca285405c80b50156275c22684c306fe230411b87c51abe0864115822319020a1c534879514fa30249794d618872355452e8345017202dc05a84db089a0dfc11b8d610505355605c80b7078a11dc26d437d815229941be8a6d1e6e23e45408d5514ba0e846b783d121b229626b7c8f915020e840548a6506fa29b479b80b9016e02d46e9821904522964141823706fe0e0c22680f109b639140a34d5586fa29b447c807b14ea02a453288c3017202dc05a807300e20f1c6aa8113028e19d460f80d901da29a4530801f0a1e426c11983910c920a3422686c70f32232454289011add3cde6bd83451e6e) (q (ReplayFast.packedGroup 6 0x409c722848709222bd42a58ae2a1131cbc827c82f11b1409e44288dd1a7a1cc47224fe7891e3cc641888da8a97113c7eb8aa10cee390c582850f0c0a152c28e866701e248ea68cc885166e3b54594888916621f1c68c88db11ba1ba42f8883706223cc45898e250c4e26ac32a85271f932c147c7d14b1542390c7a0c91915713cc646e8727163e18a435b8f411e2b32545504d19910a2cdc59887c710063b545948a83149628344448f1513563cc45898d07160a19cc7c78fc311b21ba439381cd163e391435b8629091e34645714fc3862620da7c7c72f1ecb14d43314f31889a3d9278ac44d0f8e200c241848d15ea2b8c48c8d071fae2ae45828e4315413b56038888511de3b5478a88d906263cc45cf8e45105e20ac2f28b31166e1f1c48c877b157213fc2878b050cf21e5c2b54f659b562a847a0d0df21c22ae479bce4316093cc64778f1511b2200422688851b3e2c4c4448487092a07240df849115ea26ac5718ddf07363cc45c28aa09e633cc40028b049e6338e477a8ab89e2b22146cf8b130c4e1c840e68e450926123c786cddf11053b564428d9f1626189c477888911b623743908723193a3894725cd5b1355391e5c886569c8b01c400d801d00322862712c0710dd222145898627071e0e5c1e6889511260f3c02b8ea919420084582853f1bb715c42b985b90a31367e4778d9f17c5374e39788851bb63d1c6e94ddb910a19dc6e9cfd7154136e63e287bb1d71367e038866f0e3a199446c86631b1707245cf4d8791de23626b9c071092a124c4c3801b003a006476890f5112a0e4a69ec72f11ba238c44685ef0cc534c602a828c996701541454c9d8622259a64bc11b0cc9259e0388966990701c43988eef003600649458047008a0e5a5e6c42917991a3e12c868e80cf230c03348358fa644fa419c833014e20d2637c62f1e29306678d8f0c979b10c4955405b84b2016a347c8c30d1d2d8e0168b6296ff010489b4a89805a3d92032c8c300c92a1601f8f4095030d1c8864a7d877e484a53ac0af1f8529b61d8921294d30ebc7984a658be23b52530c0b322092976020910694b30f148d242d586123f9a109c21305a9295606a9108942b0ebc52449d780e2006c00c801d1441009e06a802693572b3c4428acc930f01c460c496780363e3a472cb3f1f662c4a343d2a31abd0f6e6e0838e8523119477840db885202e61cd8d72816b261c5a440aba16e3c8a054c6ef0d721d0a04dc0db06dd0266246838e812f200c424407b804205d203ac0e7073e0db2039c54b0e7a3282038c0a9151201c403988e5150a01ec53a86c711e2362a039c071012e01d4637879114d201cc640409780ea2a145bf8a7c80eb2214038407380e201cc69e8c8280e701c40548a8911ca23b49738a8480e302a45448075192e1a1c52a80ab016a2974456915f12ce01cc089807114d901ce04c807307220e4c469848d017101c603a80a91512325c055868714aa457c4b3807b14ea22c405a8a5d0522026404b8071013603c408592951a6e29c437486ad0d5205d42cb89ab224102e67f387bc816b02a45448075192e23ac53288e714fa02d452c832115020e9c05bc229047e098a05ac0a9151201d464b88eb14ca02e411b8a81074e02ac3438a55016e02d41a2838301e2051c06c8d8681730f6c53080ab150202e405a828304320d144eb844d145a391c8b449d7816a02e40558283043202a45448075192e23ac5328a81074e1a1c52a80b7070203c40a380d906dd0f6e0548a8900ea325c4758a6515020e9c05580b9016a367c1a6837f046e0a0c10c8cc0815702a45448075192e23ac532868714aa01ec53a80b7016a0e640558a6113ae29741a6844f070203c41ed8a59082a32bc1b681df01b2052464e8cb314d10f6e12c83da93af1a1c52a83cb1dea2962055c39901522a2403a8c9711d629944738a7d0d0e295403d8a75142a02ac4eb8bcd14ba0f2c2468a5904520c841318237072e03c40898a6d1f06189c69b8c470cb21bdc0708ee1047644da5e6c39901522a2403a8c9711d629941a28f93179a34c46e94d3b977a15b2698c34501522a2403a8c9711d629947c988e714fa1a1c52a8a15016e02d405589d70fb61f746c38937197e0364070814901e20e0c8938243101a247c696c5290f0d32ce03d8a7500ea02a45448c9711ce29f434380ab13ae143c3028551190242840274bcd868a02a45448075192e23ac53283991f2601ec53a837507b609644738a7d0d0e02ac4eb8d871b721f6c3ee8b73125e013c64e8bcd14d132760548a8900ea325c4758a6500f6447453a4c97993a2a1453e80a9151201d447a8a65085201ec8a68a7488030acc3de407580ea10045424c9181e22672200cd3d196501d654082911a6229a42008a59045201d46488a5d22d2104c66888c099231a1c52a80a915120f1c648407580ea29f40548a89192e08a43438a5514ca34b41908ef514ba098c5308237091a0e5c46e80f1022634ea200c68714aa10041e883cb14ba34b60548a89192e01d453e834514ca0a4450a80ab13ae3e4c6ed88c1082645a41b6822b044636e43ed8d2c9bb70d147c987c51ba7361c6dcca150156275c07091810ef5361e7c9807b14ea285405589d713de281c7e486c51a5b463c65f4401852234b42004d6184960e3a696c0a9151203643438a5500f6) (ReplayFast.packedGroup 6 0x4641cb52ad9b461adc314880b255944360e1910ca66f07240e293370cd54ce60e69326a66f0c643595335889a30ba999c8ff10e94cc60b5840ea65f01c445c8b7d265b0aac3de532b8e363d92994c79519654c9e0e286aca64b10ac18f84aca64707dc3ba505f88320d345f692c921663bc41fc83f70b5e06043e48cbf249e082c82f516780aa1a0a34ec69d0d2e06cc8b353219056236298fc79510fd36366c68396a63b0a3c1735319865e21ea98bc75309c14c3e19d84e4a60f189c66e52f780e222e48488dfca5e701c443b88750676186c6fe8bd311814b9e0e480d6a5af1f142fa8874a5ab3cfc43e425f84be4b46038827d00ad4b2e2338c06a5770f5c73b52b18bbe414a955d24d16990e1e232834d070d4a96448888b0ed94a561e49285839607341c8524985a60cfa923c24d18f948ee44a828aa42719cc18c5203889a138a8e5c673128146a63638c9ea34b17b44c3519b842246a411a518f85c210228c0c0710b2e163c0b5817301062ddc04f517b80e21e4430e867920421db41ea83d300ae45e689c857309ee31ca8afc7910cf215aa89bc5b50b35446657691e115e1442656f8d29154d441e1148aa69ae70e6c1d78aa498ff1acc354819502e9250644286630cca362c44591071b363f244a085e7063213ec2ba911911c607244c38d7321ea0c2c1828c7f021a01547688217046a020417191090b3531fe038866309f6179c3328d8b111e222c4428c7f00ae295400f82850d5a08cc2da912f80fa1b9a893c6c7114d446644286630cca362c883894109f6179c478854b11a6446405181c3106e1ab43dc86b50822228465a911d8fb22b7a88cd0f510620c342cd807f010216d422586ad0812443606a81749b1701c446e8d8b11b1441e2a5900b11e2441a884c8e30f7a072418590f4a20f22843ec9105991e2bc287ac071003243d2850c30b0f85402e36386bd162d31fe03890f51da231fc08e4ed5821a03b40a84c7f9ae630524a0c0710cca222c478854b110a366c7e486b30d52070c06a81950d6a3a4c37381750b8631fc4a085750a6a14cc88290f4928323c42a589411b7332045804c7f80e23ae46dc92bd257617bc00e8ed092831f646a7903715cd152e4428ed51652152c476888d166e31fc4a08b050a1e1814725900b16253f9e315822316cd25064428ed50a9623b463f8b29111622344788af5166e250458f8fc91b3615ac2ba8fe70bce13ec29f866522121ab40e180d51c8a010c883807f010205d422590a0a20f070c72280d50b3620c44719107091e1ffc03e8174a2132234332888511e22bd44768b29111216d4373859b00fa1ffc88388d310621ee48bc8e4515c6046c088841513562a842278e94a20f238c3de81c9061639127f3c51d15ea1acc35486b51d26065437385c31fce17bc3dd8d7716613f9e7f386650a66070c06a8e4502ea441602190a1891e409e15684089fcf2c4c313804b1506292c64a8d1d1a4e3ef455080e916c6015455c8321075e09a27e4ce570d661aa40ca85bb0dcd395e2ef85b10c45392e2938dad8a1e36b26cdc4470d661aa40ca85bf0dcd250644286b71282198c58986eb1a962c1469384ff1e7e15aa4a0c6290a3a366c5678e4b12822c4a725c6290d6e3d1c78a4d9b8a3a0d141cd8d7111c6113472586eb1b35392e1a2844d0736395c6cdcb131b36199263fc885111e2ca444488d518fe1c9c58f86290d6e3c543148f351c9531fe37488851626420c63f4f37849a0e3a712c0e707624a9263fc8890722401c4d541ff83fa07fc0cb805502991fe603882b10ff1152e4428ed516522a0c525854b18fe236c46e85f1105a1ba48138e451626072c0e0872d038e189c58f86b71a962c1479b8e25192a34746938fbd154203640748b630cfe0dac1cc814a9c4b221472281c703960d141a38acf15c638941c88f8f879a104410a82509e6f189c209840b1a333c1c5714c7f910a2ca44448d19135631fc8508f8f15ea1214722882b1e6e23627c7d0a1068a1054571848f1c8a20ac46c872f1ba730945894c7f910a22245948d1913560d146e98b3118fe2364189882b1c8a121c0e48af50736401c58986650cee32245504c7f839a31fc7228f378e5e401c5894c7f8dd20d142268a83149628346f38ae3184a2c4c3938b1f0d6e18a463f4dd3911222145948d191356310c41281cd1e6e39146f384851ba62bd279bc6e9110a42242f48b130f761f146a58fc89ba7310c0e686e9104a0d142518497014e0c2c3de87c512322ae43c98de51be23e3c589872717522c7a68cc44d110a2a0c5258a0d092a120c249848d1c8a2bd4571882b082a374c1a388d916261ba439585e90c4e2c7c35b8c7f07ee2cc414787c28a97221476a8b29166e34642a58acf220a0f3479b88db11ba0e3c1c8882f0396327279bd0e5110a3f9c589844d092a120c2468e4515ea2b8c41788d91fae1ba45508d4b1e6d44164428ed516522cdc68c854b159e2ae48828483091a2bd477a8ae2a20b221468c8ed516522cdc2a58acf1fce236c46e8801105e4c5471250e589263cc27f3d0891ae6236c41890268a9722141a2900716263f9c2a58ab9073a35427f3d089110a3f9c8138e452143121c2488af5082a2b8a7f3c8311fce236c5718485082a2bd22a5c885200e2c4c84490a110623f9c46d8ae3090a152c57a50a1910a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30aaa44c7c91095065e0a6814f032e03b2a43cadf15e22c947eb8a9ca90b189c5875483966e2cc455c8acf2903200c6ae547f997a2a729d8c483276151f63138b0ca8f7189c56b542fa85e0294223801f0046146403f947982ea1ac2357c72b0d5d51de22386b0a8eb1ba4a39c8cb1d8d51c62938d0ea8df1dfc75e946d84522acaa35d157165d3b1e7638b3ea8d323cc3b654618f22145aa25cb3f28962caaa17d42f004613fc22385170f2a5182a33d45d167d518695e86a90dd21caca305465842e518e10c877ea8c311349b088cd28bf20546a08ab2a6c3350455d490f867e243c43d4d399a724d82a2ecabb1d8a2462a28cb0528a22cdaa2dcb39165a2c3ca1a8d0ea8b3350455c5457967e2c4c37a8b28a8ab34a455d545396722c3c37a8b24a8a32c4c74e8b30a8932ce4a1fcd01165950d62938b00a85f50fca1780230a32111c28b80810b72154c3cb94490e2a4af43588407046a029c10b823704aa11dc4429435167e3404598544fa89e2c52a26d44d1669513e9088b2aa89b2cbc96e8b26a8971b1c3205449a57a20cc2f9544796221bd45935445866e0b9aa1fd42f004613fc28c84470a2e01fc2b18565257a007c35486b10e4a1c54201943f113a230407689130992130c251815120b7416c65e943ca87f50fca21cb3719b62cc2a20c6c7161550fe75c8d9919622c92a1ecb0f19b62c3282dd05b2877336c54d5439868a2e0aa1bc6a90bd62362a1aceb928672d44a18c8a10d8e2bb2a17c72b285b111c354542b887a020aa14c39907420e4c945542782d606742075425969a0dfaa11c5bf09f95086041941f8b1e3b5aa0ec1c903861042a0dc30f093d04860e180d50241506603f80810891505e4859322a82b11842318b48a82708f440c8788a8231c7c38d93c780364f1a87fc90b21fd503e2dc85bf0eed5036198940b88fe138aa04c8c101022c1c15e86b5149e2844543861f0bca177c3dd8b33280f143c6738fe797563ef43248fe70c8150165be843f0dba1b5c518847702e2137427083c703f5500e413882921e9500605180a5106d316e30e8c5aa7ff1cbc398928aa7fb045c33553fb925e013a239c1b9194602544c58472a7f3262c23a53f7830629d278fc1571e3d3ce61de8f38a7eb111c2b753f38e621cbc4b353f191ea236a9f7c10b07c14fb624a872311c54fae3e48d2ea7d3071c2088e7105ae0ada9f3c1130ce219a45f188d9092a2e7a9f2c95302b94f8e08983c707294f864168030a7bf25f464953dd849a0e5a9edc493092a00729ecc24d07294f5e39091c0822b125408a8396899f125426753d5885212ba9e9c11b09020e5a9e8c973126d4f3e0e88748a79b11dc20553cb97a623029e4c30510f54f1e00c801d139d4f162f881cd0626006a9e1d0f507254f0643e887505be0cfa9dfc59726994ef60cc81f8a777007400c801b14494ee649680529f9b245446e434397da0fe435a8fcc85b70a2c14482db06854ede026812ca76b0b6c1a053b389260e3a9d8c91511b14ebe752814e9ddf3bbc33553ad891a238a99ec71926794eae414833310f14ea61818340a40b207490253a7878e307a9d2cde711b620ac87a4d398dea1b1c4528d3917e94e8e437886505cd4e8635686a902d648ae2c7808297af10a491584af16a2323c1649269030e2f5a9cfc3cf079a015a735c43b1cd54e764748be2a7374e6c54883a715194e6e1df83ad157d448e3bb91230ed9349635b8d24a73307b424a810f039d4e5e4058b0ea3ef2b0c8fb8aaca72b2c5444488c916aa11345618c7d00b62ab29c9c8111ed94e463618b74a0bf113c82f538f855e006a9c6c4bb11ae1dca9c5c45507ed21b64368770a71320dc4715387886e10d40415385887a10ec041538390062c3a9c0c477071d4dfe29386ff15f54bc616792f093cf0b2c4f3423987460d3c11c9194a6fb0a9c204537b904e20a400c52c18f761f041868827209101c603892c096ef01c45bb52b580e24ad28e2c0712389004e03880129f2f01c47cb4ee980e23ba276bc0711dad006e038801a803301c400c401d80e20072777c0711ddd37f60388dfc9cdb01c47364c7780e231da001c071000531e60388c7897a701c45e94b7d80e22df202bc07100ad01660388058973f01c45cf408380e2020a5bcc07116f12d6e0388b5a96f701c45bd53798c5618b45a6537780e2102420582ab02d6020a9bac36b06de1dfc0c485ad126d4dce115877d059e0daa6a4c3cb1a914dc61708232a6df0f2c79a536d876241a2823c071003a411a681c0710e561cb4681536b92362dcc1a48a68a6d3236c64e8396a6cf2ce422d8af0a0bf0e9c82f53658ee21dd42dd8620a6c701c438e8be311b212445cf8662a6c31bd431386c71a1639943a28c951f62232c94082fd14e94d7e0388b5b0f794d76331866b0cea04729adc07101062df42c586a890af01c421e843b0806020c5be858f0d5d005642b8014a09301c400e9048a6b317ac9abc6b3133a1aa49aac195221939c60e68e70a6a714942fc854ea6a348f449b534f88b623329a6c7c10f760c3415a50a9863e42a29a5c0710036006400e89baa693113c9a3c3a71b514d1618582b480670f4c48380328b3b029c158859ca687179c27d8598a6831b64356533f8046164c15b533d80e2163c04186d902ca1ab20aacb731236037c0aa80cea677) (ReplayFast.packedGroup 6 0x101cab64b9b887655a4a9c9563093e008c010848b03fa03b4a8383e1173554e618583052a7154ce34085bf0932556427c84f7297213fca998d9b0d661b640b884070806020ca31956caadf349c58a556da7460b9c9e488612ad717cc00e55338932556427c84f7297255a427f81cd2a6652945a38827003955a62478491003a1cac41585f2aacf2ce46cc8b3eaacb1e5428a5475839a51d2ab1d561093e07240e68668aac3122c33187252abf006ca76555d8e4e556c5cf88d89cfb1cac4178e7caab71c9c331555998e61a02aabd4a5055655563de87c10b2a20eaaa9c4070d6555460e490f4aa9f2b243e48acaaa9b1a843dd85f11075552e1d58b82aa5f00842cb952eaa93325455155478db2020a6fbcaf916162c346fb8b0eaa8b0d1c8e654e5814a5392aa1cad701f62a3aaa0c31311b154fe84d947b0c81130626084c30ee954f610b809ea64723dc991553b96222b346d58a9eaa632adc59a93eb15e529962f8801c8933126434095310d42547c0e68c730046299400e553795c62b3c7a88ab8a7930c4c9e45535a1362b74571910725d5539605384a0a95b2b8c5678af514722ae2a4ece45003a006c00c94aca8eb02940e289c10d65126634085bf09fe111ca5b94b918e6146c01085630aca5274a3a86b3110a54d40e686e916fa126400e849d0be25394a5ec33b29a1126636b8b7d06260c14a9b879b060a0c2ca5e849917a654e6a3182e6a97b0c3c0e680a70e6e0c143338389297954de457887aaa6b073435a88d511ae1c9c395801d060a21eca91cd27287951d63408c732972111c22684ff2a4651d4a9855338dd21134a3955318d02111c63980212a5f5274359552da9662282a94cd271625548e010949d0d6a1acc0e688d511ae1cac00e830510f65476a5988a1288552760ca81c502e950bea2a8b388d03548c340942f089a111ca4e92d90d5254a43dd88d70be20074a8e552b8f2220eaa94c313168e027a746ce8d0031548e340942f2a45549e5729525868e0db2a5fcb3d297e2ceaa91c447293a547ca908a650d51548622394d6aa3f0c4c3dd551d985e273aa7ecb8b29fa1aa2a8dc0190bd24b62a8ccb31159e373c55c551796662cfc5838b391bee2caaa8ac66b0cc619dc52a468f95c22cf43478ab6a3cf130c8f354df8cca537c331551390162b7aa88cae300ce2cfaa87cb0713bb352c58a400180022772a86d47b15ae34d4547550b95d22b9c74e8af0aa130d1c6a6550782920e240a85505a1362b92a81d15715dd54060538496a9ff205446754fd938213e405054fb959e2c4c6d58aa0a9ef0e8456854f5962a001458354ed8e4a538e00e80191da1537e08c94778a6e012282dc0d5023d3ca640a8b309d5b10a47944c0195ba336c56f486f8ac216e430f4681888e3004a6f94af1116300422394df0d5252bc46a889d28ee5274a1784ff10de53b4251847729c6240c26486b102e63904756801d0e4a048482d814b0ac61a02756c5171d5a158c76854ed8d5252bc46a949d12261c54a76486f9802111ca6f86a9295e23543749477293a50bc480886f11fe53d4273801d0d621c94203840302d653dc2898795010608c417354f7889a13fc28d859f119653daa7ccd4b162153de5088b15160e538470354f5888e145c2b186b102e653ce7688eaca95f52bc46054f180320092a77c6b102e6224c02280f2a9d328648ac89cea9bf50bca3b94e9088e113427f94dea9db007400c89cb29d7336c01254e9888e527427f8b57003a006472294ad9d7a272aa3bcc01088e5274a17844d09fe029c23c848f09121ac4354817308061ba404f84e728ee230444294db295a539e37494b709fe23fc39b94cb01e22edc33385630a36167ca70d0351196537601e8b3316562bdc3bf883523fa088c65f8f5f16d602fc32254db96822b341cd8af2a997232c6678ad0a8ef13fca3a4c01888e5274a5c84ff29965374a6d849d28ee300435486e90be25384a72c44d2959538e26184b71181538648094d109722302a6dc447293a536aa6ec447293a113427f94dd29bf51d435454dd888e536e5ab94d78d62300600e801918021462a68c90110f5532e05184470d62532c35494d129761ba418283132972113427f94d7295953660c9910ca9af21ec3ca88ff29ab426ca69d1070efd5346051848511aa01ee4608df9032601ec28c54cb888e1aa4a6594cca923086414140d381a65242a67cae3159e4c1c58954cd89fe531aa26d44d1675532e1828313297213fca65887aa9930354a648a54a997113446a9474a99352440a854c7a8863ae43bd54c59d72228aa61cb07167e53067628c80a97f444c59a54bda8c60a0aa5dc5170a36008460054b98ac216e428d54b78aa613dc28b54b39d7252caa5ac30f28f30ab410b5465891e124400d542fa8f250bc27f844728ca1aa2a59cb310f8e2cdaa32c1cd00360ab44c39464a963100c46054af88061ac2a56c8cb29572ccc66d8b38a953232c464880b28a5529e57091cd151d5296189830b0f7951e60118519088e01fca3c54a38832395270bcabb167e2ccc57b8b390642200c70b54a1921621eaa4fd46b167951e6a3c949d839a07143555479803e51e2a4dc4950926006aa4cd48d292f426ca4acae52927444c56f5491832205d2a47cad515ae2b7474e8adea91b426c571548b962a34145834c2b868e)) (q (ReplayFast.packedGroup 6 0x55dc1c85635a86a2c3a840cae321022cdab19d63100ce2a9c5728adf15a62b7440593ea9acb56bc9448d64ac632b9455d8af714722b42b16c899079e448aa5bd4b7110a01eaa5bc49900f6469c27f85190a2e52dc03f80810ac61e443cb955b2c5a23c446e88db28321cb48e784dd09c20f540fd562dac5a58beb139528ac5b469cb03962d0d8e3f867f08ab8ac5b2ca45588a1515d95106a208b12ac572cdc3638b24a34f23bc8d35629991e2b4a6d7cb13166e2ca46d78b04ac4f2294ae7c41f2b9d589645288a11be61f2456f8bed15e101ce58a8fd51a4e149c03956238e261aa2b10cfa5118d587e07d8f26a9172aec568823f291558760da8b48ac3721c4271561995aa11545735617918e2054b0acb31161a48445914b9b97362cc2b09c8cb102a535ab08c96721ea0e52affcfd50c893b0e76195ff15b9583e59c8b3315765204568560d80ce2b7ab05c0d50089582684d8ada9edf3dbc572560795c61b1c56d544b9faa512ab01c1cb2c055816a238b3cac07070c3555601ab56231aaffcd2115bd4a262ca9288abfb0a94afdc32d05cd57e69c7953cabef4e3c10b55f5808a011c4e852878b2a4a1aaf9cadb0dea2b5aaf8c3b315ed57be4eb934b1ea64f1aaf6c80b004957ae16e8448a9b31c4c35694d90cd15676052959d0e521ab2af4d5e70e32567435655e78b2a1c54354553d8f7a3274a9e883aabcb1ab4358872b1381578e0d8815eabc314845a655df87ba0a0aaeecb0d1a6a2a6aaedcf0715b5576654e8acb286a335aaebcab1164a461c57655d590a20b2442455d387fa0fe417a829eaba32b5ca208cb4ab3300640b49598ab9f10a456955cd95822b2c5648e9d1585572e41288de9ce7064c73955c984e2136aae3cca1158157161278396ab872dbc5915171833a45c215ac07d02d2027c15a55c19e3629caadfca39159956f626e84e107a2388aaddcaf1089e2b2aadcc64503161902adbc34d159901ee639807b014a3f3c4e0858f0a3156d64639526ab672c44ad98accaa1b54347049581962a2b448a58aa2aa1b543455e407bab0201ea068c0d10089560663984472b021aa203dcc73285a1ba403d849909fe1e6c22386b12b2213fc39587272b635654ad855b3a2962a7aad8cddf184a50f2ad7c7bb061a1f02ad6c3a107722a32accd599010556ae4058acb1d6e2b7a8acc0191c8a006c8ac93c6ab4f0a94ad3809eab530ad43de558198e61464223807f01025602ad3c249042d569656583a106d9568e00c8e45003656866cc8024ab3f08b410b559d814620ecabf559b996a2b7aaccc8312b2f0a943de55938dd2564aacad05b2ac5564e27f9591a956563e34088c6a0b709341c783970796416aac6c8e32af21aa2ac5d113159556268898af0aaf317ac4e055718f2a145aa90cad308b62af2018c825006101ee639957100f655e441488272a4155e6abc807aab0f107c1fe5585a71e1ef2ac1c2a90f8156063588ebf003e4d32ab8c4471f9d243e7e7858f014655fc35681cb0e32035cab8890eaaff05940b79571010555f66ae928aa7df0e5c1c793ef0089034e35480d30d6155ee00c90492696405c8235579888e1eeaab8cf9d013935d65898ca116090df61c8838f008a093c87a407b86fa126427f8d7518e650b428b85630ac21e5428c844700fe1ac475f910d02a6071c05e957111fe1c4c3bb88c100f607dc20984cd07223accabc8ae1159a1194a9d55799dee534c6ee8e0d04522a92ab8c51706fa1e5427f94d49d672a1c5088a4f15ca2cf455d8ad1069a08fc1d588830efe18ac759878906fe087448d85d92829034e0e380d2aa6b14ac32a4d7586fa55c4a9a85170ac213fc63987190e2a3b1c4e085190d6201fc374956928e6242c19a8d74a8e751cc68b94d6aa6b0df428b87952a6955de88686b0aae755cc76355759d7a2c32ab9d577119655cc2329574aaef2b8c5988acf102a2d52abacebd15b955ce771877aaae331cca164515a14a14542df86a8aab34434977553795c6115457a54d795ba1154577437d89320df4639927d27c2111c396872b29ad0df628b85630ac255641be8795093213fca9b88f524fa5274416956d866a21eaa4ec72b0e5a5272ab4c01902e9556638b88f318e61db2a9bd1df09fe55628efcae316762ae45678af50756113ca9b437d893249f4396872b06fa497c4168c9d23bd0df624c927d0e5a1cac1be93e12ac7259c8efd0f5072d0df624c85170f2a158c2a9955b09fe31cc28c844723be1aa4358807f0b3e1c5c0ba910d017a0e5c11b9559141a292c5418b2915722c4c3bf878b1a4e089c10e852b06f9556675e8df3173745345914a65914a327c6f94681901620545964499893255645328b9b0d0216fc35a84ff0a361e44442951caac31c542f955398f221452a3fc30b060a0b9aa3ad47f161d2e6e24c95591736299627c87c1294a2d1c20386b3039a29925cdc6810b7e146c2b194b91736556427b84f909321ad427f94752a72558c41995612a4655a423c801d0e4a17caab4cb7d0876127c18586630d46103aab0c4892ac2548aab1d55b2a4554e63408b9b0d6a13fca8e5533891e1cac00e4b9baab213e424c86812a662df45cd950785561f025cdd53309321a045be843b0dba1b5c2df851b0f2a15942b194b92ab213dc27c802309fe51d45cd8479297a00742f882310d66) (q (ReplayFast.packedGroup 6 0x3afc0c78fcf22ea1ba427f94cb28e63b1aa65c6e929ba532c3ca94d4a9bb242c38a84e1066a0072a65c79f067a136c1e2957291a3584c46340b580f613e4358816b110e3f3c24c80b50e5600749f087990f36144c041843b0656230446890269e2f201468340b580f613e428a86e909fe564441f807b09f2221c44e85151f9e1ba4273849909fe57ec2cf85130f3e53742098439016a0074b2487372c8a1ba478b93dd26de03c4b1a92f915453c5e37494db29962a1c5088a4f16662bdc595877f15a247f441a8223068a24dc78b836ca997536c68b8a0115de2b2422d94e1299559263748713285a345ca8740b58dd2171c3928715016a2c1c0398b2aa9bb01ecafd85130b3e020427c85150d62221c0a98fcf004612644608409056e029ca6e5645965e345c59e54dd91fe1cdc480879f0dd25374977936f01e258d457b8b2b1c4a2a8ab1acd1729cf2bbc5918e251535537647f89010dd2139c27f94db29ce345c5438a11149e2bdc595877f15a253748fe883504460d1449b8cbf123e3d7c77254e792022ccc5778ac908b6539aafdc07b09f2145437484ff0a3657963ca95e4ab4710a46a855a19626189c6ba5565886a53f2a9cc8cb0ac23484b2c54fd854657eaa77c4ff25f95186566845b15e5516e68b942d95fe352c5865027854659741734f8185a61022676c2a30811243e2f185f110f515865778c3d159114567e792892b5e007203dd42d0a2a221403d45178f8e58d203dc07b204e15847c08fcf0826145424c890f19da1cac00d937d1116597c17085170f2e08d29bec8ed1bcd33b62b086e909fe33b497ed58f1d8d243e7c092d91432243c3938a2528c25312487cf8125fa243a813c5610a2a01ec24c8885204e53f49be966aa04f13fc7c092d91f9e516c395872729de409c00d54ef94322894ad094618f2223b44e48c9b9936236aa2dcf811f9e13fca30890f08120ab400d872528b61e5ca379442921f3e04487549d9a2e2aca97ec79325b2272c4e789c329de42966e78a1c8ac3145403d84990ac242945c586a90d5a4e840b8840505c24bf444588dca5fb16cca9c85952bf216cca9c8595013e4bf2852c515110a126403d966719da13fcab2849900f6599c223890e99db518428a45618a2a01ec24c88850ac2594c3544561893201ec716851509fe15848d38727287659222b0c561093201ec7168ced121f4b64a744561893201ec716851500f61e4485292d90f26270c27f8d408a2b145403d84992cc6158448784ff2ae216cc9c29667293a5596a1d95a2921f158424c807b0a2a598cb3384ff2512243c96c8e170f76234446095a2921f126403d8ced2cc5158624c807b0a2a598cb3386e92c8a1584ab285b325b21ac420287bf10022094b274561ac8a126403d85152cc6599c3cf8561121d599e95e86a72ca1243e27f95710b664e14487943b22d9243eab886a708220aac15887b9010610dc0ce916d121e546ab22c51500f6126471696630a2a01ec24c9645104a33b43dd56458dd25914b29c5b326ed5276ab886a72ca21ba420882ab0562020c0ce9653293a546ab29c02517a2273ab22d2d90f7635ac4e755718d6210143e0549d8396035aa1dc72d02e648bca8d4515a93a55c428a40b5919640d43bf877b059a231c17e8815147e2bbc3f3845f0169145628a86e9287613fcaf2d36128bf517c46355b3902a2acaa75c2192c891456a4e807b29d6126427f85152cd61e54153840908765636a379458a93b50ec27f942d0dd25642a3ac24b071e09ec10b543ba9d601ec24c95e502e250eca3a8795214a2d5c00d882d055a09241998314a8eb50ec03d95e502e253ac24c879f0ac251d4395949d27c2006aa4ed5e502d613fca4e82ad081255b422580810a3155b641688f52ad951d624c958ca87701ecaf2816b02e253ac00f849909fe1e6c3cc85630aca154caad958d0dd21cac38b801b055a102420994cd23b607f4076959502420524ad9947525f250eaa75c07b29fa1ba47c092d91396599c03d849929fa3e0496c94eb0d6205ac050809f008601147e786e909fe1c9c38b8a25293a239c46093690872145c0768a1d229607f42b19652a9d753f47c092d9139613fca75566da5f22a6ab0bd617289559ae35486ad0b6605ac04156699592116c57756679a2e273ab32c045008e0e641d083951439598e35485b30a31434e5a4863321a559861538216acbf237446d872b1db620dab2ec26b0629596e1148ab8acb34d9c5654e8b92163a2ab2bcae719922b02b2ac4291ca9594e0a489c6a30f2cb45779187156559461598410ac9f231c4e7564d8f9e2bbab25cb3128e22c12b24ca19142e48445125647902a342ab22c01b28f23b6c181887aac87342c58656418036093ca3c563fa2962a82ad1c09f01420274ad1563d9af62dd2b1dcaad161a373c561563982e21c643555479a8f2006aa4fcacd15e6116ca4f563795de2b2422d84aea8d31c5ca345633904a5082abbd2bd0142385e3dd95af107501ee03d88851c2d3abe0538eaea8b73b1ca28911328b5559e59b8ab9159e52de4058d5c9c2f52dc03d85170f221e5ca4c807b0a2e1e5c3c8851900fe111c63994b7093213fc70b95772ace58b68408067221155de1e495769c2f01ec28b87970f22158c28c807f088e52e463994b709323594b168e172c665462b16d62d2aef) (ReplayFast.packedGroup 6 0x1022a30d46116795a8e3638b2aad435a645825047892212342478019208d5a7e0b5844aad3b4c64589569b89fa027ab4cc6c715f95a5ea8d8b8aa08f113424784911b7f4a2c8238dbf20915a563959320ad27102c351927cad2320ac43d568f8916122400d568d88220c540b8801aad1752940e6965ead13165c27e87bb0bde385ab43d2bd0566085c2ca87bd062220eab42c53309f95a0e35686a902d6162c041525da4ba1aa2b40c51d1aed59fe5988d77166d59f635a967b8aee1aa2b3cc399071d59de0b98b8b2256102c3599547034216d43735675851e1022b39c1712cd744acb355671aa8e598ab37c23716dd598621a8e3b2cc159ae009840aacc71dcc2b38770acbf0064823565daa8e4e82b29c3971439593ea528e48aa8f1b54aa356498ce2505ab22d4a52c2d58be949962f089a52944648757100207243dd9635863219aab17d6170eae05c48ea934122565082b0bc8290ff11d5e00e90f50ead537623c94dc864f24fc4bb8326ac27086cafdc3490476083aaf2c591003944be040912eab932ac45918dcf158d4c66a209318ab272caca9fcb3f229e2bda24cc499167d54766e78acca9730e741a28d5ea1db19c40fb886ca0f74244041502794ee28fc5008bd716613ace170844a9d5728744fd89c31b7f0eaca1c42a78d6605cc15382a3009214dc1974499991e2bda197c01d02e21aca03dceab110a01ec1978eab093236fc223807b0b7e14641978eab0d661b74010851b0ac643b435a84ff1d66198c0ba80a5204e385ca91502780f616fc1978eab1d661b5c876851b0ac6198c35a851b0f2a13fca9f4eb3888e01ec2df8519065e3aac3598b7d297243b424c843b2a0e05c4759879b106617cc00e832b204d3ace223807b0b7e14641978eab0d6605c45be843b09ce146c2a094b921da1ad424c84ff1d66102416982a310f6007440085c70efe1e245db8787007e0814693907b0c813ace42e8eb308113aae03d85bf0a32008428d85632972111c876832f0d6a126427f8d9b0d661b6475594cb2a3a05d40dd877511ee58ba755c07b0b7e14641978d9b0db2111c35980210a36158ca5c90ed0d6a13fca8e81750cc602940dd87752b263aac70b5593aa46242cb17551d80f616fc1978d9b0db2020c22386b509fe541ca8e959300f616fc223832f1b361b6404195070a361ad427f879528de54a2ad8c42915e5564e03d85bf065e146c2b190ed0cc555ae7648f6eaa1b2ab46ae8ac2a9df349c58654cb97c61d7caad54bb9a4e4eeaa39c76309c1517e59f8b3715ea36d4567544b991e2bba1efc4e109ba07dc1ef5319991e2ba297ecaf5166233245674eb3854655aa5cdc049008a19a22a9d387055638b4118833b270e0b9a197c32f00f61a8c2df849917363acc38987270e4a1ca497e85630aa61e5c33390f526322214a4c5319a6322e5c5be53198dce068420552fd80f616fc28d51cfa70e1032759c32f110a3aca76ecd4b15a93ace7598499065e469c5cd807b0d4616fc35a84ff0dce01f40cd81a10a361e5c8e7840b2c5d3ace1978885173601ec3748eb31d5e5534a774eb3973601ec35086e909fe31cc27c95af25f92e6e197807b0b7e1e4428d4b4795aa2aac5608a3915cd1d46594856595b62fb4576432f8aca1d44393832f2b2521beac78b388ea301ec19785650d6a13fca91432f8aca21bc24c807b0d461d445be94bb168e53345cb832f0dae1b7427b85bf0d6a146c2b1879517361ba427f945f0dd22cac57b86411a7e18b45518b431d652e6e4808bd309c2137476e81370ccd2e5e21d8b96968f21bc03d87510dae2df435185bf0d6a12645a3486f80f61d4436b8b7d29761cac39688e710de00744169318968f13fc28d8795225654fa3a8c56500f61ad427f951d00f616fc3a886e70342066c2b294bb0d461ba424c84ff168e1c9c3948ec70816532ca394b4780f616fc3a886e703421594a5d86a30dd21ad424c84ff168e1cac396886f003a55b4a94840b17352d1e27f96168ea3159403d86b509fe1c4ca91807b0b7e1b64041874f0ea252ec27c856509fe0cbc43d88010e2e1ba44638ec68acb52ec011802100f61a8437485bf093213fc5a38b69250e56bc40084f9299a007439681cb0382512c9a682d705a6385c9a6807d1d56138428d80ed0ac615943ca814904a20e5ca86544b8e5a1ba41558b7d118e512aa5dcc7300f752ec442807aa9ab34bc55c51cf91e213848e788da9e2f52cc78b8b36a99b1c94394801c907317c441c44f98e2a1c6400e407b80f613e4a6a85152999564655c91031541542ea858aeeab1b1b1c5634f1796622c1478b8b28aae71b1c59154fd88120c0426e54e1a70e53f404154dd866a1382a6ad4bb110a52ec03d84f90a2a1e4c27f958c8ac3231c40a8560a97701ec27c80b50d5133ce1e295c918f921b6436876e816b01ec27c8021093213fc05a8cf30d623f3c28a9175118252eca6a94dd0e561c9cad8879aa9bb13fc7e786b12976564ca6ac6e911ce5792a35c62716213afe570946b00b62ada679c07b09f21454a6694d50e2e1cac437807b09f23f3c00e87270a2a02d401086b11d7e05e403f84e709fe55b428d87950efe00b45cd8ae314962a0c55c8b29162654a4113821d0d8a32fc6798b6a97373af46f98b9aa9ab01ec27c851509fe531c24c807b016a13e428a86b10042)))) (q (q (ReplayFast.packedGroup 6 0x5b8e4d186089c6b5b8c8e480dd07b61e7c2a088c71002207c4108bb72e42232c4c596f31c6a507c465844d0a825c0c58987250e523914a4693871c9138d606e88c710020f6c71a941f80fe507a71ac79f0a8203748e496e32de62edcb9088c71042207c465898b089a0f6c3d0883f2e062ca4a46965b12321dfc3e285ad0a12154cb7b93a1035638d2b81d7212e355bce5db9721118e208440f88cb13165c6c57a56e3a39203741ed95c12dc547261db83db0f3e03742a096f30e264724b719702a0f739b483d5703ae5a5c845db8c291196262cb8d8b12a39302b40588a6b04ce189c8e488c6ade70f6c3cf80dd1fa25b8cb969721176e18748c488c71852232c400972515ea5bcc4c58ae8ade730a4b9085410c965c6ab71d721176e1e8441f96e320aa5bd2b71c83f2e5a5c845db87a11852232cb7a9039a3e25c2a06ec3db0f3e40e4374971501ba5b8c84d8aa6adc71fa4b8b82ab08764bb4949964f081e05c482440dd876e0372b38c1e1260a1d2c2d2877a81bb3f44b969721176e1ba4b8a85412ce201a403682bd1452089c164877f04d21424b7186f90df63c7449f862d125a014406e86430e7e220c064812aadc7426cb8b8adaace35c845db86e92e2a1fa42a096e321362b6cb79971710024cb2974ce6b16f9087610e87790c9219040c48ce8a3131fac03d971ea0730f6c3cf8541107e4ba44f08a1f14ae2ae4b388ab10df21bec36391f1196235ec3f28b49127e5cc481c8b7313464622b38d71d0c3a1cec52b86e90d165c34b8f96711af647c439d8a57143e2784374868b074e4c2455297192dc22f64b818aacae3b187439d8a57143e2784374883f0d165c34b8f971d2ce32aa448597252ce2200415e971911915c766bd91f123c64c24b8c893b16e62f644be8b49064a06b425956e18c3a19b4605811b28065cd43f688652dc14ba697483db2e3a1e7a81cc6f90df61b1c49f9039114a268c0c297338c121d2ab8ed72d2e422edc3d08541107e5c745418b290df21becb71806d1452089c3bf85092ded5c76b99905523e25cb4b908bb70a821a2cb71971917b25c72b9ac6630cca14d429981192b0a2e6ab71d72d2e422edc37a86f90df65c14b718da6ae6702cc0578a730d8e1d2ab98c6f90df62d245b9972f8d9a10b445252e98f3e4ba41ed572d847a5cae4108788ae531444a9497278b5e1deab92c61d121659c43f69090ace3020c0fa9670ae470aac041571f8fd6163c36a85c48fc310b43f088a4a5d35c845db86e90f4220fc7e8971f2cb60edcb7996f512323b843bf8801103e2bd42d6850925d25bdc3848b12ae3f5c7cb90c041007e1e2ab8fc68b0e764154b8c8bd923e235ec5db85412e3b5c0cb8dd1f120aa2edc1148c710efe2dcc65f89370a122644b808f5f24ca247ab8cd1f11af62edc46281b90f121e1c01f85d72e313f461db8fd0ae335c0c4a4571796fa4e82b8ac7e90dae23fc30e88c12cc61db40cc867b0d5a1aa40dd858f17a607e2b89c58f0b895c463678d270b5a2282638c43118e15b8e4b99700a5d3242c30e866d2dc61db43f695468d971b2c974570f80de2dcc4d48b490c124a043a4570d89fe358c03d498b9a6e309431381b5019219541bc809516fe262c1a9846eae17478c94f5709a5e228a2b83c0f10cd15c0e3848b492e062dcab82c6fb20115c0e36891b911495c06007823b0a5e1e2ab7fcf7503be1d2ab7ec5d323a15bee40a87891a1e455c66485d708ba06e404a8da712d225cc12384f1041a220a278c5d70c9a13c429756f9921607dc62d43db907e221c44e83db14ee28fc5008ab3123208a43e2877f0b5a1424b7a8aef120226e415e8f7316fa2b74656c439118126e61db87e7137226f449d80e920da32b41b756f584520edc3bf8509123216b477096f3103e5bdc22f96f4adef0edc49f89b90fce01a49b9834b1e395bd697887e7137226f449f893b2502109c25756f384520edc3bf85091dc2429c3c38789118e23242eb81b914ba2a147f59264ade303a42138372addf19ecb76c1bb2dcf063c0fc56dd8c3a19b43b643dbadce128c34596dd14ae287c4f088151a0208dc1ed96ebadd2231a1edc39907b63bdab74cd0f0bae340441a8ce722ae06e417c9115012a2d247ca80e9131627bc2378feb1ab55b7640a83b7118e1e2468796dd22ad5b9e6809157102a231c6878ef90d162edc17c81b90bae00fc41a96dd14ae2aa449f809508b6339c65f896901d227bc12356dd906a0be42eb8fd100b6246411496dcadcb44a43d955fb8d8e39947de893b126e25d448f82a12bf55b8e485861d0cda1c4c84896e1aa8e1db27a6c81f1e995b7e11492eaadbb29743bf87d112c625b427491290afe1ecab6dcc9f2cfa2e8ab6cc63f06e55b5e08c853300915b5640a8adcada74ce44c356d195be2d5456556cf8e321ab2b66c5770f515b2e36886cf197d5b2622a8bd6ad8f2b84b5fcb55159955564f196bf049e5552b62d6c50ab719ac2ad8664ad8b046408d80452bf216549438c7ead87065435956c187422b020b4c1690d595ad649589a92d6937261fb88c9051e3722b5bc1b72d6d5afe10a89e2ad7b107c1a383f6ad772954b5cd0ef0d595ade0d6812ead6b15342a785a50c155ace38488cead6306e454256afa70e4f32b56c7b7081d5aae46588c710165962b54c68111915a9e21a96a585b2) (ReplayFast.packedGroup 6 0x221c06e87952c5e26fc46388011d7e4c0c3f486ad0d52163c2ca957f253f187c465844d118e20844008c292b825c845db929f1ea63adc82c97852f1a5e0c573578595fa482428791aea53f2b549a58c8117560ccc16694d1253d26fe5db97211d7e1b5cae08b7d057a1ad446388cb1852200441089bf2c324a7cbc29058a53f570456d8ad31eba47f494f5781889a11542328af32f022b324dfc6d716fa1b6c3f489bea35f220c8d7877e8177221c05d80dcaf13054ca8449bfa97a4a4c30f4261882a0ecc25640bb8f2a02ec374962f0f2a26fc1305787868e2b5a904c34715b509865db920904c223243c387892ef2001417c8b0b17565e2c52e49bf8dd258bc3ca86b5137e09842878d26ac5f1fa43ca86d711fe462446092931d7e1ab40c9808305ae2de442f88290ee606ecab440bb8dd25c845db864b0d1658bc13089bf241223243c3878903720be42eb97870a1e2eac6409035040a0b345a48feb0175482637486a90b1e165430f87e90d5a054c98182611d7e5c845db8801118a176c410957f24121bec2878bab190240d4166978916915e365db8bab2f17320416697899eea5e12904cadb223e542419994d115d926fe13086e91d7e5c845db86b5137e23243c3878903720be42eb850f175640d4320820524115e1e5398948937f2df419c86b52e421fa434588c50bb620844df86fb1f3e1ad4b908b492f0b5c845db850f175646bc32049bf95b629cc4a4850f175606cc320821911020fe41ff8413263909863748ebf2e421fa43d0883f14ce2bf456a86f90df626fc1a3888304c223142338787125626542784261868e1ab40a98fc52a1209824dfcad50db62df44df88c916aa1134b0c978395825e065e983c518ad26fe15e86fb0df2299cb908bb7113a20fc410892b169226544df8347110613c47f5878b040a24343bf85ad0fcd3afe3f497412e2e10ec19c82ab1d7d58be3f486d711fe579c46093030d5a14e40c9866b2c5e4432bbfc63311055df668b8afeaef73ca44635779816602b453585270a9d41ee3ca8ad5118e232c75b8801089a586456083c5067a1e548c4890b09c613740fa81ef03ee020c83d805905c21854141824d12cd5dde2878bab23e2446c6388223197e24dc4cb8f5f0b06220c1a5891f2eeb148427a57738bb2173c6ea53df812a061c9ef577198e2088c65f8f5f2edf220c73dc35f0c8902ae73d80aaa313186c8c44fe78a1e3f9abb6c6490c8203a4674576b85564bb4ba989faaed33404687915705f2175c52e85210372369c4b1896d07e6332c105824708ca44a43e982c10ef95d9e20f8adcaecb0d9c32457638ee65d860c786acaeb74a4cbad801aaebf1a2433153bf80464efabaec1f30d095d6e4149584aeb3165c27e8d711dad5d5e65a8adaaeab05d43565753845a0aa41735751809e1542ba7c3d103ee1392ba6c59714795d2e56a8bed15cd5d266408b04ae8f163c95e57458d8e285aba1c22320114b9eb3b92e700315d062cb92932c8a0cbab9fc07f28415cf60b586b2aa3b200498a4ebf85ce4bb410c822d175627222a9c16b0d59037606e85530f8a246455b455381ba154c75f80dd0aa62cbc40a951d118d5cee5be833b28095ce68fe97378e862dcc2e59735934a5b62a8ec0dd0aa62cbc4438ab72e6a240421c88c116fa0ceca02951cae6b1ba406e8553165e20544438ab70f3e2bcc6ae8acd2aa62c9cb02855b01e2044cb92ce25153d554e36b88ff0c3a1dcc460876d033219ec356817103f1154e3cf888700f64fbc06e955312022f4c460929316fa1b5c0328552aaa7037455b8af32aa63bd457055538f3e0374443807b27de554cb929039039a1224949965eaaa70374443879f00f64fbcb92955320715c9655b8af3159a51846d845538aa62b82aa9c48b0912597c2ca88272aa61efab8fc1732cee2f9c208872905620062b8ed2bd1c5a163c9c34553ae32154ab85cbd708ba5c2a68dc06f16e626a45a486091a355c6e11b838eae3311e423d965eae07122c244965eadb32d2430481d90e8d5a165f68ae0a857165cb4251c992322a9a4c5d38726ed0f6e05780b10965089e11496d90efd037606e83db0f3e089c4c544f98d6a19043a185a517e64722113c7e900f64fbc2a0883f09f2089ca1556f780324122a15cab114ae287c4f088c71852232c410844d28561b14364970f21360af45538083087a4dda113c4f90fd201ec1134a6992320ef41b58a690efe109c2d68f4aadeb172c3c351c98d6a2df432187450e860af49714227a7de15048e495c1118e2084b908226a3932edcb9095c123914fbe3f4858f0c321b6c2e24227919611346148bb70fd220fc9f7942b0d6a1b14364970f1452089c167877f0c7e5bd448093caadeb3be41b9542b8e8a1d0c940893f1346182428885a90ef54fbe5768bd326ee58228e4c89d0f4220fcb7a5039a6ee39aca1544f98fd21b5c47f861d2e2a23048c487190e2a2f4c81c880110524dec64e88cd0f1213e400d9049089a08fc9f78a1ca07321ec3de830105ba0cfa71ac0e703c9262e06e83db0f3e150441f8e3513c2287c52b8ab913162ac470291f1196235ec61487e52e1d262e81c8aa90c3a462452b8a1f13c2231c400881f10425c94465871313162ab281cca57143e2784463881f10424c2481c88ca9c6b03748e495c11c695bce3bf85091371)) (q (ReplayFast.packedGroup 6 0xdb455d937315ca2bdc6608795160e293c5088a872d4658bc59585ff0d8a33aab51cae5068e293c5088a871666220c31d9406aaa7142431c888329d70d541a98b6aa6b755fc51c80bb270a1fcc21e843b26b62df45c589cf2e8e01ec59e95f115ee5c04595843d08764d6c5be8b8b139e4e143f988ff0c36554c00985c5160e05c42c394eb175555fe51c80bb15ee2cf4b6c8b2b2d465ce435686a92be25414b8087950fd24c0c949858f160e0c64460850f00e6217433587bd2afe44349c782b4ae7302ec59e86b516fa0af42ff51af997e2dcc49f89a503b25cca2ffcb2b15ca2bdc5278a11150e57c4a828415068e3ef477a8cc11f2a1e548e68b6304462c1c8d785ff2ed95a8e51c96d901762cac57b8b3d1d8e5a8caf89701966620d45278a11150e339cac186c9197e24dcb788795160e143c5d582231ebe191407086a916d615dcbba56f1949e284455d93610452142431f906d06de0d2c48f55839666339c41a8a4f14222a1c41f9582adb323fc43356a381762ccc57b8b3d149e2844543883f0d6a2df436b82bd1656339caf895839f7a501c583879515764d8411494130a12481cb788cbf16e63c744c78b6b134a5b6437b9700a40f205c3c385d72e713b1e3f497632e822df4ac19750947302ec76392071471560e35281732b06273a903cb3f0826338459992072e7e1f1417288ab2cba5a8ab9fcb3f0826338459993031716273c8ee975aa40f481c59f4ec79d8e28e605d8b3f15ee2b9496487e50fc63b1420c8ce117da293c5088a8723c61b1c65f8b2b14722c1c287977117555b860058353040e0fdc1fe845302bd28e64cb8af7149e28443458795157628e456896e1162a3f546128bb506aa0d4c2c18b6b0a1214ac27a4ec781765d7cbb180bb2e7e2cfc76288a3031a2bdc215973f167e0f8c5088a870d161b3c65f8947132e5e145998abb28263b1abc2cb3f1d8a5da63ca8c81160d3b1e59f86cf16663b1476385090c72220c3be8209053a1eac3d888170afd5d8e5c59303139e0acc716840f038a05ac736975aaebf2bdc35a8c8f167d5d46155840eacdb1b64aa38e6d2cda0aac4138829278e05c4207573f967e5c5676288a0acdb0aacba08f9d25da273a8c4c6d7270a22ec30d807b279217143538411061a0c0443d46858d0a46227c8c1cd1f21527e46085530005219e36b88c110ce527c00155efa66205aca7cc30b0815527e36b9762a8eb08a41db90d6a83f1fa4949941f11821ac47e795712b5e1104ab4541f8fd2163c9e552878fea10fc4605189a3121fa404188c103261ab2342c7f5118210ec03e86ad221a0b5c981971525261ef429c885f105219ac3b9876d2ad207b43425035906a40d283dc5f5214540d61a380e70772220c6738f9513de33a24dfc01d223d03769c3847909c102ee05d89bf165e03747e2c6e91a2d037606e8795110e02ec4df8fc5165e40d45708815194a455c5aa8af3089a5e04566807f078a1ab48868390a06b03743ca8887017626fc7e28b2f206a345c7e28b2f2c0a1ab4354831922ae113483d9461120210e419e95bca0f74dbcbaf5035910e2e2c4df80bb01ba23fc2a980030d5a23042028403087210ecb4189fb28ea527a7e2cb2f16061b6c5be86d722ae113481a978115c23f1435187250e522e5cb2f5035a88e53e27e2c6db270a2df419c86d7089a3f14a3089012b7a59aa7e2d36f2256102434486a5054e198a4dfc0bb110e03744df8795107e1ba4bbe889d1a2e2edcb908a77285a2eac6408713059a57ba675c34704463f9c6758882937f03743ca8259283e26fc34588152e4240d468b49bfa83e02ec4df80dd0f2a221c9438add04b2143c5d58c810f8a0b347e28eb728b6232c4688ac9089a240419e83c509c63a8435688c1037645d27e2c7c515ba280453b889d107e1a2c7e2907b16453f165008a3f14ee23fc1a38fc5235e23142338a5d0f0d507e05d89bf01ba1e5457f881515aa34048ab8b55046e1134b0c8c7d158126fe44380dd0f2a02ec94389bf2efa345c44e883f14ee28fc500850f17563204a1687c5059a1aa418c941f2bdf2c8c7ae87e71fce26f4364893aa83f23fc4608663082619c4b3649bf910e03743ca80bb250e1e5412c883f0d1626fca0f97212bde205481ad7690a1e40d2af7cbb7113a29dc5918bab19020b3483dd07b0d921b147a5541f84b21e544df868b11fe154c00186ad118205c42098439270a100c30d87730eda07440fc81390ce24bbca6d9637102a5de4b909768937f27c45178aff102a507c35485770f521f4c4df541f94ce28bc47f85530006230421c96fb15cd4a1e12c868b0d6a2df436b82bd250d4a7e8948ccaa50f2edcb90907b2b82345c57f8b231eba3f9a83dcbb72e4226fcb908bb70a1e40d4320888120f62054bb4507b8a1e19245918fe701ce46bc2ffc5ff1d7f24bcba849bf94ce2bfc57e91571a1e340437a86f90df6339c17c892b127e32fc4ca852f09e21424adc40bb8176221c06e89bf0f2a5cfc75f88c71002507c3f49287118e208440095c11852232cb908bb7253e187c0d28b492f0a5e34b0c833d29a13afeb9f8ebf0fd223fc8c487130e2a1c644608bd3119657bc75d907b089a09344f9507ba0f6381c56b978b9ea62ba2b9fc8c71196200422690391cd65cfabc1d38511813afe5be86a1118e200451e49bf8176) (q (ReplayFast.packedGroup 6 0xf2c405938b9c162b4c6248abc855f053c0a890f501d60344157953ca6eb01fcaf7937721ea2d1424f534196b601ecb4495e71aca163c04195e906560b9c14782ab054a4d2c9c589d684d701cc3cd888713a659b43cc867b00aa0864516826b04f64dd403e823319a24d029e2c3b3082a54929a0c1f302a2064403e87bd0f824d042f5883b267a1c4c9e28c1525a54dd610c8b5b16d23594944935f0b1e200441d80832c9e529415e822d071e027ca6d8ddf017a2f1c8478e0b144e2af43be93750efe14244c4891eacdb22743458a7b14862bc41d9970d2cda5bec03f81792e021f143be877b04565c2456f8455082a32947f68bd913a95c260f9807d02f2281453d873b0d1605ac9d081a30e260364587851120f63472b80d68925123724af48adf2d0e593ca7856fb95e22d6c6b28dc90b1e2b7c04182ab06560b9ab36c219145a09dc660877d15be1f149768b69004a4cc4ba9974701054bee53d8a0514862bc456f83b308aa0d1c86b888304463fac97d826093a759ec03988870dae2df43f882bd0dba1e643cd80552d465bc4405832b262a0a0c1cc83cb1bbe2f1c8478e0b144e2b6c5698abd0f12116c4c4934f048a59b2195c7f113a60cac9af87c10bd620ea9c5c415068e4e2ab78caf12da3372456f56a396fa1fc436d95572071372622a8415068e3722b3dc073110e1b5c5be87f1057a1b743cd8a2d04d609ec170935f0f8220042f586a51076103c17494a5071e536c6ef8bc72da2382c8478a2715b62b4c55e845b13124d3cb36cc092e0958beb3d92beac27161c2c5853eabf7185cb8955838d0229ec5218af1165a5bec463556fadf6345aa4fd6692d51519e32c852b169a0e0aa04c6b51b01464e1ad91929b1b36343b75095812a423484a540591064d861af877ea6b7444c59252c78cc614cc1e291eb9d423584a7451898b3e4dda83dc06f206b26bc369502b9192220c17c820d258d3efe51682829f0f0b84b274f33966e2bd48638ae29d8f1db46c6c5570cc533ae5478a91218e2a72433ca8f15222fb455045ff97d2294210ec6d50c2e1db205dcb0f22262c4a039c0bb00e61ba410e88670f2a17fc19e89012a1e1c4c3928729278e26e45728b2b160e293c5088a8719021f144ee859f19ce187c599882929a127765d5822b19d526e621c84792b7a102a2ffc0bb15ee219c3ca8b0704b201cc3748a4f14222a1c28785ff16562eac64091fd1eba0b3465f89371262088c7af864501c2039c8f54867843a227405d8b3d149e2844543883f1576219c4808f3290cf02ec59e8073043a1e7c433950501762bdc59e8073043a1e7c4338b2b15760ef437491fd2e1a22745278a11150e20fc9b08229123216b42848d8d0f4227744dc844d2e11363659e8abb12324d842d683bd14222a1c5999583106a5bc449b49dda7de40e2433cabb0dd223fc38987150e32187458a93c7076e219c48c8af70f8a0cd4a5093c91faa32746c6902a90cf1c5438c93c711fe1b5c48c8ef50f8a2b948c488c0843b02ec59f821d0f2a2c1c4338b2b0d8e143c5d597651149219e05d821d0f2a2c1c03985ff8dd21c4c4ee421d81762cfc039879f15763b1c57285ff10ce2cac57286c7043a2292433c7130e2a1c6430e93c710ce2c545278a11150e1a2c7ea888320aa47c43bd83552aa6142445484231f0d3b1e05d8abb167e3b1c59583e301762cf436383b726b53b1e2ff80bb0f3e2cfc03987150e3218749e388671473246455d4867866a1f147628829294117fe3cf854101762aec59f8073107e2bdc82a85ff16561ba45088a8723e21b1c8fe874316e6269430485cf2de917fe57b8b3f0e262c548f88abb167a0ef45278a11150e4d84647863f188d01ce05d8b3d149e284454385ff147224044338b2b1f7e1e5419e8b070a1e3b1c572907b0d521ab4a0f8319166640d455183d121da1104886866b00e543b648088c109ca07c4001507b867a240435a8b7d117a22e46e59409154652f41e88c5709ca4f240f593c7173e17ac634956e9d8f240421c8ec71666527c5278a11150e1ad45be82bd280d3efe05d8b3d147217fc480889d149e2844543883f15763cce11483b712321dfc3e285110a1240ac83d8ae51e663efc4dc829b2c2541ee21c8477118210245be82d3280940ae55d82291cba2b42433c0bb147217fc4808b3d149e284454386d710ce1a1421c8bd316662b9430d877303ee40d45514a39817628e45728b3f2056519c05d8a3915ca2cfc2ff8b3d0d1657ec3ca8b070a1e58bc8768b1520f63a2ab17cae5068e107c8e68aa2abf7242c5278a11150e1e7c55d96630c3a07dc3b68aa30cda2c547ea888323e241541a995532ade347428480e52aff33c465f555391060d4c1aa91f10da232fc4cb955316d63af47ee5467817628e457290ef167d087659590b723e228445438421197e263c4508a4f0f3e2aec2a0821d0efe1424678823b06a6429c3c588830bb2189c2974cf19ebe33c45b54a39817617fc51c946717165d8c9819387139e1facba35467967e3b14bb4946694731ad405d8b3f196e1ad405d83e3167e17fc59e8a3916565c3464f8b3326b653dc23b93cd1c5a06540b997592cc94d6e64f91f1149e2844543911b1fce2c1c3ca8abb26c208a42848ee12bf528e635a8b3f2cda5c522ffc0bb147255fc9ad8ae508262cf4af8834721fa) (ReplayFast.packedGroup 6 0x7c4a5795a9145a4e3c14181a502ca0c5c356885110961ba42fe87dd119a0be484a55a9842e1ef413b883b0626136aa57c23305060cc4263883b207256a2512c80b07a2128c09182bd066e5d4c1418a2d0f7a289441d852d295e1bd47d982e91eea587446654a9961652a4313844d1e0e40e456d4a1787a2128c09186b516fa0af43f883372ea60a0c5168b69144a52bc50b4a25944a4bb456b8b5529522b0c226810b072952be37a8fb31a3a1d140c18c18942f285c58592ed25f7189caed50cd888601cc3cd879900aa43343e29374a2fb2f9c31186b10d5a111c8be50cda19a110c039879b0f32221c0a4826b259b015403d8d651cae370c2b64d539aa6044c26492eea19b110c039879b0f32221c0a4826b07a2015436d8b7d0fe20cdc6109341046e395c31182830bca28b43df4e2f98464d0428e86230bc6198a69dc1730141110e039879b0f32221c0a4826b088634ec33a94532b1d34ee039879b0f32221c0a48443165a09ac2518a43140a29ec68b86e928a65ba47a388b587422b2a221c44317a601c436d858f00f6171427cc60d1c2d110e135844309f219d4a2988c689f3110c1358b2507a2015427c87ef16b607c40a8814f032203c4b8687871f661474587856d17ce188a27cc07b09f2359472b8d3a89f31b6c5be83370f121e1c11b851d050615b45168e570c4617943df444384d62c945218a0514f61504400881f1042110c2b385630cea514c587948509f23c147d98f0715be22d43e28b5b0efa1dec0bc822b16c62dcc07e8b48916b5c4cb4487bd251228b49bb964f2d0e11eca7844439042207c400826b164a290c5028a7b07a201542a08443116a1f145ad817903e2054406c877d04563f1c3bd86fb0a225c3a45ac07b2d1235943de92891cae163c516856d0a3a4b343c5959d046e4e3c141802506620062221ca4314f6150435a8b7d0fe23e7403d844301e23ecc587942b021a0092221c14d029e03640e886490e8a1d2c28886fb1c5d09ae1e880550dae240c0fb867b18ba598c86687150e324b4ca0690f4829301cc3cc826b0292110c45a86751a1b511cac748b5888605241358b2f1a2e455c37496051e8e5182221c07302922cd41358b2f15e61a043cc879b00aa221c36b867b194a345c8ab8ae10dd21134a3092751c4210249c28617043a22d403d85c52c2615b20a4c149110e22ec0398443122605243cd82590f32150413595830d02221c6868aed15de1f1c97d86751a162ba2686c25900aa1a042a095830f1208dc01f908f194a3434ab7868100aa2c8c56e94af0cea2c3437a8fb3119a03c422692ef2cd152be9c28c230a3a01ec3408833268217d472b860d10a252bc96c86b10d5213f418b84052d1a53ca686c6db2e724e143e38adc888701cc3cc867b02921e6c12c854104d6560c3408055110e5c043e38aef2682329430b938515b90526039879b0f32221c13581491226110c3e282590a82560c97d86752c6e2bb45778d0d15d158de039879b04b21e642a0826b2b06221c0a4891308861f14340805510960c5c3be8219184208dc14183cb07325c84b7d805d00d259b421381872ade58dab9cc6b516fa0af4b368a2b14c627b457789432e724dd2b36c54126ea1e24424877d0cea00fc059802d2cd9110e46086b50db62df415e8442ae7f03a47c997159102190a221c2590a82560c02a97151456298c4f68aef0f8e250c22197398ef619d48aa8ae8ae2b1a042a08789007e2edc84784430cea59b6ab78b23161a1bd4880914923fa233422e908c88874dd49a087c70bea188c2f18b231eca4404586414982921f1403987990f3609642a0826b2e02560a0a4c8870dae2304039879b04b21e642a0826b2b0619ec44386d700aa308c9a0851d0ed61d6435686631c8205440a483cb024109ae44380730f3209ac59a8af30886382c5bd94d89c17202c70554d980f64e1436d858f2e8e5c4c96c855709fa27ea221c07304d62cd44058af3110e110c48989d316b61b741578e0a93a701cc59a880b15e6221c46096a31c15110e0398b351016221c36b844316b61fc44e98e0b994a2b824e9c16b27421c5438c965f0562103a221c8870dae01cc3cc807b2bf65a24af395e92cbe593c6e48ae084d7221c13588bb00e65364b8a826b13a61e643cd8055110e4a246b28e570b1e4e1470590852cda110c0cc8193033a004c73b8e3d039619d439b566d85c20b741414e0b901601541e593411c1619d45698adb157a2b5c37a934ea9b309ac44388bb00e61e6433d971504d6274c3cd8055110e01ecafd93851016536422181f3033a05440a483cb01e2382c569966d1579536640582dd05c22edc8478c21184608dc28e828329b20f2c7058ad315ae2af480d852b08b62e446e8571584d6274c443807311765c266b28e750b1e4e12b68caf12bf64e14b68426b93a6221c039826b122623043e28b5b02f20abc73a96fb80e61e642a0879b04b2202c3be802d0ef6423c42588492e42308461182c505da169448685cb09d232fc5b98945131e2dac49f8979048e14bc07e83232cdb116c6e852fb80e65bec3cc4e7595e24bec20a8ade855f05ac73a933084d7274c44380730f321e6cb36826b055e1f14b80c0730f3219ecb7dc79b00aa4dd640588490bea4d06405970d1a750abe9a081f300fe19ec02a807b2d12579caf49375055e))))) (q (q (q (ReplayFast.packedGroup 6 0x2124611822b0b4a13e26c6c73b113a1a2c53d8a05148633ae3be877b045614445b1806f206a3ef227cc5cb2189110e35a8b7d0fe21a1a0c8c149110e01cc3cd82590f32064467585410886284c3408a1718425c843408bb715362c8c1dc84f901ce27bc340908f17a25aa48d9873d0df60be4aea90029427150450944438d0215045098d8d0826110c21c8a171536551456e444394261a045db908f2e42308c61084430772494483492f90a122f447ef96a89b1b2304481854114261a0450b8a9b1846308428e8d8d161a406c313930b147e29dc340949f06ea40aa6c6c7131cf1284e34095830946284a675c073032205243cc85410f361ad4343c68104b21a1c2518a1309f32edc84797211846308427c8a9b0f8e336c5d28d1722ae3ef4486850905e64872509ca7b140a290c54e8b2d07725baa343c6812b062edc84797211846110c27cc3b901ce32544f78feb17a226442784443952255bc54d432b80f63634195419180f601cc3cc819109f201cc3cc879b04b2221c0a4807b0322110c3438bd311825a2494489030c4614fc341856d04ea2edc3ac8ff11016308c610908f2952284c78393950c9a231a509ca8f15ae51ec73a80e70dea3ecc71f89ef119a03d417c8b7e8eb34a245e9937708f638ba343c68709f3163c27c97128d0f1d6448988c108265c249c2880b19d6551456d8ad70dea1a1a3acd7210eb2104c9c28ceb2da2202c610908f2a8a2b4c56b947b294e452480d834520551d66b908bb72d124a24af4853f0eaa33acb78880b1846423c1dc88c70eb23c1c6e4864d15d11d662eb8ad315ae4d2c8a48c99197a194c07382e9127e16ac66c8a128eab5a24af4928911824ddcb27955700365a5cb8b80430eaa1d642b644438322052444380730f321e6c221934126eb163c6b2534180f63634a15959d17a64a247178ff110164b366088cf3a5121ab42ad8e2314aa43d4a528cf29fe329ec5028a43153a2c9456f83b901ce0d1c44190d706da18ac31682230456107448f8b63126e1b143244e2f97a623049bb964f0986261caab801b2d2e010ca574d8d920657ec33688c1270a37fa221c0730f3201eca15888703220524195891311825c246b2880b0b1e56749c28c1108851a1e5478e7501ce56d2221c6ad0ab603548ba432b80f650acafd87130cda57a435696e71b1906460a4888700e61e6c35a86db16fa1b5c15e8191176e5c842218bd3066e0cac4058c23211e157c46385d70d0e2c2c54a8ad70df6039c1dc90e31f2a3f1a343cc990dea2a622afc2ab16d2157a221c6d70db61ad4b518ceb193252a45748ff115ad06464438b7d057a1b5c36d86b500f6052403987990f36192ca15819117a60cdc22185690656202c2af88c7184208dc405908f18465c845db85d70d0e08641118283078a202c71790e316aa5c145634e2f95b62af412297048d0f308c2eb880b211e3084b908bb70a821dfc274852f132226547de891b048223240dc892a8abf0cdcba982ab1a1a0b9c4e3821907721a1a195cfbd0655110e039855f110e1b6c0c88bd300e61e6c5be83372ea61e6403d942b0dae1ad40a48b9b017a0cac2218e2e9ceb0ee45474d0d85564bb2195ca7b14862a741dc80e7192a220486b864904322d8c1738cc305562b7a0c8c887029201cc3cc967b2d4639d440581910ad2308411b8c1100e6221cb51879900f650ac36e8b7d0f365b1419595de832301cc0c8855f8e4a1a8470b419180e61e640c884438abe198a0c8c0730f32221cb518e750dae1b6c7174149910e01cc3cc879b02920f441358443166a202c0c88b2f2b1e1ba4b0286751a1a3d1c566915716aa113457084392c5e45f65be88b3066e1372686cd0d00e6110c59a819122032cbc866c80b142d34360398443166a0644597879b0f32221c0a4826b07a21b6c5be8bd3066e34343e380550cea1df468b82190dd20b9c1418f47144b0c2410a82568323110c0398a7f148e1e6c3cc8887029209ac5938191162228943e287ef16b605e43138f0715c205acb578acd0ef642563be8b6301fe3eca512cb1100e61e6c3cc888704d6015403d8a250ace189c7838ae108723884b898cf926ee1654b8c4e2188722df419b96892ed528965889447144a189c32a851d0ada395c67c8e1d9e0e2b8267cd2d9257a5a244fd4a259622511c59386b50c4e195428e856d0bea44020c8c0730f361e64443814904d60f4402a8675032201cc3cd8799110e0524135844300f6289433a92cd16692896a158675166a202c1e880550db62df45e983372ea65dac4fd8ae1021a05340a78e4103d62f9c00c8a592d7d285e95f8d210aee33e24e8c2191c420b9a0c8c7ef16b61b740f88151029e06448be40d388722f4c220858f0d62034c886814c8887285c221880b00e61e6c3cc8887029209ac1e88055144a2edc8478c21184608dc70e87c716462c3437a8fb3203614ac46680f1172211344e88ac8944b09ac02a8675144a202c251825926ea1f745db908f1842308c9a0851d0bea198c42886e905da0c8c3a18f7512f1289659187c726e9285e22180730f361e64443814904d60f4402a90cd0ace158c33a8c21046e38743e28a1717a61b6cb894a179016308411b8bb7142e289270ec80b1c3a1df2512d7132d124a244608c21046e308cb90880b211e2edc1e884a304b252a4512808302f2) (ReplayFast.packedGroup 6 0x524595807316722cf45278a11150e221c3cc85410f3609640698aa301ce0ee44f784430eaa2b94a9383471986106c6af8fef043224bcb4492891aca014c2c7812d0abe33cc05e80f5139e2c54ace95f88abf1f6c4a28cbe88872a8c1dc80e713de293c5088a870d6a1b6c5be8c950c922f4c15e855f1ebe14445728cc3197d034e03d832b0292018c59e888700e61e643cd84430eaa034c6c688c081a7110c06994f725123a6c9e394a5248d034e5728347149e28445438f9526e6034c3be877b04461444284957e81a72b941a393731f2a110c03d8b39149e284454387db197e251406c80d3135d159e2b38150935f3f5458a8b3901c20d1c9b98a8714223e5465f89970f42293c34589d1135e18fc1118a179fba2daa069c3d100aa50ac33a80d302a205340f884d9021a44344e786b12ea648aa4a2c9ef06de3d7c3bc864488870f4403d8b390db62df45e982bd066e5d4c4a28ae50886139426e81eb294a5a249e384a1139e16540858a3d2a3a0e4a221cb2b0d6a3ef4091807b0946293c5088a8713a253dc50b86410c86142406c80e908862c545da8c191e0a33cc5b98cbf0dee2dec5b58b49048309043c44c19983234da5bdc80f108241945a44443a856110c4e74a1780aa3f5433a8d5293a33ef45278a11150e3e5467987db135e088c3bc976c935f0d1c86b4945855634345b489ce8657018c0a48b2b00e62ce459e88870f321e6c57b891306562ccc3e388032be2336c3be8789109213fc10c8223045608dc2fa85fd109635dc18b831b0a3a293c5088a870a820964804919d15460154141856d079619d4568922516290cae57b8a4f150e57c4b86832b0f8a2d6c157877d0ef605e457284152a4e13e60708b6286572cac5278a11150e150412c832b233a2a8a195c05516721e845278a11150e1a2c19588c1082635942bb8e570b1e4e145729527068e3e5466080e126e62d8c67982230fb65db465f863b132e2dac7ee84f5162a147433a856c86572ce45278a11150e1ad45be96a31f7a0af45728f9519822d8c679822304d71f6cbb6414980c601cc59c8b3d149e28445438887113a1e643cd868b0e7605241358903154613e458a83b91faa039c64c8e3f13de0cac59987c7100635dc5b78ceb10960634176906916fd0cae39d889d0d160cac3e28b5b02f233aa0a4c06300e62ce43cc879b04b2052459988030f8e2bdc39d8a4f150e15043be8cdb0f12212411185110a12212c6bb831b0b96181c4d18945131e24fc12392250a5d05260318073167a293c54388870f32052445fc7c516b605e40c8ccf30696492a0a4caf72be20524551819101ce2b9420a952682932ce457b95f10e76293c5088a87113a1a2c091814915ca0d1c20a8cc11f2a4dcca9380e119e62d8c3ed8b7300de25744d786d31a4e2c5493a8ad1195e48e43acc1a903c91d56b4487591ac90cae48186d700f657ec9e541918dae01ecafd832b270a1d54b4492890a7d052636b807b2bf64e143aa93772d124a24af4964f093e49d429f406380e61e6c4438063166a052454f819113a2285c8808b2f0f8e202c5bd8af316fa0b6416f88b3117e2324226917d2b7a0f1420696c69b53474467cc99912f913e636b866d09f1285e03188870dae01cc0c89101166927460398063166a064459788870f36285c86686db16fa2f4c19b8b2f0f8e1df4597880b13a1285e031807302922cd40c88b2f0f8e202c54f8af3142e2dee53f8a470d6a274e1d8877b0efa32547de8b630d0f22047c9419180c601cc0a48a9f110e06445ad87f10dba1a1c03881790f8a29fc52389d315c23c1c3168cf293a705ac9d093cd0dd22b344e9914b1621274e5f386b12e324682343cb3515e6382c157cb5b0dba2dea0c8c68700f6018c03988870f360abc4e98ae10322284a679c77d16c61dea4e9ccf90b2e274a0c8c07300c62cd4157868700f606444058149110e1e643cd942b19e601fc220959d259933ce443807319e636369ba8bd299e701cc3cc807b28561e6c6b292890b1e567404181fb19e6597c19b968b2bfa09ec26d49d399f21d662c787588d0f06440398063166a221c3cc891315e6274ca6c8e0a855f0524031807b00e62cd440588870f321e6c36d8b7d0dba03bc1578bd3066e3884ba98ae116aa2b343438a13984e2c42343d42b13f6110e08c855b0d46035a157c07300c62cd44438af32d46382a0c8c06300e62cd40a488870f3206445ad87f108862c445ad81790f8a1b5c39d8a9f14fe282444e868b0c4e1a1c5798441055e3872343c77b0a220ec40738c99140e41ea221c7130cda5c5c63d8e0b15e5064644386d700c601cc0a4879900f657ec1958b110c4e5a2494495e92cbe529481c8e1c80c701cc3cd87990a8205240c887c504b2110c509868104b2363403186c90d0d13e63898ec680c713e4034805d00c601ac3be877b10962124b908c231842088c17685cb0c0e13a44d189a9128a263c5b5893f12fe091c297834b06460e9c22c8da8888701cc3cd87990a82221c0c887c504b22d6c0bc84431b1b202c27c8bb70efa1dec847884b10923fdcb908c231842088c11582ed0bfa01bc49d84e9132a25a42979095048d110e6c680730f321e6c4438149032215042218b5b1fe22dee5bd82ae9b1b01cc3cc888703221f145ad81790a821cec6c684f990162edc3be877b211e)) (q (ReplayFast.packedGroup 6 0x3dae5988aef10c2323a47ec78b06f6220a430d5731661215664f82d1960a143ca94423180f6018c11882d110c21c5c36b885490c3018c03d88fd0a821e5443086e90e4e20fc7b58ef92b8227a45138add15a62b6c56b947b23922a9ca6991fd19ce2ed43e99413188e18fc8d74f6b868e3094710c34728ea2ab2430c06304620b4403d88d910c23daa517cd8d0ab65a5493e882d2aa123f6031823105a201ec345879f1c5e3e74374872b0e5a50b48018e2111b640ac7ae88fd145d3d766138af891fb3d7447e8d37176e3ee401e844d1182104c1a383f707f2220c14d80cd03023f92517d02b2b8240d44f88a2f15ce2be46939155198140d681595c11eba34dc01e8bb7106a501a7aed5c1161627d45198f5d13b940ae56b8ad528f63282710cb7d0fea3882801c801105a3fc600d8019003a4eec7f7c00513913e7603182310f3e0b4403d885516fa0ce47b5c85516fa1fd4b4a88d924fa20b436e86db16fa3e740e284950d66536c6ef859b1106008c15d88bd05ce08647b54f9daad2007468a4855ad2a236493e8855105a23046fc86a926723b1eaf2859a9c5f1c9c6c6969524fa20b43aa875685a308c403d806305a21c5c71787951f3a1ad453291df2d2a3b1a7cec61d0e2e598ca34867b2ec20802717c06304620b4471787171f3a2c145898d1f00093e7603182d10e2e01ec53286b50d5a018c03d823105a238bc53286b50e2e5a5446c927d10be20b40e294690ee60064bae81749c5f1c5c5f18d8d0eaa5574b4a882d0cda1d5a168c07b0462018c6a98a0d14962a0c57a8ae316522cc47ce89d11c5e189c3ca8883176a477c55c835328260b44b4a9009034a39147efc82d1fbb124c46d4f9d8e4e363493e9695105a1d547224ec791b249f44168e8d892a391271fc347076610547cd888324a2434a3aac727039207143aa86b2846301ec03188e711e608c437487271aa62744ae08a0d14962bd45718b291662189cb9491fd1c5e220c32a879506a60d542958ab9123e0b4449b4e2f8c4e2ed46738a831496283458297491aea149c002850f0fa61bdc3c582fb2b722dd26a9ca652c0e55cc3e792c923522bb2195d6b7009a0c92118c06311ce01ec19586ad02a6354c57a8ae3046254226a9c6ad02a649f42268c2b15ba2e8456947558ab658d2195c6b514ca28345258a8315ea2b8c5988ef5106a2ae43ca94070ea908c6226927c80f7018c412807b10ca1fa41188a7906552de60fa87728657018c5bd87c511b21cac94b832b1c8914361e884e286573a7c9a5423180f61fb4031832b04621c5cb2e423180c601ec432832b1cda05ac91788250fd21f1446c872b0e5a08c4a1d801d13ae391400d9745206d08c6396872b0d6a3a4c350840b174e123ca998230888b123c774809e86570cac03d8e6d02f2018c41288651b1a1fa43e28b5911b21ba439687170a1a1e548e48e9f088a477a286d5c10d0a28345258af515c62c146ba8b130efa1dec1d9834726e618c431982230a1a2d92342ce9f16a22b4a195c063104a01ec43287e90f8a1ad4b4a88d90e5a0cac3ca96271aa611168728e448657589cba442b5856a05d203dc063104a01ec3ca844511ea0cf443d868506562f94395861e8d0b01fc04096328657209447a832a888b111403d879500c6209446a8b790d0a5a5446c88db0e5a5d6c71088c10f7a0b5c9a24e2196fa1b6c19c861f10f51a1603187170dae1a125bcc063104a23546c6844500f61e545bc89d11c422f943748d4a97cb209446c4b7980c6209446a832a8a2b165c28a48d580c6239c443444580f61e5403188870062239c412848f09225d6c705432b8e2e2362118c0191432323c510407b80c61e7c03d8231104a23d45bd975b06564efc92f969511b611342428e2e8657209447a8b7b2eb64244309925f11b61134242801d1c5d08c653c806280f7018c412823100f6221c5be80310f7a4ce4bad934480f708c43cf807b00c60cac47393ef16fa5e0a195c23100c62094222963302d60cac3958b7900c62f94195943b0e5a1cac77c882511aa104c3de82b1003a41245058d5097cb5d6c248965091ab018c479832b0e561cb4a1d88d508120ac400e8e4513ae5d14647444580c62094aa38e93088a5a545bcd04711b51116031844500fe58ca222c063010605ac19588d526ed0cae031927d17ca411a118c063104a01f471f823111ce5a5446c88db0e5a0cac35088c105ae2de2195d51f13ae00649a58ef5258108c6031832b1c7e20947ce8231088a3a34b4a88d911b61cb4a3f801d1d57006445f4e8d80c60cac8978e3f088a20947ce823127460a94746872b0e5a55ec7224e8da60649f445f93271d1938fe0318825265938be00c8eaa9b93006400e8dc89c432c14b50974a9c1712446c688d92d2a1ba4a9980191b934eec6a589c89b1b1c9c46c4d539142477a5bdc4870e5a237a4e8cb13135f51045748bed15ad251631390d10d8e581c5399552917f28644dd8a212e8a2fb23aad74b160912c6086804486572094258414996d64ee2069c4130872549a039c34715c9018e03980630f3609640a48b2b0656128c0698b391666200c3e38a4f14222a1c4a1812d2956212c5b78509058a0c8c102897712f22dac7ba8fbc81a7018c5278a87110e22fc069444380aa0f4433a8196825b203c3c482ed1095034e03d80630656) (q (ReplayFast.packedGroup 6 0x964345891509460644a5984c3166e2b8c5988803025a510c67387a90f56212442585c923a20a5c67cccf90645130e03d81910842130c40094b311421ad4b15962f10c1064603d891508421e643cd8063240e200441888d31b9a2cdc5068a4b15062b8c5948e450f123e240d28787046e31f45678191069a262412292c11626189c296852b16922e440aa927d8fba1df4162884a832308dc28e8c7d299e1ad45718a8314964d5c3358c7d0b1e044456786e715420d340bc83ad0322039c8c54dcd80f61e642108063240e20c44698801122a1e6c93e930325124a5c9608dcd205e58aa960c6ad0386156a94bd6070ad14a2600c801b22b65d144504dcd91421f643c48dcd2495456e00c801b22b549f635a8cb52471481e03d89150842018c903807b0842130a925d48519ba2b2a91ccadf23c22b6a261c79b00c6130c4714d158ab6556c88685331a2948ae116821704e25d4a90ec1c511c5481e88088e2a3ef330c8465101890a121c7224b87866e136a4a2c1bd072115a688e88a0898724542428487098e130c00e801912ce006c02180252922300a210c07b0f3609643cc868b0b8e4404a5984210ad225144008b87166e2cc4a67944316de2e940969729257e0dd48e8820b048e47a64b589a0970f01ec880842100c623dc8d0494580c601ec3cc84210c2223dc88094b3128a2cdc5988803257e35dc2bb8b86a34352cc4a2c9450d5215dc8c6c8a31be61ea44018adf25922bc24a2c6b514c915a629a8e78884301ec88094b30f36018c3458569298e00bc8c691a1299e22844519607288210844a251a191c617ac3598b57032a55628c6d4b311a64ec464d94cf114258ac8bec8032db545b69838ace8ad301ec48a91012966029c05287990f36018c2ad853526ae198c2f586750ad2238c26393b109864d7452a801f0d5a095c35a82831142086459b89431661440603d8063105e16548808a510b861aa2880c59500c620bc3dd50d399322c4a6e4c01b1b91433624896770139063e0dd818f2ad143163639626a0cb06dc2554d1f837e125a328c49509261942432c5b50d650eae8fb8aad07562b0a328d69511b24eec00c801b003a20047f7407b80c601ec68f88650ca2340c81ac48f27c140ae351912a8ca3239c46e848f09221942432c07b00c6347c4328d0320562cbc2478b3b14fe1a2c3d8502bac8a39b40b5922e90cb018c93e807b00c6347c24784912cbe2194b4a4fe58b2a3884b618b5890cb018c03d8d1f091e1244b2f8b3b10ca23cc593929323522cba68fc07b00c6347c7f2927d27c2340a7f2c07b1fca347a801c7e929493f9603188e710aa2b345178f0196223b1e3138cdd15c136fe4738be49a3f01ec0318dbf11ea347c0318dbf11ea01ec717c487090a1942710ce6d252536fe03d8b3b15c2018c5798dbf0e2e23cc93e8419089a2154566834d068536fe03d8b2715c22cec85d8af29a3f49f46818cc5905a236a42ac49509261946b4a965e8463124cb2f407b80c608c4328871710aa01ec23e927c90ab1c5c47a96d90dae2f4c8e0927d0c364e3203dc063046223d4328871718be28bc03d8c9b10aa1e5447a871718be28bc6628ae316262b3c7f28ab8998b1c5c64f86b50d5215dc68f8ba290ab1c5c47a88550d6a3a2c42f861b0c2a2dec46f86a9090a3b1a64dcb0d15ba27769838ac88ca3018c11888f513ba11f432884392d26331446d46518462018c4ee847d11ea28bc03d868b1c4236fc64d927d0dd21cac39695c10f6228345258b29157239143138d371e26504c4168bb524be2b3c1d581010ca20d3c8044c9b9b7e11f447a879510aa326cb504e2191ea20fc53b8a01161a2cc459188612c2a38bc8f886270c86143c3ca8bb51566415471086e90e8a4b8c3a14e2198be237c7ce8ac893bb018c11888f5145e01ec815889d2d2a40d44ee87951c423c0439690032093309c9a55003890a4f82780cda111c249f477b848726964a2c00c8f01209138867108ad693bb23d4b4a8a2f1c162774832872d2006497c84acddf1849419647a927d11b2121c80149dd961627d45198ad715f2339c4ee5035907e29dc51f8a01161a2c8c7178add0c4e1e547828ab3123208a47b996f2a057018c11888f5145e01ec345902b1b7e40d4823cc2715c540d66df87cf25d6327c670924105962512815ca77147e28045868b3116462184b0a8add23e2189c4508509216e220c3f283532afd3f961d58f009f3b20046ae4f6b905a4a5a705d77914cd36fe58591a9162523561a7835111a929a624693a526d123560808b7e8463018c46a8a2f046201ec6df8e0b0a821e5441f87170dd229a477c872d0e563dac35a8de72a36006c00e90490452282c8c6916c9ed757047b58bef2b825c8467386271a3a349c8208509222e20d45b34f6b961627d45198ae9155a339c8fe94131e26481c8d74a699df2570451f8a0115de2c8c5598b0d1ed608a48fe8627113a29a43bf8ee1176a3c141a58509188e4dac31f97349c17018c46a8dbf0e5a1cac51782312006379c46d801b1c1536fe11888d51f3a1e54031927d089a123c24684912d2a00646df4f9d80c62354517823124fa1244b4a900311b138be5918aff161a50b4293850f1baa1cf4a774a2f8e4e28bc71747b1993e3af467087cf25d600bc2d58413031a0b2c2048cbf051e265c3d591e90f61) (ReplayFast.packedGroup 6 0x1f1c6a68da9a4ba1aa26a6c18f00f62cd4570819115e636a468acb2f0f8e4b2459d419180c63454839818f00c636f45ac86ad15e62b840c88acd089e0d340a98d4c83234b040c84dbd9a2a36a603188af11b134560c7807b166a2cec3ec8ae100c6238c15c8b590d5a0714964965f090a2bca15ccb3528122cea118c485090e597a0c8c23111c5063e03d80630322063c15d82b8993733045774c01984e2ab217fcadb15a6389454742e78bd6166a15dd1c10dae23a417342b980f61e643cd818f0322018c15c82ff11d64b8c15d82e78d5217ac7e188dc857723ac6d084a304b21ad45be9523087e0cdc15e940110021a2c9158c010f8a23747e183130bd631fc00f82bb05ce086464d89432749300660093a50f521eac42588490b42172414c8da9064530060178a77147e2c348aa877c85ff01ec0c782b928021e6417f8c010d5a1aa42bb85eb24a64022600c2ff00f6063c15c94010f32064403186b50db61b7431e95231b7a48aa31ed2971a290bfe03d818f05725004400879b0f320bfc35686a90bd63f0c41b905b0d5215dc2ad811301e2539c95f87ac85ff0dd415c807b0f3609643cc818f0322018c35a8c012a460bfc1a38f0722ea0ecc20a863d06d9300645792e28f5b2c945788e2515390ae603d8799031e064403188d911c623ac457844d26721ab435481530aee0ae4a14925318021eb49d888f9223d494e2ad910d01aa01fc9ae85330b350ae6031819111b222bc35485770d5a238c99c844d11d601ec3cd8259031e1e641ba94132bca0ae4929911f1e0e189c9dc511f868e2cb453b8a3f14022c8c5778b0d223e189c1d98cc1235a2ed418d8f9b2e85494e4f48adf14be2b6c56e82ff0f8e20d44a18b6f1eea04b411192528573156c08980f102320e34886804500fa0ae410b821929ce51fc660949192862bc2a3fc94315bd50ee57783a7159140263d68c9b11f2492a3d6cadf15ba1f1c66d89431006402416087aca7732c3c9c192bea01300bc5138adf14be2b6c56e8abd15ae51ec3e38509100626240968b6f176a40245c886f70cad3006a6d8ddf287630049dc863f06d950ee6ef943a9b7b377ca9194db1b7a45d601791749b7b10546de5429814a54028bacaf11456298c8ba8aee9b7b0db431e8f069a2b156c68a86751b7a0472a09c49311c54fbe2968d76a773289c56f8a5f15ba2b4c3e38fbd1f2633ca960c49511c545d68ba8ae8a45700bc5138adf14be2b7456b9175a2aa250a88fc26115dd23e640192be85ff27a45138adf15ba200c3e38943025a1dec11187891f7a142447c418f80f6063c3cd42b593ae33049a5418f832201ec0318799056a23a436b9663238220bc418818f0d590ad603d87990322018c15a8801105e20c48ba88eb1b424b8c6ef88dd089a121c64e80190036007487a911f26964eec9459429133e00e44c687890c4e26241228dd126e63e5408082fea2eb018c15a8831105e01ec3cc819127721ab498186a902a6163c3da87b922ea377c96093ef267248ac45888dca7df275ca099508a45705940b7808324560272960d34b2582501a8bad3ef193a006487a9175072e234c46053efa672070c97753b98322018c418882f00f61e6435a8b7d115e22e445e82bd25c62374226952f27724fbca3f543ba8760fe2a3fc80113d2289c56f8a5f15b64d2c55e81a50f12090c1228787201217f42eb8742976712b425782eb034e2eca9dcc8dd092a526c00c89d727724d2aa3acc95151941ce47588d8856b064403188d911c622bc45690730d5a4c0c5ac93390f7a163cacc9585056951a62d59726a877501ca1d844f288f3094574543b984a2b0aa09c9d7089e4a2aa03cc2515ad4fbe98e93bf984e2ba298ec34719821054130821907ee0c5c98e53b9a7763304a5d899f007226348aa53b1882a2bc29d2d4851e0d4e8eb2a8ad2a72b17bc2f584fd01414e3e47b8c5ea71b19c408e537592ba07929acc8f725314d263af8c0a9d0f20bc7435341aa8e4cf435452978bde4d62944c0d51b7a1acc2da86aca4bb15dc76051e98a6a556a8adc5951479064603d80630f361e6412c819122b62364971972923d23a34a67515b80c601ec3cc819125124974971915b252e2374996c313264f121c9a593bb25d74c1c945515b98be237418993db092a456a92ec82f0bd652cc92e52e384f623728f4c8010f0e14743c48b370d16171c41785eb29662cc4a219357299e04b448687a906ea091c8f491d09d1b23741898e8ca513064446c8062926b165452844218a562e4213dc3130eaa156c5cf935921e9064613d8063032223dc57a8ae300f610843cc89352343411c5894dcd869a4d2249ac66d2ab6199428e80f10f0e2004471844d0eaa39142498acf069a24d213dc063032223dc03d827b23410aa63ec92c884f7018c0c888f7084201ec3cc879b1b9a234c4009289252e20c440087892e1a1e1c11b851d1482456c1c792ef022a09ec02282170f720aa4aa39602a51319b45de955a9b9b018c0c888f7084201ec4718dcd25114b360df81c9029d4a2647184c30d6a4c0c944915b09264a5e94b902f24954a5e56f8b5315a54a2626192078d6a4c9a8add34b13ae456c9644dcd80f61e64031866d0eaa156caad90f50aae124c6e686b509853736356876f221a07cc52a44c39142229488e87d908322bc20c8c07b0f36)))) (q (q (ReplayFast.packedGroup 6 0x63e0c7888507514faeb2c9486a20752dcade5101a1362a9c56a8a8f0a1e440c4408640912f2c1c7ea8d2a8eab2c347d98b228c432ab457493eb1619156e46c882f1d19130e87a8019032d0ea61d4818f0c42130c44b87550f2e156c33986631b1623c4a569109205e57a23aac755031d225e2618ddf0c420ea40c788970f2e527c59b8ab9159e0e7411f94d92202498aa6cd0df1661527e0c78ddf1b0e1f643cb8c251fc324645564d87a4962b7a44bc621031e0ea444b8b05162636bc00288011b0d225e1d484c31bbe3094a4f44c38c42063c1d492e3112e130c8d388ef089a236444c87971d5a2ae47468919105e52ca756cfe1205e2a9c7568ad29fc32b7c55a8ef515e1226640095831002226481794d8913357ec5874897831e225c2ad86730232046c33185350a66362c87a8b9b1132124c60a4897831e54348be889711ba439484484950ead130e26187972c263f8457156138f2e57a43ec902f2c0e40dc56955e995be2ad450a8af0898736bc26187d9205e43be6408ad4945f28bca8d8786945f2ce434087868c43063caf48797075228bc9159613295e1884ab790ef2929188695295e70c41586ea5d93a4ac2755bcb01d4c32bfb1a0405d91132bf750d43c34a2f831e57a43cb83a9145e22448be55b5ab6a545cb1591131e2d57e6acc878694932924a4a55e987525442aefc6ad0d520c64a8a55d9a9764e94a4a4a2f945e36bcb508d4f2c552926b168abb15a20e745245511ab7a5444a4a806728a956f6b068b38ab6b52cca8b88a11e2d56a61878256ab332cdc4058b3eab072c140028b12aaff242426e557b95c62cfc594957395422bd4a9b8fd6aadf2cdc5828b3f162655a64058004a1a7434c550555b8b861ffa517cdaf145e55666c08b38aaa72ad4565920b153954ce58a952999322a8aa93d62d167e2b945248abaaa371a044018b32aa1b063c8be88970571540600d94f08eab45f444b88dd057223643aa908906261d5aa77c50f160d536656b94d3800a2b52a63cb0f290a5762a5dd1131a9e2c1aa57c58f0daa1aa26d7cb050a1e36ba880c8f111ba23644179100a93f2c3c6a78af8898758ac26152e391e2317a517c8c30176444c58094531a950ea60c78a2f18860ea4572879125c648ac7ea8f06a5c7063c5178c4307521e44583850f167e2b943c98abb16561b1c1a3841f220635446938aa3073a2c548118ad087530ea40c7879115c64b8c915947f984e2c4a971c3a9031e2b8c5178c430f26426a82ad47f29510ea60c78791145e4b8c91587930752527c4f48a5f15ae2a9ca3d8a2715aa2b4c2879055075e190480d86cf2e15527e3c9841f184e29165568a4515d10ea60c7879124561e8434583a913d2297c56b8a2715aa406cbbb43a9831e1e449158793293e377ca548c25155a2b0c1d48a94a95324143c887931d4a0f540fb867d029e1dd496981c92c35527e3c9947f184e2ab484c8a94a8ff0f243c887931d4a07dc33e814f02a221b408586d901d951be1088046a89f2b9cb4c8beca17742ec9298ae8a8132b5c56a925315b54d563138aaca693581cb13517da2fa1992971c18f145e310c3c987911ea3426c4f48a5f154e289cb038ad519df41548f88fe6945f33bc517818f0f2652340c78793145e33bc3c88f5121362b527a8c18f0f2628bc6778c8721362b721d4c46507523d427f7c50f289e3fbc5868b2324a71bd46a54fef8f9e20540029441114133be0c78cef145e1e4c3c8922b24a63fbc58952c19e521e1a929d2c1160e2b9c9298ad4a583321c5998a01147e29dc5598b0d15de37cc82a901b11461f8c1d7970aa4bb40246525253968e3292780c021023933be517818f0f261e449158f0124a633bc92e8c2715a949761e485270c4e3c8679086589e03063c3c8922b1e02494e57c8b13190e2c32780c18f0f2228bc780522b8cde302c8bec66306320642677c64b291633bc002917595562bfc6e78ac099df2d1c40a8527156633bc5645009962a20545864f019e023fbeb258b3e9e03063c22687911e0200144648b069e03063c3c98791168e3bfe287946e968f2bfc40a8b06945f063c47688d9105a2004b4a8a2f11ba1e4477f8b47092a526c9ed93bb00323fba5a3c8010f261e445a388012a192d1e0028b469dff121c7f842b991b20ae446e4da9972a597a6a6c49513ad2deea008b7a85734a5c7e1427bac464d240c8c6a926aa1aca0c7c18f00f60ae4804818f00f62b8413d81910f32018c4758da125c63456566930716210ae613d8191031e018c41788312cbe121c15c863d91d6237215cc27b00c6063c0c8882f1062597c03d879b166a2cec3ec82b926061ab4354816f02ca163c3da89fb01060cdc70d97528573063c03d82b884f7063c03d827b166a2cbc3e38da9031e01ec59a8ae115e609ec68a86dd0db6018c0c8940110021e646a68acd0c7a3c026a6c68b00f62cd435a8b2f0f8e1e645238a091a9a2c44a9185090a2235dc7608ba50a5a474414d8fbd1dfd353653f8a470ab6044c4e98a9e84f735340c7819100c620c4417965f15e62b841a3827b184a2c4213dc19100f61e640c78ae100c609ec2ad8111273a046c54f8b27159a447e2278fd69a9b063c579807b15c22cd41548b3a8323063c03d806303223534839900996762cd48be8b2e9b7b03a427c4d4d80f6063c59a8191165e) (ReplayFast.packedGroup 6 0x242433e83d5113513063a882a9121219440c784c10792226c33c92e32c3513063a882a9121219440c78a23148a226c1ea94c72976469c46c84c10bca4cb2522c9090cfa531c88987d926b6469c46c932d0bd61aa435a8d8894471d4415489090ca2063c33c889b07a6292444cc9090cf2226c1ea83d300ae469c63c9359090a479c26085710c22007463942a98ca21d440c782a9292a2b5c8d388ef11b22004189800515aa19e45118d1f292a23bc44d87710d6a442464c83d7151d0aa615486510ea22264477961a91331944aec889911b10aa63a886790ca20aa451188ef148945e6a4291131fa93ab61e69510948b107ca628e9f0f8a1f64b788b38944719443a8818f11360f34a8891a7089a3ab2154c651212a2c3c1548ae88ca31d444828a23073219441e4917b07a648ac6ef8a45154e31d65d88ad4948b3094a6c8aac8ca3288c3a88905031e194433786652456187450dcc890eea1db40cd81bd03f119463a88a23031e29141e683cf0ca22a9c5d88ad50cf2481c12f4651944629141e787510732063c328920704be286a328ca23148a1d4433c83cf0732286c4828651234d29163a88a2307322914a3d8ad3157a31d41eb8ddf2b462a9a63acad7120a063c547913b15aa19e430e825f0eea469c5ce9695037e20b49a54a458ea2288c63a909515d210648bc83d7148945e65618ae9089e28cc53589f5031e2a548bc8af924724b5c58a5179920a187412f8775234e2e74b4a81bf105a4eea644c9050c3a316c3b6814322f1097e482861d0eea1db40cd954703f20294051825f10fe21f43f6883c98eb1d44482873b031e19e433e8c89212a27d45358a3315d231d4561844f24724b5c9ad52398a1e310caba4a238ea2063c5118905113619e456a850f0cde2b5c33e8cbd151d288e3a8818f120a226c3378a230cfa19e402c8769083e0d1c6448c272117422c5564769867a0a2c146821126e208cc27282e30ed1288e3a8923914454d6e7ea8b07162a2a8c89d8ad0a473063c482889b0cfa19bc33c9207143632241d88ae921462b9a644ca9321462a5250dc347083e2f1c50d8ae915222fc45734a1b868e32245518a1b14a65b22903c905234e310c5ce9695092612541734a238ea2063c5114f17889e0e941a68b849447241444d867d1bbe3c5c903923915a22a3455f89e514b6288c76492d6a4730e6c1cf8a90a40f107c5e38c8915462a4450d8a531d922f5a78bd1a7173a20b424b920719691d463a8854b26b63c5c91c83d327d658ac36387d928ff246455853eb996a442291ccf1724721d449ad88f1031e226c46e8485089a23649718c2b02a61acc2f5933726594d6e9ad854b0ea14d6e78b90c5164a2d4c5765019869a2afc80c8a8ca66f19cc99b8756a20312549dd4f178ea22e744168c4311da5a5446e854b05ce121c6a942e78032007463f82e700fe16d4baa47518ea23c5c7f392c726b62b8c59f8af52a6e4404a88535b9fce54441e683d71bbe4fac88995c89e2f063c3a892c71e2e244444d935b15c62cfc57a95371fae51fc33b8aa0a6b71d44ac892c796524d6c5954fe787a6526278bc7512932566c5718b3f2b323c5c5aa8ace9e2f1d44571947f166e2cfc5418a4b141a4b1c78b8b051a0e366c7e487c50fba1f6c7f393030d525c4c8f585952b3a11fc7224fe78d6a3f9aacdc7512b214b1e33986650cc64b1c08d85350a6611fc8ac5591ab22478459c55918d8e444cacd55738cfe01546cd8fc90ae944067eb83d7154121ce66e8ac68ea321cc3a88b2913fa28ec5398adb16562bb422a910125ae2a648118ac7295b0e6c5eb52d787622f5a880d2d70ea321cc3a8910115c62cfc57a95372f121ab2880c8732189407e5738c8715dd21ce3a8887307320f4c1e483d522022ca480f8adaa203377ca5691010cca295435651018ce656443639100a95b533c36394ac90e71d44ab9887325af2b6c6138b0aa147143c00290a30ef6200496b48738ea221ccab9c18f120e226c33986ad0d52577c18c866b0236443403f807d1ce611fc87a85950bd6177c3fe887490e7063c3a886ad10e6581c1a38c25288121ce483889b10e6434c7119533120e32d456b86f51196345c463844d15ba20042718e730676508285dc44d07f121ce33f961d112e32d4a044751aae6241c35a87512ae6241c35a8873111a223c8be86630cca3d9429981910b6a1b9c0cf819b2c6e426c1a38e7721762cfcae4d5fb15ed42eeaf486650232046c1be844d2b9121ceab98907225e1ad40c7888d111e366cb1b962d120e426c85d8055227215c430988730a7e0a340118232abf729b45515573ac2655cc0c7889b0d6a58ccb1b909b07ae0f34af48498aae71ad4afd86772c6655ccb1bd62715c555ceb139573167d58be573926b152157ee35a95fb2c5e58cebab8b28ac5f58bc56b8ae52812390ca27562fa176390cb16d62721a542ee44b90bb2c3b2c4ca2b8d4b1609584e0c7961307a60f241ea909b220e2a9c54794b91579584e44d9583067a57ee35a95fb0ce619dc88055fb8d6a426c56b8ae5281219fca2755e99d925726b138aa11fae2bd2a27cc99151d42ee85d944ea4a72b445609253158556f6ae48b2aab075434ac186e6aa1b170ca8655838342066c272550d8b7621faa6cc41f1aa152b684d947b192a2a3aa4fd4571ae90ea655690df1619)) (q (ReplayFast.packedGroup 6 0xadaa18c59705660272a04c8851112284c9be88ed0a965a54a1886e90e5a006400e801b2776010c50594091d9e352c4e487910cfe376aa18c8ed26fa237462194650922006400e89cb2e8a327a717d58b159d331633e92d2846323d471796951a0608c46624e2f91ea38bc46e5273851a0a241818256a2f32e445b7512d89265a4a801d2c928613c8695f8ce70afd3b7691292170caa090c5bf4e1587964f62509c9af1425374e80193e0980b0f4c70a49af980a26bc38b87150e321ba46e98ad715ca4d2c76e8885269651ec56b912d15aa149c6128ddf079211fc790512d95c6422ca494edd95ca221476e8ae329262b4c571927318a9374e4428dd29fc319e48964dd3868e30144d78fe11ba5422e84587912d8d3f8638c87150e2e1ba47f0834722f2220a7f0d6c521163f82b63c6790c3a00cc8b8c057259d422e4848a2303ee0f5433e96b70f263a949698151029e042c87a80ed066a11fc8b84fe1883e0d1c7f08793184e422c54a4fe1883e0d1c61393bb152a3f8402c876921153f8633c8c5500661f147f0476987a61da401956c5984e5e2c58a56c395ee41f45514c55920a1e4430e8c54ac5b0cccb1656bf920e0f4c19e8e830e6e073472856a3961a3cc49dd4df190fa37c443b540993ae48cc5368e44935f301437489af28125a8cb5f8b1517a22c3ab5fd6a32812309cb5dc885292a2b8ab51c8f10e5a1cac37496a315ae4d2c24288db060e5aec1ea84e303a2221456d96070e895aee54788852c0e3262798c4851e615a8e4428c271626510465a5409910a5a8ca3d96072d762b9464a8a8f2d6e5022b5dc72b0e5a5a649a556b787aa19fc81056a3910a309cae8d5d116255a66242969391da3312b45c027072159ee33f80550f2e3bb439b81cb038238e2b36c63b06d9598e4018f329393006400e801b139158de91990e5153526be4d796372c9722145715637980a26bc3749637110a2bd47a98b3eac6f26bc2a55349913a4d22996cfbd19e526be44e89af265958ce5f68ae8ac5b1e4c43b49af913a3c1c31389aeac3b18c44414b678d6a551c3218fbd057a2d9a73fc67b0c3a39fa602c2a91427284c57046198c323012b0dc0e90d92190ab09cf05227e2dcc7ba953981d2190a89fc7dd227d4ae685992b8a337466c11954ed8e5253b2a8dc73b00c946060e691809dcb0d2c7725425907e546a71fc381020203fca12403f807e38fa2afc7dd0abd46761d8919c988f2fbc62349d58bb6275268dcf1b1a3505567f58154a2ab00bc8aa5125816644923b4c90b0ed153f64619538a5cf05cc9735269816249a24dcc3311371466e516919a80b7230c02d54a9a952288a193c0b1064d532623c94fca7d3070ca64505b8146416a8acc01d22b1460605193e88f6f1edc8c052f792164bda8bdc90722f525066cf894099071cbc6414b7785662dda7f2c72b1fc957ee2408c7c8aa71b742a951cb9b3e472a9abc72726ad4bce48592f29dcb18b47724dff920637faa0fc901283d11164188444a6b31c8c9ac54bd8fea52f2ac3c3472b0d54bea979302a7331c8c9cc540d878a5032507c671141d4f9e38e93e6a2bf18748af506d876e41b2ab5c3e32ad515663898558a50f240494355f98e2e4702af4c5a12df9504638e9410a67f029c99f51d18b424742959c1bb25654ad617292b4abb32dcc65f8b4904822daa698c3d11a6154d665f8fc116d61bdca9a4cd5858a0b3466a874110a53e662298f98ab4733041d98f9b068e10541b680e901c228cc53589f52a6e34b69b98cf304461f6c7e08cbf101a34b45b5559d815e02c425a559b8dee55d60ec87448483203c1205537901e493c3c45527901a2d22a6cc4f50caa1bcc2c14a17966a29fc52387c719e513e607086271e0a4dcc11184f900de32fc4d08a1697c311745f054d39e0a4dcc5da8cbf127e531e40c93eb848a1e2242ac8e710aa4a6a9add3731e9633ca996d34915c54aee8068b3aa4730d1c5368415239a2cea154c8850551484e33292130cd536ee28e8dba8b6f16dc3fd522b8ce61994b6b8662a213442459c520795da2bbc7998ae6a3cf2a8c7eb8af6a2132c545958e4b160d3cce3e38d069d5b21fc740861e9a3f236446e9695105a4cda67dcc9d051532263198cfa975b19fc95d4a458cfa2912524c60710a129161eb889a913310543a8c34720f9084ead782130f811306548844f15190aa60c787510552130433788991212288c44d8aa107920f4c0738a1b959e2ae4b2d8bac9133156474c851d0cde19940c795f924561946482861d1436226a260c2a90ea2063c5898627098224243288899160a428cab74899921219e444d83c9299d19469718f0c89830aa43a8818f09822cfc7998b13120a097c8518b0484bf241433c889b1912097a260c54b05531d440c78651055219bc2ac84c11212226c1cc83c907a6549a260c7510552194474c866f0cca130444c45598cde19942ac8e98913352542acc8ef1b151306154875124560aa43a88e990a6614d433786650ca2063c26088ef1132408c756811902362e6c8ac837d049e0c1418595110516567c2ac95470ede5b9c35648999132444c3ec92c915ed226659c8a05148629ec5788acb2b7652b2260c2a90ea219bc3328651031e226c6cf8ead2a22390cb5d42a98ea20aa44848651031e1304a4a8ad711b2226440094d29447) (q (ReplayFast.packedGroup 6 0x55349398ecb112a2244a4f82b3003e5a1c95e87bd28de165441d9109860e0a2a765c01f03ce4424a9991eb2bbe1c9439485391d9547ae15983cd23d6092cb47959f0e4a4e82939d4e92a525c7c0b98be7112a2244b3d9273145a4dc4976567b8232122424589670725553644e85972a9a54cc98186b1299a05ac15887c30626562e204955b85ca112aa94d4e92e3e05cc5f385390cc6199c39490f51f9f0ac4a5292ed05ca2e622f1c9ab113a4b1c0f3867707ae3f3c2f194eda212527e3e28cb0a2130acc95e87bd0b2a0c6441d83132cce198a629c11318a53f3e2cb954d2a664c0c3588fcf299a39040fe814b0cc229042e0851a8bc7178ca744f878cee408c79a848929d926ae4d58885258e2bd45068b3f1506292c59b955b1572566448c87c518722c144e9c1e72a9a274c1599687257a1ef411a85951f0e20ea4e9c67329d248aca7684892e3d03ce8118113079e3cd4392968f01e526ae0f3888922122214963891115ea283459f8a8314962cdc55095990762078461c8b051c620f347c496ab13561bec37c845b2e0a2d244e98e9525e25c32a2bc8b7270a163c96c5253930e0e4a90ac045008e0e4a884c3d7110a244457a8a0d167e2a0c5258b371c62566458292c71873181468387db0fba5b9a2f1c10d02e6199c5f3853883cf222450985e303ce30e4478847d2e4e237444296f3161e1caca208b13190a5a8a7f7c4e309ba06640fd4c3983ce2c2c4428b13187246a45864c3983ce178c61c88891426485456183452a522ab46c2c229073a435a61cc1e7162a221405d41e78bc64424483883f1112284c0f3847d2d325a5446e96f30dd237646a5914b13925adcb7e41e79872178c88481e70c4e58fc3138d851d5f356c5684d858dea494cb5b8d0b102a5ce20f3c8891426178c8848c391b0a22140f38b291fde2bf26c2c47707920e441c796b7004e59ac208912b1d5e36120f3c8891426178c23b83c9072203c48848c3928ae3ecc7628c81160e5adc0f38aa2a8af178c4448a1308ee0f241c880f1110a239261cd109242a189cb1f86271112284c2f19109110a4854a2b86c7293e1b1c48386f524a61e44685880125aa0ceca10807f086e30e49bb5529910a241c19e879307a65afcac1943127421ab4040807d0fda10d40b8964510fe13944b3861f265207eaa4fc897192a5adc5515253a00e494aa2bc62728ae54a4b5b949ea42b178c4448a1308ee0f241c78391131601fc04087eb2e8e50844f194030f265afc8ea51098bc622245099215221223c423e88dd16f6236c3958c9d106e5cf418688850c4e562cb1fcd5b158d562ea59847d0a9610242099126aa5358fc56752158bc622245098885221223c423e88dd22321114b7986e92ace007487a8dd90032352c8a58043139248cc1ea867f032d44262f188851112284c96392150d8e562c884942f2cf654a2ac5c885258e562cba5c3c9183e5d260788fb2ab17401cac55743ab32231ab3dc7972cf655cab9ec3c901315ce654d914b15913ac675887baaa33546459f4bbf8afe57a45df54d595ea535459b569782e6127c00c969708164ad49495567888a006ca3290ccaab7559c59f4b998ffe556c5cc554d8b2e3594b4495af2a9a366ab9ac30905095ca66978aaaae4f4df447696952de64eeab89c6f30dee24ac4d091d10f515c3eb4a8e449bb3259c87a8dd9251527164e28822ae1b109c5b95709a2560adab82c457063612cab80c95902c10896295878680a324b465f8051044a09a2b7fc7c50f922c8c2228e87245e26fab7eca9d26fa23b4b4a96f324655bee0b58410ade71cb4b78c49111b95bae36481dd0e895b9e428831b2dce1bec37c8b492dfe17eab73d6e70e915ba60ec8748adcf2334254885093a7212439e89d2adb707847be8d1a8bc722142f156d98636212a917c491219911162228173245d43360b8965101461cb4b6390ccadaf123c24889d6ad8f165c197444590620ac422295498b2e1f0a88cc72b250616544178b570d6644bcaad84070f7d178e2f191190a964856acc96d9167d42a631386550a5a48545f09149127e42a465f51198bc644648a78b53164954ce897955aa95b123c41887f89f1f0e447c78396a813232c463844d10023ba298cc45b29593ca66de836a8bc72214b4e888528123ca498c85e30bda55242f486e91112284ca998e21252605ac3e286b10d6a50cc8698c812d8e2c12a99d77b2a66453cb68cd17164555263748b1516563f5459f86c71a96552458396c78cfe1e442b584ff1a4d3ca6442969d110a502498c8889142650c4ac996d71e5154ceb688aeca8631654b9e8e20a6335024442888914264c6439b8eaf1ce2071c0e581cd1d26104489586b1089601fc0ce80d728614c6644294091112284ca4995332b265b1cb6493191e533ca4b6cd457118d4c6698c96d7adae2bb45d08b22adaf453cb68d64715dd5b1e4b390f5137e4eec61c8396aa6722245098885292654ccb6396c92da22c4c8038aceada34c643138883068a2b1cb238ac8ad9359143f68e6d27423a4caf756c793ae26fc9dd8c41251554ce44294091112284c58a8b2b278e2cfc3638d1d2a660364b6281fd175a2c1ca619693ad2632020fec1fd033257bab62cabb28ba2464b49c7c52c89524e05181710d5a1acc2da8e93225e1b9c207819f25ce50c6a18859b0046) (ReplayFast.packedGroup 6 0x3aec59f4ecb910a03cc765948d2e52453cb044c9f82260f3c64f4ecb910a079c07982a90e521c941e69253049a0e3c76583930226354cabd4ecba4a63b2cabd95ab2949494e24e9610a31f0ccc126828a9d97044c64fd2531e6907f684d934a81e709e40f381fd110a03cc64f86e90e4a1ca47c385610dd2365c7654f87a84e2cfa765cecb18a61b1c647945928122882765caf51ae64cc264fc0f3110a079c7c3867303fa09e4b64951928c656f2079c88504f23e1c3c881e70ce607f407980572a22463c374955f09123b2cae485330ae617d4b499747286610a444f8c9ead272ca457a96fd154157266ed8ed10cc257128c7c8850ce648ac7b294932d1e5904516918f046954467e7955f2d91518e3639462a9f353e42074d978b2e53344148d96a8b32ffcb8f533195ea2ae45678345203f08fc8ca4f8783fa09e40f38885203e3e1cb7394c29f0f188c7c386e90e4a1ca49989427ad8a4f1a998c6232a22314a80fc88503fa09e43119331203e221431184292e8d4cc644281e71f0e1c943948fcf2abe533400d8019112a48527e7c4892c2d3a5643f8875060e0cfa555cb47155635745604c5395da30f45634623960a143ca2c41fd84f2079c62986231f9e2214a3b8b3f15a23a54ae487250e5207f27e7c62303ce09e4629888528ee5b6cb9c462383ce09e4629862328ee3a54261c6e90ac107f633983d700aa130c19981fd265238e40a88309021a509c0764e95910a19cc7e78f650cc619941eb94930a66043487a8ed1066609249944c9f993e2bba311c1e704f2314c3398541110a51dcb6d86232d921c943948e95229e5a4c4eb4e9595422bd4567969708b60accbad8e951cda104c99856c9ad923d94332949321e95b6e442867307ae0154b6d96c91eca524c26156db80aa1c9439484c32c2e0ccc4c39328a8ef19cc1e6910328ee3cdc7b2811b21e938ae768811d1c555a5e41f8a0d15422bd45678a4b08b63a542098425084e5a5c3748be1119a207cb6d56978cca274c5cd81172e3e5a5c18592ec98a709e44428c53160e32043e294c303ce3e1cb2292930e524f1aba3c8a511461f3c4304c87aa2a1aca629cc5304f2221464396e7a5fa5b9c80f973d868a10a41cd88832cda2292b73cac11dc63202a31d1a92895321e3c9888503ce3e1c37487250e52518c1eb86232a22321aa31d4632a2226fcb49d6452b571f14a1955118d8e323c573969313ad518e5828e450a1e585c199898728c60a127c3d6c92a21321e57a8c3d159d314e0f3947701e209e41e68f37110a440ca888c531f0e321aa3bd103079a0da433592130722092c359848b130e05cca3b5103879a3cdc881955eaa2350c4a498756a5af26a430451e797562c12643cb2915fa321c5915103879a3cdcb734f879f0e407c57a4f87a29e38945504c53879a314c7c34e09846e08641434c398cc619944e985352e8d2e663318665063226aa311c9fd147629cc5768b29158e2a6422d92d68b73323c56745718ae615c42dc862284f330e45cc82792c6230e45cc827921362a9c8818abc98732e6413c82a90dd230e44888e0915ca3dbc8f38b2aa9772b6c5768a99082a41f2704d5ab1c12548446649119c8622144884c39910a09e415486e917324b1c61c8b3929762cfa764cb2515fa43845914c3998722b4c5788ec9178930e661c8e0915bd30e6704880b13d2289c52f8c3915a92e6613c88852a22221448881e704f20aa43948725079a5c348ac95b5049a0e4c0898059071e0c2c1828313294a1f0c14182e30d4e2e6216dc96705b55ca684d8ad284f3079c13c88852e5219ccada5729910a09e4b9494b3258e5cf4baaccb12a315d1e52a91378d6644dc356573d84f22214ada97291222079c7218fcf0dd253f4b9ccb3f15a257261a295c89f9f19947b292891f9d5ca613c88851222079c96395b52e1a5ca2aa6d54d16715ca6a598cb12e4f2cc459b90df15715c361e68e30ae0b1f1cb319728adfb07843a456e78e4a1ca432f896706d15afe48c8ab2aabf1c94394955e9e6f122479b56a38f8e34baaa6cabb21be2ccaa94cac9158e2b2cb318ac0a40f481c5784ccf8736333aa76cac90f8e2b2a8f5cb2b16722c1cb318b329d9705cc07981190912035c205819d01dd3a4e55f8ac71c4a2a324e9c6630cca13ec4d5ca550d65178e244848b22b109e613c89ab113a4b1c0f38e930ce63b2c2f194e913a647ac76586651eca3f3c08890f5293e54cc35487b70d59527eb43964f05c208d24e9c1e70ce6274ca9996a30cca3d9435486ad02361edc87a4e9384f226ac44e92c703ce53b4aa68e9329d22254a9491eb8e4a1ca400d949f23d554a60f3967b2d0e54a411a912f2bbd59eea9986ad0d5205c42ca87b70ead54a61599555257a1ef41c78595062620ea749c1e7135653b4aa68279113a5c7c0b98be7112a14e4b3d942f1d261ba4b554e9383ce05cc5f395df0cd64ff474954ed9356227496381e70bc653b4a9456a38e4a1ca4b2082e3046949ce33183190d51178e4d5954d03cd09e64d5889d1222079c2f186731c8638c41e6954d1d963b441598fcf0e4a1ca400d82492b3e085c8f587ff0b7a170413c51eba94a599a7e7c6651eca524c08e4ecbae3e05cc5f38ecb0e523f3c00c4ecb82e62f9c3328b8b29263a4e74995332c9e43d22f1c9ab113a4b1c0f385e300b2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x33125bbc3cd06d2261c1c84a218c4e2b0a4e9c6d5270e273c23d847922b224d6226893510022324a7a49cfaa8e34347168590938f2e2c98194e92ade5c7471687c51c3501d61a280749283444c54e48bf97161aa4af393a10b22006c5bb964f05c25a1a446ca19143a263401c8a21133e4c644e7488b8b2e4c0caa392b52a0d1b9e88996588be73e944644591a9d2165c98186d50a36294452093950a7913561e7802686fb4a042574315aaae0aac95a840e84f31a0462442539c5e2b420fec1e702e259dcb28809c83cf028c05296c681e705c4245912b2a8e5b3a009c1e700261c9c1549161110a03cc0fe88ed1a3e557446e40f38e4e22144a08253111a363446e848f091a2e7c079933684a702945c68491219a50020fec0a5292503ce2f58c868027079c079801305521ba43928729110a094c3398315120e1e4413c803303fa541484d83352c12581c5538abd1b9e2b7441492d4862b22143748fe722b20c54963960115ca403459f43158ce6327c23f8391071e1984126830300ae15c44458fee84a722140f3801305521ca439280f304a60c547a8948c862b241c1e98033067a1e4c33b8df100b233ea13cc9070792327c077825592ce4f0a129c88503ce004c15487290e4a03cc7f391592b6a094c23f8ea1071e0df418483112a91094e963959121022cfa077c33508fe3fba068c3110f85004e07981e704f2135444280d1002619cc12987250e52095448396b70f22015c0778e2b00360ab423c833508124e1c21a85911ca503be3948725004205cc00c8ddb29f219840774255ab7a52ccbaa425383ce004c339888501a2135413c80f31872198c33296b7022214d4299928921ea52cca748479055a102420988a32a31004e068888509aa09e407981e71d4a004c37487250e52095448388bf04a617cc01094cd08f20cd437383151be2224444994c909c64e1c21b840503f6162c076814d0d621984a1146e790021b9a2f9c539138e17ca45fc623003611e415688bf0811271e4838173003253e423c8335086e10441868df11122224c33384e3021a07ea373c8c7298517ce4e789c3214a272a12ad58f2a2d004e44284d504f203cc0f395df225e08d4009801f0be611ec23c8255042e101c35992130632047433b86628be7034426a8279110a188c0f395df0d6a59aca8a851d138d0cbe5008a3f14ee2dd2009c88503ce09e4aef912f01a203cc197847b08f21d5c15b80130a26579429b8c86802705cc00992ec865f034426a8279110a188c07985f3120e079caef912f2cee0cbcb35851302d654543738537003a0cd4a868893117e53224e3d4c31a1e280451f8a77156633bc57f45f3910a0344ada45138092011433540d1910a09e407981e70a2619cc2f996b701a21c943948d97138e305476840d18cca3d944e98a5501a259ac00f847b023917ce0f385130ce6221426a80f30be61c9439489c722b211e415887f913163274040858f046a1f04a3c85c1285653ca2f9c6730cc6199429a853301a20acca0e915908f2527c3fc96a70b2308d476d40d197360344b8f847925cd144e44284d504f203cc0f385f30a261c943948d97138e164460ac01b08f2585a2c8d4f30cee16424e3c7290e4a5c7c23c80188b23270c50e920b138d144e0f395df225e16442898023056650c411a8539042e545412a801329f1144e0f385130b1e1fac6439741009117ce44280f303ce32c444285f28a27079c28995de89ab079c079888507a609e460a87250e52135488186730f2e4084419915908f20cc46cd9127055a0924b4651279c5605cc895841104665cd26cdc0551a620a2c51682111b35440e1e995b500660cf43c9867700b20a2c146898712ce0c241248d9ba6e2102226ac1e7182a1ca439280f3110a0f4c13c8d9b0ce61e5c7189021258e456423c833105621fe4204898b0822327420984d50b1e39041428bad1c2e08643e2912725f9366e0f38c150e521c94079888507a632c4019833d0f26365c33b805905160a344c3971f28dd32c63948725258e456488184790ff232c4b334c1583ce03cc44283d304f24af4aef8c151b354af60f380f3110a0f4c13c86730f2e3d9481086652ae62954b35847b08f2456260ac1e701e622141e982792bbe30542f9c0f303ce17ccb3d82b3257a5c743de859508f220ea077c0d7086e03ba97ecacf068a2b3c5509253873e357a881d2c722b211e4158971f29d2165c5b487c319631f144008cb11d972cdc6838b049b3756d460ac907067a1e4cac1432f814a028c0b8809d065e0adc2da91ce8be7079c6cd827901e6577ca99968929d21646b8f817308f611e45f387568a271b9c0b586b32426165c022427981e611dc44281e70792307c08d8ea1071e3cd413c87250cc2584464e837d06060c243fc840908224e1c3538e2309fa138c28989072b6909e613c80f308ee22141e481e71e6a307c08d85f30c460e3c2c8966b1c4656d448384df117f104cba345f38ce648ac7b28c15003516464c580810b1e4e842e192bd13c509e60f380f30792307c08d84771d420e3c8818f371ac2259cafa85910a6e1acc354816b110a1b9c2dd85bf0b8617cc5208833120e0cf43c9887e81e7079c07982a90dd22214765872904f222fc6a992fd167d22fe92994332c4e1f1435a96072eb61454ab596bd117e0a3c9bd87bca4a7) (ReplayFast.packedGroup 6 0x327ca0d8be90c360a1cb1682e30ff9092e1998793110a32c4125913d2c590b46b0b844d11964b5212fc013008e1c5413c890504be19e43c8861d11364e7c967425f8026011c38a871901e61ba413c8ea11f9e543c44295a11dfe5df2079c5910735011e13c888500260c54079804704be188ca2e8aab1db6143c7f38d731fde3af4462902684bf011c009827901e6221418a89050f2614ec02c825f089a4b5416886d92a8e0ce4464880110ee0b8caad82d9050e103c0b8941a85a314ec3c989050d5a05c4b76849f28361dc4199923a84bf14ec3c98905110a59ac0b8816b2dda092c4278615190e1dd4aa3889506720a341718e8084970ccc65888771ca633143fe4047802609e407983150496011c12f844d05a21dac35a8369112d1dae30a80a7120a1aa495285eb27810da6464881528950b46442862284bf004c13c80f3008e092c0538d9b06d20e4444283150c2a241464386b505a2097cb354369920a224c44a8d9684bf009c1e7838f046e1daa079c79104bd011e442801301e6092c1b484892cee59ac13c89050a7a1ffc26a96ed004e22543ba8771072e186c352824f0a3613f402347ff8496221418a801301e60da424483cf071e08dc44286230ed73bfc7684369803a391487a89d700364f1c4b380192dee263401c899f072e0ebc2268bd68497004c0798279120a1e4c2c8853b04be0e6c30a876b02e65bb4013877306d21b54aa3824b0a360ce49ca887c8ed71ab435995470672318a26ad68b2cd50e6e87a8b76862b09e444280132862223418a965d05561fb4a838b692c8a1ef4223853f1002457c26a853b0c460e6c68f8dc103f914ee482879314891356a18884f03fa4d0422682ab0fda1ef46db92d4862b004c7e780f3003a43d429f851916ee457c70d4279910a004c29d83150dd21c5438c915909aa1ffc2c882530ed609e490c47ffab1e55322c8c3cd1e6d135638c88850e2a45642c882b109aa42849738be90ffd1356204841102d61a8c353955b23b90c56442831509aa09e4373cb3915ee2d4c59f427984a61b9c13c44d5862a20cc29d8885002603cc26a844d0912178c96389352d52553249ac013110a178c30886790f2e24d40b98407139e53a42f3824b0d52567caa349358d5a1acc63985e70ad51356009888501e60c54419853b2cd659dc26a8934939f184433c9561088e1a94952856a926b2214aa69727296656245d096be89ab0f34aca905b1ac24b1ca744315910a004c26a888d11160c5497383130fff1ffc1728a510f6f1edca7c488b911a59acb3b816b26ee222caad8eb32d0e53a2446c0810daa4e823b2c055032f0f5c0cb44d5802614ec33c888501e613543b2844d0bc61844af385950d6a1b54aa38a512aae20045cf87c5111a232451c488d8f2e15ac2b984ff00aa4bf46cc8b388ecb004c44280f30a7659ac0b58e410eca2234af385950daa551c9bb955b2a0d22368ac82b10ff2102464e921289ab004c44280f30a7619e426a85e30c22579c2ca86b50daa551c5289557173e1f147a087970ae6015486944d5910a004c079853b2cd639043b28f410f8a55541cb84d5071d1d9633c8797079a565444d83912bce1d945d680268a772214009853b0dd21c5438c950f22b25aacac7859189121fe41588c9d185a0e5c1c783cf1d5114ee442956f0a76530ca59868116a238aa29dc013110a273c2c8853b0a7a24d49814591a83a1644850831525ce146c15887ff05c60b9452094b525da22322c8d677257a164445f8e2d1dd224d464e9174a83b5074850831525ce146c15887ff05c60b9452092ed2b4d5076b3b92bd0b2222fc1598ee92a8e24d464e959e939f004c44280f3117e1b64aa382ab126a178c4e796772ab63acc445953c926b551c15586d90daa24d42ca89cf2ab61f02a01d4031cda1efaa04d6a92c1d4f0eb46840908220b74b4f46e78dce5aa2960d2c1167d4cc699887c52aae52ca8b8c9090cf230145119170865b185c3ad9387065a57bc04153b7945a020cb30956529d24b1c8ac537bab0202ec8a5933792822a82998cf41285e4bf605d8c99128109f63c88e4304fa213c43e887f061a44f4ac54c9f97d2327c24f52d98f22390c13e884f105221f2850c6d50b1e58e45f490a1093d477696c85152aed0c5624f871902e2477418a9340a5cf5294aab849f2a8e1c649d052d5962a2b446d58aa284f309e457a521995ee2cfc90c8aa28ed719e43cb8055148a0f5c967876b25a54b1e30885312bca558295ec71903f9484eb3b80a71116027c8bad479225f08bcb7d8eb2a24f185438a887d06761314aa38772a20748cc9dd89c925165bdc866c0fb01ce0e7c9db50a59dfe45d2840d4a90e322e323b4c9050f261da452280589fdf1584a608b069fcf0014b1d4f51804e104276dcaa915de373c55f4ed1968e1e226a8c7cf2cd10e6e57b8ad1157610a41cd83451aa1321e643867d0ed93a8637487150e323722715cae9000a2b9a70dd6f7176227226cdc33f05a60b742044d978c2a3a043b69547256a5a9268fd57d2ded33ee171823299df33b40414cc5aab633b2658c0a3014e0c3464e841108120a1c0b58eb2993f0c1443e4c878ee65bb435642a397160ab41519683013d213e4eb93bb278e4a2c4279232865b0cb406e4c159212288c1ea81f70cfa4b4c140c79d0502138a5c6c3d503ee)) (q (ReplayFast.packedGroup 6 0x1a9e1148c470c4b18fc3bf45179646437c558417b8e4e1ba40bd8a13291e4e94a858d73076610541a38f5d06da355c31d8f0682f70ba4396872b0e4e1ba4247817b1002327418685170c4a51441cb90831bed145e1f1868b0812104c9c288650b3e3b24705950b117e1e243c383b324a22edc41a91fd197e251c4cb829d0a2e17463d785d10ef51896ae6834528a230946fb417b891e236c48a817b16fa1a8c5cb417b922a365c39389150c4a123c37486a7115a347c2e284ff287a50b466d817a9b2f22c4a7c4d7395fa352c5854d1fa70a2912677c33b10ed33160978a52996745bc2704ba197421aca658c49111c5321e02a82869873124cae24c15879601548c7498b88fa262a5f4c055259d20ce41988e2975b0f741424ba389264f725d0c5e709f644da2c5c3d11d1d05d603f858b013a05d25bbc48f19d90a8e15191be955745a456741d783ae42322e8c5d123a116962d585a50e8529463cd80570add2916af78cee947b121441888de945f48bcb2f416f82de1aca4e9c6052baa41d43c48f890f0e0bb465f8525127d273e0028b0a938f578c1fe49afa80248724a0c459169924d648a82b8807f589c5068a8316522c4c5828b3115ea2b8c29380050f16206401f48bf961a001457f48ab91ea237225ec4bd2241229e5068a8316522c4c5828b3115c62bd429387870f1600fe40b803e855b0204154872b0e5a0ab424794f902e6102c20486a72d360ada44bc339051a0b8c43c42ad80360ab4a3284089117137caf584e290cb2c0c5888b2f1d3a2cd2427cf17159d20ce46c848512291ffe3ff94c5174637ca3ffcb37257e2cc23fece9f15b51a163428ae32a122bd23f6cb2f0f9e2cea3dbc42906d91dae48c8ab48ecb2c8c6ab8afe8eaf06442cd913700fe443236cc1e1151d194601383968c471cac396801c8bff006400e804285b70b6c64e91088bc7165c63f45b995be3bc4565459182e20e6e24880a30735156616982b689ab2b0c510865487b32c3ca42865487375c24208438d96722ccc8708b0686d3050c02b432da1ba2ad218aca23121219e42b98c0500ad0b4615587ed0f790a9e0b982a717150aa603f8e90854f21946ce4281957e2b3cac685b884f3201495f425f803a092e00d8512845f029c05295e50d5104867da8b2a808f004c023855911de1c5c8d382a9091e12442a580bb2d2a310ca32801d003208bc4e5853b0f9e2464b7b40bb808e152c44280130e2e0aa48d388ef11b212348b08559049619e405d8611105e17ac3b687750d661ad40b981212dda1d9412f8aa91a522bc212fc42904bd02ee248848f21ea006405d8765045d092e023854b110a004c38b88ef11b2200415491a722c21564125882f0bd652cc3548e2b0d6a40da12fd4b31155092e248848f1fe108be248848f089a37649dd8dab246502ee248848f089a5b5c6ec8db12ded011e0098889008e26bc38982a8808f221400980470e2619bc74c8665049602ec484822f1eca45ec10e90f508f209e2117c7130cca092c93983190daa551c9c382a7081211dc23c8b990eae07dc2f087748177004c02387130cde199405d822f0f221942117c047002619bc38980bb1eca199412590f5045e3a64299888504be1134a0d8be9060a0a0461c94090f2e0f5c6594281911a5974aab8a5100fa556c3db425f84a61c4c332824b21ea59dc445851310660ab49e182492a32583cb9e9588849705c40e4966a845f2214915947702365a3cb20822f225e102205dc04700261c4c74c851d0cde1994442927306321ad436a86d92a8e1acc153817101762e64125853b2806188ca2e88a508523b6a125c6b302e228bc2ff888a8177004c02387131d320c6435981710cde49ccaa382a70db21ad428e8665110a408c0fc80bb120a500c3ba86150eae12242048413114a4b0205dc013008e1c4c74c83190d6605c433792732a8e0a9c35a8665110a02ec2f18b9f071a537c51e959f29662284b9340bb910a1c4c74c83190cde49ccaa382a70d6a1474204888b082652cc45392c0808f221400980471212092c12f86e90e2a1c6405d86792116094c8ac832d22e2224ca6493870daa1ddc0fb937a817702ec23c93bb200e4a2a05dc88501761da43118e1b2c2e0a0205dd56f04a6543c60a80bb2296250212fc04700262424442825f0cf230148bd821d04f211ec23c91590c221db43ba86b52a8e07dc9984279a70e59acb3b827d081205c40b588330fee4eda12fc04704962214009825f1d4a188c13c9081050250c4b2e87ed04fa591423d910285034294a45427d911a262a13cc047110a097c3118013285e57f44e9827908f6271a12fc047110a004c3b4825f089a11ec13c96a9298509e64e988be84bf004c02388850ed255bc1e9966b02d6097c9c38083066e55fa12fc88d2c05092e009890908ee0f2460f838f04be092c38a87192c21092e1e484770026242426a824b03ee19ec10e938709bd097e18483030822138c0fb802684970f2423b8013121259ac26a8e41144607dc33e905505020542023c885002609e448280470e2a1c6412f824b0cf21e4430e889b259e327c13e83d902863f84815954684fb1e4464f92d904f9092e12f8013008e1c6438a86e904f222141258ea11f0e15845ff96168497097c00980470e321c543748279120a22143c9853b00b2213c19982d10496) (q (ReplayFast.packedGroup 6 0x87e5f78adb15be2b8cb0391fd2422566c3a185a5211a3464858421b807e374c01f84450e4e284c17486e92b8213541ba84931a3e34b45768ae9145627b4313907f1a6e14b41a3851d01e230e46fb8d9b04362d244228b7f192a357c10f8f74843734dc078906120fe14b46a5862713da28ac17481a901f23df45488e1515523dcc5b99535125e086c7ec4d2d807e135437484450e4e284cae082e91a6a01046ba89f5161634b45874d758a3a010424983752b8211141748bef1a6e03c461c8d750a5a366c6fb8df127620d1c7cd91cd108937de1cc93d91df137c68fe837505d23e6c5a488451a7e07843628f750bf6105c25a4d9b8c4e02f4820809f0c8a13fc5204d759a6e03c402083752b820ba4904852d07661054a5d836d239a385482095d70352211269ad5c107b241fc4fa8a33161634b68fe83b3082a0d1c6608f9b06da03846964d1f807e1c9c37484452b8251ec56d89e9144e2b7c5698ad71bee195c8fe852b227e3c146128cbf01921d9a26ac6e9007e111439395c105d2235426a8ae9260e2afa26ac4d50dd21c9c174803f088a284cae088d51a3e28145878acb2b7614b429583a7069a38fa68fc6e90e4e0ba401f84451426570446a8d1f2b462c2a68fc0410dd21c9c174803f088a284cae088d517de2484600c52d0a56373469b8ddf168210548e6836d1f362556820884492430104563852d0a56373226ac6e90e4e0ba401f84451426570446a83d920fe13544fa8a3316162ba41d3844f1de247f4121834d089e0e9c7cd91ad1f8220343c348d5a8f627a456b8abd0caa195c07f810116fe0d3c61248a78d06015c6ed403f808e00fa156d2dd166900fe393803f090a1ba41568b0b114e4f8441688f5066a01ec589842190ee21f43e285f50841229e39382ad161a2c2c01f84a305d21a2c587938316de50f43e3894321d6142442587ab04b60b042fe8cf91e410ab601f848505d21ba415693e1105a23d419a807b24be21dc43e87c50bea229a0ccc4dd09c64e1c17281990891229e31384a317de34dc868907f2b82229c2108ac711aa220a453c62716522b3c29687430e9234d408086c914e91086451874908263cea156c03f090a128c17486e9055a10845218b252c562cdc3138e051a3a2ed43b2cd371ae61d12210c4a3084228fc59188611a3a34dc83f8745024a14b40d493f6884334dc83f95c101e22fbc3138d1f25ba2dbc4aa8421159d0ab6374803f0e4e34dc07882ad114e361c01f86e905d234dc07888a72b8241fc31390d117de1d945918ac9176a3c1411086c9124234723b2c03f01e2229c1568764914f23ac242872d0e564da23b2cf070a56366a156c8eb090a10e4204830d11b505ee59688610ec900fe023817b0e4e01ec01f82ad1426229c4e88ad715d220b44738fdd1586377c20a844f239a552c54a8c0100aa330490b83331c1135ce0d4812514e9346636391fd2b3624fc2158cbe914f229c156862716bb346486295da914f0ab40bd882d05d21ba447386271fba229c5008a7715de2b745648d37089e03fc76e48a78dd205ec1568627007e150441f95c12bb6229c522cf0715a5229e83f852d0c4e43445f782e923fa229a304cb2715e6453c59d42ad82f640d4393969d0dd205ec41f90350c4e00fc2a082e917de41fc69b90d12b820ab452286c724221d0c3a285a50b9618240d48b5c948b05ec81a86e9107e2fbc83f862721a25704156803f0a820ba45988af523fa14b4453cce7106a01bc5b989a916921824b7442ad8c4e2c8c5768b290a562d444418c710fae1f541a5834916c900fe39382e9055a284c52288a7007e5a7436392fa948b05ec03d882d0e56239c6f8830527c10ab60bd90350e4e5a740bd90350dd21c9c6b9848f0e4e1cac29e86e90c4e35d43639211114a13fc15684131489382e83f89d09bef51ec32a8ad682f7011c0bd4db1a88232145894d9d8c4e195c07884932cde0e5a210cbb508422dba4a0c63311020e9c4a08e3e844314ac08080ff2bb22dfc3ee82210ef92efe8688d9b11060d541a9801113422efc7604d9b957a2ed48bc4b61ab823b24a85942d176e189c83f8d3723fa339c5da94350a561f1c4018b6f1a5e212c4868b91063e2d820bdc72702f62cbc5938af314260f8c3748727162247f431382e90d1619542e8cb350f8e200c53f8a09142e20d4673800b00de24ec4d08975053a17420bdc72702f61504374868b1a353666a4288829b2f3dd45b991bd0e85347e07895c30a5a14ac11b8b91072e2b1a68dc2e90d4e2e5c64dd3a515bd2e5eae08b97140228fc5918b0d15de2b7464d9061076610541a384f989f20db25cbd5c10f8e250c66d90df106a49045cb8a3315ae2ba46de93c4972f088c31390d11a6e4554aed961b1eea2d8c4b280ff048e2dba353d5c105d2123c4c78a43140a2c94a428b0f165a2bc41ec90611e0a195c5da83b3106a5cdc68d80f1197e1a9c54e893f156a38549128aca931f57044c78a01147e2c8c58690610c4e41fc69b913f0a5a3c142958cbf065e03f45afd11716d5263eae088bf8f8e336c41a8ce72482142445f8b0b27062ba46bb90eb23fa17f465f898f0a5d22fe4a182230f8e4904673883519b60f8c31390d120fe34dc6de886520c22d8c65f80fd128e265c7e3829d100e1742432c62719b614246738ea7176a3c848758b5f0c0d) (ReplayFast.packedGroup 6 0x20fc41688e128261a9c3d08d1f138a189c4398c011c2b2b4c6f8ccdd157d300690885090a22143c3638d1d0c4e434437b86f317de2fb48a08a5f157a46bc4958da7074e037c4d0923d1802519a4e2ca83141a292c5948ae3159e2bd437986f7138a21125dfc03f1ba6087c3458bbf1062504c84a487390e62b6a5dfc6272966220c5df94c5114258ac430960710060fa45d24bbf8c4e52cc86882e916622cdc5418b29288637c44019713177d374e01f848f1b9a374a705cce7106a41845b94e0997de46e465f82cf05961df26e9c68b007e087c2228dd29bef2ca459296ff16463a9c6fb87ab082659d26fbcb29164a5bfc4514dd385d221946e984a31be22cc48f08b2c9be335d48d48b369ba7123c7e6486590ca2c926e6c82d11c5366e32c8d5386f61e2a5d1c6f723c91a9e6a994ce843f192c6cd803f1282326c32586271b36284c01f894121a21a9c1748ba31062087ca098ad315da2ed46e64c018dee189c32980ff0f1630045a64dcd957e0d345318bef0c4e2d04b098b49282a488a5d1c03f17462bbc6cec4850c792e8e3138bef05d200fc5d18aed15b636844394d9b807e250435382e90d1611146cb822115e1365e247863c8443189c5f790d1176a21946ba8a7715de35cc6d090610cae19541108ac89aeb2fbc5d1c80316de235684789430f8e339c425825b058a41845b848659646438443246a78c961a9c509862705d200fc461868b17de43445d188312826248446a8a7b15be2b2c1d3834d1bda188c393865491ab1a2c174864b0d4e284c01f8ba31062504c44e88d48c471bcc2278dcd001a188a69acbef0c4e192c55e8f05280e493468dc34f247a2dfc600c50929b1248631390d117de29cc56d89210caa4a3c5da906491ab2fbc68d88d5180202bc52d8caf14bd300637986f70c4e43445f78d0291ab189c86884a30c96570432a8c0111a9346e2518b410c4e43445f78a7315b62b1c4908f95089e1e1c6758cd5908609825d1c64b0d4e326c32586a71426128c3458ba31646392c313864b176a43445f782e91ae6346a5d1c64b0d4e284c34584a317de35dc4018b6f211e08dc66a8ba2977f200c8478d770a562dbc5f786270cae367439394ed0ef6339c5df4cd58c96200c8478e9d0c4e2ed48688bef05d234d468d4ba38c96284c01f8adb12421f1c7608493072e15dc0c846a785d21a2c22286a7164e2cbc2e8cb3514fe291c50486270ba21bdc3798d028ba30f8c31386552c361742353c48f088a128c313864b05d2028c053868b17de43445d18801193a0c3461686a7176a1e1c002851d1ae633545b08099072e104408f9595027e04ec3cd85712e0a50d26b9c62714ee2c8c5968d358dee340a5b0c4a316822fbc31390d1044a00145da8cd50dee34d453d8acb1b4e48f45b04d358dee189c8688bef211e340eb098b4899ab21945924ba3891e2dde01f88e296c34184a6946a78c960ba45b085410d4d25064168b92908b08946e647fd9cae4fd2395c2a316ee2df2393c52b0a5a250472346238de61bdc31383a717de43448dd83db12722d2449f895902be188c1a68ef1082e1c9c65f4417882e12b415f83f48e4f01b43629001040a3302311cadf1e0a2dcc66a8dc682d34d7c4598168884313ec63f403f808e1cb4395803f0036188c00c89bf0e4e4eec37484211c8a5d143fe8dd9201a4d2a3fec01b003201244cf898d0072010c2c2802500f6189c6a58641139213fc79f856e8b0b347469b907f0e8a060c1104421807e1cac3968d030036188c00c899f131a00e44df90f512ce1c9c9dd86e908420dd46ec934b0b9616144eb45cb868e47f41d984151f3247341b68d3720fe03842968845020611444a691ad1b2d108644e872b0e5a1c9c9dd801b0c4600644cf898d0072189c374928b08420e841a2961b1a6e03fc0808f0529a64d6a210c72b0e5a1c9c9dd801b0c4600644cf898d0072189c3748d3720fe586c110c0ff0a5a14ac0808b4d0c4e3c14110880f0f1100fe023803e843700f4422403f807e1114393821b043e574410d803f084211143938a1309460ba437487fd0b9600fc10d821f088a411a3fec83124be087c22289fd147629cc5948adb164a41fc69b851d0a5603c461c8a591b361ff4bab8ab10fbe227c36883b72065108601f84450e4e086c10f848510620ba43748ba316162b5ca208b13158634d42108b0e9a6b0d3451989f51c0a228485987430e8a1f1484687bd08c6069c14783fe974700fc222821b043e1ba45d184a305d234b42e5c6c70c4e381468e907f1a6e43443a187450b9635ca696d16d15c52e8e01f844512ab2b1c3b2d30715b5108647a833500f6108210fc8eb1e61086e393803f088a0ba4374821b043e2bd457686c714562ba47058e050a5a1d9468e421f8e4e086c01f844513a21ba439382e9007e1114509821b043e347c1ba89551c16010428e852d1a6e03c461c95c10926366c5d180f106ea0ba46fb92391f3621125d1cc3909262ca496487c51746278c1cb495595b6581c69f8a5f144e382c2968d1d1a6e566c4aa4d1f93a234b441f82e91a6a382c020852d0a562fbcae08d1e9a6b2b6c5138a5f15c6581c705852d0a4e4844acd87431256169496b421f85d224548728e0b00822744296852b043e34b65768ad3201a2bd210fcbef2b82087c68fcdcd1a332b3c26ad58d17d9)))) (q (q (ReplayFast.packedGroup 6 0x1b66118862717462fbc36c8789044a1d5c94d844d07b60d1471f475787c61a2c53d8b4917222d34094873da0c2058477246d990022e4c3138ba317de29ec6128351069e2dfc6cd422184422c8c5868ac90db208c629682308db32c8c34586d927d6189c5d18a77147e2d246d3896d0e791b665918627174629dc51f8a01101e1b645a4473d8c4e29dc51f8a01110649347828d1a8db3189cb0942218442178c353cb0b02f62b5a2f1c03d043e15946138abc8acb200c8478627176a2dbc5f78ba3048a340a110c22115862dbc1228ae9107e4e0c58583a7146629ac34583451f261cf22aec31f0f9a212a2aad08f17de212c42491bd0bf513568038ac6844320fc01f868b0aaa088426a8abe8aab1a2c401883f0f8e4384425831b16c2263a26ac80327d5108e24a949b27b653c2210c1031f950f7649f8b6b01fe3f2a118c6f320fd087e4aa8b0a82d31f1c87592a7109500f6020803d251e28ca08ec50f16050436023803f023a2c9c0868b3b02d2121411888e3166a20c496e8b2e82d30474579810d164e2cec363803f02d2123cb42416991ba238c4168914821b00fc6ce811d02d22b8401f821f1622028c0538af3021a504c2498831193a4cec63f88bf09f626740898899153d0436086803f1282047410f8b1102d22bcc5708acd069a113c0c783dd0cca03c40c88e57088e15d4adf8ab700aa2a7c1d2838087bb04340b4811d164e087c5888af315c22b342278675061f3f5c54f410d823a00fc10f8b1102d20c3c4188e272a5e236405180a722fa14e4344899d021a374c022430f823a05a401f8941043e2c445938b2f166a028c053966316060b6c3ab968113390b6e01086a682d300fc24788dd11c60c340b488b1224105a601f811d043e365c588894105b62c9a09ec34d0685047601f811d027a05a4418941307ba238410f89d11c4e11340c783050146029c210830f20061f14bad951f10f2178c8298c6701e2035408686ad27361ad42b28bed20320e0455f430f9062389c0c7952f060a0c3c22688e12826029c5678af523be0d341d3838101e2267433285390aba15541438cd32755108601f883111c2389c0c78ae32c0e2b4c6ac8adb060a028c053975b2a3e21e42f190530bea319c3a5810d0db10f7601f8169106204f44194169823a04f401f821f02d21084470882d2826389c226818f060a0c3c174842307ba24d426a8abe926b108408e803f031e20b410f813d02d2389c18288e1282611341748423061e0f741a68343218a2bb21a1c41906850f760c780a3014e2b3c57a91df069a0e9c1c080f1133a199464885390aba19d41ee828a88472b6c4f48a2714be2b8cb038add15a62af48f188a1074e49343e287d50fae21e4494893b197e17d44a889750e961d0c0ec81e1127e041440b85d32dca0e12210c03f014e047410f813d02d2028c419818f126a3f0c64e842327c64cec63f89c1084222fe05387571872027a210cfc90842198c344856f09da015a211c11d027a37c42118b25201a2cda211c2e9027a00fc10f811d02d220cc4008935094637c405380a30846347c3c392890a3a2672211d08f13fa2ca45638b232166395464294892902108c45f4df195b62b8c56e92dd15bd05a660088e113a104f601f811d128204f441888d902d2028c0538dd3915a56120b4c1690bc537362238e570ffa459c2b541699062238c46c830b02d252922f1c0a30bc6027a634cdad15cd16e656d8dad15a904f608e803f027a0ae447585b918d2504c40087870a3a267407881130f5931a601f811d027a16e415c88eb18d2504c40087870a3a2674078811329cd16e601f80a7023a04f415c88eb05d2028c6e68a43140a2c9456f8af1159656ec1a683a72a96220c2dc8381048603c47af899d0cca25dc64891370a72054c33a8417153a0c948574dcd823a04f401f82b911d6028c0538c6916462b74577943b15920d34227838101e226743328c910a7219d47eb8a9a98d30474634813c992300842104c69807e028c4018d770a3a31a45dfc577257d2aae56d8ac7089e2bb2395cd770702147464844bda1c22b5209ec11d043e00fc5858b0f15ae04f46d0817bab462ba209ecb0d270628cc4fa868b15860d344c4924d110618ac48f899b161e4e0c9dc90eb0b923c8208ec03f091e3734395848f088a087c05180a7007e300471388dd193a0c3448a84bd091e087c222872b1802389c400811d14f6290c5028b372c562cb45658345110622944508c71085e1f5465f89891ebd04765df872b007e123c10f84451802237448a8e27060e029c0518c9d100259dc847811d1592218401f83a1068a3ef450087870f1214744ce935d01e205ec57f83810bae06e4af0411dacee4b746bb94830a3a2674331811d027a0f4409c828309b608642098aaa9a3f52cc3c388490a3a18149ae8ecb2d4254b2600cb0d1b622c3a5dfc48f007e1cac22282e913fa29cc5948b25158e2c8c75388dd1aba24542518c8518e247e4a4488bf8d9e2dc2395c48f007e2374458872a85b7123c7138801014e00fc22282a701461e1c28e899d0cc64d7408e9529240e1e6409e813f1aba0b6c559970515691cf63e390e121d633cc45f873d1f791a9e299935c843f00fc325821f0d4e284c222848f1b9a51324e2cbed1be121ce0d784168d4f00fc6e9864b043e0ba4461868b177e) (ReplayFast.packedGroup 6 0x2a941238dcd040605bc04e473d864234bc25a87dd03be2dca311d3031fa629020aacbef0c4e105c5d1873d069a188c5318af1046226241128789048a2e447828b4924fa0552311cbef082e1cf43138ba3074e113c1ed86228e7b189c5d18a5f15a608c411287890e7a2d341a8934690672ddc09f803f20e6043424b803f0f9b236445793388c470e9c1188bef0e7a3bc442282450f0a188c83f473d889e115c5a48da712da34d220bcadb15da2aac490834d074e489a14bc34d070203fc491829712b2057c20b41fd817a597c24891d51961079e1ba848d250607f46ec413f827e01ec01f81e7105e3f9449941e783ce124409f810d137e1244722847d229e5b5a0f3c13f007e59dc03d81fd021a4a0c471801d003626fc412802523c2391209fc07b021a00fc0f380bd027e4eec248873c817b20bc05e88d88e7b4a0c47191d52775079e1ba848d250639ac81c8dd916fa163c0b886aa827f01ec09f882f100204340f384910e79079e01f810d11ba079c39ec22517de189c4df928b0032007400d82311746267c955878883cf079c0b89651013a5c5ca2b8d0c827f00fc658807b11b202f4313810d1ab64a2a05ec59516ae5c5c45982ab0f7d01ee03d810d007e04fc2418c5f11c623d440088370bd602f43c4823703220e5a05ec07b027e00fc62f88f50906238ca0080bd2cee5474241926f013104fe05e813f2ba204fc84a43dd9a62084412b413f80f602f401f847d027e22ac600413f807e02f403d847d027e1cf43e688ab07ba2cb23e6c47d007e22ac592473d817a01ec09f847d0e7a189c96e87659ab62b2239ec83f1bed04fe23e803f14962ca4598813f11562cda304c3a115850f7696e900715950a5e49b8cbf123e0f7407f90d4843f2dac48f8cbf12ae0a5c20d815f07f901ee03d80bd0c1101ee05e807b043e2742388c1030cb1174656d8cc115d9087e313807b017a2d7203dc07b06ea02f4086803f275a123446e8915105659cc6ec407b817a01ec4e88d2d043e2afc140cad3069a511a10fc73d229e1d9203dc0bd043e174403d810d11861a2c14089f514d628cc585944116262b0c5748b0d074e493445291e31142104c21587c50faa24dc0378cbf129e26dc3e693bb0b8e20ac419893f0e22115c1228d3f020a0e12419c1d9198e415c3a547cd82e212442054281817a401c140473dab1a323a2f1caed15ea46a457745918b2205c401191368ba32bc459b962b191d087e05e883f043e37c44e885e3299e2fbc53b850595de417c564421f817a087c6d88b0c843f02f441f8915007a2fbc10f8a77164621845988aef159250ecb0a82312b36174422691bb264a1cf44078da7065e141491e93468e7b08947fb9351268d174601f88dc843f2fbc4018d771d3a04fc2968b2915da5bfc0b4d125109104fe96e8565159d02f6086803f027e23ac6d08221017a361c46c88dd090e2e5417340bd807e04fc1108a131b4220fc05e8a6b14662b0c586943d15ae250c1d08f95249a2d8a05ec10d007e04fc6d088eb107e2dec1108a1302d2171c0c784a3043e2c8c5648add0c4e392c1a68ba315fe2374226954b15663684564822114ee280447591c511b2373440082250f122d3405e8c7e843f5c8441f880316de087c5f7856529da04b446a422191d6475a0b4d3bb251626fc00d8019003a5c842b289ca827f04fc1108a13007e21543458b35165e2c4459388330ba104fe110810d007e05a409f8b0f25362e5488046d995e24a6c5ca8d4c827f08840b486d9027e00fc5ca8169193504fe0b48221007e1b645ca93ad100217bc2f2848d000a1e24580823701320e5c07887ad079604ec09f879b0ae51b6601f810d0c4e172c353929b092a3c1c9a546a788464e222e5d3ad091a0ea694d883682d30ea4353803f07520884086868b0db2171c313803d17de05a45778ad310060894441835506a6247c4cd8f2082d308841d4868b06ea00fc08686d90b8e1f340b48add14ee2fbc01e83b3082a172c41f95371ae50046441835506a6427400841698d160dd42e387cd17de00f483088030aba1f1c0b4812d0dee2e5a008c35506a6246c00889651342332c14c83e90e791f364fe8a3b15b62c8c7538aed0c4e220c1aa835316de089448d801112ca2684665829907d20fb439ecf39048d1b6641f883711c6125482443a9844200fc9d6848d10021b645858ae90f1208dc04c839701e2389454a83cb07511b663e686d915de20cc6ba46d98442043441f803f275a1f344008225211e20dc2e385eb0e7a1b648308627147e280489f8f052322576239ec221021a123441f803f275a1f3440088370b8e17ac1f1868b16de08dc1cb80f117de1b64b90855d044a423c83085550f96576465f89530e7920ce3e3812c8f9b20fc34588648db3566c35a8b568443043401f822114261b6459a878f91ce5bcc6d446d984422b345978b110c4e2c9cb0d8a1307c61a2c5d18345107e189c53f8a09142e44fc67380ff01c224a4b8080ce89ab20dc658965e84430884586900715910886110810d007e13544fa8a6b14662b0c5878ae9074e0d147c986d915ae113c6f68f07235a090c6738ce88db3239cb798b952775135684a8221021a00fc26a8acb11ce5bcc5ca928a89ab2d0401f822109aa00f436c47578f1e4c441bf46d98462189c5d18bef298e1b645318e0b1691)) (q (ReplayFast.packedGroup 6 0x1432086c72d1bc500fe023803e80f7213c5504045803244dc63f801902ea166a01fc045025e2b8459392bb008a04bc593807b007e04fc6df8b35021a16549ab851d0a6a36b4581410d825e0114593807b021a00fcb2f816f092a389c400811b133a147461b84ce82df597c5708acd02de267408881c9153e18f488f8af282df1474691965f0f9a389a09fc045025e2b84593807b007e04fc94b8e2711b211344758af3017a05bc4ce8113061d05be94b84c0827f011403d810d007e597c176813e825f0114593810d007e04bc9d6816f1676079c59781fd10560ab20fec03f021a04bc022816f03ce0a9a0b7c48d11ba4eb40fe82170b9504be0b7804500f604341108a2f105e16545f3928322322e9c0b58173080e04bc4fd4221808a2cbc022816f167646a4593416f808a2c9c03d810d007e1e3c0fe8b2f166a05bc4ce86630442597cb318b030cea1642110c0f104422bcc088972482df2cd40fe8b2f09aa598c29a8b02825f39b45b44045808a221a05ed2972852389a022c04500f600fc5ca812f105e16548448b59250602f4839935716fa22dc459844d0a3a14d40b7931d075504be022807b007e2e5420b8da105fe4a5c15c8e27089a04bc2bb85e7133a03c4089948711f2539a17fc03f082e011424682ff2759105e022807b007e2e54052810d082e4a5c15c8d471c4d105e02280a500f600fc20b853f0a6a26742c8d35d14aa2e2c35988af0bd6363229fc6891731105e022807b082e19d48f44417807e011403d8b952a52105c226853f133a15ae0788dd08a7f00fc2f784c18bce04bc46c4417808a01ec01f8e2705ff237410bc5eb025f22bc3544045910e00fc03d810d04be01140e4899d0a3a348c03d803f021a097c3e6804580f6389c400803f021a097c022811b215a2672022c12f007e36fc03d8e2711ba105c400863d021a085c12f81a50a7e4ff49ab8bcf0cc6165c72b844701e204440e180450d124e6c3568ddf14a22df445b82bd2ea62f1ca5d87ad05fe0c5c42887871d2601041c08383048a47dc260453f875201ea27cc111236d105e3da907087572bb46348af082df16e456f412f80f600fc086825f025e046c1d5899c825f01ec01f810d04be0bb471388dd106e218c47a82a7031e05bc20b9357179e198cabc80f10222070c344939b0d5a15bc35a804b10ce04bc2f18a6503c22ca220bc03f00f6043412f83ab85da0ea66b88e2685db07240e28ba11339097e00c825e842f5c5c3f882ab08764bb45b482171c5a144a153c07b021a00fc153859104bd085e2489465003a144a0b7c07b021a00fc09fc3a91c4d01ee09f807b142503f6794864080f700fc03d813f01fa20bc9418595014a456c3e19345003e31fa0aac15f040e0ff208ad0b32d964ae207ec0fd027e01ec086803f022a085c241816f11c620040aa9441162636045874155807a063c112862702aa0bb48068e450f0e36bc3c4851d046e188cafd8e9b114d0bb63138bef14e62ca44df8b25034a42cc6c091f111062ed436883552bb105560aa8ada842f00fc086807b022a03f409f82172a5e526c24a8eaa842f238c80288dc822b03f409f810d11861a2c08a93270d16230c03d813f01fa045401f816f042e51045898ad71b02492a10bc13f212905ee40793ea82ab0554571416f91ea572a0aad1e115bd04564e8862702aa385408a816f074e34620b7c62717de346401e823117460d342278ded07b646ec1c0824504862d2407f812910e63fa20aac417158d045656d914f15c503f601f807b027e045441790731b7e03f45858ad702f62c3a07ec03d007e0434417907311c650a42e38dbf0c4e2fbc0aa816f15da298c36c961320c2165441785c722b63a1c5be87c50d5e04b46798153169203f4772416f97de00fc41790731b7e22743d0868b02de085c53d93b107660d1c83084f91981085e2e3882f11c611345f7868b07660d1c830841519823e6c13091ad07b60db418d80e11f822d24103812902be0fd20b7ca73164a174411583b31f2a33ac3ed877920f6349a0aacbef0c4e00f456d8a5f15be3c1489f9061197e501c88b834b2a6a2dac4078224822b045401f810d02aa36849dd849511c620045748b0b0f1208dc1cb80f1021e389454a4155827e045456b8ac3069a04349dd81a500f600fc6df8b0f161628cc53589f5031e05bc2268487228a54bc1d58ae90a7e0e9c6f6815515f23734359416f822a00fc03d813f161636fc5878ad70c7a05ea0aacdad0a1e14943c293792b72274a08ac07b027e05540b78801007e04346d08dbf0c4e00f45f78115089a108c24a908f269626fc4eb82311e0a0ecc7cd90610bf6098208ac07b007e055409f816f031e2374176853f0e7a20046d08dbf000a1e2411b8115072e0274078810f0d060bfc0c88e570f72111c10b856b04323304573473d821a558a176c8af260505be01f810d031e36fc471952f0846526c24a853f003231fc4df85ff0ffa392c4e4415580f620cc400803f027e04345f781550c7a1134243952f25164d2c00c801b137e0e846e88ef1133e08c41128b9082ab01ec01f8dbf1066043409f803d031e20043d088c30d16055455f8ac7157a4a2c11880050f122b043c3851d02de1144176826082df00fc03d86270c462b1c78281a51596296c5f7803d1692369c49f83f31c1205bc1de873c82df) (q (ReplayFast.packedGroup 6 0x1d7c282c56b0cc90c3e05e803f11ee23cc0088041061e141415c8af08a0b05d40a9803f11e61c5c4d7825f252e389c22682b92a122b7a1f4c03f0e2e47a48be430f817a05d401f88f711e60044020871702e605c412f8169042e179cb1186b5061e3214578430f817a00fc38b804102ea05c412f817302d2085c2f396230d6a323c0084169807e1c5c18740bd807e23dc4798011017a05a46f994c48443007400c801b139505a605e803f11ee23cc008816915ae2ba4a518b0e82d3004405e803f11ee23cc0b48af115a61f24313880311061eac1f48e5482d3004405e804102d200fc4798adf083252145028a4314f61cec461868b11461f543eb91e3197e26c46c382210b8e0f64441852b29d5088601f87170d4d05a60208011017a08842e387c9007e1cec451841913d2289c401816884431f24451930d085a10644f48a2714be4d2ca3d81a5089632fc110880709ab328c6fd8848844317ec49f8809291102f600880bd04422c3401f88f3165a23dc5778a77147e280438b930d0896105c56493ad0bd6393464744c19a960eac5f54169a3c605a42aa8d4b036e2faa225c7df23dd105e8f18627126e3094203d23d0a56366a110c011007e23cc11082b9161d088600880bd0b8e00fc47b88f30d1608845788a6313da1f2440187870a56321472a8ec10f561b44367857f05863cb2110c03f11e6088453d80110d16401c565848d0f610f661ec8659075706dc386422180221f244518413044220044698409055b0a3c3d54221807e1cec00888f3017a171c5f787c90e2e4eb411082ad2b990886008803d261a0f8c3458220855b1504892809684432fbc40182211aed02f601f88f711e6004402087170d1620dc658804587c64eec00c801d003637644eb8025131a00e44e588030f0e4c341104011808200fc38b80bd00222f8c46c82ed04be2e7c2f5955d252e26743598671091a2952008c041017a011401f8717055a533c9c7810d2e1e0042156c041017a011415696f32e1d0ab601f871723ae0042022c2ad008200fc38b83ab0576460c00e801b00890eae156803f0e2e237436b95f9075620dc00e8553000652c489b43ab807e1c5c36b95f9075317ac35442ad807e1c5c46e811f8dae4ce205ec041007e1c5c47988f711d22cc459b8803002205d44d78e45023e02f43c3851d0559047e01f8717135e05cc08f830f891a4eb42f585ef2996588a08fd67f0a3a085a008cb371662200c5258a0d15062bd43458b130c4e1e1c296852b0f12047c57188450021047e59b8b3110061e2411b8af50aba2c4c3c3852b0c4e51445258a0d150600fc38b868b07c60884567848d275a0264b3b883728020e5c2f2811f079619ec09b8ab929aa1dbc85387cb16cd08863c4852b0a5a189c441923d12e2266c94f41fd807e1c5cafc831311b9010601f871700820bfc15181fd04422c447638acc85ff124c46e42a3aa822f8a110c03f0e2e010415181fd031e0bfc11088e11935088644e873b044220b446f830510ee21f43e2861d061e2ba49648ad6861f0c3c55f92c915790c3e3138883069a2b542938d5317d50bfe020803f0e2e1cec151889d03fa20fc110848511b90ae63e4803f0e2e3214b3e8ec0854700fc38b804103fa0a8c17f82b9105a3634a6742b9807e1c5c15c94ce85ff029c7469412854700fc38b8941057507f6020803f0e2e123c46e4041807e23cc47b88e900822cbc59d8b3515e61f24153803f11d2010459d88f3166a07f45974175807e1c5c3568ba10ebe198a020c041007e23a447b88f301461c5c151849328262004188933b02ea31fc2bb87fe855b00fc4ce80f124ea2b8c57a8aa1077e105415641758546124c020803f0e2e504c188830d100223a4479912101320e5c209839901e20ab417f8b2d0f9e05d217fc03f11d2010415187170926504c400830d2242104c188809907320e5c0788e19055b00fc93a871715421e1c28e86630cda2c1497c80e70a890a8e020803f11d223dc47982a3055a04f417f8a0114ee141456e413d95be56ec09e42ff8f9200fc8c696250aee1ad4b11413d807e1c5c56f8af1027a2b2a156cb3115c62b3c57a8b37069a113c1d3872a854700fc47487170146010424796770752085e01f8717133a4e343314041807e23a447b88f30082468464d821715ba309c58642178f923a7c9d14041807e1c5c10b941306220c34400849311d223dc479912101320e5c2088413073203c40a9816b20b6112c15e8041165e54c459d4041854601043108b0e80830ba4313865900822fbc69b8ee50a560ab453b9187156606b48538b7e855b07f444188a518e229ec1a4916485472a0c5898a0d15ea2cdc55c87871dca14b429587891a6e5ac479c4217807e23a447b88f3042e2cbc59d8b3515e61f2415182a7a5922b82151c217165e00fc4798b3511d207f459d4217807e23a447b88f30e76085c110c22113ea29ac56b8b0f15d22c4c82f8ac28443533c1108abf157a553c96442218c4e2fbc1108a77165a2b7482f8aee8443220c6c38e9d069a1f244018ad310922ed48924217807e23a44798217161e2c340fe8b12842f00fc47488f711e6401c5678ac9157e59545654175807e1c5c4518175114107f601f8717190a39540bac6b508260a8a0b7c84927de449209fc62707424dcc8308f0504622e8c5ba412f83d6) (ReplayFast.packedGroup 6 0x63a0b4c117023e05a4251803f0e2e1a2c0ba8407054d05a6251803f0e2e1cec461868b0ab62b3c0b4829717c60a8c0789145031f302c4ce86b30cda0c6208fc83f022e00fc38b844503ce0114446898a822f00fc38b95f90dae36fc0fe88dd022e047c00c842b031e275c63f94af0f6a4f2a0c7c4a30f4200fc38b86d703fa4c0c46e844d022e063c08f934b0032006c24b85ff141610541d991cd2c6e0ad479c84ad04325bdc18b83cb0519047e08f803e822f0abc42b88c0822b004401f88f311ee23a408b813d022a2b7c59b82e715e1045600881170b2a04f401f827b0b8e23dc39d88c30d1609841f48ae915a6298c4f681151362130457386111cfa147494783ab20fd09ee01f871704f50b9e17392c88847184471943e98022045c1308b5105cf1f147434261807e04f42ca826107d21d7cb114261827a00fc47482e715c60d1c13042e7807e23a447b82bb87662bd2130c03f11d223dc053813d014a1c5c941849715ea2c4c0c78ae3089a105483e836b20de0984550821915720c5c1e5828d050a015411b8d05160904f62ca882f007e1c5c5d3965d0d665d3469d4117807e23a447b88f300221c5c08b813d05720a041738b0f15be2cdc53d8a4315e2108c20c88e3100210ac1d98789249e0aea215c01d2a010b9e0088117050200fc38b82b911d204f447b82e715ea2ba45698a63145627b44eb93ed1002045411294eb18490a0601f871705720a0408d825e85cf00fc38b8011022e23a409e868b054e0b9c203c3470766106401f871705721e8434590b323c6567417681a5184a27d408a8953128e0db41b580e12dc20e0e0af95d285db30949dd42e78d1600fc38b88e9027a0a9c15c8b131c8a00fc4748a4b15060aec228831b04c10aee01f93ed100212540d286270e76230c3458bb50f1212ac11b89f31a6d0a9e15c83750e7627a45138a5f15c62b5ca3d934b054e06949f688010a020ecc8dd844b176a00145b985fb134a292215cc83128250a9e52f89e911861134471880110624d2c0d285010896478c65f8b73129626c44d2847501260c6c2608a48827b00fc38b844503cd045e01f88e911ee23cc0088045022e04f459b4117807e23cc47b88e9008a1c5c3458175050206442cb8117159e2afc55e82a721ea20c45f692c90d6a1f14356958501aa2872153c03f0e2e070c69986ac822f1a2c01f88f311ee23a40228175050203c408b8af515a60d3415390f51062389c2268b4107010a9e01f871703865ae208bc68b007e23cc47b88e9008a05d414080f1074e342401f88f311ee23a4022868b02ea0a041a283a7007e1c5c0c8859701e20e041c1844d046e08fc7138aa710621ee49a5933d022e567c2894297874e34245714281807e1c5c605899d0cda1d7c981853882eb1e8439d88c302d205d45108f0c82eb0a0414b834d02e90a5e1d381750832113c8598ded19ea1f841fb83f90416031c5d9417593d2289c52f804115ad05a65678b1315ea2a0c5068a4b15c6189c22783a7069a46ec9318381048a090c08080ff16fe41fc255901d1946089414b80bd8b5a16bc6934045888a559c9178e45003a43d400c89d72516267c4c68039004a01244ce93bb00834c340ba4011817a010400880452d2a2cd2022c011165e20fc022803f0e2e0aea05ec011165e00fc4798b3511d2011615c8b3a80830044020803f0e2e597c02280bd05da2f8a05ec0110082597c02296f315c2043468a404580222cbc01f88e9167623cc59a87c911ee2bcc15380410022597c248803f11e61c5c9c44011807e1c5c05e804505ce004494b88d88023011401f871700222c3456e8169271e2772008c045007e1c5c05e82e7031e05a4008882b224e237a008c011008a05a401f8717271e0ae46c34169808a00fc38b80bd05ce004446c969502d21ad4b1242e7817a010401f871705ce2f8c176825e85cf011405e804105ce2c341108add021a2772173c041007e0b9c1d48045008202f4173803f07b2101c20bd35925d64d2a203c6271c290f6601f8717271e04344eb43a9a7764d6457442e78022011405e8041007e1c5c1d4810d05ce23621d4c3a915ae2b0c1a6844f068700fc38b8342875300fc38b88dd094611348a283a9157a189c251803f0e2e1ab435a89c48753189c1d38bef21a20f6c1d4803f0e2e44dc273923d1105011605e8041007e1c5cb798217008a2f8c46c825f173e55742f5899d0ce226aa022c0bd007e1c5c02283d923ae2bba1ecc045017a0104b798221007e1c5c10b8ac900225a54596930d165a2c3453b8a3f140205d62258416808b05d40208011017a011401f871707b25a548eb8af087b302f401f871702ea0104b7991d713ad05d60208011017a011401f8717042e5bcc39d88c30d16101c2e3969514f6290c5028b0f290a2b2c44183a7075248f429583d90cb226dc0808379125620640ba4407a776376400e80190036189c4cf898d0072309420383a9a3c60c3c45188a108561b3c49b430f8faa1f5c49b41758c4e48f43ab852b06f61962022c68b007e1c5cb7981750089085e24688dc82eb00fc38b8c850d6a50da0b4c03f0e2e0ea2022c83f106e011423e88de817b0044020803f0e2e23cc05e817502a60c3c0b48add135e097c94b8e27089a30aa0b4c03f02ea1c5c0b9817104be05a410b8ac90bde179c7139623089a))))) (q (q (q (ReplayFast.packedGroup 6 0x645e888c90dd21bfc22689b52bea4a2c5aa827c8c9b007400d80191a42340468791570c9a113444195f506ee4a2a422c33d0f2a38423cec5c10a3109f613e89ba84ab142c538419790c2213c4df801114e2065c33e879d2465065e00e801b003209544e1801d0036006402190f5108a065c9194845802229c43cec8552776221409e8e4484ab09544eb801b003200743ce8dd91dea26ea3cec25513ae213c4df88ef047e485c2268f9d11b5095642789bf108a218400d8019003a0954012879d0f1e5bdc1148c030a951e7600e801b0032215c42a93bb002229c43178255008643d44b389c90f3a149c62e89d92466335c94548579212006c00e80190092010c44d83d31bb6386a422c891109e26fc33c867d21ea259c430884510ad21869e388552776006c00e801904aa009402392b714e1215e42a801d00360064021896722060f4c20b4855901219bc4df884f8036007400c8255004a011c53886b7110a360472248458792120c1ca48098036538a12ac84f04aa4a2c9dd801b003a00640248043108a27243ff880913ae26fc31388550cfe48cc62093c70022486c53848558036007400c8049008621144e487911bb5213e42289c90f22006c00e80190092010c42a48458a1e011c5388629110a483c72248098036007400c8049008620240088a71108a213c9dd88851c8a18a435e88551a56272242ac6731bb5213e404801114e20954945801b003a00640248043109e27243ff96b7137e0454919484f8c96202412a928b002229c44b3801d0036006402188172dee15048669233171a26fc3758dc8908b20243c889c9002229c44428e45106718a440cc6bd1a5520264b3801d003600640218809102f1e4c5ea48099c36011c538801b003a006402480430ffe5adc4df873524661adc64c93bb0ce62e6a12ac01d0036006412a83c92429095600d801d0032205c12a83cd0092010c40493bb008e386c3ff86730e6a198a404c8092466006c00e8019008e29c464c86bd23e91ffe33c87fe902f275c40492330762007400d801911da29a44dd8a810a95202600e801b00320f3c90a47ff8f2244c23fec07d05564d7a3eac01d003600644658bf50dd2144e28993ba8f9b068437247cb8d8e2cfa3e1c0e50c851ee644083b906d91ed696780a51dda07e63b68775033607e23d6c57b102e1ea231ac345110637441bf86370c6a443a3c7c9090cf230123afca6f00222a1a3abc629247e1cf61ae88828e6f1bd4375873395a20044562472d95a21cae4058da28e2f2cfc3778b1e8e1b189c58546d99faa00441d246af957e4b1456746a79ede55aca9046839dc62b3a31ecef12a860e12311cec5167d188658f87cf163117fe7518b088bc7143c58245d18c363a522e5cac508b62baa2dcc6bd15e9166e7d98ad68b231c7c8f94585ae862cfa276c24d09d915ae6118ade8acb1f6c7a7455b808e2c822a9cd7909923cd22a2c5210a4a2d2a29fc4e90a5d143653d8a4316364ab45924501a0162c7c35b8b2889833d1c1c983910e3e1c6c4c344ab868a2ea223ac883222e0dcc1a58b6b084e32fa225c44b159618bc6ad444b8dd60f5c22590830721112e1e786eb0e76352c69b8b0101e2390c33f8e39037e13240ff40d185aa0342222c1cb07b1105e1458289066e08ca203c7d91c6d0f761e8805507ba0a2a1f4d11316350f6639980110e6d0eae0f88e768753004403143a58c52189c58443438dd6161215ac6eb05690b9e31b888281370ee41a5809a856b349c4fb874309fe36ea153c5e50be21dd214bc0c303122d92140c33f06020c14204427b8c522c82130c6650222097a0fec3cd15a20d141eb8aa307a62bdc4428a6d167d079e4428b3e831f2d8c32241758946589a09ec6bd1931047e74f8ad8822b18bc90d4045835606a41c0403f8dd2004401f8b2f167a348459a403f8dd2004401f8b3f1662348459b403f807e1ba4008804510de128c3748bd10022293c5688b33165647aca128d5d0f8e15043c38565128643ac2fe812d2956212c28482c50646383c29740458e260114086cacb200e2c3a022c03f0e321c54389873b0dd201144818d2115922c3411086271d86577421c847903ee102418084e0808b00443458a11149e2a1c5688b33162a53dca5587c7128633ac1a28dbd23720db201fc6e9002200fca7e8b3c807f1ba4008803f16722bc45658681269d00fe374803f0e2653f4374801114222a1c5688af7162a50943c387270f1100fe3748011007e53f4568403f8dd2004401f864b29fa1ba40088a11150e2ccc57b8b2b29565094b31878721d6144428485fd0a5e15748fe93d0807f53f45278b331656159458a4011808e00fc38b8011008a04344178595027a236413d8a12821b0114086803f0e2e00440c788d911ba20c4b2f849114250436022803f11d2043400881150502284a08bc3a5153d0456022803f11d204345708acd069a23dc579844f06862cea086c045002211145174045802200fc38b8115209e004408a811f007e1c5c0228be5007e1c5c51e9359085501160088115023e011401f871721ca043446c88250855011601f8717008a063c5f28d86808b045c01f8717088a079c5f2804482d30b7c17284e0823f004408a868b007e047c08b818f02d207f40ba8f31082e0ea20fed0e507b1063e01f871717c60a8c12f81c9038a) (ReplayFast.packedGroup 6 0xee44f7877901360dcc0c69150935706fc0de8396934b2034b7a8848933f2d4457545079236141c5b947d58f2a1f524cec7bd0bd61f024c9c1cd003100de2148036931f0f1460f498d891248d24c5c0a5014e12724b2c6b7164125563148b1b163e353c57d449f99be2c020e2c40f0812071424f49418922123c00c49358e620062499c34524a524868f888a3114a35ec3f29390922b0acc20748f9958e3adc56d48d592162de231bc487090a18da349c7c91d821a4c45448d389764ef245fc71f24b122de0e592d291671af4584430ba68a0c2c455c47b003109de13b84e4914f020c37183372e9d22660e68ccc8143201459a409f9632250c58d409d813a028404f801891234e1c23d84e0911b06342af487387aa19dc44d486f8cee044c3338f490cc9219e35e8b2090cb1af458e48638dfe2c7a430d0592d662d2242bc90317a6137a42ac8c71679202626f84e31ce657aa3eacc871759196e16983408ca72b5c1a68ac28a2719ec02a865a88572bdc0088aea83ff01547a381131a9207040ff431da7fe1cc4397831c877b231c17e88ca87770f445fc438580321c8482742ed95a245cc56142c39212226a151c49500310a7e36c888284972bac77a8aae8443143c54940638c5e1a62024d2a9032d00e638e82a2803b1f1c57f401b86de0dac0c482cf20ed006600e801b003243d44b3831d143a329c01c40438b4a190201cc24b278e232c01c82c305d900e612593c711961ba414f801b003a00640cb82212dee18dc12593c711920e143c28881063a1f544df882110022f142158bd91196455c024899f0086263401c929d0e124a3c4da8b4912720324031896d12a22a1408183bb139218742b793c109fe23fc69384f51c8a1b3c2c143bb809a5ad21c2c2212dee092c9e3878b003a006400d8bd91196267c4c68039070a4eec29587090c990e161258513278d0c760cb965f04425bdc31b89d7077a092c9e3801b003a0064024899f131a00e487a823f08b608e41c2919511020d4461e879d11921e2c3748653036e20849dd8b49127219a448d89510a4213a408289c90cda26fc32083bb063a3dd231bc01b003a006440489bb032e597c11096f7076e43d44b38855287218da42ac1972cbe0884b7b8019003a006c1db90f512ce113486c83452ca520260cb965f04423dc4b7b46378c6e28723cecc29103e175c3c6464d86920d2c48f8a852e56369a31bc477072d09f62eb8992844308849e3824b802229c4314801d0036006413e4221804a275c00e801b003243d44b3824b0441110e2d78cbf059a00da110c01d0036006401c898d133e065cb2f802513ae0884722841787662f5a125c44d08b6594a110d0f5003a006c4b3801908862874653801b00320074501844321ea007400d89670032092c6db8417137e065cb2f802513ae230c8ab82210fd20ecc3ce8a71253a1932221c417137e065cb2f802513ae230c00e801b0032267c4c68039074e116c8ab8221088610ac3f48345242e37444648801103e1e143ce8a710c6a4a748cb88fd0c6e3c423cec8ff0dae018c46088770826427a221cdb513ad105e012879d13ae007400d801921ea259c61e88cb0497329c50e4025832e597c00e801b003200941d0844314390096221928b082e00942098074822b163c3f786db283e3592012c417022a092c4df8025278e231c3cec6e90dea0a7e12f93ba822b00949e38115102a088208ac24b137e065c01293c708864a2c1a28e631002007400c801b022a0a7c4dd89b52356267c021898d0072259c3ce844d10aa10ac19e880900c6391440f82871cca24fc10c836b085e462465f4855804a202c9e34809a65e507a3cecb850c9b4eec289c8cb05871ba412f429f868a46ac00e801b0032267c01c8b551e4e11946618ef11cc62f645a4812912c606bc8ab824307fe3834161829e8887092c4df8025278e007400d8019088657d220bc01b003a006491983d1022a26d40cb804312ce0ea420b4443889a1f5208ac24b137e00949e384a3003a006c00c80390d161bbc5ee8735118e113417e95f525160d148cb8eb71376045491983d10886286421c8c572bd9110e37786b9068739947d88a750e89045600d801d003204542894025804a19344e4801114e2092c4df879d21ea0044538824b137e007400d80190086162c1e881470cea03649dd86b71a39009632689c921ea259c4ec824b03a22024919801d0036006432689c9141643d44b389d92516092c4df81972cbe267c4c680390686110c3ca93bb027e05ec0124809a516004453889bf0036007400c8049022a4eec9ae86e924d91e766549232868743d44b389d925160044538824b137e007400d8019133e263401c83dd08860cf49dd80250d6e0d0a326c01114e2092c8bb89be849700743ce864d27760064125479d8c9a4eec3898a710f3a27244048671260248ca427c62922652026326880927751e7600d801d0032012402190f50cda19a437494110cb62f44012465b8c3a1e542b9464d803a006c00c8255278e0044538862f04fb282c4414255832e597c00e801b0032010c4b3864d139209f4293833d04aa0a2c1e283d1251648cc07d8dd10f0e231432d42558c9a27240cb83a904a9193600d801d00320124021827d067a242c30e87950ade1e7443f427d803a006c00c80250c9a0884405801d0036)) (q (ReplayFast.packedGroup 6 0x19ec3b741358cda314206ac6ef2b1d02d61a38adf068a2b2c61688eb1672240c23b91d9146210e445788ad183e0e3c06a81c31c760c2400c809d0a1a0adc040807d05a605dc26d822f1c463b4c09c81350a3602d4776450d8a2a1432616c47723b228c421c94c909ba137c739865b05a6020c60f8d6101aa027415b92b30fde4ba428a49118c961cec375891128a5302e2358e631199127e18293b487af06140c687448177221405d8b1b166e1af41eb849e8983044c1ea84c097f3044c260491180222c6a1ebc91107ae112e2558aca87af2fe41eb843587aa23c4241838f11ba236c74d85f119390f5e1eb867f17f20f544428b371672112c21a9497183e03c45928fb3161d10d633f8bf907ae112c58783d5110a2cdc48481f71816525423b89f7071e138c21a93a8981718bc7834c0182b22dd2225c3d5110a044c60f84c129310f5e5fc8e430f1e23c459283d708950e8e1d18bd697f33d64578842901762fae91f8b1a8133026424688ef11ba236c39187211939244605d8b1a8aa71a6434b817d09d62d921ebcbeb0e760f5c0238b1b0c522fe44888e3100aa154c6ad8aca97f3011c58d86b7093d2fae54e804719522c6a225c44b161d1e5e3cb942e97cf3fec59541df83be1d22119ccfb046602047564737958e1cdc561483789220062208c48d042e236c2f89401106e4da41869121082210f406a817697cb1c7446c4bd5a016323a110cc950442190216bc33b05ae3e425e7d58915e92f360df9364975b4cdc5514ba78e5e4c825d1c82f106200625d0cb230f8e2c925cdca97158a52e45574b99a1c22bea5cbcad9172332a45474839a7e620e25c6c76114052e2e36f8bd2970b0cd4a684b7b82720e525bccdf500312dde3148aae96d3020403e86e3250d2d9e561862f15892d865728af71dea2aea5aecaa517622b025acc33b1d592d5e05280a310792d068c18a8b1fbe0a8a598c347154d2aae575845515b1035e06b809c95174f844df929a94a3236c0e688d8949700641ec882d173929261a3829e946b06542054a1d95522ec45734a1988ca53fa50bc311060621da4f9c8f11469266652f8a270129174e2e9829d12ea266404a87052bd1277646e848700311ec60fb890b09c903be05180ee881b3f7c4e4438b866a1214271410b87160ee45458ef91dee0e644f9810b155e1034553909b0906410c2418ab10c96414455c89dd1b4110360858aaf07162ac41dc8a8b1df23bdc1cc84771e6a2ab4375862f0f62476455c86b9114a1a64209815308191ec61cc8ef707722a2c77c84771e6a2ab40858aaf1432285c10a87b0942f3be477b847702160ee45458399142d286618487b0942f2abc79a8aad04a21ec61ca809901e2483455d410b87160ee45458ef91dee0e64008909b154e11dc3d8801f021630b450b83948f630e2c558801115763bdc77c909b154e11dc1cc83b915163cd455686f50d1627cc50e8a49279a05ac3d88a191566004468b8aba8f6311dc52b80031cda2ae43d88ab294930e2c55880111df2426c55384130872453455c44d390f2134c43a4a1f8f9e2aca50ecef90716004484d8aa71dee11dc4f98a1d15720e641dc8a8b1e6a2ab455d8ab1143e34e250ec9012e75286671685152cc927ce1c58ab107323bdc77c83b9151628640088abb13e63cd455686f51e8528664f98f3515622abc55686eb13e6286455c8a4121362a9c21c8a1c948323ac6d08e9b145f270446d4a1d946227dc959810b0721286635c8745114a32d40e8841313ee2a9a1c5cef907323bdc1dc83a10716240c55c890b156a23dc55d8067154e27cc54581f713ee104c21a84371d364e9c1c7810b143205dc50e8e5515652876aa395e7071e006464e87f89433104410a8a17861209424fbc4db1f024ea41c7438b951607dc1c589f309c6137c16e93a9071e27ce24184771576019c553438b951607dc50b8a0313e627dc00c86151432044c556838b010201f419d86e509ca138c00892b5089a2aec6db90908717280c55c9547155e28741c584de943b1134241929d1575280e5018dfc94332a2c0fb8a170d6a2ae450c84df08ee32d45534a19951607dc4f989f70032185450b92b51432113424184b9157636dca504a1983422a2c0fb8a1909c527de5458a1703ee120408789f709be138c0d08a1985ba4e9c2244a1783ee27cc50b8a190032120408784df072a287433d8ea5028e0674076801f04a128760fb925b275d286655c81f713c2295c30a87770ee619c437487150e422ab49aa8aaf15761af434c8697114a228494e83bd0b4606c45e64a1783ee27cc4fb80190c2a1ddc3b986710e424d5455d933509be10e4505cf07154d280e21f930e93f7230425c890e93ef07dc24088570dbe186c942877293e70cd4a0549c998be4d644e44307890636849ac88db0e420c1c00c49dda4be20ac222839093b307dc4ebc67b0eed274e441820d0f1527465808aff2c32433a0ebc74503ae1d0a4e5c903118127263908018938b42248728dd70031270e0e683d8937f1c844df49c18be20f621a0c4df09ca0c141a049bf8e4600624ddc9771925217642f885d0eee07043b649b7904e20a400c49b5940e0dbc4f783730696109c8a849af926e3f6c8a84475875e08a448c877f140e0dbc2d68509110211d2446c0e707721f744d7864525f2220444649af81ce) (q (ReplayFast.packedGroup 6 0x34b456f87c71a8e27244df8d3d11ba12f446c4d4791d200e456b909509da4722380c1f7078e138a25ec5c7014a2af40088add173e179425e8ad71a8e4c8c3808a8e9a8f2b743e38701151e19ec877470195b218bc56e880313d2297c441835116de08946c98701169912f6331866d097934f647489bf1a7718dc46e4d3991d21c7446c880115aa2b4c0088ad915ba27a452f8a271a5a2b7c2ae902d1a364f9c5478d770a4218a45d48c9506920d2c35f8b649a5b23a469644979bbe2ea2018cb41104a1fa401894a514a2125a69ad4691e0534ce2ed82f1127d34be24183c509b9009619e861d0f2a211443f87e90fea000c63b88d503ea17c47c884e106260092696cb411a37377c0088d1997522b62686c6d10f852e762b48ae115a6080457283b3173a406c4c58c9384b227a452f8a27220e5cb448c877f169216b423a8c750a1203a49b54c83a7be277a4ddc18713752e76569820115ca189c5da898b222e220c1a592db133327a452f899916fe25a4123878a93bf47c4b1e42ffa27e406c88b891d13162d2417f806b0fb614447d485069317117c700491d90261aee22e88c885ff2dcc7c995b906962472100cabd0402029c051849305fe43e49b442018ad22b84569889515be004456c864b0abe2af44f48a5f144e26fc46e88d9089a0e1424a934b0b8e1794a47898b0d6a1dcc3b681d10cf608045478179077e1aec25989df0bf5262e56e8adf14be289c6938d1d1b7a250a44ac55f157a3f7c4df88dd131623622b4c55f157a22145718895002223bc56c86bd0ad244b44df88dd173a262e24a882b269515a62b48ae2912b221457188950d7a324a44ad44f110a2b8c325947b2c525254b5b8d2b15a9157e2af889d13162b84b038adb157a320c44a9349172f23c4971848311b64a544e04895912a120cb1448959a7a2e5c1c88895111e19943989368972f00440898b969907157c44e898b15c2581c56d8abd19062b5c39a8047172d324e0238ad88e6b0f3c33b81131e6a011c3338f470bda073439a4c8395ca2fd42268c99151e0f3cba4839096bf4a040f14a418df64a043a249af8df64bd24c5c55f11121d5e44e88868b371d5c918455f95b62af4571888515c2157c2cd8aa7220e0edc68f8f052c360edc63a89e914be289c3bf898b01ce1df43b3c5090a1e31d468f89e914be289c3b3911722a11d9e16782c906d61d9c028498b876e41b41b991fb22a1166e56f8ae315b6166c572801111ce2b6431486b71316190c0738a8f19be2b544d7879500aa0ad456b498b9fbe497c1e2848318be20ac1c881cb0049166e56f8ae315b622145708a5f144e166c73a83b315a60cf49568ad90752262c520936f15ad166e571888515b62b7c52f8a270b360f14480833d255a2b641d4898b15ae29049b7839109ba138c08d844103f52906480844d08fe12048ab801915ba1fa4740498b94be289c9568ad9078a3eccb2380f115ba29641c887e909024a4c00c459b95c6221456d825913d2297c5138ad30b36262c56b8fe307962a3c5f8919c93172b6c46189af0a1e190489986b50d6e2a3c56c83cb02264dbc1c9898b2da526be569825915b627a452f8a2715aa467454781ff879619d40ff459b91023e4c68f947b0c5a220412c89e914be289c115822316c63fac7af8979197e1b143248367294e324c9b7844d24d212b22afcae315b62af44f48a5f144e26bc553859b0abe2204314862d28f6347c56c822b044600447af8ae5130629045698f9316c615943bd4a4195c6221425183c516be03c40898a8f294e039c21981850255166e56d89af154e22145708abd1cea0ecc569859b15ca13b424188eb18be320c520459b910a2b8473a839916be03c4089859a96bf42141c9455fac363c1441f89e914be289c5af822b12522614686834b01c23ef41b6855f0d6e10cc6408ad9233a2b540088a8f15ca346456b880b0dea42a2686ca5f2c362d7c513818f06be220a5afc9e914be289c3be877f0aca14245af8c75869603841b749af910a2b8455e89e914be289c11483b71f0634345728d1f2c36346c63a8ad7188e03847c183b7045224645d5877f0fba26ba68fc88121ad31d641f89e914be289c68d8a8f1a3231d268dcc95111a246268cc1130cea199c68ac51d0ad534361db90df15ba3e0c55e89e914be289c0088ad90c52341456d86b72c3632a45d586411f7a44fc4d74d0591d20e148728d03937e2372283c77d0ef6088c2834cf590061eaa675d7212bb1154e01585528c6b0e8431a49d59f2a2752208c011082133a646196aa852f00ac14b4115802204520b9c8852f01059e02383a8806f0ec401b409d82ce02720b6c16d0139046608c809c81d703ac04e40ed82e60272010c02101d905de0108176803f007c0bb4cd7892a261a669ca97247e2a822dcc5b915d53336ae7923e996303c43324ca78d6e55d264dc6292195324647b90e513912d1602a8b448b0b1c5c2c24c8780ce2b6263fc8c71fda544a634c0bb153931463148aea832f0c74b78819698830364078814c81f7571c32b8ca101f62a4a1c2d0e5092a0e1261cc8ef186e12442478384986f23bc46e88db106226fa457c45b15d11f2e7d28af6893f139424f84de8edf1f2c595451b8d8e325228ac6650cd619b429c450da9f20062221c6cf08525c2c49f931b12b6110c0f2422f83ee) (ReplayFast.packedGroup 6 0x473231ac44d1d720cf444e862301ba320c485888918961f144648bd910024b0ca5087cf0752185453b86211a3618d434140dd81ba35ac6c9417f8c521af43f188c711960ef48788697036217540bf8d4c9ad71ba475c890b11121f1444e801107521c6438a862300320cd46b5887681bb07dc75c890b11121f1444e8d930022188c1d48d9701020cec6b8887701ba20041898c6d0e022d543414d979b26004444e862318963ae4aa387730ee2186c3388083103200f40bc86272036345468c4d93913a36362cd86208f47143cb5b83d50c5214ec75291ed01b2191a024d699174e012234dc8f31bce13ce4df88d882ff017436188a502fe1a6c34c84f30baa1e8c2c08a3f1ffd35e63f18e611af131b63e78adc81c710c407188a5030e31b26c3c88f072135e61de8d4c81571f3c3f18a3f14ee28040558adc9067227441986209aeb23d4b484d738e521c9400c4d7190ee3a0441e4d65913a414402386209aa70d3c441461f8b76187a6a6c7cf0fca0cba69ec7cf164534e633d925a9a331f3c3f28a7713bd3456384929090331f3c58644359a72345468c94b3143e0edc3f6839d0d065adc4378ea5086a011c31083a5103121be3e78afe886b09947cb843510dd34e668c8d1529662ae4b2d83b70fda5adc8f34d1b88fe120400c4d199a322ae41d78af49a33287c3e783af15dd345668a8c83076a287a68acab919270ed45504c838f9e2a6a623c9bf11bd05de0bb81c3003d05deb0581c302ed30a6a0b8b91aada26fa513c339263d1e0e65f856504561e0a4cccc29103e48da44acd7b190515ae87d8920829327a452f8a2702922b542b5850f0ece5014322479b80da16bc2d385071f0a3afa3b3c50f0efe3204114822b04463d7c4968cbf0b5e16a4324855101ce013a3abc6711a2917a62178e67114515ae2b5814915aa143c0748adb0d9219222b5c17515c2052456a850f0bd22a3c44380e90ad619c43ab8ad90c521afc32047578dae1c4c93945e981d2372c899818d0f7115ae0a48ad50a1e51ec322455f87420d148cb4505903e1772193c345074210c472d88a485ff23d441288db11b21eec2f4863684ab0f1c3d8414982920bfc553879515be05d41d48ad9064e2b945c8825515ae2b8c3178d18864f05243ca8adf02ea0ea456c92b70ad6202c56b851d118e1ba473c8d3c85ff05d40a483a915b22b841db82ff06ea157c193889515ca43ec2828c930ad31c149704505829205d457083b7064e246412c91070efe16b41d48ad905fe0dd42af889515ca43ec77089e914be289c3ab801b11020d241a58509123e19344cd87051a2e232c2c08efc864f05240ba82590f350bfe0a4817504b21e6c0ba8ae1076e2af46ef8b83047e35540da8259144e20fc88393730f121e2c1b58ee104c61764252832684ab05d40a483a915b218a46ad8d1a849f18749388025917600920a4c24f15ae297c513947b04aa05242b4891904521dfc2888c4701d21d9a0a4cd3915ca1d5c571824f15ae09546bd947b11060d2c1a48d5b05fe2af480d85050a822a9c0a489991a9a4c2c33d8a8e829327a451381d103ee2a3c0739133026214240a44d4d878a240ca068d4d26964a1424087750c2e215a6a6c611054e1dd442286e917a22b7a12ac75715c605d4570824f15ae1414a3d8d5b05fe240c55e88831a722b9473a83b706b219ec74d81f7154e1914a0684ff0846095269cc24f15ae004456c862f0a0a356c68d8ae3112a2b7c68cd11d1a31272647b84ed139134664418c0306b6228a44ac8f3112914161278ad70abe0dd484a424f8a8227a452f8a270c962e44572824f15b6157c1ba8d391bbe39847fe8883040218ac9bc8feb20f21e2a127cb9115ca05d4570866d049e0dd468c86a71d761ba42824d2d83ee242c1dd4d19849e0dd43368ddf0eae2b8c6ff8d18849f19b40ba8ae1049e0e646968e74849f2af43368a5f144e093c68a8a8f0eae2b8c6ff890315b2039c3148c9511061ad435f834b19e6063c3e291d306e51d5e0ba87569a2b0f1c5fc424f8cda2e4468a8adf0c3a2e44572824f0dd21c7c46889b702ea351e4438e132665093e3368b9115ca3d9433186650a3a14cc08d81192696093c6878add2bee26dc10c8cd12b093456572883f1016333646386e91a2a198a5c8cb911a8e1c7433186651b1623a457188f70022333456c4d4780222b6469ec55f06ea125a5c8c01115b219b433a8b9115b50c7631b831d11b934e60ba83a115c12e7668e86411f7a454a17fcd1b15ca157c0ba8ae113d2297c5138ad3173a0bfc47f8ade85ff189c1d982fe9a37157c55e8d050071270e0da88ca8ad3039c3218cbd0b56311a161c3c9058512f62f489c2892b4c2437a8f3d131624fa0bac04715b205d45478629092a32520bac04702ea2b9425e856915a627a452f8a27110a346a2b4c5690cee2af41e78d2d957a2fe42af456982ea2b9402384bd15a62b5c4f48a5f144e22142b48d1ba6322b8a0bac04715b218a468d854b0d7a32545478d2d11de390c5538d2902e934b656d840702eb05d456f96b715a5346e0238ad9110a2b8c35e8cdf15a912f656c8629097a2b542878885241e2b8a25ed6b72d75125635e964a8403088c68f9116807323a425e820100722b5c8038b9c840312f447489bf11ba236468d8375092a08045cf8ad71cf234e225ecadd11d2)))) (q (q (ReplayFast.packedGroup 6 0x62e024964d06565c8462587e30a0a0b9c96d818b114a0b3c2168d4d010a117c10e88cb030a1ba4b988c83218634f20c5c89d113e062c39d97468317227403c87ed00925934195850503b6188444f92db05ce5c843258d3d24ea320c1df818b2b3a252422f837c8657227403c87ed009259346258eb9107e2064293862f0c6218cc31080112ef25c84002878b0c460bec282898b0fca125454289df1b4e5ad42168931114a013c1df8894832f188c008819685cf0124b26889d00f21fb434183a711021f8c6a885051992465c8cc87e125e20cba0edc0492c9a1f8c361868d077a232c22f8d4c83170124b26889f2b3a5c846258eb9107e1414463881511961f9422f8185112a076c0c58c6a832f18a43104185913a01e43f680492c9a0efc282972118961f8c75c883f14ee2dcc4ef8d7b12f2117c0ea88cb065612ca055c8ed26fa2e9c0cb40a980fe186c2df912280f32274026c0471b19012644e804d0fda011c31086bd1d7201e431180491a7a02a465a81748153241c9be89bf23ad012644e804d0fda01e431180470c4218a475c89070e7640340ba89f326fa11f48eb882b0092292c22281c71f1e356c3414079913a01343f680470c4218a435e8eb91186061469e80790f2202aa03cc89d009a1fb4023862100f23ae448387c5118e200443a85f50151061644e804d0fda3ae417381850f1e1da2173c89d009a1fb402386210d7a3ae4b5b87a310dd061650f889d009a1fb475c89070f8a015c5d8886f0f22187462a867922f621d4776883c80f33ae444e804d0fda1ba403c8623008e18843778d3d22f621bc3b48bb1143d01e675c889d009a1fb437480110c421af431480791a7a45ec055cd2b10dd01e644e8eb9009a1fb4374890723ae35940ba404d98961f8c75c889d009a34f405586e905ce20040c2801111ea188446f80790c6e2e9c40c418581560b9c2ed8185113a013469e886f0fc6188c6bd86fb1a9a1b3445281891f410b9e0558185113a013469e886f0fc61e1c29282670c4635ec37d8e651a9902ae05582678022364a055c185113a21bc3118505113a013469e8e050c465c8462580ab1a3105fe43a887b067a1e7a055c0ab1906061444e804d1a7a21bc4658e61089a06d43418e07078e3cd440c40ab830a22740268d3d10de5c844448c4b1d721f143e782e702fe188c13388c71c0a232c4008d191af211340559281135e1a0c3a48ecd0bea0ea4269887510f2102419d833509ae293415b4267830a22740268d3d10de05fc3118d7b0f9e0b9c53b97211112128c6258eb90f8a1bbc37d86211a320ea436681dd216e22943a581890bea099c4008879067a287c21a8c6a84cf5c843c388c90a8e30ec1d6813082ff01340c2886f1a7a22743e782e70fca1f8c75c801111ea18840bf86e90de2475c63690b704ce0cbc41588df089a120c34183ad048a3bc20bfc04d1a7a004476688a51d7223d43a185f502fe475cbb342e79a7a227428285250bf2188c3c380110bb63b343a14185ae42061211ec377110506160268d3d113a08f43118ffd0a82312c3f18eb9107e1f3c3f28a7705ce4a044ef86cd030a2292173cd7b1ffa0b9c37d89df127e1b344d1973285cf38148128748847b013469e8c4b0fc622740088621047a206403cc6eb0d7201e211eceb911ea08f45d382679d7223d469d423d809a34f444e80110c421ae40bf85f50dd21d0a0bfc6e9009a34f444e80110c421ae475c8c4b0fc61f14ab680dd103201e645282cf00f10376397893480f318bc32b83d70e8a3e7c44186990352032465f83eb27c9013675c87c500f2013430e8b910f8a3ae4485804d0c3a227403c86e9111205fc311404d80f23ae443780dd009a0cf403c86e910de227406e8623119611344638801009a3ae448587c529421d6c6b540dd8dd22274008871d0c4236cc40c4079913a01e4008862101ba49ec64140e392160cf441940799d72242c44484a30f8a22743118079143e5c844cc804d10de1874071833b212221fc40083a9118e23243c48d5d0c420b9c11e80e500ba1b0c85a8c3a81c73ae403c804d10de187444e862313320374641890b11121f1407180e505ce05fe463817f04cd0b9e44487c503721c1446482678c4220041d48874843b1f5c68b9157222a343a072d72118963462071c89d02f2020c0728d0d0c4e48c440c86210cda0872026c89d086a188c4cc9721143e03746418eb912161cec44484a318961f8c3e28541009a1e7c07183171dbe099c102823f047a15ac43a8801118e232400287870372353402e8545129230ec1aa82e68ad717d43bc8f8a81c70374641889d0c46266475c890b0fc61f1443b8d7110020ba446388c90372038c6a640798c6a07bc2b580789067187498f456b889a3ae419e889d0c46242c4448c4b0f8a5c8446488cb22ae200453b92c329420ea430a862100321c1423c97670ad501e631a81ef1d720cf444e862301ba242c62588330c3a185402c80192e4226643e78a7700f2104c21884dd1a320f142af868280f3227431189992e4222246258eb9142e0ea431089211b2e01e250bc33d0f8a285c143828b04320f148b486829b2f22743118c4b124211b4234868318da0f1479b48339d720cf448588890f8a21fc1d48795106621ba31aceb9067a242c44e86351ad7138427183c50d0603746418413068a) (ReplayFast.packedGroup 6 0x1e5c59f40d18cf2034451182c315462b449058aba81a303442fa80a900f2221402386e7179e050459b8ab92b323cba0a0c42916a62faa06bc4090916122400c40d18cf203440a085c30286015c06b4143815202ec33c889b079e01e4442945f28aa2d4c5e741418cf2226c3bb83690aea170409d40d18cf2226c06881410eea0da406b414181a219e444d813b00ae050c3bb939f110a02a403c867911360e64a2f81410e2a094c1a286e70ad656220a0c29f008e1f343728e71032a143209dc67901af3ddc2ba40d18cf2226c054807901a215d402b939f028602ec3bb87750dbe1ba4a2f8ce928a9034603f8679113602a403c85bf0b66503c3b69123028607b43748eed079e0064ad794fd0ab502a63c889050c3a034405480810b823a52054c0d1015219e43c889051136035c7f081431a8a1ffa06bc0d10cf21e44482889b01520f3c30e888500f231cc27b80470ffe1f3409d81430cce1dd42ea80a7054e4f02068c791120a187433c889b015244e40a187770bf2457c3ba85ed027605041e7888500f2011c9a187cd0dca01f40ca8e95046a44f42ea85330e3e035c00c8c9f2ca20344afb45d58dd21ce40518e7127822d8440085d48bf302042e18e948bab1a9c4664519814e028c39c40a98c3a24143c8867900ae1ffc2ba84f7015214622b5d01f245a2aba07cc0f901ea2d2a2adc1e716662ce43e488a10d7a156a2a3c547284a152c2a39425002201e46c088031d99151e34088011672004403c8b1b164a221459b86b90ad6151c882456b8d022ce44008885166e31a45658345073e15ac5368af08ad731a44f98a8102e9151e47892568a0b2c6c4028b188a07509459c449b958e2cac0908b54802719bc009900a819f14243bf403f802214443d08a8714221094213803f197e15dc281403f913a0044a7785110a1e1f1c3d0883f094622242098a871422293c2128427123232fc55d877d04460d9c1ad8b631ebe14145958913233a3ef455186b51182126c35486b1228600fc0a98e410796033c0788e3c8a0b22740088a8714221a2c39d86d72c4641ec68e8b148a07251c3e394250f1244a43d744d78ad224fc9028f6c89a71bac37a842a892b004457b44358a4e2b9a216c9bf00990a7e0ba80672c61087636189368133203ca9340798132152c03c89bf11ae20c41868035085901e66cf854b053e0264400807911de2374189821d086a006441785e5006a1db435a8db916a638ac8eb8d8902e910d60528bcc843b0264189807911de20ac621821d003200d40df84910ee2573c35a88a8853f026414f89bf10620c3441688d7110a152ca59842d86fa228a1f5c6bd15890df6209841f081205d214fc099053e23bc03c8c050022221446e935918f20c4c00c8611054e1db499181f500ae1b942df856c853f367c04c807911de230c1be83130db20a7c24684910a960064308882b03f202ec5a983d79ab62afa14fc175068e0a7a1bec8ef11b90cae18995508133026414fcd9f11860a7a04cc8ef05f602646ef42fb91b6236424789be813302641a38174852f4f5c5288fdd003108762428487003226fc4779320813323bc2468099042e236c5f183cf0e4626fc390830d065501e603c829681cb3374560407981ca01e4246844d0cde19f444294fa81cb01e4248848f003223bc4df88d910561234226867d0cde03945878a9d1b562b2a072c6790cde01e423e8491091e006447789bf11b220ac61c950b1002004410e8af9161a03943e49036843b19e43378079091e23bc4df88d91872004433e88c30db21234400821d01ca321417d421d8cf201e4246844d0cfa2a4c6d58ac081cb1af40028b0880f319bc33c867d11de30dc03c829711b6039446e9401137e1c84186821d06573d449b442fb95fe2a6c89d8ac885cf00d464042cf81ce2a5a14bc175118619bc524421d91861b6494680fa80f330dc337867915f201e42a540e591de4df4681407980f23202026c83711b901263c8861d0cf221fc44d92d10f6900d644e8035009a1fb201ac0492c9a312c3f18eb9107e227401a86230022188410e80e5143e10d4b9082e70d7a18a491f8bed0c82190c44182cf197e254c48b869d09d60a5c10490a70f9e3b842ea882285cf1f8c042808701123532133c31710f50396024964d113a00d431180110c42039461f8d3c832f102c0c2c15321e1039675c818510de1e5444e80350c46004431080490f8a18744798de510ea26fc41580190d7a5bc4532403580925934444889d032e0ea44cc86210ad200d40724197830a21bc75c82671a7a1874024964d0f8a22740cb8435043a2664072845f2502232425988011bc1087602491e32c99065e0cb821c84cf0124b2692db0fc63ff4989972f1a99087612c80492c9a2664b9092db18961f8c75c883f0852323cace841708be353449f80691375065e02483b32c99062e38f8c96830b065c133889d0c46062c03c87ed0092593410e845f2502455c46587050df6188469e8185190649d4a1d84af0a1e227c320418584ce227431180790fda0124b26821d08be1f948ab83bf0fc2061210ec0492c9a2274133862325b614143f191e31a99065e133889d0c46062c024964d18961f8c40c852721a2220c80d977913a6076c687898b19c639645a480c912da246c2c1850309e9062e44e818b032d076e3c582fb0f0d)) (q (ReplayFast.packedGroup 6 0x22741a383e302f21b340c0808d164e0fe41cc890b03ee113444540078332128c1b8841f068e3a7c45287ff000e1b340c0808d202e0fe4ac3839902161134103833d0f6a1b9c51d8f350d862c2a003ce9f083e22942d78371059a00b42b58347125224ec4ac89751012220c003821d0012002c10383f707fa11a40af400986e23a7c166841f114a16bc2b5802d127625d44948959068e3384ae980cd02be023c0d887ce800f001c045800914762494670838290130dc40168e9f083e22942d782cd0ad624a44ac8cbf0ffe06641a3890b03ee405c80a888302160eec22696bd1856081c066869102be022c7af47ff883e06641b8902f068e290c10e8b1b201a2c9480a83651106569493a94848d870b340168ce12ba6220c4ba86330c62249a0ccd02f0496107c1a38199166a473454e41998d86107c0cc88a51d3e0dc43bc86c725f22a62361c24b20d60666125841f068e1ffc81481988d1b20543d4419984961ffc54f86c30d1a22741f18ab703322b341cf88088333242c1e2819890131ffc1258a81153d201e0168929126e2564860891e8fff1b0c346889d07c6405c80a890b073256b40cc810a8d871ffc361421d86e23a7c166841f114a16bc016856b0c460872361c371005a092c2b5841f068e291c54f83a9163a426455b8795160608ac1118f45110633fc7aa8f1f12e224dcae986c319ed1a364858615100e1ffc1258a470b8e02941b8802d0ad6107c74f88a50f8a16bc16683a9163a1b0c791868d165e26dc114887b067a2ada3ffc24b07521ffa403c61512163a7c3e28875104e00d23ffc41f113a0d1c8e68cd28faf07dc00a87b083330cf468d84e3033207bc071801900b2463a152c2a50031005630a8e8110fa3a0c95a80148f6b0edc08583a1158e2afc69695ac8f5f0cf4373c90b0e010dc620f88a5068e40441b84623883e188c45246938ad6107c44e834700221b043498e9f114a16bc3d786e7178e2ebc1b6808d059a24a449d895912ea16e45f58e550f6a03043eb923f02bd1f5e04784530f9f403cb5e47b5883e0d1c1fc958705ea403a373c41f114a22741d985b88d271b042fc80110496107c1a3830f163a2cd43d18b2f0dce1a4c85d910a8f4723dc79887b48bcb1c7447b8a3d0f450c3e2fc85e5061e1ed647b872326b220bc00c47a391ee42249ac8018861f107c18780110f45179620f830f002217943d1c143114917962fc88f71e610c3e2fc88f70d82107c44e83e31caa0c3c1cc83b707420ee455a8acb153a120c0fb87011012137ca068337273211244df8019188e06842f28772861f0044360841f1caa2c6c5218a05175e15ac20f8e9f114a1b0c311830e8d833a7c3d186c10f4200d2311c3470c451ebe20f88a50022092c43247a39e0e107c4528011113a16e420f88a50022092c1a38865076659b20ccc4dd283206623cbca4714122d2a391c8db11b212144df46e78d062c72360c5f90022092c2b5841f068e1c8c01a8b19147e280437388a9175e1b04361822b126e188e31188828e4717e4279c8f309e51b9e4798b2f0dce0ee40fb8a9a8dcf2cbc1db83a10772042c5648a9b09060eea346c24b1412291c2b596bd18560a640ab8c008d072f0c58846238d223d5410395868bf3004444e85f88497011c125841f0c4618d691f8b2083fb1e4c0fe889a8c47011c44e80790bf1092e023824a8bf3140465a424b8496107c1a3911311060e946288629163617e45bb8033002632d22fcc2291ed20dc2125c5f90946107c1a3900d20fa48fc023841f113a092c58b853b19a517e66478347083e40441b683b116a631a2279d359136e3cc427945d5876e0e841dc8a5714b6294c19e84830e0115ae65a86bd14de15ac0238a7e8ad71af453786c714e6107c1a391cd14a63c1c313863b14d60db493a855b8742296a299c08100fa1b92294c54119c63a946d242f19f7a1904b0d915084f7034455d83b7167907761ae971483a705c45c441318bfa1bb43a14069967200fc595877d0ef614cc03485f50c0a1b2458384ff167a2cac5438a11149e08a41118abb0a1241846de86431f7a246c58a827b125e014c0988aa300aa14a2098c1dd026101a659c86c91092214c178806909462a1c527874b0e86074c651809512fa246419145338ef614443bd877d150e28445278223045632fc5b18f5f24c904c61dc81308a5319d41d48574807f00fcac9450d8de2329a1b4c5fd055f201c875403f807e2cf459595f100e62b9457b841506da038457b8ae5167a3e6c7ca8cc1082a2ce45438a11149e44fc1118b6304d61b147ba8cbf16d654dc04c87870a523f0201fc913167a2ce45958a871422293c01f95f1227e0abc320826b0446347a157cb3d15ee57c4b9f8b39227e3ef45438a11149e08048a8426b84d61dea12ec88106924544320403f967a2ce435a83e315ee2a1c52789652be21b241b488c1055e2ccca558943007e09721b4cb39150e293c209938506d22ccca55894304bb18fc12e8b6286d3163c3f786db2ae10b86338818a854f0b840ce8082853f20a43de82a5284104f66348b1b027a2c3a0a1c6bd16310346068814303ce2cac0238b21080e2ce4595804712ca323c57b827b2d6e146c5514235960e2cac58a804713fe2c82068c0d102872aeca778d40828307bc44840d181a2241447d89090dcd03460688791110a) (q (ReplayFast.packedGroup 6 0x2bc11b80ad14b608d452f834d0522220c314875e849f02c453d8235015e08dc0568a5b0f1220041278a6307b6297c1488ef1150e11349f843db846a02bc11b80ad14b60f6c22683e687b702bc11b8789100202b477487f904ad093e11a80af046e02b45128a5b1bde567411d8a5f082632aa058c0b10166214c3e287c714ee423c40080af015a28943de423386220f72057c0af093106660f68776815f093c531819914e60f6c3af80af016608ca1edc0ad07b6296a0ccca63015a296c0cc8a8707b7116c11d419994c606642768a83046a2a2c22683da885b23cc34d8de7105610b2276c0ad14b608d405880af09663bac226845b14be2a1c4798de71a050666531823514f613b428d81991505146e0568a5b016202cc11d844f08b6297c54388e910a2200417d44ed94f6298c0568a5b016202cc11d844d08b62a1c42888010baa238a127c0b1015e02cc1278a5f09da29ec428880110162a1c3af847d11b6238c47588f70dd22a0c53986b90e8d13b60f38a5702b6170c529415b867a056a127c51b016202cc276824f14f62144400880b150e236439185d58dd25702127c05f00c20214043808900ba13b40568a5b03ce295c05780b30f2a093c539874b0d6a1adc537875f283e11948ab832e89db24044758a7b1eae2a1a012c02501c50dc63f98bd2847708d41ed415b87a24ca204ec09d010502b611a80b1015e056c53184b3089a0dc40f38a57015a02bc1c78397079608ea1b8c4ed06e229ea276c1e714ae08dc0ad8a63046a066454184ed111223fc5a08a870f1234044008a770932156e3ca861d1a8d0dc611b815b14c608d40cc8a8309da3d5c5b7837089db29cc0ad8a63046a079c52b80b1015a02bc78d855b14d612cc226936f0ba9056e2768a8702b629cc2ec847714be001c5418903089a079c52b83c5178a29ec19e86230fe6000c5e98e888c47079c52b80e30931176611a828703ce295c05680af0f5e17566be8a5289db056c53981e714ae23dc27689bf23ae368452f851b800e2a0a0adc15b150602bc05985c314a6146c3a445c3846a02b40578d7c89331264533456b94d63c6c2adc6eb0dea1d7a24cc0ad01660e0e2878550846b08d41d98a62846b08d42ad8a82846b126453d838314e608d47ab875e8ab70e0c53983b90742294c2ad8a5a89330e0c53983b914a60e8452d84991506156e78d851b81661ba46d08a870dea29ac0898f470cd619d428e8dd514cd12661d08a5b0772294c1c18a7307321264543851b0dea29ac93b86c7196a297a28dc3832b8112660f38a57067a230c47a8d2f0ebe104c49243838706156a1e1cc2f0ee50e2e30d890b0716121c4df80190ee6170c6ba438387060ee4529438383ce295c1d98a6303ee0e0c53d908f1002202c54388f709065034623438387320ecc531888903ce295c19e890b1a5a1ec42ea844d08ee346c2098a8714be1f5c1a383a914de3c1c1fc869511950dc65438d0514ed079e0f38fd114fd0a1e7ab8a7a847703c466242358d723e7a119c6b70e95079e0f3821d910a2a0a0fec19914c5079e0f38d2914f5079e0f38a63008e29bc31486bd1a56299cb5b8c9514a5079e1d78199885256720c0c6b51181056e3638f9e82ab39cc0bb40f79192231c0dc80f702aa2d24537917314d5055651b9173146503de38387031611034685c8322819b429c11d878b0bb214ba047c1ef0ec626dca50408d866e020a004c08d01a200243c78af7110a2cfc21480470c6902365838009011e2c54337808d0012034448281fc811f53bc00480d1011e14ec65e8aa2811f2c1c046cb391a9e079a004cb2b008e2c840048b39110a101c59f400980120344442876f00661262004c009110a2cfc33f8aa30ce61b6428d8b2a8013002433b82348013221402c80090ede2cfc068955900170f4c483833d0f26205c14682110465002659588852a7d001e34980070012092c59e901715750026349824b000e2cf400480cd2be24052004c08d0d26001c1b8802d0ad6107c1a38b2b124a3a7c45282cd0b5e24a44ac8883011e00240058207138d0336349902f000e2ce419e808d04962cf41b8856b068e242c07b8399077253dc55187af1a3611343eb96bd18560ea410382c11642056c06640f78d26001c20f83710432092c8178b39068e0db40cc80c112160cf4046856b0456088c06680f715460f4469687d7050a113468d823706fe2b4207bc3470ad6092c3498371000e40bc59c808d0446107c1b68199018208ac066821903022c1c19e802d024601641468287078a08dc5688d5506fe03dc230815483030cf43ca8d310301066620f834706da1a4c817800716720fe42268d2d0303039c5514155846e293c2a2878a819b293c01683a90f2a2c845838f4519fe2d92046c693205e001c59c824b167a107c1a388a5216e06040468b2b07f20ee4af894f7089a1ebc551400798e2001c74f841f114a16bc1b882cd005a15ac1a3892912b2220c047846908aa28ac10e800900160552047c41f114a0dc4b5e8c2b040e1a44004408b8ce251aa02dc71f0031001e003819906e2107c452808b00b65af41038e9f083e22942d78371059a00b42b589370496291c1a386230012220a02dc371005a3a7c20f88a50b5e0b342b58199000e022c49489810496048c251834708ca016c1e190128117092c8178b35083e) (ReplayFast.packedGroup 6 0x11ec4db4a33910a229458f4a23991e2baa27dc4fb1445072e24688db0be244b453481cb038e3e3a25ec8db097a1eea515c8891ec5288e29b8e16943f134c1f9824693972f4c4e54a1797a6511212bc97309a5008e05280a30a72008c12b4a13839a4692249c4930b0127ce4cb834292232444587449392da139a151c4930545277e24c90f293ab202c65188c693a7202c2a3d0b9109502862a380a0938f029c1e28d1b17bd26ee5088815140126d659783a1159126be01a88a0814302845974837901e5b62417d1c1273a20c44178836930308ec4414979964e2c44b0286eb00222c724b2cef7156e0e74566495591fa19624a9c4f709a525266508afa927f146c4ac493b83b2041249cc4ed0685201e24c834280175c8400588068f2f002c3cb42f1ae42002c178493780163c3a135c00b2e4209aa12ec00b2e4209723b3d72100161d9a3cdd72100161e6a07cd721001603e23c1c00b0f0524d6b90800b2441135eb90800b09ad24ae005972117390266b90800b0131110e00597210885141e00597210a0d24a600597211a65249eb90800b18752496005972113bd154eb90800b0aa50e8e00597210745174eb90800b0ba52236b90800b11191596005856492475c84005932c83af5c840eb486180165c84430492180165c8490f4475ae42002c23a4545ae42002c2a2491f80165c844da464d80165c84326441780165c8420b491bae42002c8a8418f80165c840c7401b8016006a10fc00b2e42087a393c00b0e4d03f6005972101f904feb90800b027d1556b9085548083002cb908040922f002c71f421b8016086a489d721191123ee005961291e3002c67548ef80162dc2470c00b1e950146005805091bf002cb9093188bf75c8400585fa91af5c8467848cd80165c846de4899801641ea44ac00b2e4233ca448d72100164672445c00b2e42252243ec00b2e425ad243cc00b2e425db2239d721001611ca439d72100163c7a437c00b2e422f5a432d72100164812431c00b26f1208e005972125592066b90800b1df9205eb90923c9013002cb90915c8fff5c8493447d7ae42002c5b147cf80165c848aa476f80165c8478e475fae422982366c00b14b91b0e0058b7e8d43002c88a469bae423faa34ad7211ebd1a4e0058f748cff002cb9089d48cdf002cb908f4c8cb75c840058fc08c6b002cb908fc68c475c8400590588bb75c840058a888bb3002cb908f228bab5c8453a45c3ae42002c80045b5ae4242322c6d72100163c422b5d7210016413228dd721124513f6b90891a89ef5c8448f44edae422daa273d72100162d22269d7210016369a24cc00b2e4224fa238d721001624aa1f3d721001624e204ad721001602521edc00b125101be005806e870b002c49b437980162dca1a1c00b197d0d06b908c6e8603002c54242ffae42002c23842df80162d3216bcaed09a62ba214fc53b2d6e02a2143c87b27920cfa127c82521ca0e14623423bab6e2b8211ac6e90e3e1c6cac788cb00320ac4655414b83d604440a540b191ea2e9c058421d80165c841a68b551d6e119479391970bb63c440fec0cb1105079e180865a83a75c841de8342832f11e472441918c523caa0b6c4e505be0d0208ac8f70e3a1dc202dc71b00b502ce0fb8d388163238400c40af91b62364a5280dc815b1c6c861408f9a6e232c1bc8882807b124420482ab0816058c0418089092238b40b6816316b61eec40081c3014600f45de84fc807b167c273801109fe13dc77783a50c8a56e4005802b007a1dec3c4877f059a08145b6408985660aac0b681630b1a020a043c7e9110a240404388c105fe1ad459e8089022a16d436f8f630f762c9c31488270dde3874b8c8196811324043f48089010e230404787bb0f8226dc0578b7d015a074c16b8a130322319a057c9010fd22214043808f0f7626dc4608f630c521ad40578d5b159902be74d8c95153d023e44287e91202021c17f8b3d11821ad42bb80af1ec64d0c314808f1bfa2c9c3778696811f24043f488850112021c460833b16d2023c30e94a109c226dc22681cd1132120462d953a815f24043f48089010e23045be86dd1c420a7c05686a10676006463281d318ce284a044c88512021fa404388c101120ea436d8b7d0dae2d62044c8850fd2240404388c11ec618a404440ad920222141d4903f16f9022635a8d2b1605021e4428bd3010e3d8c31484391c39021e36d941e810b1e54961406190c62c4a02fc737118d01762808955044100ee005802900762dd2005c05d14fe002c0238a6e8017017c54186bd00c2002c64c8a6a80c3017453f81e714ae294c0308a87010a29cc29d8286810b002c2b5406180ba29fc0238a6f001629ac05980791a4a29ca005c05d14fe08740308399001607f2030c05d14fe011c537806114e61adc0058a63110a323c541406180c2017453f807911f624140428a8680c3017453f81e700c2295a042ca7b22262a0a005c05d14fe079c52b83d300162a1c47880619c621262005c05d14fe079c52b805f1506002c3378033222629ea005c05f1506079c52b805d14fe444c53d87930066241c439867300b2002a02fc05d110a29fa02ec0af046e017c0308085010e022402e824f065e34040588a7b07b60f9c531823b089a02bc11a959d082602b4512840887cf2a1c057823711ea11f46b4878887b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1992079c9090cf201e444d94c901e6164400c40f3a99254ac00c8e9718c902ee1e4847702aa0e441c7843702ee59444c682508157011c00986bd135d01862c0869c806b00d40d88011002618a40e586c7080e02ec02ecc95153900d601a8060809b379c5d380dd009900d60d8805d03961b1c0558175083e22a447687c5006a209405740618362004400981cb080e01740d88011002618a4110806101e602ec02e81b10022004c0e589ff0022004c31483092d6e0f5a184c011002618a46ad8ac08443356c56140f381e606c400880131952072a079c05d0362004400986291ab62a3202ec1b100ba2e5c0798220849723749428a2e81e706c407981b10bf205d2110c1b10022004c0e58061080e2bc202ec24b03620044009862903961b1c02e8673044101760d88011113a0f3418486631b1623b48e5805c86130e240d8801100261cbc06e82a3071e0c241be923e871306c41e68011113a223c449939f0712237439780dd0cc244b42b8805c879b199439787310546361c9b4424b83620f3c33b81131e8e3cd41c9872f19ad03ce47680f283630f340e586c70496453c0048047002618a41ba86ef11960ef47fe86990362249a2a5c0e715250576060817d02b90f361e68047002600240e586ef118e200431486c725ca337c5a3453b8252139a1e6c1cb079a072c02380130c521b1c6ad9474879b0f3402380132d6e1306314923f08520f5a1e6c009008e004c37783cd17a202ea1e6c89d0c521b1c64a8bac8587092c0ba41cb808e402c0e58d811649072e02380130c5258fc023900b0396241c26041cb83960b0c3c88673008e402c44d83c909810b0e023900b05860f32260cc8f15d90f365858c9915310b0e023801303965adc9168aec8397011c57e80132016337a079c1cb042d01860238bd480672214019404989ee25c2019c06101e61e44260829f0cf22a84073804900660b0c50d4049898203cc03089050cf21e4444d854b008e012431480a9079a178a260c4c11626011c2a58b290e2e1404024862900c203cc59f8f152d6e2bd461e8acf11ca2fd41e78c0c8983011c2a580490c52220c023854b0a020124314854b1e2a0d1439a8ace81e7152c0798b29008e1612079c0610a7619cc2a58047009218a4260867d0316220c1a38ae3265603ca33ec06109821e3c2a5945e8983152c02380490c5213042f1cd5b159d1306030854b2cb62cdc55c853b008e01243148673141a445c3bf913f1f06142420b847515ea24242608c930a9601243148f0706e62b8c20981548a77011c589854b00922cfcacc9172899715a41de84e680c31fac2f183cf09963a94030867702263cd45a18f4707264b348d24061808e2c142a58b3f162601846a544cb8fd6178c1e7854b008e01245828b3f0a76132c285867d17f22c4a29dc5e3008e1fac582854b0a762ca438b8d4b0e6a2c4a2f1c54b008e012431485e322662a82265c4cb166d1fae56783450a96011c5d480488f272fcc24c96e28d83181c03789a88c43370c5a144cb9652140438b8d568887258c273441781c203a449c412f890e04ba1e9cdd5108232021d7c9cf15f90eae54b8ad90772330a1cec5390bde1eea143c3b71f590a061e883aa81b706ec0e1814e816f3bb422283d90382053a03bc98b23c6189c5fe8c8f082e2d4422e844280273c2403b8b1b002634a45574077910a2c7c03b8aeb0c42004c557807715d608a44428b1f009223b441288db142a05d424680db158901de4428b1f009201dc58c8a790d8205d203bc013155e2214b6f8b1e809302dc0048013155e22244fc8f63163e01245758aab075e21ba024c0b702ea22241408f63163e107c0098aaf04522c6c0248b17073a2b141e4807717562bea140c83f07a502de5158b1f016e2bac0098aaf00922c5c5a98b1b01522ec457d40b7816e104c5158b1f0502386458d4281816e4e1c0248b1712121e4c140828709961faa1cec229068a0e741b547eb802601dc57d83a397622aba143c7eb0c3624240098aaf045252844db81ef1b1e138c1ea8b9a85034e1c3f5847b08f212e44db8140816f004c55780b7032f1f1448c40b7801228ac58f828107461e4c05b8197050d02de0048a2b163e0a041d18049162e0f4c4828793136e11ec0f780b709c10a1e1e9800914562c7c14083a300922c5c4828141016f0c5c0098aaf05022b141ce80b68283528430a861b02820062140c049162e0f4c48280130f2628ac58f815515d62d443e28281091612244db80190c2a0b441434281920a38b4204840b05560ac41408251072e070c4db8bf7003105561e48c1f08ee05549e643d394560f4a3c9ca2b16322c7c00996df155d18863108b5087472bac0098aaf13f22b142e583a287d32044273404980922b140098aaf068a3612024c73b0012004c5578049110a2c7c2808bb114462bec1e4867320420fa21e9cb1f07d20022024c00916121cec0098885163e140484d81752e96288a009c88507a6140403c8009163e27e48898b1b0f2624140248b09002600cc44d8aeb079a237a024c3d30a0201e40048b1f22262c6c482853b0c9628ec57d878f00921f144cf4a3b87a6140403c8009163e444c58d853b17e22a5a519c93109a5237e46f8ac487a7221458f8a231466104c20f817507a62c7c45089af0f8a1f6458d8793067a241c96184dd146f) (ReplayFast.packedGroup 6 0x11440098b1d0766105458b836f16363e6418f84a920c22c6c4fc85b506f21d2c2d7884887eb004c58e83b3068e10541b68cc113b646b4256831b07ea0304a8443f587ce25641a389f902be196c10383f486df0dbc26084d4864b25dc19244d580262c741d98ad9068e10541b684a316422aac38484ad095e54240c187ff0182412a260cad9000e2c7c3748013163a0ecc1968ac51a12193c783436f95b2001c58f8013163a0ecc1a3841506da33044fc82191ea62c841b78ac52c3a37bc6848caf1e2e081407f81830eb2146c4b0421995b2130410c8007163e3d4c1b78b208983192c0098b1d15b210541d98347107e001c660836d163e3d4c7cd8b2106de2b142278def1a1246b42568fd704b6493c05f8389820a0c944bd89508433004c58e8415158a113c1a683a7094620fc4fc8b09198237bc8d684ad043208dc102825b249e0c5c55783250faa25dc489894886df2b644738fdf065a03741b3cc2716110cb694d8b9505450b0e246882b138211140e38388831f1b4416182cf152e41a40c742c3824627e4bb786d10d9e18fc1b683490696228c166832d0686253427684e9212619640db81028553001c56c8b2118e2104c214835b06ce2bac23b836f20161b3c196889f125e0aa454b83c703ee49dc26f8b09074a242c80d8d151636274c27342a998e210a457583670586001c56c85db05522abc0298ee7131d0dbe8c588a082872b140038ad90286227c2609279059e5c541b744c196120e9439e8d1c828731d45628143164231c44fc88a506e60dac80586cf065a036431d80e7059e0d244a68a0f082e2c242958d150e21050e0038ad918e210bc8fc88a3114a2c6c16686b520160dcc06c863b059e283c0a180b303ee0f1c584852915f512e61a285e900262c7459083452332157c63889f90972090c26084e7065a3ef42e144c193322c8225cc9f900262c7459083452332157c6388d550f3a126427383e706860cb44a8971111423ef42d68dcb0209121e3678d270b5a40da21bd01d09a90fae0dc8d3687af2ff4b88880687ab29047d88926879f0ac400c41d39482074a1e6c09527f10f26aea837887771e2c0ed8a1e806b16d43a44033806a00ca1d6c5110a1211d489f8416875328bc62f437d809a0df21c4d181191a0e5a1bec7e9104a12f446c432d8d7a27e43678378862b116402284ae861740443db4309895a06ac25a4209982621220a1c33d121611dc1e287af09ba2a5c167841320d2063c1b9403780262c7407386450772190c36886cf13f20824499803706e6026c1f58aeb113e13a4275889d0a021e1c760880b02863244433420980262c7407389f90c8a142407386430da21b3c1dc91f906860b0c1b69069041213b2161c35b1105026e1dc80e71abe026c1b9834909da10bc1a142a993f2039c28786451f421b443b3429f859e187457d861b1f72272c35a8fa115f508d611f9066805300a4016826884430de49ba41158ce207dc08a41ed952e2b641d6961f08ca0d348d5893483971214243801909724ad46ba41b1868a43520aac09512f904f61e88e8480cb1a044808065039604f40fb81c1140656cc1cc81ec827b01940e581b10d6a1a04480880111862f9c09e833d07a221ec4f584e4827b1a044428065100206c409e86b5110a40f44618be72b6626ec1db822902aa20d41008d1f05e1072e0d886811002230c5e984390b761b7cb6a94d117ce0cf4a8d40658d02221448088011186205411088c117a6072c19e92c310f60ea42fa861b16322f9c03286ef279d088640a8681110a40f4480800303e2110403281c12b660edc0f641cb8d02240446187f3118210e4b6a951b17ce07dc0e590fe80cb1a0444288c317ce240440080652b660cf41e883bb21da11345e98e5307522f7458c40658d02240412c82210fe6230421c80652da908864808bd3032f065c46041ed8d02200446181f7039607b45a3822121fe3ee44e5422183ee1a0448088150dbe37f45018bd306760f1c2708ac9089a50e20f6c61d25ee496a0e5c6811002072c6fe875d2979072e3388681110a240440081cb0fe62304979843907523c64b6a41cb8d0224045e989cb0f8a070448c95b283830cf4ba741b18d02230c00186dd0dc22f9c40a815590462c6209ec901075233bc5be413ba5e2279c3be40f38ad243ec24c40bb81ce2a6a055c4f7133502a604085d080f31ef4924887a808f07b4087814e806b02a4023801325be1f6402380130d7a18a403c8035245a19042878ae70ed22c02054c079006a011c009862925be1f6419689050152004c35e8079196a323c91f81750826055450e40a99ab62d7203cc2c3006a227402380a900f2004c35e8d81027901e60238679053e187448280ab00f21db43ba81f90a665bb40cd81bf234501e633c829f120a1e4444d80bb008e01e439c8e7103820aa43e68fe08177187405281f91d064b4477640ab8f2218748bd83150bda45c2054c047002600d433c80ab053e18744828791265602a4602917b00ae1c7c89c813b0032170462a40a9806a130433c8791120a226cb8683c9015102ae44e8035008e004c35e8079001202ac3c780ba8157011c00986bd113a00d403c8009015602ee6478bce815700d433c932b008e004c35e8909015602ec65b80f307aa06c452a89150816103c155830a836300d403c8009046a)) (q (ReplayFast.packedGroup 6 0x2c6407b90df155d03de03a8b1f1206116408f83c5158a024c07b411f95b20d1c0498b1900ea2c7c481883f035e27e4046859f023e14140f690eb118e104c20d841d0b9a176414f41ed96321f1c66d818f86da23343be411f80ea2c7c481845881ef0c9c56c409380ea2c7c481883f035e1cec3918b2101262b646438347013a023403f80810dbe1fbc9af88c1051e0b542098c7d1d6a2b1204ec399078a0f440f6409380ea2c7c48182e1107e06bc21c87f90ffa102c6fe88c109522d6c374805b03ea39cc58484e11a6e3a5c1e283d10bfd01d60498b2118e247e403a40938f46047a03ac11f05c206bc8178ad91dd20e243e287bb0f7a0ac41ef8075114a104c205808985620aac04480190b124cfc04e407593f21f7c1a189b1129624f41bc82190e761ad444f807501264bfc1de86e90e16189c01b818f152e0dac63a822f069213b4081851f15f501d625184e70b8e20445ec801901ee11bc45f80750ce22a5a1efc2b10556004c58e81a50abe00645628589267e0274b5743899142202c187c9f9118e2324367854706f21d7c424430793e615fa08fcb190f9206bc72a811f082610241478cf485c30b8458f8307205e2b6459082190bea202c42487c50f922c643dd87bd0bbe16c4155859d270e020c00c816309724f34562430780262c741708b1f11ee0c3c17d8ad885c3240c39182e1158a0d140098b1d035e2c841838a9707120f7c20991cc87bf240c2fa883f096a13840fa8763010623043f88b190a0a43aa1c4c83f0bea0e22183c83f0bea0b841838ac5120606bc0fb83d1011a137c2de85b108722b643dd83279ef62c62183c013120606bc643843907120f7a170c9030bea20fc0d782e1155e0a5c5908c87087212d41c490df09c22c640fa8e6b01050b861708903035e0f14046861700b20c9c623830716410c9e1e2808d01020cc4126919b050502364818bd310ae13740fa808c860f240c2fa883f035e183c2de85b1003207bc3dd84e30a0a3d82170c903107e06bc1e381f70e02137c42b83070872183c30b85bd0b622c8456c8afb00ce0cc400c87bb16320b8474e8b08835f004c58e81af073208641d083b707722c7c5628aaf152e240c23f8d1b03ee0c9c58d837106c617d43078bd3139613943e2831710a50dc648186e11bfa1b7c21f88a686c707dc1b18772864f240c19e861529420dc40e041af835e2c7c19383f51636185423c82ea864f13042278b21089a0c9c25f44c1889e2c84226890b097f2f1458d432780262c742278b21035e2c7c193844d0e7652843e288a10d6a047c46488cb08ee1ba45628773068a465c6e88e6303ee3a8c49a41af889e2c84193844d035e0fd458d94a125ee1fa40018b1911aa1ba4a7f43f5889e0fd2254c90311821dcc0fa8b5a853f01fc36f88c116b6433c58c41af889e2c842268013163a12a468d8ac5068a11e456c829f08262f4c30d8b1b06da38348cb90e317b237440be853b035d0a7e5e2829f163512d636f85bd11810a7e1a2890317062abc0e0829e88f311e445544a98c2a18442ef8b1b15f6433c6b78b18889f23dc3914327898e1c8c59083270bea0c141c4861510e221ac00c92f308f60bac58f4389862e2c6c4058850864f131418284c7062e11340098b1d13f20e2458d844f163e1f6408f884b10a611dc23e85cf158a2c846c091f90abe0d1419391990b4e201a227c44f08b31c8c590444f9636433c58c8e97066e37f41e143f5889a2f14590438987120c141d5c9bf266a2c821c4c4c5097e131c3ba8773171a2c7c1c4800715b211dc25c8ac4871311f4175436f83ea39b20f6cac515b2004c58e81ed069a46621b3c61713b10d863be836111450d8e37489bf1642231c465844d1a5a2f2210cc013163a0ee454b83a1158a0ecc5758399043249dc175425b80b6430a10cc25b0732004c58e83b315d60edc55783a1158a0ee454b8b0906c62c6c003821915b211dc70c81f70826227c26f926711ee0c5c8b58b2086c71ebc23b82eb800e2b62157c33d0f61096e44e85011612086645283631a39069e59088f3009903fe07f86c282bf1164273403586ea2abc167936f1612202c3c4901b006902fe4748d050821002e25183e3000e2c7c0af844d15562c84005939d06cd00d61028a1e80170d1c20a80bf07c6128c0af844f158a11442298013163a0ecc1b689f9162e002c2548321063e00d455783f51612069c30285b515f607fc1d541a7a0221d2a005cb17082a02fc1f184a302be2aac590844d00262c741d984b500161ba439f874111c620048da403589520c7c01a400b962e057c228845300262c741d98347082a0db466080bf13f2088c1158035030612a42da88530aca1f6c4a388830f8e574c062800a806b2c5c4fc83e50069057e20a8013163a0ecc257834706da060c05f84ad235a33044fc83f72a12081c0d380c105d62ecc0af895907b60f9c2fb82ae817f10541f18013163a0ecc25180bf16422aac652867f1ea502fe58d83e3017e1ba410c8b170e3a0dbc58440bf963610541a383e300262c741d984c109aa2b14227836f062a33041b68def1a1246b4256924f04b602fc092838889ab0cb40038b1e8983001c58f8caf065a2b121fac64b0dd22b6420a8013163a0ecc58b8ef31f321bcc1b78b1b07ea1134228856b11c6200426084b50e7e1d048da44c195b2) (q (ReplayFast.packedGroup 6 0x2b1447f8b411642262c46488cb00ea2bac0098b1b237620044fc9157027619bc3c58b19155e156c9bf410180ea2c6c07b8ac511fe2d045908bd915d6262c8dd8627119227e488b8a1f027619ba07bc34500262c7403a8aeb074e2c6c39d89f900162b640808b1f11fe10b4590845b024a2bec7dc850f1f2646b43b380f703021902092c07515d6002c56c842d1642116c47f834500262c741d3837500ee27e430e8ccf235a03c46078b09074a17fc33d876d0d6a37f445c892b144e08e4557410180ea2bac1a28013163a0e9c64790110e9903fe24c927f10f903de667834508264e14257836d062a167c09281830441027658489f9074a478c1eb4077813a086403a8aeb00262c7407f8b2102d22c2439d89f900ed027658f816916121ba41d2894901ee004c03a80ff16421ba447f81690a32027430e8d1716321fa42ad807881ff05bc56289bf05d205a458486e913f241fc69b8101184a0d3c07f416f81ee23cc4df809d1fb903de0d3816f164226fc58d8169161203dc04e81ed11d22c7c0038ad90ff22c7c03a8aeb0e7627e458c87c9012e3a7476085c9224907b67ee8b20834f2b140d38b1f13f22c6c03a8aeb02d2010458441a782de2c8407b809d11d2236a0b7c6e902dd05a6374871d164205a40b7cbd1163505a607b805b0e3a2c8403a86e9118e232c55596171e4903de374844d01ee232c59040f78756123c03a8aeb00162b6204ec8010dd201d4575873b13f23dfc590871d137e2c24416883116362c6404e8b1f0f923a740b7409d80262c7403a8aeb161227e40058ad9017e2b143c487270f0d026e03a8aeb00260ecc58e407581362c8403a8f7f0139026e04e809b163601d4400873b0e3a26fc58482e910622c643c3852d0946437c3e3913f19b63b048e885a11342265c4bf89a3064621342a18606813b026c58d809d164201d440084a313f21e243c380e3163217946488ba316122b140d282250a5a0d14bbf82de81c744fc86f87c719b61ea442589a5025a33e48e8409d81362c6c04e8b1f0fb2038a04ec0f700262c74481809d03ee2a5c0b488c1082610e4aa28ad882d3004c58e809d03ee2a5c1dc81d10d6a1d841678643074a32c4095409d920603dc04d8b1b00ea02745578c87087223046fe90df163239aca8385eb08f102764818075100202746fe843f066e3704270409d920603dc04d8b1b00ea200439d88c10ee610e42fa809d10a2232418b920281ef1f140718b1f01362c6c03a8801094603dc0fa8b5b1632437c69090cf106a212c65181b905de055406840f78f8a038c58f890301362c6c03a88010412240c04d8b1b0dc237f45ad81691632113486740e381362c6c03a8801114247e44518431061d026e03a809b0f8a03d458f80e311461df48c9877a81eb216442d890b0fe6000c5e986e103ea13843b98313039a17c400c40e39ab2026e04d86b501ee2bec07180f501ee2bec30e807510025be433d8c290dd2231c59040f580262c7455783b7152e32544408fae813703dc57d861d121627640f68b1f01c62abc0038ad901ea2a5c167809a81eb03dc57d861d121601d4400866d034e30443b6409b80262c741db8075100227e458483a5044a34746bf86cf0da203d4490809a83db03dc57d80e3155e187448581ed118227642098439152e425c56c41ed81ee2bec0718aaf0d6a37f421f833b0452004c58e83b700ea200468f8c951aba2a5c12a8ac481ef0e8c07b8b1f03da242c13188c1082610e456c8227068e34b4167836c844f03dc58f890b04c6230421c89cb067a01d41898227047e05fc25b838b039a1282131c6b506e249ac54b423f80ea03dc58f81ed121607bc25d89b7118206bc58c422781ee2c7c0f6890b00ea346c41385f1163206bc46084bb02fd07b64858013163a0e841db83b9158a2abc54b87af03ee0dc468d89fb02fd06be4fc86b51bfa0af4287820119ce21e20bfc90b1cde272a0a0c345233103de03a88010e76001c56c80050f121e1c5848525034e231c46481b905f2222a03ac0f7163e089c57d82e701ee2c7c0d780751636089c0038ad903da0864485829f081205fc15882ab0c2a186c0a0801901060c5c19e8163155e4f341148263047e2b120bfc01302fd0a7e0d780751636089c57d81ed12161f1473681f509c20cf455782291f4d089e0f68075163603dc58f8219121606bc30e8845155e08a400396df15b22c64113829f09c20c5c1318cd11c5a102411f8ac5279a0b5604487ba853f01d458d861d121607d40f78e6d0032424404185891dad089e485833529ba0dbca5041ed81ee2c7c03a8b1b03da186c9c382ea83db104c0f687c501ee228c58f41ed882601d458d80f7163e0864485887b067a2abc11388a481ef06bc03a8b1b0126242c0f6829f01ee1d6c43584e0853f07b403a8b1b121606bc97b88c10f8a000c0fa84e1067a246455741ed80ea2c6c4858013163a104c21c8bd315b2186c3f9887b067a43f455740939216024c5e986df0c361fcc3b984d110f5024e485809301ee000c4358e4e81ef186c48592f3139621c4a39409392164bdc46088d5000501d641f8075163e240c0498b1901ee0f8c3918b210f8e141408fc77d19b6231c111822b178a4afc5d282f50ba503de07b8075163e240c1708013163a0e841db83b9158a2abc54b81f706e250341b140f78126) (ReplayFast.packedGroup 6 0x1d45908bd116422c6c374880b006a2c5c0098b1d13f207746118afb0a3a198c335867501e22a5c16783b902561cfc3a09715231621220bbc0f7163e06ec04f8439120201dc10486e90816102414782210fd238b44608089032a1eec0bb8801197108865908035162e1be458c881511923e343d98d0f0f120be4277857f12da1b32104c1bb01ee2c7c04f80771642240421c8d1716321fa471688c1081610240ca808902ee1eec40089b70f0e39c45e541bb8376004c58e803501ee2c7c04f8209038e3bcc58489f9089a11dc23c8ac50b8e0d141d0907f0a56245a0ddc03501ee2c7c04f8209038e2c2421c81bb081610241108e2d136e02248b14221806a2c5c5909647163106ee07b8b1f013e10e420581a5006a03dc58f809f0412071c5908ef312022c2421c89f90376138426f833d07322abc83f82290a5614b432690d6838f240421c847d038e4a6a104c0351636027c07b8b1f041208645908ef31195086621c88eb08fa475c0e3c8db1382071c5c04209961200d458b8231074a027c1f184a313f2026c17f878911f60be4273409f813e143c01a8b1700262c7456c89f9175608ac11181f9125a24bc34a86930c8107e65d582290a1e07e402783b92266330c3b341f99756088c1158c810a1e15442a685a90a4221e420b86c90ece19120eec50f0c0a2eac3bd82290456088c1358551111a1a4c9fd41af82f604fa04fcad9068e027c1d28882813f00d458b809f16322bec56c80f7163e192c03a8b2121363c1c9658e5f1ffa06bc31584711636265448087e90a5e348c042407591d601d48448f31063906be5e892cb1cbe3ff40d78c22813f2b641a38883006a2c5c3d08ad9068e27e41d2862b0c5a077459080771636027c4018369044602ac79041ed87ce26ca0eec81511061e1c68b92cb1cbe3ff40d7c25709e1050e17c892681f30b6c25840f7806a2c5c10c86c701ee03e458d88a1114a10bc44183a500ee12e40a182a91589050e10c84b9028503e601a889d0a02360207bc1dd114902c62358c0680ef23d403b8f6b01b901de47a9299016101d647589c4806f44849d682b101b900d601b8ac500ea2bac0098b1d076603dc03b883f006a002c56c80f9035e2a5c33881ed163e10a41a2830b114907b6417939d238250042268b9f2e0e333a0d7cac5068a004c58e807515d603dc0058ad901f200d403b8a7d163e20bc4748b1926c619b45cc403781f2004c58e807515d603dc0058ad9006a20fc03b80bf163e10a48618a97059e1ee401b40f9806a03e43368b2101ee01dc6e240f9835e01d45758013163a2bec07c810187663e4c07488811f5503e657d80f70e7627e404ed13f0a1e1d9c89986450c8203843cd889880831df464089e70d8100d604e807515d6004c58e83b3006a03dc58491bb00820e9439d89f9227e226488b892a813b03dc3ed8ce4808303dc4fc807515d62c2404e80411589027607c80f7006a086403a8aeb16124c94590898b123a027207cc0f901ee00d410c807515d62c2499291bb074a01dc39d89f9000e2b649d68ba3034a121c01b822127a903e603a8aeb01ee595458c403581ee01d4575803516a62c7a04dc1b507d500d603a8aeb01f223a4590845f08ba116c44e80f71612026c1d2873b13f200d489f87db044e0de444c894d09ce32647de8420806b01d407c88e916422bac22f845d0b96026c226803481f3026c226807703f208240f681af163e01d457580f7161211341d2873b13f2172c22e845f15564e142cf913f006a089c07c81011a3a3ef412e80fc844f56e40748779123d00d603a8aeb01ee2c241d289f9006908260d78b1f00ea2bac07b8b09089a0e9403b89f90412230446e87c51642172c22e845f006b10dc24c84d30efa088c114803502d108260d78b1f089a01dc10441ed835e2c7c2268077082607b4104cdfd11ba113407b883f00ea2c8455584091cd60a3c58c8505174907b6584807515d603dc0f68d27094a104c0d78b1f089a0e9403b873b11821f1446e8b2108ba117c2878511086e277c42941ed889a01dc0f681f991ba2c820f6c413035e2c7c35a88c10f8a01d457584a5161203dc8dc83a50e7627e422e845f086e214c24c91bd02021e0a0d7c07515d610a470c80f6834f117c44540f780ea2bac07b8429043227e464788a30da21b3c3f28343030708040c0c69511060d2c48d8125a6c2191207bcb1f013603da080c63f140e226207cc6410efe08ac44c40f781ee2b1458d88ff16822c8403a8aeb13f2040422e845f024a2c241d2901b222e134c24c894f01f2048c0b480e1020613dc295865882d3347450386450b5614241a184f706963e4a07cc07515d627e454b82cf193232f450385ab0a120d0c07c8cd8824b03dc5628101089a01dc092811b072e3fcc3354125963603dc56288ff16822c8403a8101155601dc86182cf13de2a5c575845f08ba11340928a712c2e2c640b48afb02df187433681f882d32c6c47f8013163a3ee428781af23a64be2092c07700ea27e42e3861509ce07e434d866d1bd21912080c0f7158a2c6c47f8b41164201d403b8aeb0e76232440081011612049449a81a522ae2c643f4800b15b259148b187fd04be37f42c49782824b03dc5628b1b11fe2d04590807525b62baa080c075163603dc56288ff16822c8457592db020201d45758b1b01ee)))) (q (q (ReplayFast.packedGroup 6 0x1ee412824f11e613cc22682cf128200c40728011001618bc16a86b505ce0ba435e807a85d31874479867b0eee1db40f989bf1cda4f22173c01111e613cc1678941006216e216accdd05a90b863ca8be885ab2b3c35788a481cb2f940724117ac662c4a072c0110016230c17081170db20b9c16a80e515a90b9e329888285ab149c4aa4117822e048c55f86af16ce2af45608ac3095e149c5e182d519c61e2c0d683550dfa493c10d42e18022002c170859b159d0b86008800b05c20e9c5698ae9069a2f0a170c0330022002c093c23b0d05045e093803327362b3408b8af2824f0b9c17482e113ca2afc3578abd151a2b04257852705aa2f0c67181ad024e1e2c95786fd06aa0eec67e830085d30b8456142e7910218bc5898ad715d21064452869107f10b86441863d0ca60d341bd8ce315a90b6e019898085ab220c0728ca10ca50b3e41288f30e422362154c03319022c0a127c8f3049d0a860198886853f00cc1f04277a62a0e5a135c2d50f79098e4798772833701543ca80110c3a19ec4df87750eda15d40cd85bf0dc9092e241824b11ba097c1c7831101b9097e46c8fdd01b9007600e8b0084bb0044005423984ee127a10bc4430539083e55490df15dd077e35b8aec838b43ec26541778aee13fc2e2417582ea2b82004c0091679027e2be8579127100deb2787c10f7a07142f580d6806b0ecc8cf40138e86077ca3483428017002c0bb8b1e8017004c58e809f15d60ecc0058037006a2c5c9898ffd25b6139c4b182170f4208e412e83490446083c9b982a084bb00dc04f8aeb047227e401a8b1726264b6c3c58ffd09ce0974441834b09fa13a4092425d93f21a6a11fd1910d8508e610b87a100262c7401a8b17013e2bac01b931325b63ff4269894f113a27e411f88cb187a231c5e8878504ba08e450f8b091012411212ec3b3069227bc111890d26e60f943bf85ad11c108fe0098b1d013e2bac1d98201006a2c5c01b86f511863bcc0098b1d013e2bac98992db1ffa134c1f984e709320ecc4fc82210472276c46483430f0a19bca3482472ce20d1466788fd0196163211cc237013e2bac0098035162e00dc96d8ffd262611342e5845b143e0e5c1c7825924c108861d99373027608ac1a588c50efe13f42748786842f00d458b809f15d600dc98992db1ffa139c4b1800b11862c6468b88351a0244a411041fd848e082c0078cca83b309641f0971b1a0104260738102818b38943498109084a4db2005c09f00162baa04bc535003100de0bb8b1f164200dc3d08097018a1f1c58d40c5813e2bac01a800b15b2239c0fe804d068a2b1424680c5042d025e3d0809f15d600d458b800b15b227e404b834b068a07645628b1b091a239c94d804d018b0b0c46d4097813e2bac0098b1d006a2c5c0058ad9076627e40fe8b1b1106200c04b81d90c0617f400680c506da3b042ae8427060d07f6473804d184a2c220ecc803012e180c2fe8ec10f5635dc5b784ef0afe082c0554037813e2bac0098b1d006a2c5c0058ad907662c8411c8037089a12344ed8ac5068a333c0fe8894806f2c8404f8aeb02ee2c7c58c8239047e00dc213877d06b606ee441862d112900de12f8035013e2bac0098b1d162e002c56c81bb16360ecc41b89f904ba22041a4834b068a2b149d680370dd22c2432a86570d8607640da84ae84bb004c58e809f15d60ecc1b6825d01c2225212ec09f15d6002c56c817916b6097212fc09f15d6002c56c803d174508fe01a8b21013e2bac0098b1d162e002c56c8177163e2c640dd8b1b04720ecc41b89f9270a167c11f88011746212442581a50bfa17ec4ed83cd068a3e4a11fcb211162236a11ccb1902ee2c7c04f8aeb006a002c56c8b210472027c5758013163a00d458b800b15b20ecc4fc823f04be11342478491091a276c25684af25e229c4562831b108607642e389890cb5097e11f8013163a027c57583b316322c7c4fc825f04c620045d181a504d60d241a583452a6e1e243c38ac5046e1b0c2678b0884d7027c5758013163a002c56c8b1f270a167c1d989f906d60b347c9834304460952131cb1f163208fc12f826311c608fc0098b1d006a2c5c04f8aeb07660dac166836d00162b6458f93850b3e2c644fc86e904d62c24b0e904107ca0e1411184f684d7027c575800b15b210f406e82b126bd098e04f8aeb00262c740058ad9076622041a4834b068a54dc56293ad0dd2098c3fc80dc84c7027c5758035162e27e45848655248a0764361425f813e2bac3e2825e847f027c57587c516322c7c0058ad9082608fc12e425f80162b6412ece2d0816102401e808904af2e8c3dd423f813e2bac213842500262c741d9800b15b227e4226848d158a0d1490b8ccf2452090c11f85af0686095634a8882847f123c2488a710b8e12345628035162e027c57589f90fb60de427381b703b2331c423874684732c6c0ddc8e706f906561a584f682ef227401a809f15d61404647412ba0c2306207bc5b5126e1d2204fc013163a00d458b89f9013e03dc226847d08ee11e45908ac50b8e0d141d0837f048609145ff86fb10c6586c9b9865a81ef03dc58f81bb006a2c5c04f83e3094627e40bb8b1b02562c644018789032a2c8469096a91ffa1bec17c892704130d144318882832b23ac46d91d701ba0c348ed412b82ee2c6c07b8b1f0376) (ReplayFast.packedGroup 6 0xae4ab48af6818f2bc4548825b15d20aec6508ce3018e1c1c5e0842a818f06dc081892d009e153c00281b70dd22004405880f10822bdc239821b275a0a5c0638684820703c449e84990206203c1a580c70f1a08dc17982f9072a0ffc4648ad3091a2bda15dc62f0f0e09744058af682570ee45488ef9071600441cc82bb02560ca412d8ae8865319ec02a804700320ca427f8357251e310432243578c960d5a194c64b0c2215b42f785311d9e0ca41abc881288d0ca61948af7275a2912194cc2315e10aee578838b00220ee454882bb0a3a45fca2342bb87163be400883b9152214748bf8ae90c4e19ec1cc8055008e0d1c1ab835915a6191427f856d1806250c30b861105762bbc9c280190562035a017c02f075903460688328827f0d1409f444388ee110a135c40104d5071e03b81c689971a2c371401f8d16007a263c68b0b31002e358800a898b1ab400540ed81da002a260c6dd001512fe352800a82cb059400544bd8d46002a0b5c16b001505c60b8800a89731b6c00544b78e52002a25ac719001512a638a800a893f1c4c00544958dae002a248c6d50015123e2ca800a890f1c9400544598b0e002a10fc597001503362c7800a80a30d1c10f402980520142007c00f019903f607e836c82830e840a0444fa482141a221c3c713ed10c6017891e885f2014b514429ab4a0ba21d4c4830751108e1e38b788343068451a44178102285a015c02b082d10861d987b48833240c501440d805e246a1fac67b08450fae23f9246838f10b40e340bf885a02fa1f2c311107100964818024879323d420642b38cda4caa044c2b301110e4e61a8306852f23a414b430591ce2d0215ac609059d078e73a8174839b5b0416a41bfa9ee00220b3d5f10011051e0df88d28217042c186412b87163be41dc8a9100220f7c574824d00aa0e649d995f1071e1134182828b02ce4a74005410f9aee2bba008c3b3025600440a38ae880230ecc576810f15ce27fc00280110016207c24a414787660ee45488aed1df20e2c9b783cd089a0f92008c14707662bb40878ae707720e2c1ba85271c0e27fc650800b0c6600440ed95f11386086a095c14702560ecc08783b915223be41c583990632078c2f6853d056a3cdc9b781cd07990ad6569800715ea0ad457b88e705af3f7c06e42b5856a23420f1c14702560ecc1c581e315ea0cb4af88d1715de0ad63f48d6c83c72274150414787660ee4548838b07321ba47fa82d682570ecc576810f15ce0ee4548838b15e204ac08981470dd219ac28e8dac83531aa4005414787160ecc1dc8a91021e2b9c578812b02262bb43028ef90732306c6ab81d10d6a06a428e83190a9e012c6a481470cba39040ef86ab001506a61d9810f15ce2bb45788c1b1df209641dc89ed1aae061c0d481ab02562a441c583e5079906a630281e312ba257c498804f26a615442ea85a5101e0f22095caed15d20b5c703800520ba306c407880d03521752087c3b307722a4477c838b03fe2ba416b810f02ce1e540058af1227e2bb44f681df0255043e77c838b07660ee454881ff07d60ecc77c838b07722a440ff82d715d20154576810f2c422bdc008800b03be0ad2087c10f1df20e2c30983b307722a440ff8ae900aa0b5c313907f0a3a15bc27f864505470d64441410f87263be41c5824d12ce0ecc1dc8a9103fe043c57883b305ae0e2c1fa8bd105462bda087cef907160ecc1dc8a9103fe2ba408782bb000e0fd42458ad287eb27341c5439387660ee4548839907163be41c981ff07d703c416b8d3715d107360e685ed12cd0f9677c838b049a044c33593f31ae657c45ee800a87c31acc005410f87160ecc1dc8a91021e02941cc83e105460e421f0c38b07660ee4548810f15da028c1cc95f10c4e208c0058f0715a6591c1f08aee816f1e5460a805507ca2bb40ff8ae9016e0b5c1f585f50c261d2400c81d1021e4b3406d81ce87d701543ca82e10ae6029428e8d95210d0f963ca8c1500aa011c30e8e7f11fe00642f785ed10ea225c3b687e918ed0f863f492930032122c1c843dfa186016c12683cc83371e5460a88f303350aee15d82e687af19ac2f08c670a710f3608983cb07250eae174830b20ea0b520ecc2e918460022019c03303b10e96019903c874700cc4da438b8066536a1c4c03312c90df60198978807f00cc01f423b806608ea1bdc0330f2d022e019808a86e300cc76c4069806601a205ac03301690dbe0198854823b00cc08e436380661fb21adc0332e050d4601995be869f00cca304327806656c2191c0331d150c7601994be862b00cc347430f806642f2186c033156d0c2e0198b26860f00cc50442ff80662bca177c033165d0bae0198acc85d300cc59a42e780662cea16ac03316050b3e0198b10849f00cc344423580662a7a093c0330f31045e019879e81cb296484d403180620a82057c0110c52002a018c7e911ce00c44128b93015e12f203dcbc315d100c641288f311b600cc41288f317ca093c008800b059e25040938825049e23cc279844d059e250401880e50c3a2f94008800b00f627a45718ad7157a2b4c31783a70fc2220c1a78351022e22848a087c50fc60d0c43a84ed0f2a14ac55388fd0469045e167894109e601ec479803115c6004435e800a80f7209447984f3059e25040188be5002201ec58988b3022d)) (q (ReplayFast.packedGroup 6 0x352c891865f059d0c460ba834705ae08d41e6848685af1d440ba429f85aa23fc209887f10ee186c189938502ea0d1c85182cf26de070e83e8234830b23fc17f830d022e02a49c28ef502e904de47f861d27920614419887b062204da0c2c8ff0c3a4f241998303026f187447f8397071e0a7c09b89d682df070c1cb41598ee61db49de814516f504d606180b9030a0564177816f066a002424a805905fe37f41d282d70dfe0b3c47f81350c520b5405690f704690b5e31482bd0b8e220c169834b0692233c22e845f06f6085c2be87b285a71154467416f85de030c0ac84951bfa0af447f81850d6a1f14374890f05a60b743e8816e857310240ba416f8c520c1c15c90f102ea054c2074135814a04d4089816e830b030c16b86e9030a1c741938008866b02e4061830505410c9e461836e85e70ef426b42d785e6061616786270d6a02e406182ef060e0d8c18284951bfa1f443e980090dfe0b5c05c835b030a44aa179c0590172030c3e28363060a37f447f82f303162d5c3ae866d10ea21ec19c811685e7430c24a862911fe1ad40b78d2b05a9056602c86b5064e0b9a02cc0590f8a030c17984d502ea242c460815885e7030c35a8363092a18a417981f708e50bce06183631bfa0cec24a86290172016448584e105b711dc0abcf0702e90166061805917160d8a02cc0b905b6055c061890b0f8a0d8c5e9817f0c3607bc0fb8147099a13443b68235012621fc33680e705aa045c02c8d611f564dc43148283097a327216dc2cf0c4e02e406183c900120b3c0ab80c31e0e05d49c382db046a40c426a42db8c36242c0fb8c5b0ee60b54285849082af030c05c82ef060e1f141b183050fa21f4c0048335059e189c23f8413087205d41a384cf02ae006474d9285046a0e6464541578dd2171c25482f302ae0fc416d447f921623046fe87530e9e4bdc19d85f11a36138219ac90b00b611fc19a84cf262e2302267c47f066a1b9c11a80e71216104c21c8bd302ea186c26796792a4913ce003817489e3142c16a44e98c2a235226ac7c506520a82267c335062221ea25ec5eb0351129e0b884b5098908ee30a84a90ee50126316862b035215dc3d991290416012205cc0b9093a08ec06187c506c6090424a832881730bbc24e82eb01861f1417f838b068a0d8c12084950fa21f4c47f88c108263e4c1a28307068602e412a449d8c5210d66ad82ea87f300241cfc34f119108ee11d80af02ea0bac004846508690a661cf82348327127c0d484c503264434607963482b3001c17340b9844602e20abc3f907ee05640ab87a505320d0c467870309310f967dd84c484bf23ac6d0848304be0f949f1448d86a61312243cc25059d10d68ab82ee842f0bd410b4327864e22921fec4c1086903e67a3866509f203e2161c8e7065a0b0c950436f874a0dba0b9c5770351030e3e28363048205cc0ba83fd1102030c480843906521ad41a282eb08060f1c239cc950469100e23b84092702532426e8e3b0ab1030e1fe82ef018600243e987d10806455a21ac4b9010510ae9898bd909cd100e00482ef05fe2204185830708be117420184992c360d0a201c81b23610ff61b1817302ea0bbc061800904821f4c3e883070f8a0e945d488830c4e0b3c1fe844d07fe0bfc1a78403072a08d2201c11304ed0ffe48084390652476420584c1097228b40b884bd01065384b30833b003203b426e84e10a6e07ec09b866a87fb0bbc061915700110fee480833d137235c21d6c4e712da1ecc66584ef1a1d0e6e14f838e872b039c1d88f931abe27bc1a183598ef20d5e34a8644865324046564173818609041b1832906fa002417783a506ae455c23282eb02e6426a1abcca505fd0d4e25b848700310ca617780c300120ca450c82ea86530d8c17780c3001209041d283291e0e0c1c3e987d10c4e0b3c1ab869506860d641a9830c86b308a47fc435786a6429c1864353919e05ce1e2833d120211340b984e300fe4dbc1c8811b03f50ca600483e311a10c3e36487c285e70ff41fb81570bb10b6e1fe87a70d3d080e20983fa8187097431482ef06c60904473820301860b3c0db804d05b5080e47384a704050b5e15c817484070c2c12e86b70c52239c3e987d1060e236c6ad82eb057212340ba40c38616097435b82ef04821f4c3e8864b06fa20b4415801904ba18bc177830711060ae468e864121e205d4061855302a6080c1cd42b9857215f434b42bb8a5641fa15cc88321e20d4c439429795e21f1c577424185de1f1c17441f38f8e2c320edc52f1322265427e824108e102be0578882836f239c16b832c833756b46968388821f0e2447b84850662040e1cc91852b5903fe42585a910a1031e1598018816f00441c58ef907722a44081801107163be41dc8a91018e0e6432580ff15ce1e5402a867b0c3a4b3c05b819b15ee2a4428985e70bde189c548867b021e343c32c8aef01e22d140f98ed681ff00441c58ef907722a44063810f061e03fa095c495003218543b981f30006230426283910806127207fc83f0e7604ac57b899903b603fc38489c31c0d04ae12e862f085a2912087c51d22fe144c21a8ae8818f0ee4548838b002204ac57380c70a3a149c8bf8ae8818f0ee45488ef907160044063810387be2ba2063c39900220e2c1d0830f077204ac57380c715e2043c15d8ca10dd2) (q (ReplayFast.packedGroup 6 0xe2c1cc833d021e2b4401888f5025e0e8c09e84dd08fa121455e801910560454567841f19c1045612e87b121da000ca6885bb0995043e17595ad073200541c58389067a1ec408790ed159e053cac68114829f0e2c25182eb077256b41cc801507120cf43d88ac7021e43b4567819b03e2053a0cdc6ef0d72074a0a7c2eb00420734ad68399002a0e2c1c4833d0f622b1c08790ed159e0ee473284a30d96279488d837912ba2d7c81d819b029e2ffa0cdc2eb00420734ad68399002a0e2c1c4833d0f622b1c08790ed159e001c55e83b91cca128c36589e522360de44ae8b5f20760d0c4a5814f11960ef423781b51a2e381c1d182b508120aac158808306a6061606681a8829f279437d8924821f0bac01081cd2b5a0e6400a838b07120cf43d88ac713ca1ad408a81d120761d143a586fb0bea053c62b810f159d053e1c582eb2b5a07c435a8389067a1134264814f000636dca68414f959e360c464411585d656b41cc801507160e2419e87b1158e279426d84e5089a24045678bd91482043e88d8e651249005617595ad0716104c00a81151596053c563842103ee043c0df817f159e364448581f717fe1ba443687730ce2185451084791e1905fe4858bd3088210e40018b8b0c3653949e4899302fd043ead6838b03ee043c4df86370c2a072c131414f8716053c21c8abd004207340c28ad122ee09720c2c2eb004207344f28ffd1cbe4b2c24c892d03f1045600a8021107e049a00ac41305d6005445a80db004207344f282eb071610e46ef804b17160612025c021039a0bac4f28115056a012c0c2c1dd158d012e1c5890300950456441864b1441012e17595ad071607dc33881150ee2359c0df40158042073417595ad07160e241cc833d002a061421f85f518b2012c1c1401587120e2c19e82eb2b5a2b3c0a78ac7084207dc485801508f206720a7cacf08260e2c67083a3000e22944518abd0d6a1ae43e29387019a002c0b88405136e1efa081c14f116e1dc206dce19159d01be08881eb259a036c25b81ce80bf202c3c3888317a218ac313862d0bae1bec0ed402185d6066c45a95ad00422b1c08181bf0712015402f81d1042219d4405806f09fe1e1c28e81e90ad901be17595ad04220084563819b116a192c4f2806f0efe1dec364836504460d5c2b241e9ab5a19d42fa8c310cc5017e175819b116a56b40108103037e202c02f81e905d656b41c4805507160e6433a82339daa162a108c2eb033622d408181bf2b5a008439b8bd083d3040c17595ad00422b1c1c4819b116a06fc02a839904a61cb44058c230982147402f81518cea0544720800b088e395c2b6419b87160e2417595ad07321e540ad8055067a0a341089371145a066a0e4c15b0f2a0cf4119419b8336056c02a833d0f2a0a3410895a9159e10240cec0071579066e0ad8055067a1e540f4828c82070bacad6838900aa0e2c1cc8103067a1e540ad88f5025e31841468c9d042233ec961410385d656b408181d1116a0084563825d05d61adc627806e82070084563825d020603640c8410380422b1c1c483991cee19d415a87370d6e0902010c38900aa0bac1c5839903ee19ec0cd81c902a2008430b808d04722b4447b810309be0cdc0ce9387089108e6461838907160bac0e483990336008430b808d04a50726ad6819b00420e241c5867b073208e40e481be847356b41c5810f137e4c8a0e4c67b03ee072419b8e2f045f240c6fe87768393138c4818e2e804319ec1cc838900aa0e2c0fb815118ba0724969824d04722ee42b68021037e1c6c02d8e2f130e0cc4481940f045d08e61c4838b0732185c30880190c6e0cc40df8987045f0a2c14182a71c5e240c11c40218cf60154117856d033e0084639424d8712015433d8399071607dc62e81c925a614d43308019130e18dc19881bf0516155c71789030ee9066ead683890716066cb7c85131426056a037d5ad056a19d41c480550a8227941cc913f1f7a0934138874b0bea1734301827301d20d94491806f0efe21044ca85090a5e1e1a139c6430c9218a427f825d0ada370c0df4271ab5a0e640e881ad02a20364321862b0c5209740df8fb104df076c611424d8e8a07440a880d90c8618a45e8873284830bacad683890732189c69386431a6e41fc3a280d901e237ac0e88e3d039907a610895a918ad0616480833d24e21fcc0018bd3027905660b5800a828b0edc085413988f2102a023c047048104d624a81a882571ad48e384948173175c68740ad994a05d2051c0ed0989011e09a80590172030c3e28363060a23fc4608009008e029c05684a90be21c6c04580a2815b185405380a5060a002447f87730eda4ef409c8145015a19ec09580a389e20b3a023c7c5018601641b188ff026a230405180b9060a20f4023808b8c3a21ec43a82dd0f2a0cfa023c0b901860d8c18280a3107a00643e2813511fe230402c82ff030a011c045861b1bf221d4245827f04e20e3a045c2dd08264e1404182d7062207a40ce823504da09bc8a340478f8a030c02c8363026a23fc460818501720c14051883d0032104c17f8d7110f6186c9c2817505ae0c441a3823504e609d4023808b1105028e05c80c306c61f1409a88ff1182016409b8185066609343e2813705aa23fc05188c108260bfc14f8311270a10f41ad861b25de05641c786e90796) (ReplayFast.packedGroup 6 0x43c12e81bf064e008c087825d009e0e2c00a806e8047013c1c5806f07320e2409782af03ee043c12e8d2d02fe0b9c07c890b0922506411d8478800f0e2c0378077000e0e241c5806f067a013c081812f0732016404382e701a20abc01194a10c3603e69c384f281d70b7c2698387129e0412011c6711a5a0abc19e89b7104e0cac38f847b029619a4b249419054e008c42f828481a3013c1c5806f00b2005604382e7037e0c1c00a830b1ffa1b2c73280b11cc2139c88d83788123087c3dd4059800e0162040c17f1a590166027806f07160164154407f920212eca7284a11182187c9e4400787120e2c037833d009e040c09787950392056c04283dd1a62289412495a912020b9c9b88007057101d60f5811080df074c097838901a2015402782e9002a0d14081838b0732049c03a8bd300fe230447581bf010201bc04882cf256e084c1b880eb01062e1c155899d08f102465d4867500aa02440f882810b160544720814e812319d402a8083036a0cdc0ec975302661f040a6821f096101be18580550dd21bbc1be81a9098a19d4037848f1c8203e400c82812c9e0242040c38b020601d45e9807f118223ac0df804f0746011c0ed82e90c5202aa03fc07507160e24097810301a2013c1cc808100fe06fa040c12704ba132c0f8819f1cee38f433a80f1059e0df477d407f871601d41c4812f0206034402a8015068a0e645d484c101060cdc08a867503b2105c116807f0dd203e203fc38900ea1304041838b073204bc0688055066e04540ec804f05d219d403781030716230c027807f06e202044ce8018822b0e2c1c480750982020c19b88c3025e040c068812700aa013c174839906fa01fc1b881d9014f267408a40818982020c053811480ff34841d1407581020e2c03a88eb037e013c1c4812f02060344093830b00aa0ba403f86e90dde0df433a81a91cae16cc066856d2d020e8a03fc04f071601d447581bf025e0e24068801507320d1403f848684270e2c475804f07120e6426484d903b247641b8407f80fe01540da84c909b207648ec8eb702e907665128fbe826704cc333851d03b106d633a8055046501d603a8081821e12e203ac38b0206230421c808100fe0e2409780d100aa0e6403a84ff0b6606d410987c1269a289468882890506158c2688e76836b013c023877a80eb040c0da85c50aee013c1c58389025e034409382e900ea0e8c0238ec080eb15dc18580cd0c521adc34b86ef06fa01d400441b587160e24097810301a2049c72b860d036a07ac00c95af009e0e2c0818239002906d6068838b071204bc08181271cae013c00a8399036a08e61d182e91006230421c817516aa0024108c4ab04b906d64608439010201fc02a82130f824d345128d110ace0a22093c903036a2e2c4ec861717a50456155950708f212fc8e740d1822a06fc0e9804f05aa0ba4081838b0732049c481830b042205d421c80d12cc655a417782cf2c9e08e435b835303521314247883b04d508e6302880b20ea0c5c6ab874b0dd21bbc0e881a909b6123c23c40d18c0a202c1c482590716128c35a8d5701a22322117c6c90d8a10cc1ed898484233d9c00a4127809e04540df81d3002a0e2c093843902ea3d9c1744127822a06fc02782e9002a049c0f4cf6702e9049e02782e905aa0e2c1c4812f0206074c0da830b11821ad408a81bf10160e64093966305de07a423c899d144a28b41428317075507a617482d50616181473484de83b7356c00a41d3809e0b9c17487d906c1073e40582e8839b204c1f441cba5fe39841f488c68347068c3dd41b592065d3c46083371bf906ae3dd82d103470334041419d80b609820cdc171136e09aa0c3c1c90109055648184951181047680d8e0309cd040e00a83a11ac60e641c4812f02060e2c19e81550239036e19e80031202036a0aac0550f2a3164171828c825f0054ad682988207040c02787c50551040e081811584ba043e255801482070e2402a804f07160e6408a867b021e0c740fb890316b601c409e88b918f60cc402d8102821f07dc08787f6822b06fc02782e9002a04541d18d5b0c521f14055c3070c5a18ac4ea877b0efa09e411180ab23a104561c58389002a013c18e839916b601c425584c103e20154075812f0cea04540a893e9029f1984262412f86fa0dc2087c903021e1fec2de822e81d705ac48a81a301d6087c00541118222045633a858a821f0cdc172974e81b7110409e404f87420052025c16b0989008624784a90351005617595ad07160e6400a810f009600840fb804f089a137c4818252809f0bacad6838b004207dc08788b5009606fc00a8389009e240cba78317066e37f446087c510a617d41e1404f821e012c129402185d6043c45a804b037e005401081cd077227941c4825907160e64563804f089a036a027c2eb0042073408788b5158e181402581bf07720e2412c8c0911961bec28785511192013c4098a3281b7181425180d11aae306c0e881870356136c18b885310a21f743ed881301ed034637d86f9118a2144aea90b902aa0342025c021039a09740259177158d012e1c580db159e23ac175810f116a0054ad68389073207dcba784df066e11f46fe8ddf0095036e12e82eb021e22d400a95ad07160e6444e8407158e07dc47b84df08fa036c20f8abc821f005417595ad0712))))) (q (q (q (ReplayFast.packedGroup 6 0x406c8a4824883ab2fbc3138b2d0fa61f4488b892b044e0d0c44c86ff05e504061f1854102020bfc00482cf0c4e0ba405089d5060e452448e84d311061dec0d3c509032904060808a1115ee2ce436c8b15284a059ca5587890efa10dc102822b025a026c44141018d0204045748b0d161e27540d68bc5118e274c31481a68203075434091730202038c57741d58d022cb480d8c250efa231c1a4822b0e121eac10b9156835b445c41a819e813714241a58195081a134c04d91ba820306b4313884b1092452418d91bd020106b65f781b50359073644c87ce835b44fc3138813102208044c581cd09a612640b480e901c2113a080c43713bd00764d181ac802f0074174800905aa0bfc00b810103aa113422f845508ba05d4735813510161e1c5d485250a420d241a5837a83ab0074097c2e9178a0022076c495005a04d424f84c50046087c21d82ab02e20064076840906265612080c01d05d2002416a9569059d00ee73d8baa803b007459c8b0715ee2844a77803b15ca075422984510ef604bc24c810083ab007401d8ae529de2ce45838af70ef62eac66a87870f1214841028a1111ae0406080856480770074a778b3915ee005c01d8b39160e28443bd87870f121f743ed8bab0a4204041a182050d2a00ac7d5403ba9de2c1c57b8a112ee600ec22681d50ef61f743ed83d30a3a04041bc811115a245fc7358aa3109e04d20eac2fd14221b6458a95b9013612642b2877a80772c1cbb994ef15ee0934116877b101e1f743ed884310820f4c2a8851d22fe2a8c1df91c30966075401d422da9de08b4583424d95ee2b441e98785242d08b658a877b0a4e21046ea401d803a2b9c57889ed0e76227428785f304a62b4c87184691f4a231c130822d03a618a438195b9093209342ec422d95a611a4871822c84c3438c287862717f6349c8b988612b7212644b786d30aca1802129c5f315e20f8c13083751f4a231c12981b92222249a130c5f315e2143c4f68abf08d611b47d288c7000a08b40e986290e0656e424c8343049b159442582c51f4d08b639d8270803b098422e845508be007400b873b04c6192c116826b049a2b52135c44d08be1174131873b1cd604d4463827317b61c0c2698471093209ac0e981b5135214240d681951f2509ce325873b049b143c097826b0499098e22e845f1016098c4f88af90c4e2ed411284d3032a3092131c73b0a1e09ac4638bb704c609c6097888a84c7143c313826284d718a45ed81d3118e56e438184990bf61594425426397f656e424c85650aa9098611688c8849315542fd87dd04771b04428422d901600720d6c5650359074e3148511219106b630385fb10a5068e5ad81a2826b127c24a8135019a087c9c28083014605ac48a401d8766227439d80170f42074c56f815f16022f64465801d0c964b2c11681ad04734ec425741d3802e08e4226845f2cb21174735823b16021cec28781d30492094e87488c68493192c39d847113520924126c88b118d0926287873b0c52326c3058dd50a3a45fc120d1331539074e44e8b0f290a148c69391732b720f9c4d686d30b3e4e140e98082847711347358dfd113a20044628ee910022c043d0850f2ee602544de877b1a962eac3e282cd161e1f9c64d849f0122028a11cc01707662324580977310021e8439d889d003a192c119882104590076580850f0f42227458791bb003a349a119c1a50ad2127c24a802d098a008c066816b00322d6cacb8082845b143c04a89bd0ef604ec3f38c9b126900765808a05175636e4a3489e711c1005e00e8017166606cea6b96a881a32ea476085770059027631487030bb21afc3e14017803a005c1c690e113a1005e00e873b113a2ce45788a0516022b7c0af88cb0a1e36e46738ca50fa6207400b809d0c52135cadc8342813b192c39d89350366542200bca05002e5214a9195b91131007600e80d0805b127c09a401d805a007457f8aef1666280439d889d020244fc04e8c9b0ad24e4c1bc891d09cd07c63038f2e805b0e341f181f1003a20140168213893e12545df81a8803b2ce400e8b390c522bc45808569165a2814a1f88831a1e4b6c106834b0a89007657883e30e7622740da8b01165a281428788350402339c43c801d0d0e22620f6d30b046900b61f1873b113a07b41c6802d03e318a400ec1f1110600745d5835f1f5500b60da81f1052e00745d5850f005a0b34a1e95230c4e16bc113889883e31df411582231b72067c6408afe833f34848678805194606e40cf41ed85de0b5487082e8832b0d240ca41db83da1c3a0ecd117047d003600684ef1031074e0b5840a801703340cd800a8393234437f8ae924ba2b5a0dfcaad16622f0a0dac3b3016d067e10b8ba482ff0d541f687b30afa15ec4a9415f9672115456f415ba2e6231c3778b0a82a326dc76b935f0b260a92031cb150296018a0a7cb2b15da2f9c6248ac682971bac3778b1482672f9c1d7401782662bbc574801715e104ce0998b0d161e0fbc56b41338dfe4a747a994d7002e2b7a097c80d0bb9049e0dc9200822b0c14599411188ae057a087c0bb0c89040e14b877a81f337f43fa88ff01f21874513830d0f42011c48c406f80de03e63d080d1808e0aa2037c7a1008e009448c830c80b3309c167404f80ca231a011c48f035100561be88c6800f013c003802306fa) (ReplayFast.packedGroup 6 0x1ec00b849700f6001c3f488ff2c8a016c04e89e50c5201ac441844d08be11744cc8e6b09a637f40ca96dd0a1200ec560409d800e116c035c7e911fe232440082d11bfa01aa00bc041001e005c5688345175201ea00bc00f008201ec00b809b89562afa00bc4ab13ca2b243148815118e005c38187052e5a246424c87d30fa211d4074834280f723fc24a849f005a1314b6e8319020219ac3388a548083010403d809b01fe2c5204dc00f1bbe1a9c46586e9013a1fa447f849511820f940a4407b80f602b204cc7e911fe1254005978280f7003c02087e92c8a23fc04c844d1cd637f44609385001601ec045880105da45cc457407b8136116c1a2807a81372b042858ac2808302b404d8495001e010430e88ff0986042204dc5610dfe026a084c76d0ee65bbc26240e3892a129a020c041015b2c548038ad08083001c0208561015a232404c96d50392037e20a867e815b59a422d88c52cae00145614099801e001c02088c9119620043748099013b4a7404dc4ab1585026647f8495098a05ac001806b9182104c9c284ad0c36099a020cae9200e2afa017d36f0912096a00bc8c70e061c1444183491a024b6c50f400f801e0ba400482ff01c6026c00b880b015a0ba4076862911060d24017837518420d2400ec56921f6247450f4017801e0d3c097400f836a003c00b80e3013619b4325873b003a27b457b804106ea3e946118c21227e147404c8ad321c63fb446489990dd211a4334888b044e044c035809d152102661f180ed2726232446381b90285010600e8af701c6026c0078abf00822d5456980ed0c52232411e8c2080831f2c00ec017013619b40208099003a1e1c28e80df0203127c33140df8c5204b200ec099002e038c04d80df001e19b42a08801003a125424f802d098a062c0118f470cca087cb7681191ba61dc206fc0170136010404c8ae515a2342433680f115ca0d344418629093e199204cc041002e026c007866d101632946664041802e038c04d800f0e7603b406f8a110c52026408487870a3a45fc551820f192a04040e989a51092212c35f936d094a0102084c0ed0a82007640786291422192c39d888304020d2c00e810115460f7c55d832108ea0d7418441018c52083c64a86bf1129026606f80e301362b4425580ec803b2034314809903b6007427e86bf0a121a640be864681bf038c04d80ed002e003c2a0873b176e24749c985690932268c26983f31016232422d8c210c5200740ea8882801f2bc41d98af11672026c007815f15be192c39d80df250208e206fc8c910423c2c49a400f8136038c07690fb001e038c04d80ed0c52192c00b8541118e1c14464936708ba134c1f989730f0e1e24441853f1a8206ca007c09b01c6005c2a08801020208cc41084e709a612644ad8973100208cc0768629140a192c39d81d3026a2ad400781092b721afc284864301be13da084ca0502120de40918a2903ca4c6a09ac0ed0c520f7c08440ed826a1fc40764109940a09040d388828203200404d80e304662b2cb2c8a050412485a07fcae5260e2b4200ec499044e01b400e409b8202059c0808b3915ee005c0848789162a44fc36c8bb51422150439d809b0636493c21380fe8213203c58a86d9203a44fc04dcb150db22844612911701364d84aff41018212038c0e7810113da2bc45748ad30c4e4abc8718d150f0e1b0c1aa944682031e8408081f1218e2b5a0f8cbef042d07560d9806b03e1073e7d2810901c64e5c5f787a1131631fc37f87071016189c56f92af1042139c441896d06aa1b0c0ea84fc8213042416781cf047507b6167862703d908ee17482ff01c60c1c3d0821681ff03fc11d422789ce12641bc856519c9085e8a49173123a2fec0ecc4e712da134c3139117110608fc0ca81d58a1213d43bd85a30b05073e0e7810987c604245748fa50f12406c31388c91a2a401c0a14169844a4524313901b123a134c0ca8882821305a408481b511922474100845f08b61e244cc8a1f005f08a4017877e836708341234169901604265028b0f290a06d408491490f0e4b6c0ec4109961e407450291171316208411f849907ce134c8038883251e25440b4834b0211063e254801881c7005c07181b315ee2ccc59c8ae50f8e01cc0b38415031e52aa0d9c1b31f462bbc578829715a6150439d90cf21c611a411641b38a821cec0ea81b30f8e201412441d595be1a04652412d80e6220a080caf1194a2b7a071c0170a821cec080864b01c62ccc59c87c729561444a1288490f0e26940ea40e38202038c0238297036a2edc09687c7184636d428e8ac9041e45fc54d420f8fb61f7444692a3072904b6340821728923124464820125b609644cc845f143d038e00b810107c61504113820f04b21a0432580e315de1df43c48223025a1dec61189a51b6a1424297824712d62652071c681049a038c31481ac849b1cec34082499192247422f822d9092336c5f9851113bd089e1f1868105d22bc459681b5118e08043bd88350f561ea496d85d2842f2cb455a87d30452080463a877f081a03a4218420f8ed6081610282ff05de10bc18642059df25afc402884b041e0c7c0f9c201033d075629f860712e6269a080c0170e7604040f981d516661f1c59c41f383e62c3a0eac89d0e76005c0808047036a0a5c2a0862717de07543ed82270d02)) (q (ReplayFast.packedGroup 6 0x222a00ec00d16462bb43868b0b0e0e1c245f38787110631243c49157194a4b6c10686cd075a287c4b18f130539005e05e800d007e231c00e80bd001a0c2c17f8017007e1ba43778ca502ea035c01b84c1009500de9c2801716b600dc04140d78972061205ec01d05d20034405803e816f5ab40ac401d801a00fc00e89ed15da2bc47d280ad918e02a60ee8c210df61be4464805f06ee0be41a3892681171a1cb0d401d801a00fc008808b003a2edc463809d8f0e080446492db0d9a1a6c110961b1e0a1a82045c00d007e202c006803f1002005c3d08011003a2edc411881f1042022c04c8fed00a62b7a04cc821103e1bec462820113b604ec32d408b90462c3c98981d8803b2edc5928f79123a08043c48bc51332231c0b4913f08be116c4458227003a03a423a40538ffa068c260843d02d61314a7c8352802f003401f801705fe022c17482ef0616028479982d5008e27541cf8ca5123a4c4c24c892d085e081402981ff046a07841d88d7c81170bbc1859647059d005e006803f0d02005c5778af1052e040c045958f174a4afca4889d30f120f8c10582c10ba5005e006803f176e026404e8011002d00be0178cda813b1a046528b231742570c2ae890d033d02663408ca5176e2c9459694491a2e232417c882313324c4c27383ad12c6082c1109128811727b45768fa315de2bc45698369174a397c87188c907da0a6c02cc4e700771a6c441402fa3a209e200bd13f123a4c4c8d9820109ce196c34d961a801f07cc591400d802e003417f800f02ea0d1c20a802f1dea0c341ef81c2805f01640ba400f801e0034004802f0fd2005cb22803b011623fc46093850c3604dc02d90c301fe1dcc9de8147135606f4977839104da21fa01dc00f005e1fa401d408b859e1fa4b22809905fe23fc4608413270a186c278808b100226dc0d2809d0cf6066204ec23520fa0b3c37f830706960d24467845d02bd00be006800905de003c07c804705fe23fc0178175074a027416986e90dfe0b3cb6e82a8813b0bbc1d2804700b25b34016402f801a002400782ef01f2011c00b83a5005e027409b82a8813b18a417780f9008e23fc167800505aa187404e88c1270a01e40bb87a8813b000c45d8179008e0b3c00282d50c520bbc1838ba9222e01e448c87ab0f5a0d2c27f8509081a0c34147829309fa1e5406b84e707ea07b2017c8ff015a010408480e305aa230430d80ff000a0b3c24f802f277a1dca03cc8831cf61e02006c09d001a003c0b38af714221fa43d0801711fe20fc44e80a915ca01cc20a8f951dea5b0c01a8abb07be2c5403c80bd11c102a6007809d001a059c57b8a110fd21e8447f883f113a0f8c04c862903a6046403c88e1057a00d4503822b1bfa2eac3bf88c1160e13fc284863f270a18740ca85c512ae15dc34e40798efa1dec44a8923119a0d2c35a91d306d900ee6fe88bd006f0aac01b400d801e005c04e88ff001a00ec4f68ad3016e0d1c86b82011e0e08ac1148f950c52189c34a834315521254574946907be127cb6e962e8077003c00b809d001a1e8401d856925b643ec273896302921154035c347082a418c660403b8fd223fc0a484551ea6329437488011f6e050a006c7e90f4223fc41f889d01325914314800d13da02dc88b888303a6046408b834b11822254209938511c20b24166861b17561dfc1b98ae70a12039c04584ed152200a4413803b0cf60b84554400d836a02643f4964511fe01ac2268e6b1bfa23049c2861b001a02a403c80ff100226dc42e87890cf608dc1cd400d8b3e4b6c2b490fb09322f6c31483e306ea096408c834309a6139c88b803504420eec00681948287125426288c102a6080a04ec09d1666050c5728a1102ce01cc441820119ce20d47ca86950685050e04e8b3302ce339c41a81430c52220c08c8201024b0d2c20681248287003c0b38af71422005c39d889d015a2c1ca778bab044621e444c8f9301d22eea09ac2290c52220c1a4834b106a1dfc08c840c8067044c019409d813a04d40a18629148905fe40a86ff11064abc467846708d205fa09ac09d07c6050c4f68aef016e027e40a86291106080441a8119026a0d2c680809f128e5b920bec195070904de3368136828706d40a1809c826f062c47f861d05660064244817d0eee04dc00188bb1c3d05f66fe88bd19d9050e2b4862911061cec0a181d3069604644cc92db112a0cbc1f38a072636258471a4143976e15a409a814310ca1aea0afc6c31cb1050e26b81358232074c097c8350685046631486bf2a71045e35a8dfd0256190415e8509005504063e280030efa1dec0bc87d6813b005c00788ff092a027424f802d098a430c2bb96ed0ee6186c084819311821f14080868d15dd042624a88ff00825e0a04ec09d02124efc5694109813a040624a88d10dd213140a4815308aa542204ec495001e005c47f804101c623049c280ad01fe02745778ae928e22b9a04ec413013903fe08b80a8815b125447f804111824e1430d80e3021212a409b8018813b186c05681b50c360272056c7951066042443a8333095220f204ec09d089a02b4374945a815b13140d484592b2902764658cbb095d01060718495000622ec0b594f9031e131200bc00f008201ec00b809b89562b4200bc00f008201ec00b809a807719b43f496450566067200bc00f0082) (q (ReplayFast.packedGroup 6 0x5e37880450e8900464a684e7020a06c2006c011001a0074018801704ba12740db82c301450076008800d003a097400b830b0d6e18a41518642803b003412e801105fe005c18582e9093a1adc3148307227e04640e98fbd0c820e1449187d70a1206543e2804706d6104c20a8175183a448401e808904ad004605c80170022003412e889d0c522f6c08c801d15da077c7828fbd0c8200d449187d70a122bc47838dc702fa006a00ec017002202e4006825d003a00d6006825d02322f6c3148031036e0cb416186e911060d1c904834b2f0e1adc15d8340803b046431480bd0d6e06442868fbd0c821f5c66080bf003a00d4025401d8c521adc320850903a604645ed8195003a255c4cd86ed00c102fe08c8bdb00f102f63148b25227e012e08c9117009502e600b800d017200c412e83930c52445c4418345158e2b2c35b913f05e102e6006825d002e18a4008811911060e4c057c34500f22b22051cf0b02e9005e00680171a0a02fc01c8347015d005e006825d002e125c47494ad05f626fcb788ba2802f003412e8497001a028c12e80170c520252051c00d04ba230c36c8095085a3c3204ac119009b220c1a2834b29da225200bc8e70099004e73883d8801b0034009801705fe00241858307012a344c0ba409587c61adc3778569003b3ef40514017801a005c009801d165632a455186290d6e19040c880e102322bdc2868a1129de074c466850919820254051c6290c82142488b893f00650256595801103220384508814b0dda07fc3b78aba80871adc021401d803a003400987a1014602540ef8042812b344c04a40a393fa2bb42b48629222e02e47de86430c8223342848cc109ee255c0518032817300440e9811915da27f405181c506f208ac3128a068147074c08c8629222e2bb42b489fd0e064b6c07984e704420d0a021c6ef0c52290402186410d2e0ef487d84eb0925005e0098017003a003444e80070f4220fc0518a1115ee2cac568862903221adc1a280e901c203f432087d7084a1444470877c8147028c4118c5281471bbc035c4ab158d004e00e801700260bfc03580a3001605d47a980088147004c006830b00120bfc00b801d00d6002c0ba84551fae08d4374837d02263d1c335867506325e241f0406b802600241a788cb00260bac1a28007069e0024006830b05fe007400b883f0dd21bec03580a302ea0d4420a83f7095a329417b82bf12520c92051c7e903364e14ba8808a80d71ba406b4013803a005c0068013001601ac4f68af715da2b4c72f92cb002202461a3805880d7005c00e801300161e8441f800d113a01ac5088b2b15ca0044a828073006a3e4c20a836d2d86038444a88e11e0a1b643b381ff160d01ae00b801d00260244035409d9332080402c84d30146196a048c00b08aa0522035c017003a004c00587a1001a0244008809d259601ac215409d93d204ec4ed820117b24c4c96d865a8123004c0068017003a002c56d88cb194a004406f400b8fd2066c04884b9001502464c693850816103c24582ab0032020c24784c102b1022e06b84c50982020a009c01d002e00340488af716562b441d38a110f4220fc44e834501164dcc92682011106027444a869b0d2a23842d4811104fa004a04ec3a7068a0dfc1218b83070248a409f93730116493444188950d361d9c4709305129a224449d4091803a1e840068011072602443538ddf013a2bb455f8ad306fe3c1c72f8ffd10c5027604e938b26262f6441084e7017201ae4b1806a812300340088393003a005c05e8aed157e0d14048846b08da01667fe820100b1030e34d84e6817b007400b800d00220e4c05e9313012211747fe84d309ce022c100869b0cb6220c051c22b019e0652048c7e91192232c40086e90122100405184c1035502f6563845b25b6157c803893481732af44f483a70162232c37c86fb085604ec26986930172220c4319194817322049218816813b2b1c56d83a7069a02c461291971269026620784c109725c8a021c6c50085025635b86ef038a15a401bc129006718a4019401d803a00241d282ef001a0c2c17f8037110218ac316848707f2026404a8d170df21bec07383b113de0dea01bc01d00120bbc00680c3061600dc17f4099846a3f140898cb8806f220c68b86fb0df200dc04ac45d22ad00de1a4834b006e0dea03cc03f106a060a00ec01d001a2cac5998af714220044100808b106a060401f404b824a220a019c64302ba43c200ec033001a007468b8823164500ce00e80331a2e2bba019c04b0c96003400e85612da2345c5f08a0123fa3d4c1ba931313320f9c26984e7002225644a8803304020584083865b1dca08ac06784f68097003400e8017107e1584b688d1717c20dd458687550c4e08c46a58f052626220c3c980c90e92078410d4033818a34fa00ec00d003a1bbc38186ff0e0a2bb45918b0b0c522f9c0a78c4911061e248ab92db046e08342268a1f00660e5a00ec01d0df21bec02589ed15de20543c387892a060be43668079124e0eb41f6829b007501e6431823c8097003400e80110df21bec03c80990096280404e404b994a0dd4464845d012a11c44b489751342012c3c44099802226ec04c4079872602741c98098809707f41d68f13225100fe673812e806f142403c401d801a2bb4591801d0c96455c22f845d0172) (ReplayFast.packedGroup 6 0xa401b80450a822edc04681e3068e017a046c03d000200a401b8bb717a21bec06f90e3012101b61a38f9501ce473420d8634808b00a45db8c230a3a093c5e886f50df638a4af98a952f0e438c1dc8058806f003421c800f002500a612c837515320ee41008f79178a1e245e8899905f206e450f4001807a00040918029006e28145658b2515be119446586f50df61be41a692cb1106493431580ea80773e5403c4037807a00040918029000e377c5db803b006e2af47ca90e31cbe46cc100865b083608ac6ee4037807a00a400380010246377c01d8bb723664bfc8cb803680772b1c56d803b0c96087201dc8f916161bfc0224029805200f45928acb068a3984070402980520f8c003803b019e2b2201dc03d07c600ec01acb2302422e8408f4029800e00d4000803d001a128c0148bb7101602b201dcbb723664bfc730803789ce0d14100803a80530f8c091800d0946227456389fd15620d14114802910222fcc42487db003500a697f800d094622741a2855f04520a1c24c91690312260c21982c70aca01b413488531f0a15240144035807a004c01a872d158d00d601e801307c600dc01a4013801a10e400940378dde00da01ac03d001a10e47bc88c70dd212ac05380352c9e031201bc6b71cc200dc0e5400f8c521adc8ff4001801e554c00783c1000202345468aa501ce0a1c0649714811b4bfc054803d001e023437d83c100020d1402c40a9801e2f44aa9408f8c4e023a046cac71532482c558400f807a0e4c063800f1d86023437d86f9018602a4761400f818e00f4003839307c6003c06686fb0df20344061c00715962a741a280e7110605044f780c281a300f400380c707c6003c066839301531a0405440cf8f8e20d40f940a9801a128c05440cd8726001c0668acb165a2a741a28c0b01ce47348d58d5f2dd6231c165881b0c6903361c98007001a128c44e8d2115922a6c1a28c0b239a357cb7582cb045e075a007cb2516462e8441a800e818f00f400380c71bbe033402280cf0df60344070c00707262b2c0a0805881a300f400383931bbe011400684a301a1037e00684a315be034640580a8819f031cb0040cd80d61bbcb0040c78f4200f40068439017e004e05380352c9e03141a98e711382004c3fe81a2818b008c2628171003102fe31480432c7d02e65a7877a808b2c94563804515b5022e3318665063229541f0407d99022b02009c00d087201f40b581590116123c0094035814e00344568b5b137200d40ac848f0031029e00684c109722d6c04182ab014d023624d8ada80cf062c063406180b600341e2890300c21db436f808d1eca346a02dc00d07d6016a030c00d078a184430b8d1b0119012e006890308f239ac8ec8dfd017101267858ade807b0034481803d00920184033875700962a8c073812b01a601744608ae500e61f147ca81ba80cf0184024803d0136028a030c03d00920184033862900ce074c88b811700ba3c1c0a4405d801a240c21c8477185a476446083c503ce0172033c00d092a03b400e802100ce052205cc035079d01860068903000e028c31481d30402046408b8060814700344818495005a127c01084c5019a087c86d8a550a29018600688831bbe0d2c21c88c10f8a2252024c03d001a240c030804916722ccc28180b90c52084a025c27b07720314551404980c200f40248bb7009618a4ac796a9092a127c22681b90146430c05f8a9b029244fc96589990772330c113404b8d0200340258f070f122b7411b847724f231f405d8a9b1566190c064c88d1231012e402894319b609e48678d21174a220c10382f505820fb42e9404980c200f40068903140a2cb434080c900962204314862b0402125424f8ce7106a1a54a24802b007e0a5402440c98772051454e80c583ee503412d4061807a018459c8b3315a21f1c05ec34501a102de0c6889880c302f401e873b000e01844408bd12d5211340dc80bf0c5202dc24a804501462b2205fc00d087218a4016815508120b642db40619e1a02f41f180610ec902f6340803d140a2b2c5968007068a435c441924d040208ac314862b19ce13b4a24802b0686125424f8049083a10a205bcadd157a20143e390e125fe08b201ec00d120600f405b86d91d5e02f409640b7807a02dc0068903017a0524783800d0c52125400e802100cf019c1f580188043125401040bd801a10e423b8a31185a476471683c7078a0ac41288650816f003408680070e7602f44408a210c52011424a947b087205545ad816b016d02f6006810d176e128c05e8ac3095605ec7b38d35101644fc56b8d5d087205543e28b5b22d605e447740bd821a2edc95b800d0e7622747838d35029210e40aa87c516b61dec3be81790456073201ec00d120600f436c8b331d5e02e659c800d1e0e437c5728abb078a30b201ec03d0172003448180bd0c4e18a45868495014502f60068f0700c22b746108477146230b411b83c70ca102e6a42804a807b043401e84ab092a00f405c8d5a80bb393c5ad404b801a012c35a8883016a0f1c02e40b9a8fa028e69082790dd205ca030c7c70359012e0068903110602d41a383c515be2ad421c8196803b00740064045a1c6465c2328eb71e4e24d43278882807b2b2451094ed1e0e06b201ac00d087211ec460840b02c62d6a00ec4b501ae13144e5816516b5)))) (q (q (ReplayFast.packedGroup 6 0x9419e890100c60f1402d804900d2125401684c5063219ac1f5806d221a13a400c406980c6008c0228ba9001a24041e2806d00d20d1c0f1406d801a10e42014069976e18a40068025007a019e3148f07013d00f601e8afe80c7008c006802500f618a403188830f8a0d1403e4063801a18a44418ddf06521ad409586410a1e152a030c00d00de0bba022c023001a009419e804d008a01ea02ad4ef109e2a8a026c00d0fd20cf448083c507d601244db80190c2a5342024c1ef0902138a022c00d0fd201144db94d10f76186c30a84c70632272c780875d0ccd0116052804b092d00f6287810e80470034011803d000201141ef83eb046a039c02482d51f5618a424a801d00420062024c66d00cd01160008023007a0bac25580a2807b000401182ef05d200f487082d50cda018201ec00100460bbc02382e9017a0baa01cc00d04ba495424e4023800200e412e8023093900e600082e90012004405082ef06163ccc16a864b060e003401c8075011a05d41a3804480730004174800900220bbc02382eb068a2ea40558d5a80230044000830b00720004004800d01220c5201cc00100220c3400482e9296e0baa008c00100120044185800d007200bc0ba82e9007a044c0728082807b0004008830b001200e40178175068e0ba43258307007a1504022c8830c5a18ac7fe8e5f04dd00f6000830b00120044006803905d2202c16a824f1a0e1f141f583530cc60c6427d839c8073000439582e880230004175800105d200241a28ba9002607a2000c001001a23ac4618011009a104401e9255149200e201ec04d001a000447580110822120c46d94011b4200f412e89c104be01240a28bb70a2e18a435b8c9502320112026c00d000200446d088eb0906236c2f88801192227142228276807b00340008011006f2724011c00d11d60f1412540118002097422580010022005c12e88c300461b6404a4023801a0974885847d092d005e3d1800c802300040118bb700220974314961b00990046003800d11d6097446184a300521b6410c8ddf19521adc00880971585004635b81311f7a32a4b0d8017006e313c008403782f61752014d0891e6203744ee4023800201ac12e4001800200f459c8055000200f45958029006e00340119505005e28c493c86b702a6018a011c001167200f4595800d006e00a40918a11094601b40398b0700ea2c5436c80690f8a025c35a8e9b07d600642478eb10045025e118913f1e0a41847de86411832142437b88f080e728440ee406d82462844251917702321adc5838075162a052c89f8c188053000401e8b3900aa00f40008b2b154632a41dc8037167228440178073005100de0008b39007a00dc02acb330f8e01a201bc00115a20d14003803721b22aea01bc03d000200dc0368b3915a20d140038b2b142200340098ae51f2a025c5838055035e2c5202ac05515ca3e541e8834516722cac508867500d24dcc0bd87db0aca0de404e80d91cee053404d81d101e21ad46e887450ebe1d2a04ecc3313de0d6204dc05507a2048c251814d050203c48868dd1098a118c37480f6812f1d9c441406d8002026a008c8fb002100de01e800115462ce45688345000e2844014c06901ce22348c54001801a00a40008037078e02d401e8b25140a128c44e806d156a583484d8145045210e493c8443122207447be801b80361df2036c029001a000401b83c7016a00f45928d9904b20dd4006927902262b7c52c882306a6199433586750a3a397c7fe8b010776088c5d54037807a00a454e8b25140a000400684a3113a0ee401b8ab52c1a426c114806d165a1dac3e8801b11020ee4187807880db32a40174037807a00a4592800106ea096401b8b2d0d02512406a96a92b1e3ff417c81b9075a082c50f4037807a00a45928a9d0772281401b8adf19864b2c72f809c80bf368c5914035801a11dc8ec402980be00d4014800106ea00f4006806d2136096434080971b46438c72f91b32b1e134c23886f507e6268458681fd1841025e0898a591b46020e1a980a680db017c01a8001005200f4340806d15ba1f1c6838ad5118e1ba485595f280db00d4340805f00520004006847724f247641478ba52c85017e01a8029000200f459181211742017c56d920900da188433a80b880db27f458589431106088c318863309fa2fec31188c880bf003423b82ad23b100d601a805f00d901d6089808300ea296404b405f976e0d1c0ee805e814f044c6e1866a80db000401a806d13d2037c5e840838cea2d0a036c72b005d00d60148001007a003401a8adb1ef230844648f07046e11349f1870c806b00f40069279005e4adc585402f801a11dc5188e6b23b20ac40448082805300f40148035005e426c0a28bb7001a128c44e80cf01762acc1438d4304525c546e3822e805f00f401480350002035404691b32d5201b40f1862312da00bc1dc8a9a80db00f40148001006a0234ac78bb700da037a046c00d078a10e423b8a311c4647644e38b871ac20ada036ce5f2366438c5db8f9500da011603c8a9a806b27f45918a99006a0ee401d4029807a0004006802921362edc0468045012310e423b8a311cd647641588089001e020e0b8816b00322d6c04187bb0be2035a022c145220e2a9c0228a8e811b05145db8a99156208a4022cd1f01923252014c03d0002) (ReplayFast.packedGroup 6 0x38b40449163136e278c0b7402b8c5204b400296090053001400684a3213600cc56b400b802200c4002800b0047426c0a44013801a240421c8477146201b40b58171078e000c0fd832909c20cec1fe40118002001418680110452004c023877c802700346d088eb0906236c2f8825d11860c2c872802908461b6489a823480230004002830d05d2004c16780110029004e0008005061a0ba40098015a1be0bba009c001000a0c5400482e9256e00ba002c023000a00ac024802b002a003400280130c5e00b4012c1c71e19004e00a8013000a008c12e8041004900ae00a8013000a0c1401c8023006e2c52009c005004600ac0098049962a08445614013802a00ac009800d0092071c6ef8bc2809300ac0028013005b18bc75740138056001412e800914222cac568800700262ccca63813e802709745958a110012004c572813f048a1184778402b800a003400a833d00460f140168b15000a008c00a800d067a0f14016802b006f005401b803f8c5e04b2016c00d12020cb42418e51075100ae00a8037000a008c12e802594922b92002c01500460034461802b00920014012802d000e00fc1f180410c5201444fa809f1619014637f80fa8083003421c804102a900fe0158015000a230c0168007004601246ef803f13ea2b0c5868ad7152a11944418cc305223c9c8d580cb00a23d1460b82de80a3032c67382010c56014201fc02b212900b60068901005900ce37f86b7253a29041de803307aa04a408e4005800a0124011802b1186005441180690f2a04ca002c049000a008c01588c3002a001c01f8c4500aa016c3ca813300b2586c03c8b0c80b7003421c833d12020fec00188b902b205ac631813880b3230c09986f52c8e50b202ac007188a22043868a212332157c02c403f9186377c0a48883144200fc8048b54809300ac00680150fd201240268497009f012c1948615104e4bda026c00d0fd212540aa9287003a11044db81a280931e8401580bf004600ac00380131bbe0524024870d144200fc4fa8eb70df602c402c4049802600ac786403f8e1a3134510402b802a008c01580390c5200dc01f8f0715ad00fe00a800d0056009401c80370a163c2c56a4039801a240419e83c500920094011849507d6006430a84a9064500ae00a8005007200ac01188c3001a00fc026806520122054313803c8057005401b80230055013601180371186052401f804d15f22c2c4fa97871756220c11181f90d3624ba026c3471a163d6a01fc00d07d60f1419e89010f2a18646b88bd301b6315c2728d1b1c463a0c63183e08073005400683c5067a240401c89b7090225142714039809a1fa4006833d120221ec04292b122c500de00683c5087211dc62b402b918600ac58590091b4500ae317802b1e0e5b52015c05f0c5e368c4fe817f15b50016002802a805b07dc04081c0800b00341e28023059e189c00a808705de0cf44808815000a0b543ca861917a60b6c62b4015800200340168015006e002200ac02300020ba44058015004600041678627001a00b41e28903185a055a015c023005500b60118001005700ac175401780020b3c17482d52ad2002400b837d1a9500ae80382ce804700b40118045001a0cf4480803901b6015402d802b16562c1ca77803f022629648bb8062807f2ccc5088ad1068a20d45d58ce7044621e43648255007d00ae016800d0046240401c80db00b60154032833d0056044c93c8a59009e018e1a9866b1d364dbc5cf80190bc25342027cda300c500ae0068065113a01ac015800d00ca01ac0038bb7009e232437d844d07fe05246ef846700b100ae5db800716462bf45a78ac70f0e20d46738201068a14840158879016e0db2035cda300d5016e03a818680ab00e40168023008a016c02a806f165645dc583406f804600b401c8055001a1e84037405580b600341e880db008a0cf4480801300aa0d4c06b8bd321da04f42728c5707fa07ac03f8151136e044c1eb94d080df02fc93c804300c748245d44039805a008c022800d0946227401c805b00e61f14001817900de2ccc595800914222a8c1dc80e71246018c3bd883506da18e4783822e80df008c022802d0072016c03980030fea003419e8795120218645e9806f07fa01dc03d8ddf110618b4080407b878a0fac27283531c46131203bc00d02d626e42464073801a0cf43ca89010c322f4c0428d7111822d5c1898cb280df008c01c805b001a0cf43ca89010c322f4c0168023008a00343148069078a023462b844d17ba576a034c629001a220c6ef83fb00c70d2c080405b801a0cf43ca89010c322f4c3f4808524e226dc6328f9118cd00e60118045001a240401c800929de2a8c8998dcb0772039c31686b500b500e6016824f0046018c01c8069001a24041e2808d01de0d4c3328663063206a41f084c1221901a65db802d000e0034011890101160d4c4dc8ddf0292220c10090d71f2a18b434a822b0fae00fc1a1877b164602ec362918a80c700b41278023007201541a986650cc6022c08d8319136e458a02ac7e9001a20a4ad792b1170900e6016862910462bf45c78faa805b008c016800d03ee036c1e88671083243fc4e5402d804600340128045120200b401c94ef1546015489983b901ce1254316805b8202034c460404580ee003201cc039001100b60228023001a)) (q (ReplayFast.packedGroup 5 0x8047ca82291ee6377463a8413081a439c0aa4003800a0034001800b1576071c3148a0a8017000c2558009026a0454564400389560024002800d000607dc0058aa5078e10640598ea504ca2ea40df834b02020ca2005c009001a000c481800b0872003c09a8ac8801f0f1c201400b826a3c2c56e4003800a05140018ab313c2019a001c005028a0024001813515ba42fc54d4003800a015c006813515922a6c3148477146200f430e80e7001a10e44818c950d6a0ca407a80030c8a024c0fa816309fe5374270801910d217b42b74009801e002c1758211001e0014186800b05d600340048011010e52dc1744011801e002400582eb000a0c346e782ee801f0004002800f04ba004401187e9001a10e40cd809906510046009800f04ba002c0038005001a128c44e8011003e28445688abb0db20d141148cdd1e0a006a00fc00b00260014008800707260014012801f2c3601e2012cb0d15921bd4047401fa6aa08a468f40138002003c12e80050026008c0068053146e007a009c00f04ba002c0038005001a128c44e801314222b4455d8b33068a08a468f8f0719ce006a009c005001600443258012803f003421c83ff081605ac0014013800e0e4c00280131106586c05740139102435ca36862b0c5a080403c8ce7106a13f4364887913223ec4287852f1a1d00460038012801f0004005800d0c52009400f800f0c52002c003814b00222c545088ad1068a1adc69380fd1a3a00ac84991b920820f8c1a04011803e003c005802907c6004200fc00b000e0014009cab1158e08a472e401180860e4c00684a30dde231c40d83bd17ba1adc314819107aa43c434b8a411aa603042be8952801f002c0038001008a003c00887a1000a20fc44e8bb700262b4455d83450232074c48c937311c1004e0008045001e00443d08042802300140088b33026a2aea008c005001a1bbc6d18191293a019409a80ba801f18a4b1f800b801a00444808005001606dc0168027087211dc518803524f2004c71194dd09c20cec15b8e3b27a6007c0d083290f8a51fc0078a38805b002c0088005001a009c21c8477146200d471680890562458c4db825127a5009e008800b036e0014011400b801a0044480800b005a10e423b8a31006a01b41e380271c460e5ca6e84e1042a0cec15b402d805a002c006801112020dd4002802f24be0ea43148801034a2edc441978716620d2c1128789176a0c02017c031005e00fc58a4031961648245e1402f800a0034251814b21362b7456b862f02b6232c40e881b024e249a016c00b0022001412e80130045002e0068011000a00c43f4800b005610e423b8a31006a) (q (ReplayFast.packedGroup 3 0x4600687570022240c4e58367002d003e005800300020024009800f002a189c05182ce802b000400480210096055a007c0090042125400e8019001a240c68d800f078e1c04181838e801f00240108001009605d41a38005061a08a400740138012002c00180010c523c2c0ba804b002637f445c82ab1339004e000805d0869004600688b91716240c00281f7078e139426f81e7133a346a007cd5f0469002e0018001000a0c3400a82e88007000c004800f00160522007c00d0fd2013a005c0091e160132001c00900c200240028003008205240058ab30216278401d400b8006002c0028144801700240208149001a) (ReplayFast.packedGroup 1 0x2a1001a0024481800500060004186800b001e0e6400383b5046a07dc008807102d9))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2185203 : (runProg 6 (evenMask 217) (s2185203,get4 s2185203 0) p2185203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h44 h50 h51 h52 h58 h59 h61 h64 h115 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2185203 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z3929,Z791,Z791⟩,Z1456,Z2023⟩,⟨⟨(R u70 Z279 70),(R u57 Z2928 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4010,Z996,Z996⟩,Z1566,(R Z2270 u106 106)⟩,⟨⟨Z493,Z3305,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4109,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1695 42),Z2395⟩,⟨⟨(R u6 Z642 6),Z3585,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u59 59) u155 155),(R Z1875 u5 5),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u51 Z2824 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z852 50),Z3946,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1490,Z2060⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z4030,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1586,Z2304⟩,⟨⟨Z526,Z3322,Z526,Z526⟩,⟨Z1181,Z4139,Z1181,Z1181⟩,(R u51 Z1749 51),Z2416⟩,⟨⟨(R u70 Z679 70),Z3670,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1379 26),(R u6 Z1912 6),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z911 51),Z3970,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1523,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),(R Z3208 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4065,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1619,Z2337⟩,⟨⟨Z567,Z3384,Z567,Z567⟩,Z1212,Z1799,Z2444⟩,⟨⟨(R u71 Z721 71),Z3818,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2892,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u148 148),Z3988,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1545,Z2214⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z3262 u123 123),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1637,Z2371⟩,⟨⟨(R Z604 u5 5),Z3472,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1280 26),Z1837,Z2474⟩,⟨⟨Z758,Z3905,Z758,Z758⟩,(R Z1427 u90 90),(R u71 Z1991 71),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2810,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z800 1),Z3933,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1476 u89 89) u125 125),Z2034⟩,⟨⟨(R u7 Z287 7),Z3052,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4014,Z1001,Z1001⟩,Z1571,(R Z2275 u106 106)⟩,⟨⟨Z500,Z3309,Z500,Z500⟩,⟨(R u71 Z1148 71),Z4123,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u50 (R u42 Z1701 42) 50),Z2401⟩,⟨⟨(R u6 Z650 6),Z3610,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1354,Z1881,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2836,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 (R u26 Z860 26) 50),Z3952,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,(R u26 Z1494 26),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4035,Z1037,Z1037⟩,Z1595,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z533,Z3327,Z533,Z533⟩,⟨Z1189,Z4145,Z1189,Z1189⟩,(R u51 Z1758 51),Z2421⟩,⟨⟨(R u7 Z691 7),Z3696,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R u6 Z1921 6),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3974,Z925,Z925⟩,(R Z1532 u90 90),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4072,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1623,(R u42 Z2342 42)⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,(R u57 (R u26 Z1225 26) 57),Z1812,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,(R u7 Z1962 7),Z2755⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2898,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z3992,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1550,(R Z2221 u123 123)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3293,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1110,Z4092,Z1110,Z1110⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z613,Z3505,Z613,Z613⟩,(R (R u26 Z1290 26) u154 154),Z1845,Z2479⟩,⟨⟨Z769,Z3911,Z769,Z769⟩,Z1433,(R u71 Z1999 71),Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2814,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3937,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1480 u89 89) u125 125),Z2042⟩,⟨⟨(R u7 Z296 7),(R u122 Z3092 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1005,Z4019,Z1005,Z1005⟩,Z1576,Z2283⟩,⟨⟨Z507,Z3314,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4129,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u50 (R u42 Z1710 42) 50),Z2408⟩,⟨⟨(R u70 Z664 70),Z3644,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1371 u89 89) u123 123),Z1889,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2847,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z895 u90 90) u114 114),Z3956,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R u26 Z1500 26),(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3197 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z4040,Z1045,Z1045⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3353,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1194,Z4160,Z1194,Z1194⟩,Z1773,Z2427⟩,⟨⟨(R u7 Z700 7),Z3750,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1387 26),(R u70 Z1935 70),(R (R (R Z2725 u49 49) u61 61) u181 181)⟩⟩,⟨⟨⟨Z163,(R (R (R Z2884 u52 52) u64 64) u184 184),Z163,Z163⟩,⟨(R Z947 u115 115),Z3978,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1536,Z2185⟩,⟨⟨(R u65 Z396 65),Z3245,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1079 u150 150),Z4076,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1627,(R u42 Z2348 42)⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,(R u57 Z1232 57),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2464⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,Z1418,(R u7 Z1971 7),(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2904,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z3998,Z984,Z984⟩,Z1558,Z2256⟩,⟨⟨Z474,Z3297,Z474,Z474⟩,⟨(R u7 Z1120 7),Z4098,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1655 1),Z2386⟩,⟨⟨Z622,Z3521,Z622,Z622⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1849,Z2484⟩,⟨⟨Z777,Z3915,Z777,Z777⟩,Z1442,(R u71 Z2004 71),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u51 Z2819 51),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3942,Z845,Z845⟩,Z1485,Z2049⟩,⟨⟨(R u71 Z302 71),Z3096,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z4024,Z1019,Z1019⟩,Z1582,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z516,Z3318,Z516,Z516⟩,⟨Z1168,Z4135,Z1168,Z1168⟩,(R (R Z1744 u106 106) u114 114),Z2412⟩,⟨⟨(R u70 Z673 70),Z3663,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R Z1900 u69 69),(R (R Z2694 u114 114) u115 115)⟩⟩,⟨⟨⟨Z88,Z2856,Z88,Z88⟩,⟨Z900,Z3962,Z900,Z900⟩,Z1511,(R u42 Z2122 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3201 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z4046,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1615,Z2332⟩,⟨⟨Z560,Z3376,Z560,Z560⟩,⟨Z1202,Z4164,Z1202,Z1202⟩,(R Z1795 u115 115),Z2434⟩,⟨⟨(R u7 Z706 7),Z3810,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1391 26),(R u70 Z1944 70),Z2742⟩⟩,⟨⟨⟨Z189,Z2888,Z189,Z189⟩,⟨Z951,Z3982,Z951,Z951⟩,Z1540,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z421,(R (R Z3258 u123 123) u125 125),Z421,Z421⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1633,Z2359⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,(R u26 Z1272 26),Z1832,Z2469⟩,⟨⟨Z749,Z3901,Z749,Z749⟩,(R Z1422 u90 90),(R u7 Z1977 7),(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2908,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,Z4006,Z991,Z991⟩,Z1562,Z2266⟩,⟨⟨Z481,Z3301,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4103,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,Z1334,Z1860,(R u50 Z2560 50)⟩,⟨⟨Z786,Z3921,Z786,Z786⟩,(R (R Z1451 u61 61) u157 157),Z2016,(R Z2801 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u51 Z2807 51),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3930,Z792,Z792⟩,Z1457,Z2025⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4011,Z998,Z998⟩,Z1567,(R Z2272 u106 106)⟩,⟨⟨Z495,Z3306,Z495,Z495⟩,⟨(R u71 Z1142 71),Z4110,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u50 Z1696 50),Z2396⟩,⟨⟨(R u6 Z644 6),Z3598,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u59 59) u155 155),(R Z1876 u5 5),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 (R u26 Z854 26) 50),Z3949,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1491,Z2061⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4031,Z1032,Z1032⟩,Z1587,Z2306⟩,⟨⟨Z527,Z3323,Z527,Z527⟩,⟨Z1184,Z4142,Z1184,Z1184⟩,Z1751,Z2418⟩,⟨⟨Z682,Z3689,Z682,Z682⟩,Z1380,(R u6 Z1915 6),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z913 51),Z3971,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1528 u90 90),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4067,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,Z2339⟩,⟨⟨Z570,Z3385,Z570,Z570⟩,Z1213,Z1800,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1400,(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2893,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z3989,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1546,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u26 Z433 26),(R (R Z3263 u123 123) u125 125),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1638,(R Z2377 u106 106)⟩,⟨⟨Z609,Z3498,Z609,Z609⟩,(R u26 Z1281 26),Z1839,Z2476⟩,⟨⟨Z760,Z3906,Z760,Z760⟩,Z1428,(R u71 Z1993 71),(R u50 Z2770 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u51 Z2811 51),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1477 u89 89) u125 125),Z2035⟩,⟨⟨(R u7 Z292 7),(R u122 Z3089 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z4015,Z1002,Z1002⟩,Z1572,Z2276⟩,⟨⟨Z503,Z3310,Z503,Z503⟩,⟨(R u71 Z1150 71),Z4124,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u42 Z1704 42),Z2404⟩,⟨⟨(R u6 Z651 6),Z3611,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1356,Z1883,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2840,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 (R u26 Z863 26) 50),Z3953,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1496,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨Z315,(R (R (R Z3184 u58 58) u64 64) u190 190),Z315,Z315⟩,⟨Z1039,Z4036,Z1039,Z1039⟩,Z1601,(R Z2324 u105 105)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3328,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1190,Z4146,Z1190,Z1190⟩,(R u51 Z1760 51),Z2422⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,(R u6 Z1923 6),(R (R (R Z2722 u49 49) u61 61) u181 181)⟩⟩,⟨⟨⟨Z141,(R (R (R Z2881 u52 52) u64 64) u184 184),Z141,Z141⟩,⟨Z926,Z3975,Z926,Z926⟩,(R Z1533 u90 90),Z2170⟩,⟨⟨(R u1 Z383 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4073,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1624,Z2343⟩,⟨⟨Z576,Z3422,Z576,Z576⟩,(R u57 (R u26 Z1226 26) 57),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u7 Z1965 7),Z2756⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2901,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3995,Z981,Z981⟩,Z1552,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z448,Z3294,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4093,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z616,Z3506,Z616,Z616⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1846,Z2481⟩,⟨⟨Z771,Z3912,Z771,Z771⟩,Z1434,(R u71 Z2000 71),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2815,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3938,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2043⟩,⟨⟨(R u7 Z297 7),(R u122 Z3093 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1008,Z4020,Z1008,Z1008⟩,Z1578,Z2285⟩,⟨⟨Z510,Z3315,Z510,Z510⟩,⟨(R u71 Z1156 71),Z4130,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1720,Z2409⟩,⟨⟨(R u70 Z667 70),Z3645,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1372 u89 89) u123 123),Z1890,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2853 u115 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z896 u90 90) u114 114),Z3959,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1505,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3198,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z4043,Z1048,Z1048⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1196,Z4161,Z1196,Z1196⟩,Z1774,Z2430⟩,⟨⟨(R u7 Z701 7),Z3754,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1388 26),(R u70 Z1938 70),(R (R (R Z2726 u49 49) u61 61) u181 181)⟩⟩,⟨⟨⟨Z164,(R (R (R Z2885 u52 52) u64 64) u184 184),Z164,Z164⟩,⟨(R Z948 u115 115),Z3979,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1537,Z2188⟩,⟨⟨(R u65 Z399 65),Z3246,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1628,Z2353⟩,⟨⟨Z580,Z3441,Z580,Z580⟩,(R u57 Z1234 57),Z1828,Z2465⟩,⟨⟨Z743,Z3898,Z743,Z743⟩,Z1419,(R u7 Z1973 7),(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2905,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3999,Z986,Z986⟩,Z1559,Z2257⟩,⟨⟨Z477,Z3298,Z477,Z477⟩,⟨(R u7 Z1122 7),Z4099,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1658 1),Z2387⟩,⟨⟨Z625,Z3522,Z625,Z625⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1850,Z2485⟩,⟨⟨Z778,Z3916,Z778,Z778⟩,Z1445,Z2005,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z847 26),Z3943,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1486 26),Z2051⟩,⟨⟨(R u71 Z303 71),(R Z3103 u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z4027,Z1022,Z1022⟩,Z1583,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z519,Z3319,Z519,Z519⟩,⟨Z1172,Z4136,Z1172,Z1172⟩,(R (R Z1745 u106 106) u114 114),Z2413⟩,⟨⟨(R u70 Z674 70),Z3665,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1376 26),(R Z1901 u69 69),(R (R Z2695 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2857 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z902 51),Z3963,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1516,(R u42 Z2124 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3202 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z4047,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1616,(R u42 Z2334 42)⟩,⟨⟨Z561,Z3378,Z561,Z561⟩,⟨Z1204,Z4165,Z1204,Z1204⟩,(R Z1796 u115 115),Z2435⟩,⟨⟨(R u71 Z714 71),Z3811,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1392,(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z190,Z2889,Z190,Z190⟩,⟨Z952,Z3985,Z952,Z952⟩,Z1541,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u26 Z424 26),(R (R Z3259 u123 123) u125 125),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1634,Z2363⟩,⟨⟨Z599,Z3469,Z599,Z599⟩,(R u26 Z1274 26),Z1833,Z2470⟩,⟨⟨Z751,Z3902,Z751,Z751⟩,(R Z1423 u90 90),(R u7 Z1978 7),(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2909,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4007,Z992,Z992⟩,Z1563,Z2267⟩,⟨⟨Z484,Z3302,Z484,Z484⟩,⟨(R u7 Z1129 7),Z4104,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨(R u6 Z635 6),Z3548,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,Z1866,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z787,Z3922,Z787,Z787⟩,(R (R Z1452 u61 61) u157 157),Z2017,(R Z2802 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z795 1),Z3931,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1462,Z2028⟩,⟨⟨(R u7 Z285 7),(R u122 (R u121 Z2973 121) 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4012,Z999,Z999⟩,Z1569,(R Z2273 u106 106)⟩,⟨⟨Z496,Z3307,Z496,Z496⟩,⟨(R u71 Z1144 71),Z4111,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u42 Z1698 42),Z2398⟩,⟨⟨(R u6 Z647 6),Z3602,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u59 59) u155 155),(R Z1877 u5 5),(R u51 Z2613 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2834,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z856 26),Z3950,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1492 26),Z2062⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4033,Z1034,Z1034⟩,Z1589,Z2311⟩,⟨⟨Z528,Z3324,Z528,Z528⟩,⟨Z1186,Z4143,Z1186,Z1186⟩,(R u51 Z1752 51),Z2419⟩,⟨⟨Z686,Z3690,Z686,Z686⟩,Z1381,(R u6 Z1918 6),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2869,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z916 51),Z3972,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1529 u90 90),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z377 1),Z3231,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4068,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1621,(R u42 Z2340 42)⟩,⟨⟨Z572,Z3386,Z572,Z572⟩,(R u57 (R u26 Z1220 26) 57),Z1803,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z726 71),Z3825,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,Z1952,Z2753⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2896,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z3990,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1547,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u42 Z434 42),Z3291,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1103 70),Z4089,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1639,(R Z2380 u106 106)⟩,⟨⟨Z610,Z3500,Z610,Z610⟩,(R u26 Z1283 26),Z1841,Z2477⟩,⟨⟨Z761,Z3909,Z761,Z761⟩,Z1430,(R u71 Z1994 71),(R u50 Z2771 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u51 Z2812 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),Z2038⟩,⟨⟨(R u7 Z293 7),(R u122 Z3090 122),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1003,Z4017,Z1003,Z1003⟩,Z1573,Z2277⟩,⟨⟨Z504,Z3311,Z504,Z504⟩,⟨(R u71 Z1152 71),Z4127,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u50 Z1705 50),Z2406⟩,⟨⟨(R u6 Z653 6),Z3613,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1365,Z1884,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2841,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3954,Z872,Z872⟩,Z1497,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3195 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4038,Z1041,Z1041⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3351,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1191,Z4158,Z1191,Z1191⟩,(R u51 Z1763 51),Z2424⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,(R u6 Z1924 6),(R (R Z2723 u49 49) u181 181)⟩⟩,⟨⟨⟨Z161,(R (R Z2882 u52 52) u184 184),Z161,Z161⟩,⟨Z929,Z3976,Z929,Z929⟩,Z1534,Z2181⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4074,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1625,Z2345⟩,⟨⟨Z577,Z3424,Z577,Z577⟩,(R u57 Z1229 57),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2462⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u7 Z1967 7),Z2757⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2902,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3996,Z982,Z982⟩,Z1553,Z2254⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3295,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),Z4094,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1649 1),Z2384⟩,⟨⟨Z618,Z3517,Z618,Z618⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1847,Z2482⟩,⟨⟨Z772,Z3913,Z772,Z772⟩,Z1439,(R u71 Z2002 71),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 Z2817 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3940,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1482 26),Z2045⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 Z3094 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,Z4022,Z1009,Z1009⟩,Z1579,Z2289⟩,⟨⟨Z512,Z3316,Z512,Z512⟩,⟨Z1158,Z4131,Z1158,Z1158⟩,(R Z1742 u114 114),Z2410⟩,⟨⟨(R u70 Z668 70),Z3651,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1373 u123 123),Z1892,Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2854 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z897 u90 90) u114 114),Z3960,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1509,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3199,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1613 u64 64) u160 160),Z2329⟩,⟨⟨Z558,Z3373,Z558,Z558⟩,⟨Z1198,Z4162,Z1198,Z1198⟩,Z1777,Z2432⟩,⟨⟨(R u7 Z703 7),Z3756,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1389 26),(R u70 Z1940 70),Z2729⟩⟩,⟨⟨⟨Z187,Z2886,Z187,Z187⟩,⟨(R Z949 u115 115),Z3980,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1538,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4078,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1629,Z2357⟩,⟨⟨Z586,Z3443,Z586,Z586⟩,(R u57 Z1235 57),Z1830,Z2467⟩,⟨⟨Z745,Z3899,Z745,Z745⟩,Z1420,(R u7 Z1974 7),Z2761⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2906,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z4000,Z987,Z987⟩,Z1560,Z2258⟩,⟨⟨Z478,Z3299,Z478,Z478⟩,⟨(R u7 Z1124 7),Z4100,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1661 u49 49) u161 161),Z2388⟩,⟨⟨(R Z627 u69 69),Z3524,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,Z1851,Z2486⟩,⟨⟨Z781,Z3919,Z781,Z781⟩,(R Z1449 u157 157),Z2011,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z849 50),Z3944,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u26 Z1487 26),Z2054⟩,⟨⟨(R u71 Z308 71),Z3158,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4028,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z521,Z3320,Z521,Z521⟩,⟨Z1174,Z4137,Z1174,Z1174⟩,Z1746,Z2414⟩,⟨⟨(R u70 Z676 70),Z3666,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1377 26),(R Z1902 u69 69),(R (R Z2696 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2858 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z905 51),Z3964,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1517,(R u42 Z2126 42)⟩,⟨⟨Z368,(R u122 Z3203 122),Z368,Z368⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1617,(R u42 Z2335 42)⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,⟨Z1207,Z4166,Z1207,Z1207⟩,(R Z1797 u115 115),Z2437⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1393,(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2890,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3986,Z954,Z954⟩,Z1543,Z2201⟩,⟨⟨(R u42 Z425 42),(R (R Z3260 u123 123) u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1635,Z2365⟩,⟨⟨(R Z601 u5 5),Z3470,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1275 26),Z1834,Z2472⟩,⟨⟨Z752,Z3903,Z752,Z752⟩,(R Z1424 u90 90),(R Z1979 u167 167),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2910,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4008,Z994,Z994⟩,Z1564,Z2268⟩,⟨⟨Z487,Z3303,Z487,Z487⟩,⟨(R u7 Z1130 7),Z4105,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1687 u105 105) u113 113),Z2393⟩,⟨⟨(R u6 Z638 6),Z3550,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,Z1869,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z789,Z3923,Z789,Z789⟩,(R (R Z1453 u61 61) u157 157),Z2019,(R Z2804 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2809,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3932,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2033⟩,⟨⟨(R u7 Z286 7),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4013,Z1000,Z1000⟩,Z1570,Z2274⟩,⟨⟨Z499,Z3308,Z499,Z499⟩,⟨(R u71 Z1146 71),Z4112,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u50 Z1699 50),Z2399⟩,⟨⟨(R u6 Z648 6),Z3606,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1348 u59 59) u155 155),Z1880,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,Z2835,Z35,Z35⟩,⟨(R u50 Z858 50),Z3951,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u26 Z1493 26),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4034,Z1035,Z1035⟩,Z1590,Z2317⟩,⟨⟨Z532,Z3325,Z532,Z532⟩,⟨Z1187,Z4144,Z1187,Z1187⟩,(R u51 Z1754 51),Z2420⟩,⟨⟨(R u7 Z688 7),Z3691,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1382,(R u6 Z1920 6),Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3973,Z919,Z919⟩,(R Z1530 u90 90),(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4069,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1622,(R u42 Z2341 42)⟩,⟨⟨Z574,Z3388,Z574,Z574⟩,(R u57 (R u26 Z1223 26) 57),Z1806,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,Z1958,(R u50 Z2754 50)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2897,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z3991,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1549,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3292,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1105,Z4090,Z1105,Z1105⟩,Z1640,(R Z2381 u106 106)⟩,⟨⟨Z612,Z3501,Z612,Z612⟩,(R u26 Z1286 26),Z1842,Z2478⟩,⟨⟨Z763,Z3910,Z763,Z763⟩,Z1431,(R u71 Z1997 71),Z2777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u51 Z2813 51),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z814 u49 49) u145 145),Z3936,(R (R Z814 u49 49) u145 145),(R (R Z814 u49 49) u145 145)⟩,(R (R Z1479 u89 89) u125 125),Z2039⟩,⟨⟨(R u7 Z295 7),(R u122 Z3091 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,Z1575,Z2280⟩,⟨⟨Z506,Z3313,Z506,Z506⟩,⟨(R u71 Z1153 71),Z4128,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u50 (R u42 Z1707 42) 50),Z2407⟩,⟨⟨(R u70 Z661 70),Z3642,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1370 u89 89) u123 123),Z1886,(R (R (R u51 (R Z2620 u49 49) 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2846,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z892 u90 90),Z3955,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u26 Z1499 26),(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3196 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4039,Z1043,Z1043⟩,(R (R Z1610 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3352,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1193,Z4159,Z1193,Z1193⟩,Z1768,Z2425⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1386 26),(R u6 Z1925 6),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z162,(R (R Z2883 u64 64) u184 184),Z162,Z162⟩,⟨Z935,Z3977,Z935,Z935⟩,Z1535,Z2183⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3237 u59 59) u61 61) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1077 6),Z4075,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1626,(R u42 Z2346 42)⟩,⟨⟨Z578,Z3425,Z578,Z578⟩,(R u57 Z1231 57),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2463⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,Z1411,(R u7 Z1968 7),(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2903,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z3997,Z983,Z983⟩,Z1555,Z2255⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3296,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1118 7),Z4097,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1653 1),Z2385⟩,⟨⟨Z619,Z3519,Z619,Z619⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1848,Z2483⟩,⟨⟨Z775,Z3914,Z775,Z775⟩,Z1440,(R u71 Z2003 71),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u51 Z2818 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3941,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1483,Z2048⟩,⟨⟨(R u71 Z301 71),Z3095,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z4023,Z1013,Z1013⟩,Z1581,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z513,Z3317,Z513,Z513⟩,⟨Z1163,Z4132,Z1163,Z1163⟩,(R (R Z1743 u106 106) u114 114),Z2411⟩,⟨⟨(R u70 Z670 70),Z3661,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1374 u89 89) u123 123),Z1895,Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2855 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3961,Z898,Z898⟩,Z1510,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3200,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4045,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1614,(R u42 Z2330 42)⟩,⟨⟨Z559,Z3375,Z559,Z559⟩,⟨Z1200,Z4163,Z1200,Z1200⟩,Z1783,Z2433⟩,⟨⟨(R u7 Z704 7),Z3757,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1390 26),(R u70 Z1941 70),Z2736⟩⟩,⟨⟨⟨Z188,Z2887,Z188,Z188⟩,⟨(R Z950 u115 115),Z3981,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1539,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3257,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1631,Z2358⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,(R u26 Z1271 26),Z1831,Z2468⟩,⟨⟨Z746,Z3900,Z746,Z746⟩,Z1421,(R u7 Z1976 7),Z2762⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2907,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z4005,Z990,Z990⟩,Z1561,Z2259⟩,⟨⟨Z480,Z3300,Z480,Z480⟩,⟨(R u7 Z1126 7),Z4101,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨(R Z628 u69 69),Z3545,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1333,Z1852,Z2487⟩,⟨⟨Z784,Z3920,Z784,Z784⟩,(R (R Z1450 u61 61) u157 157),Z2014,(R Z2800 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u51 Z2823 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z850 26),Z3945,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u26 Z1488 26),Z2059⟩,⟨⟨(R u71 Z309 71),Z3178,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z4029,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1585,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z522,Z3321,Z522,Z522⟩,⟨Z1178,Z4138,Z1178,Z1178⟩,Z1748,Z2415⟩,⟨⟨(R u70 Z677 70),Z3668,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1378 26),Z1905,(R (R Z2697 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z907 51),Z3969,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1522,(R u42 Z2135 42)⟩,⟨⟨(R u1 Z370 1),Z3204,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1618,(R u42 Z2336 42)⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨Z1210,Z4167,Z1210,Z1210⟩,(R Z1798 u115 115),Z2439⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1394,(R u70 Z1949 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2891,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3987,Z963,Z963⟩,Z1544,Z2203⟩,⟨⟨(R u42 Z428 42),(R Z3261 u125 125),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1636,Z2369⟩,⟨⟨(R Z602 u5 5),Z3471,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1277 26),Z1835,Z2473⟩,⟨⟨Z755,Z3904,Z755,Z755⟩,(R Z1425 u90 90),(R u71 Z1988 71),Z2767⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2911,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4009,Z995,Z995⟩,Z1565,Z2269⟩,⟨⟨Z490,Z3304,Z490,Z490⟩,⟨(R Z1132 u151 151),Z4108,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1693,Z2394⟩,⟨⟨(R u6 Z641 6),Z3551,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),(R Z1874 u5 5),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z790,Z3924,Z790,Z790⟩,(R (R Z1454 u61 61) u157 157),Z2022,(R Z2805 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2185203 ok2185203)
