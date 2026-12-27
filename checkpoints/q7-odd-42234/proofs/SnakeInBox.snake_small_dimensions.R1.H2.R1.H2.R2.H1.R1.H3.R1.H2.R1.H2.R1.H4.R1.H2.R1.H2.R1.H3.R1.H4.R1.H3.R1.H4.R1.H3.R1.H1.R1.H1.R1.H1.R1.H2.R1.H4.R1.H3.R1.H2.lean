import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2465175 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3211529) (lf 548869) (lf 548869)) (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672815) (lf 14967038159)) (node (node (lf 647199) (lf 3473717) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 118211393151171) (lf 136904835899561)) (node (node (lf 118208171532435) (lf 3424615) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 5436465227) (lf 1957999)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 1116994424628740248) (lf 122060220711062) (lf 25233924152))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 819750800968704134) (lf 102264782405656) (lf 819750800968704134) (lf 819750800968704134)) (lf 4094107697) (lf 17248805073)) (node (node (lf 663569) (lf 3375425) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 128107132035209) (lf 13355929156955920744490)) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 14966972615) (lf 8523735087)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 51133398278171) (lf 141304224653501))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 125355600674856) (lf 128104447402121) (lf 128104447402121)) (lf 97322144410151951708749891) (lf 811075)) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 138554169589866) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 68726792478821)) (node (node (lf 102814874558611) (lf 3539321) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 712787) (lf 1657386792662171728)) (node (node (lf 6644080675) (lf 13422362631) (lf 6644080675) (lf 6644080675)) (lf 4094074909) (lf 120960977551514) (lf 141304358756543))) (node (node (node (lf 9887797121271134814212) (lf 3244331) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 139650057355316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 918844288368394372) (lf 15638241445)) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 7315529805) (lf 139104396091627)) (node (node (lf 4093878293) (lf 57349) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 761877) (lf 8892402629997261095088)) (node (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429913244) (lf 16980353181) (lf 1157564759124410608)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 15704342545) (lf 3154452519) (lf 3154452519)) (lf 140200551866551) (lf 17114587295)) (node (node (lf 1433745) (lf 3408183) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 117661166649416) (lf 4094009381) (lf 4094009381)) (lf 963883583311200390) (lf 132506789159081)) (node (node (lf 7895918115861830975622) (lf 3391851) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661834789) (lf 5302214727) (lf 62129856929839)) (node (node (lf 4228112411) (lf 14362386518) (lf 4228112411) (lf 4228112411)) (lf 34638710399027) (lf 712729) (lf 141303956185273))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 31339370061863) (lf 125354526933016) (lf 31339370061863) (lf 31339370061863)) (lf 1441185969646010416) (lf 17248690337)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (lf 1044949476249747592) (lf 130307900137643)) (node (node (lf 828750302635262088) (lf 3391859) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947558) (lf 1712209) (lf 140203907735759)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 104466155389082) (lf 12765570287955625001034) (lf 16980353213))) (node (node (node (lf 110512261243017) (lf 3326245) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 138549740404776) (lf 128105521225897) (lf 128105521225897)) (lf 111063963566275) (lf 1876069)) (node (node (lf 1946329107) (lf 3178833) (lf 1946329107) (lf 1946329107)) (node (lf 16040452267) (lf 139654083887216) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 3391869) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136309) (lf 6107619411) (lf 132507192107241)) (node (node (lf 6644129827) (lf 14630469639) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 8389369947) (lf 140754602934462))) (node (node (node (lf 1286277) (lf 3178801) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 119858981978166) (lf 129204227498147) (lf 129204227498147)) (lf 1026932878649892996) (lf 7449894951)) (node (node (lf 30238650327059) (lf 3539291) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833321) (lf 14027432139) (lf 130307900350669)) (node (node (lf 10805813403) (lf 139269) (lf 10805813403) (lf 10805813403)) (lf 94300641405253634983526424) (lf 6376054855) (lf 811091)) (node (node (lf 88255274414894044227608580) (lf 11274616849) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4228341815) (lf 69825364451415) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 3691307043) (lf 16644186232) (lf 3691307043) (lf 3691307043)) (lf 140200551833759) (lf 140202699612367)) (node (node (lf 1695879) (lf 3522871) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 131954818023496) (lf 11879686315) (lf 11879686315)) (lf 5436416069) (lf 1117020815994978472)) (node (node (lf 2214797333) (lf 3539307) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782356) (lf 7449731143) (lf 69826572574799)) (node (node (lf 86441664369572614550798358) (lf 15301910628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 32439015923739) (lf 991305) (lf 208915598770268))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145800) (lf 138548666662936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1441184869865881632) (lf 1153043565163184288)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (lf 58829174300739) (lf 1071986469458493610)) (node (node (lf 32437539397651) (lf 3539315) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579116744491030) (lf 114912858317001) (lf 1144046262788374734)) (node (node (lf 10805829789) (lf 11274616839) (lf 10805829789) (lf 10805829789)) (lf 4094124061) (lf 122610379350219) (lf 69826438225983))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 109963242962996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 1603340847750594628)) (node (node (lf 3556974613) (lf 3375445) (lf 3556974613) (lf 3556974613)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 3506557) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 6107586579) (lf 141303419347177)) (node (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 8389369933) (lf 141304359002353))) (node (node (node (lf 1679517) (lf 3309873) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 136351656640566) (lf 129205167055019) (lf 129205167055019)) (lf 5839069255) (lf 196819964149798)) (node (node (lf 84023517438318590189256710) (lf 3514795) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 14027432133) (lf 132507057823949)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 52232641470487) (lf 2072825)) (node (node (lf 99517413499043) (lf 12214255633) (lf 99517413499043) (lf 99517413499043)) (lf 4228309039) (lf 69825364418639) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 17046839422) (lf 100616656707747) (lf 100616656707747)) (lf 1144019321196232862) (lf 9371950412022486253726)) (node (node (lf 927837191354318982) (lf 3440955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 114912455614601) (lf 61030211084331)) (node (node (lf 101715631349911) (lf 3342701) (lf 101715631349911) (lf 101715631349911)) (lf 12685090997) (lf 16040730831) (lf 7449960495)) (node (node (lf 14966595743) (lf 16107217008) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 1549304248285069336) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3522847) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 102265856147496) (lf 97318121824393) (lf 97318121824393)) (lf 5570601027) (lf 7181475939)) (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 62129722712165)) (node (node (lf 10404224882845128286226) (lf 3424633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 132505178579145) (lf 1144045712696787118)) (node (node (lf 1335331) (lf 12214255623) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 122060556427466) (lf 1720444884026638398))) (node (node (node (lf 368645) (lf 3457321) (lf 368645) (lf 368645)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 112713432342723) (lf 1603340847750348836)) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 6241755211) (lf 110016382146554406048989228)) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 6241804357) (lf 141303419314353)) (node (node (lf 55528894275619) (lf 16643981319) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 14832853149) (lf 17249067249))) (node (node (node (lf 385041) (lf 3277107) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 136905372803301)) (node (node (lf 100615985504407) (lf 3457381) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 15906480325) (lf 9298240007368016167116)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 122609976533143) (lf 2072757)) (node (node (lf 6641602578041397330052) (lf 13422362641) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341855) (lf 14967070935) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 17114587351)) (node (node (lf 647215) (lf 3506485) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 927851487757353094) (lf 128108474212521)) (node (node (lf 118209782145171) (lf 3457383) (lf 118209782145171) (lf 118209782145171)) (lf 92484965266054652776169490) (lf 5436465223) (lf 7584211051)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 1116994424628641944) (lf 122060220711062) (lf 17249018089))) (node (node (node (lf 73733) (lf 3162391) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (lf 4094042145) (lf 17248805025)) (node (node (lf 1187977) (lf 3408193) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 1044949476249747652) (lf 13355938164155175485482)) (node (node (lf 720660063086346376) (lf 3457393) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638441930791) (lf 16040714439) (lf 140203907735787)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 51133398212635) (lf 141304224522429))) (node (node (node (lf 1630343) (lf 3178789) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 128654135607336) (lf 128104984289445) (lf 128104984289445)) (lf 13356277955) (lf 811043)) (node (node (lf 84672462880915) (lf 3244363) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 139653681234026) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 59930565189709)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 3825655861) (lf 745555) (lf 1657386792662171696)) (node (node (lf 2886000675) (lf 13422878792) (lf 2886000675) (lf 2886000675)) (lf 8389107765) (lf 122060489179290) (lf 140203773386943))) (node (node (node (lf 1286289) (lf 3260715) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 30238650343447) (lf 3391835) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 6241755205) (lf 132507057873101)) (node (node (lf 6241361941) (lf 1105925) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 565269) (lf 9445818464107209818288)) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429847708) (lf 1135028616763637916) (lf 3162371)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3691323431) (lf 16107044881) (lf 3691323431) (lf 3691323431)) (lf 140200551866543) (lf 122610245099727)) (node (node (lf 1695889) (lf 3424567) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 119860189937736) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 136904835670185)) (node (node (lf 7896026205551422750854) (lf 3441003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834773) (lf 6375989323) (lf 8523751535)) (node (node (lf 6375596059) (lf 14630469637) (lf 6375596059) (lf 6375596059)) (lf 33539064487979) (lf 8120885321) (lf 140754200363192))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 128653061865496) (lf 26940786663433) (lf 26940786663433)) (lf 1441185969646010400) (lf 140752388325584)) (node (node (lf 1204243) (lf 3391811) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 1044949476249731208) (lf 131407411765419)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 62127843434573) (lf 140203907735727)) (node (node (lf 2214846489) (lf 1187975) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 12765570287955625000986) (lf 139104127525053))) (node (node (node (lf 6198790635083801870468) (lf 3162407) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 59930162520133)) (node (node (lf 3556941843) (lf 3211601) (lf 3556941843) (lf 3556941843)) (node (lf 12819226791) (lf 138555109113976) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (lf 3825655849) (lf 5839151171) (lf 141303419363561)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 6241869853) (lf 1153061708313116862))) (node (node (node (lf 1417349) (lf 3211569) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 125356540198966) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 6644359207)) (node (node (lf 47832446984211) (lf 3277151) (lf 47832446984211) (lf 47832446984211)) (lf 797232803100295312) (lf 13758980293) (lf 130307900350637)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 6376054807) (lf 811059)) (node (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 52232909938719) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 3691372583) (lf 16912449553) (lf 3691372583) (lf 3691372583)) (lf 860289795624386718) (lf 140202699612319)) (node (node (lf 1433759) (lf 3178809) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 136352864600136) (lf 11611234469) (lf 11611234469)) (lf 5436416009) (lf 1117024664621220008)) (node (node (lf 3825410069) (lf 3178861) (lf 3825410069) (lf 3825410069)) (lf 11363446580124630417428) (lf 7449862223) (lf 69826572574767)) (node (node (lf 10805829787) (lf 15704342533) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051498) (lf 598041) (lf 208915598770236))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218129416) (lf 139648178307096) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1597507) (lf 140752388227232)) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 58829979639883) (lf 129758144315562)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 14027448521) (lf 1144046262788374702)) (node (node (lf 10805829785) (lf 11275395112) (lf 10805829785) (lf 10805829785)) (lf 8389107771) (lf 122610379350171) (lf 210015244632158))) (node (node (node (lf 368657) (lf 3326247) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 117659824472116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6778593349) (lf 1603340847750594596)) (node (node (lf 3557007381) (lf 3391829) (lf 3557007381) (lf 3557007381)) (lf 1450033) (lf 1053955576194228418) (lf 68727060930605)) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 761939) (lf 132507057856689)) (node (node (lf 29139809902627) (lf 15704580202) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 8389369885) (lf 17249067261))) (node (node (node (lf 1679533) (lf 3162419) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 138550679928886) (lf 129205167022243) (lf 129205167022243)) (lf 5302181955) (lf 196819158614054)) (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 14832771277) (lf 132507057823917)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 47834326425623) (lf 2040037)) (node (node (lf 125905692565667) (lf 12215001142) (lf 125905692565667) (lf 125905692565667)) (lf 4228309023) (lf 69825364418591) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3391763) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 1144019320927797406) (lf 14967087313)) (node (node (lf 139273) (lf 3522875) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 125358687682646) (lf 12685025453) (lf 12685025453)) (lf 128106595147913) (lf 59930565173291)) (node (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (lf 12416622757) (lf 13893198023) (lf 69826438324303)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 109962437656616) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3293511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 12175328519692063703115) (lf 68727060930667)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 16174948557) (lf 1974385)) (node (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 368669) (lf 3522857) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 15906709733)) (node (node (lf 99516339658901) (lf 3473751) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 7315497035) (lf 110016824881924623630434348)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 6241804309) (lf 132506789224625)) (node (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 139103053766861) (lf 17249050873))) (node (node (node (lf 647185) (lf 3375413) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 119859250413626) (lf 3288703019) (lf 3288703019)) (lf 113812943986883) (lf 132506789388489)) (node (node (lf 118208171548823) (lf 3539301) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 15906611405) (lf 9298240007368016167084)) (node (node (lf 14832607389) (lf 12214255621) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 14899929286) (lf 1876149)) (node (node (lf 8412490009117514285188) (lf 13422960712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 14967070927) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 15301640209) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 14967038111)) (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 963880284776317062) (lf 136905372803273)) (node (node (lf 118209782210711) (lf 3539303) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 6376005711) (lf 69826572574827)) (node (node (lf 6375612447) (lf 13422862408) (lf 6375612447) (lf 6375612447)) (lf 1116994424494424216) (lf 712777) (lf 17249018041))) (node (node (node (lf 172037) (lf 3211543) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 117657945423896) (lf 26940786663461) (lf 26940786663461)) (lf 3825606689) (lf 17248788689)) (node (node (lf 1319057) (lf 3440961) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936859236700815496) (lf 131407546245323)) (node (node (lf 828746454143238280) (lf 3482023) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638307680295) (lf 16040845519) (lf 132507192090831)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 52232909905995) (lf 16980484317))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 7181459523)) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 136355548954736) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 59930565189677)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 680003) (lf 1657386792661942320)) (node (node (lf 3422871587) (lf 14362001415) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 1810525) (lf 140754603065566))) (node (node (node (lf 1417361) (lf 3309867) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (lf 1026930679425286276) (lf 15906676901)) (node (node (lf 47830836387863) (lf 3440987) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 7315497029) (lf 132507057873069)) (node (node (lf 6241624093) (lf 1089543) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 1531274456344330260) (lf 9445818464106941382832)) (node (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022027194524) (lf 1826911) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 16107315312) (lf 30239724199971) (lf 30239724199971)) (lf 140200551866527) (lf 140202699612375)) (node (node (lf 1302663) (lf 3473719) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 125357748158536) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 1117024664621449416)) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 7449731147) (lf 7584211023)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 34638576115755) (lf 5839069209) (lf 2072701))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145828) (lf 131951596797976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1441185969645944864) (lf 122060556337312)) (node (node (lf 1543675923) (lf 3424579) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 130857723322570)) (node (node (lf 32437673631771) (lf 3473779) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 62127843418185) (lf 140203773485263)) (node (node (lf 2214830105) (lf 10200743943) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 12765570287955624935450) (lf 1153060608667254972))) (node (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530236715075) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3244369) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 139654620758136) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 3441021) (lf 120409073868947) (lf 120409073868947)) (lf 3825655833) (lf 5839151123) (lf 132507192074449)) (node (node (lf 11476983971) (lf 15301640199) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 68725718605901) (lf 1153061708313116862))) (node (node (node (lf 1679493) (lf 3244337) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 128655075131446) (lf 102816082649251) (lf 102816082649251)) (lf 4899528771) (lf 7449665575)) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (lf 1080961229026328720) (lf 14832738507) (lf 139104127639757)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 5839052823) (lf 679987)) (node (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 69825364451407) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 16912621692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019321196298414) (lf 140202699579599)) (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 138551887888456) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 1925227)) (node (node (lf 84626873552489231146975240) (lf 3195245) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464594523139899412) (lf 14027448523) (lf 8523735147)) (node (node (lf 10805829783) (lf 15704563818) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051482) (lf 991257) (lf 208915598639164))) (node (node (node (lf 73735) (lf 3490077) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 140752254009504)) (node (node (lf 3422740499) (lf 3162439) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 131956697071716) (lf 7449468971) (lf 7449468971)) (lf 58829979607107) (lf 130857655943338)) (node (node (lf 50031738740763) (lf 3375481) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 16174948559) (lf 1080995317913600174)) (node (node (lf 10805813401) (lf 12080021511) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 121510733373595) (lf 210015244632126))) (node (node (node (lf 630801) (lf 3408169) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 119858847760436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6778626117) (lf 1603336999258325028)) (node (node (lf 83417800140907063963435012) (lf 3424597) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719401) (lf 5436448843) (lf 68726792429645)) (node (node (lf 2214830107) (lf 3359103) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 680005) (lf 141303419347121)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 14832853197) (lf 141304358969585))) (node (node (node (lf 918828892453732484) (lf 3195187) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 139650191573046) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839052867) (lf 196819963920422)) (node (node (lf 100615582834835) (lf 3391845) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 15906513101) (lf 139104396091597)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 52232641372183) (lf 2039989)) (node (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 8523341879) (lf 12913148743045081579550) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3522835) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 98966247473176) (lf 100617059360931) (lf 100617059360931)) (lf 4228358193) (lf 17248805085)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 128657222615126) (lf 15906250925) (lf 15906250925)) (lf 128107132035269) (lf 13355938164705535475786)) (node (node (lf 101715094446217) (lf 3375473) (lf 101715094446217) (lf 101715094446217)) (lf 12148056213) (lf 14966972619) (lf 69826438324271)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 52233044189259) (lf 17249050861))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 117659019165736) (lf 101716168335497) (lf 101716168335497)) (lf 5570617411) (lf 6778806307)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 131957099724906) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 62129722712141)) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 16174948553) (lf 62129856946257)) (node (node (lf 2885984291) (lf 12482723847) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 122060556427418) (lf 141304358887647))) (node (node (node (lf 630813) (lf 3162411) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 130307766132933)) (node (node (lf 702645114753925252) (lf 3490135) (lf 702645114753925252) (lf 702645114753925252)) (lf 7583703085) (lf 5436448837) (lf 110016824868412175078228012)) (node (node (lf 4093911069) (lf 3473791) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 5570600981) (lf 9445818464107210014928)) (node (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 139103053766813) (lf 17249050865))) (node (node (node (lf 647175) (lf 3391797) (lf 647175) (lf 647175)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 132506789388457)) (node (node (lf 118209782161559) (lf 3359079) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 8707854109071898132676) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 14899929238) (lf 138555109966004)) (node (node (lf 8412526037914533249156) (lf 14362001425) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705583) (lf 17114587355) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 2751782947) (lf 15302008932) (lf 2751782947) (lf 2751782947)) (lf 105015911309471) (lf 17114587343)) (node (node (lf 1302673) (lf 3359031) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 963883583378350214) (lf 136905372803241)) (node (node (lf 6715326495144419672198) (lf 3359083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638579237) (lf 7449747535) (lf 62129856929871)) (node (node (lf 2080595991) (lf 14362001413) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 991319) (lf 16712016057))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 119856968712216) (lf 31338833174565) (lf 31338833174565)) (lf 11806195463340117327904) (lf 17248788641)) (node (node (lf 1450129) (lf 3522881) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 1044945627757707400) (lf 131407546245291)) (node (node (lf 828750302635278472) (lf 3359091) (lf 828750302635278472) (lf 828750302635278472)) (lf 30239992635415) (lf 8781650092566125297862) (lf 132507192090799)) (node (node (lf 8191210140627843104918) (lf 139271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103366643761306) (lf 52232909840411) (lf 16980484285))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 136350717116456) (lf 101716705222793) (lf 101716705222793)) (lf 13624729795) (lf 7181459491)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 138554572243056) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 3375485) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 679955) (lf 1657386792527724592)) (node (node (lf 3422904355) (lf 14362402902) (lf 3422904355) (lf 3422904355)) (lf 8389107741) (lf 6241869901) (lf 140754603065534))) (node (node (node (lf 1679505) (lf 3457325) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 117659958689846) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878448541828) (lf 1062977070777794724)) (node (node (lf 47832447000599) (lf 3490139) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 7315628109) (lf 139104127639781)) (node (node (lf 85837127663781805736280084) (lf 1106053) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 88255274414894044026257412) (lf 10201735192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1564735) (lf 52232909938767) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 3154436131) (lf 16643981329) (lf 3154436131) (lf 3154436131)) (lf 140200551833775) (lf 122610245099679)) (node (node (lf 1433735) (lf 3506487) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 128656283091016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436416071) (lf 1117024664621449384)) (node (node (lf 18143619768341) (lf 3506539) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782372) (lf 6375989319) (lf 7584210991)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 8120885273) (lf 68726792364093))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 136349643374616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1441185969377509408) (lf 140752388325536)) (node (node (lf 1812111379) (lf 3457347) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 130857723322538)) (node (node (lf 50029859676187) (lf 3506547) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835849238) (lf 12396576851988690042896) (lf 140203773485231)) (node (node (lf 10625473221738958618640) (lf 10201653272) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094124077) (lf 12765561280206010400794) (lf 2089087))) (node (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6778560579) (lf 59930162274341)) (node (node (lf 1946361877) (lf 3342673) (lf 1946361877) (lf 1946361877)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 3473789) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639543) (lf 6107586627) (lf 132507192074417)) (node (node (lf 93469629776035) (lf 15301927012) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665325) (lf 68725718605853) (lf 140203706269886))) (node (node (node (lf 1417373) (lf 3260721) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 131953610063926) (lf 129204361715875) (lf 129204361715875)) (lf 5302198343) (lf 196819964149830)) (node (node (lf 84022336846697872777953286) (lf 3342687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1080961229026295952) (lf 15906480331) (lf 139104127639725)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 52232641470535) (lf 203416228479026)) (node (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 8523341883) (lf 69825364451359) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 17046683665) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196298398) (lf 140202699579551)) (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 139651399532616) (lf 15906218155) (lf 15906218155)) (lf 128107132035271) (lf 61030211084363)) (node (node (lf 88520954929301) (lf 3309933) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608667668) (lf 14966989007) (lf 7449960527)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 8120770585) (lf 1711436585126035516))) (node (node (node (lf 188423) (lf 3522845) (lf 188423) (lf 188423)) (node (lf 101716705222823) (lf 100066832859176) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 827491)) (node (node (lf 3422773267) (lf 3211591) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 1941613)) (node (node (lf 50031738707987) (lf 3408249) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 14027432137) (lf 1144046262788145326)) (node (node (lf 725166411895472272) (lf 12080701492) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 122610245001371) (lf 210015244501054))) (node (node (node (lf 237573) (lf 3424553) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 13134568224772871192612)) (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (lf 7583703087) (lf 5167996997) (lf 68726792429613)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 679957) (lf 141303419314385)) (node (node (lf 55528357404707) (lf 16107233392) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021021) (lf 16980353243) (lf 17249067257))) (node (node (node (lf 253969) (lf 3227955) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 109963645616186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839118407) (lf 1612349146315407398)) (node (node (lf 118207768879251) (lf 3424613) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 14832738501) (lf 139104396091565)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 12617996332616565440534) (lf 2072805)) (node (node (lf 125905692598437) (lf 12483436602) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 12913288357382309134366) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 783718705347707014) (lf 100065759117336) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228325425) (lf 14967087265)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 131955757547606) (lf 12684992677) (lf 12684992677)) (lf 128106595131529) (lf 13355938164705535475754)) (node (node (lf 101715631349897) (lf 3408241) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163456660) (lf 16040714443) (lf 8523735119)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 52233044189211) (lf 17249050845))) (node (node (node (lf 1237127) (lf 3244321) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 119858042454056) (lf 128105521160359) (lf 128105521160359)) (lf 6644392003) (lf 876643)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 136355146301546) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 120407194837147) (lf 3506553) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 3422855203) (lf 12483354682) (lf 3422855203) (lf 3422855203)) (lf 4094074925) (lf 999920078253801626) (lf 141304358887615))) (node (node (node (lf 630829) (lf 3195179) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 15638241477)) (node (node (lf 810733704834072708) (lf 3227993) (lf 810733704834072708) (lf 810733704834072708)) (lf 7583703081) (lf 6241787981) (lf 132507057873125)) (node (node (lf 6241394717) (lf 3539327) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 761925) (lf 9445818464107210014896)) (node (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913260) (lf 16980353229) (lf 17249018097))) (node (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 128655343566906) (lf 4094009387) (lf 4094009387)) (lf 118211393167559) (lf 136904835899593)) (node (node (lf 100615985488019) (lf 3408231) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 833265998702641304) (lf 14430027926) (lf 2039929)) (node (node (lf 8412526040113556504708) (lf 14362484822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 14967070879) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2465175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c5064c898ff6286464489f3069e17945d387ff12aa2fda644c0a5014632242ca89e7191703f40934c8986da321e2ca89e681bb018c4b680fd02060372642c7fb00ce018c2fc85e299070e8c4fb4c81875a0e5261ecc3d065224a44a5888898ff0bc4493c7ff124e1dba639c0a501460d041b2812713cd1fee4ff87fb18e531de1d587948ff71fec4ff80a50146018c4b687750b12279c09180df003631dc05480a300ce25b43b98467095631fa63bc9ff0152028c04589ab00ce25b464084670b0a31dc4fd4c818cfe31fe2c289fa98fb1dc43b98a15140e0f0c0ef831698f7077c5b14c7585be08c261fc46b094923763ba89ee911f1dc450847fb93fe31cc2f28c7513fe1fec2c489e68ff727bc05280a300c625b43fd80f506ea037c09447fb81c227fc2a080a9014a028c04389ab00ce25b44f9810b05e2006c05e812906820df44f58c3f111e1fec46e85770b0a11ac4fd84a90cfe119c2524c798b0e27fa63bc489094931d64ff877518e7161c5084c7185be1d0a637c7010ec131b638287b298d72cac3294c698c72194a633c4d30b8531964af88a788561ff63fe88a698c71c543374c61929a317e3fb88f70ca531765708c4098b70be41954c59844a1d0a570cae111ed315e05380a306e6095262ac4710ce5314e38a867098a31c043384c4f88a21942626c5e50b71312e0738c4987d20caa623c20b0ce5311657f832a988718e436184550ca131063608792987f082c1964c3d85f21dba61dc63918731ae432847e7928a1f9a402c805010930de178832a986b1a8c34f84db096d30ce38a8c04986303341884c2f875a10aa616c35905e60eb4187480390060182571cae3127130ae33d86669617114c32847e58fca2c2a614ca070ef627ba613c6c10f2130961e18794984703441884c218ca2307e57188f6983b096412e85ab0b5204cc09b84b5095e2c1245fc943117d0f8622284eb08cd0f7e1f0806f07bd306e27d80750bc21bf260cc4f708cd305e05280a90c652c562ee8b14982b120422449078a3e14543b245a58f32251c3ff8907124e1a742d2876e8f9b1cac3e64c13927a1e02608c76705861d72607c587130d303610b82509817086419d4c098c02300e23f858090fb300c43e4c0793261b044c74c0587ea1ed2601c7f5180324dc3c04bff91e61c2c3ff89550f752ff63c88bfb96da251a5fcc72316652fde1fa87b691b324ec46c48f9969623ca3fcc8f90f6a1fe44ae4bf5840619d25f9c63f179711c433748ef8a0a2f2a40cc8ef0fe702143f9881897e30ee41ca4bef97c21eca5f6cbdd131d2fae3b9898e96e717945b94be98bca1eda5f3c14d07511bc6378807497cb0b241d0485b8ffa216a5f1c71f0f65215e49d885697c32db44794bdf97b21e525eec029004e2d8a5edc6f50ecd2f0637a8bc097b32b8443f4bd78e162f5631b866e97a718dc3394bd18c6e1c2c3384bcf88120e8a5e6c2cb01312f2e28387b29793252c43e4bc78bca2f165d587b2978717e42be48f5929623d25e0c6f700e920ae478882a977f1e043858b70977b2d643da4bbb85920ea25dcc70b0f692ede30187c8976b2eac3db4bb38e2a19da5d8c88712ae22825d7c7f7127120b64a1882c975b1ed45d5c95517531ffc5d3c9350f012e9649c893b11492e8e4528ba18fee24e43c04b9f8f6e144c3da4811810a04ec408882f928a20ba5cec6cb168d2e5e5cb887a97372dbc3db4b998e221eca5cbc7ff12aa1eda5cac9550ffe24743a14b938a6a1d8a5c8c93d164a19c25c7c3b30f2921663fc8858971b1dbc43d8957124d2e2e49b8b89929625225c3cafd10f52e163fa88fe970717942be4b818a7a18ca5b0cb6110b12dfe1d6839296fb0dcc19d48858ffa22125bdc36b0675235e3fd88d696f31fd447a865491a7252c4694b778caa2dd658e888096e711ac2c14b718f6a2dbe49a8b6d92ae25525b5c6cb131d2da65a5893496cf24e449d892096cb18342c14b638c6e19525b0c9251279213e499884e96bf0e4c44ac7ff11292d761798b5b804e00941894b599276256a5abc813117324cc45c4b558c7e1dba5a9c46b0cdd2ca6594887c96a311dc31f87170cdd2d3e41988639236218a5a6c2f307720c3a5a5c95711f92d262298654968f18dc3294b458a861dba5a1c2a904bd2cd62918b34968309cc35a4b3f8c721ae434f4b3d8c721b0434e4b3b8c721b04578869d1673251c59bc957120d2cd6167809896671f543e24b318c721a8a597c729165b1f443e24b2b91ea2ca64a58936964f03b40758aea911b2234592c92512052c8e0a685bc9643113c3284b1f8ca22c763fc88f89637039c1954b1984160ca258bc7f510fa0c42581c00b03c22c0a58ac5db00e92c4e1eb8afa89df1abc35a82a309de01d2588c2cb039d2c3e0e881ce900b20443f4c0610fd22012586c7030ce12c2e3f1800a9613133c3594b0781a62c160058b0380c21f8c4a1880296030ca457fc93515fb255c4434afb8dde1bb403a4af9899a2bde30885b895eb0fec3da4af38d962bc61e1879295df11ec264844895db0e7c2de4aeb8422084c574c00b010a1f9c4a2881095cf20440424ae5818a030a571c79115c31fdc4a64adf8ede1e04493895712692b7622286ac95b70dc40934ad981fa15fa56bc363146d2b56532858b14cd2b4e1a7835914992b460a7800d00e9) (q (ReplayFast.packedGroup 6 0x3062244c043091112160218484890f010c24344838086120a232c03108c9013e01e804e8a7f02a429f40df805a037a175c0a705d50bbe05382ee836f02940db404b807a012a026c03d00992d0e13d8b42966b010c59a4107807e041a084c03f021108860208220821700fc085446180621182176c0a705d908060178200843f010410f44678062119a231c03108c511a6018846883ff00bc0ff41fb805e07ea0fec02f03f907e601781f89a8f00b46a34cef89d633ba1f0c03107c11f8e31b86410c86002c0f287e31286210a6bac29105d935ce03983e496ab13342dc495592aa1ed2494c94b12522d526b8c4cd0d5935be29285170ec935b63af85190ecd123624687409ad701242544d69868e2c6a486c9251219359e02481289acb1aa42e04d63861e21fe49d887e9213252c4844d6184c60b424a4c949126d357e0cf83a29abb1b8c37280749ab709ac1d0480f901e02126acc4c10d59355e14b82769aab181c3e44d5385760ae41944d5182c60c42405c06111da202a6a7c1790c59353635d879289eb1d7c27a87649a27344c3a047e78fce002a459c9331165352e13883a09a930eac1d04d47817e05ac06f4d45839607fa6a1c46b095135060e683a09a7f01240934d3d8406093269dc049095534e65fd87929293252c4a487929a6f1c043e74d358422190c3384d3388be199a698c7150f6534be13983a09a5b17943d94d2b8bca15ea694c60d0f9d349e1698203049534862358d209a4b05a41d14d238896348629484a49a3f1b2c3c94cb18d96345247eccb111f93476345878a9a3712042bd4d198dbe1b843be4d178a5212a268ac7431a271e4c37dcb89123d1bce1d483a102da13ba378c6f30de11be637c80730df522d64a188b4920324ec4808670882f0be41fd8394882b105c04984149a2317cc3db4d0f8cea2ef65de89009a1b0b2413b4d0b96520c3a2f0c5df0bc201d2684c07100e60f72683c1a5083134163c08b690ce5340e07c83389a030ecc53f4cff869633f617c8cfb87d20ca267cc9290edd2f360208bcc99ef1cac20587c699eb0b9c395876499e710443e44b4585e60bc45314b1f88a62c7c5a24cf183be33c43fd4b8588e21dbc5c2866e901f250c4074b1f963e24b2678cb75061d33be22284d299db19bc47c865099d70d3c1954ce987ce1f3a66fc2dd0e8d336e179830e999f102419f4ca583a22d1a63ec94d0f31315e16f874693ef17145c749eb8c6e331247bc93b089623dc32848d59276235246ec93b11ed0c7618e8a110ee22372481cccf12b923763d589ff063a28442be80e1120627cc50a80a9014a171431987d714320fd446e89ab85e230941a18cde920728544ff831d14221eac2e28c17194a279c3c1877513de0f0c0688357184a253449d887f062e31f40e88c5713d51ffe36587ff17ad0c764ff8067063a1eac4d5431d93e6240c50c83f506391e8e31f8715111d0c7618e80e119b50c764f98903142a1eac04480870b8a106c1a7857d195227cc1a78ce913ee1e5461283ab13de1e8c18e8ba9865e221e5d48886863b029c05280a30406082c4f5837704960c740944ce9971e0be466fc94d11160caa448c8a9112133762358cbd81c2160a481c903141a1eac05480a50fb218ca633c01b0182319a65dc9e701fa27ca614c6370d962c2a481c7ab120626ae2be80fd190d24e638086ae920727cc66d80e100ce28543d585c50af624e450c834f0f0224d448189570e02221c3e783e706560bc45718c28920711ac4f98937127a252c4928949120619bc33a86370406082c50389eb190e029c05189ab06ee32f24d5c2530cc2092a49cc9f30e1626ac49c893b12b630124d5c70b08d6029c051896d13561e041a0835106a60d244f589e713de164407b89fb08fa007c0f6824b04aa080c3418675140e23fc3658cba99b71eac2be47a3810e26ac08380c10745019e2eb87ab01520294051806300ce178c31987dd19b633743d18a0d143228442c389ff19be1c2c3da895b127624e42ca878113ce0d041a78c73025203744f94ce788d615ea672c6370e162d663b787b316b224aa671c7f717ad33866548b8e99070f9c1f78c8299bf0f9c043806307de27dc1d18151018215f2491c925124533763ed863299b71f4c3194cd98fba18ca66bc3ef0f6933562388bd499a71ae46344cd186562c9c194481390260212667c925120619ba666c6bb0f21332e00d814d18cd332659c869e998f32a46124cc58d961942661c5c50f2933061dc8794997f0d643c047f58fea25246124cbd984a27ba3ffc8fd0ffe251c3c84cbb8fea25243c84ae38f021b2c5714cb9875632de6548794996b18dc6234cb39696251a4aac9551963255c48e4caf97f61e52656cbfb0f6532ae571878099532e844a64ca78f02326664c8934994b029405180fd06ea049a651c7030c7e19ba650c2f1061d327e38087c68ff7077c5a347ab8ff6180c3d54c9d8e021eca3fbc9010fee326e4ad87b299331ffc4aa8c978e161eca64ac7370d59321635b865096af11e45ab8084911f082c33847ab990a1eac4474b85970a24a2649c3291923256c445c93b1115323e4ad8c8d92762402644c1df061e2dd45a447ab943232244f787fb0bf2280c2a1861d190a17942e280a9014e0d645d387ff11c225542d587b30f6e04ac38083e707de27dc1d187ab0ec6) (ReplayFast.packedGroup 6 0x544714e39802a24aa712c2f31c4938de57087929c6b1c5455f4e338d360982718c0fd024938be66d83b51c5b074c5824e2b85e60ed418887f1015e20cc09d4e298ee62aea713c0cb0629387e17983b91c462e7c4ad895910fe2e2444b8ded076a33041ca85d11c3e20b44014e2385e60ee4404880f1066388c66087930ba2174c4018e25876a0a045afcb5f10f5388e179894d128e21fc44a8e1f0729388606983149c3f0bcc6f68311019604ea70ecb251071386e31b8c889c331dcc5204e1784c20e6270ac70b14b5384e31e863b0fcd3846413818d0655383e2a285470fcd38360e68274970722244ac832b0f6e03845c14e0b8a822a92704c3e914e9381e04d809f046538161ca8e03825616f2700c2af057208b26ffc777140937f63d685bd1bf70eac09583949bf32ebc44c48278656354c41380f09bef37cc1304b4f82762d3c1304df5956a1c145594df38a8a19144334df184d21aba6f7c54110cd37b617983b71bd7034c1884de9802e004c0204de7840608b26f2c1df0cb1204615a88109bc714746774de190ee257a6efc35d076b0bcc1da4ddd86261da42ae86549bb71c2c57a4b87970e259a6ecc7711559375e2a285470fc937562a887ea9ba70fbc6e8c3631769373e6cb87809b9b03f42be4dcb8c8a37262a788a89b8f08241038ae89b8b1c545e24dc3948e36cc5624dc185be10a26dfc0fd06710ed61da8dbd83b60c3a6ddc5510a9e04d45744db985be1d126dbc8bf100536d63fe895e9b670b7c1aa842896b318fc38a8b589b631c545544daf8c7e2aca6d6c715156536ae1ff83fd10090b6617c8d9c851f07741d782d904b20a3a6d4c1371609280e50180170026005446f4da790f6259a4a2c2df128936963b88a489b470bcc4544da190f22cdc60e869e851f1b141474827904e204a6cfc9d31b3b22a44ac4d9b8fd6230a6ccc63711512e5e1f78b9712cd365e1b18359146936563c08d939b260d441ae8a4c9b2728d41a48a3692cf0eb44b34d9185f20ca26c7c5170a4212a26c6c3e9076610a26c5c2730de5362653f83e907290d4e1a98a3706ce287a1a9c35306a2286a6c3ca6d0d8229aa6c2c19f02a1360e16482cd039d36066ae86ac9aff025c28e86b5129609d26bec043007e15fa6bdc5210911314e31f8c5293bf277c6bcc3ef0f6d2ec65d88d4595861b0455d4cf98e061a7265ac19f029d2ec656189d71575278e31b86c10ca1277e5fb8a6293b7246c47389d78c7219424dfc9bf157a1b0455a49d387f61eda4e7cabb149632d453a49cb8e961d4435649c7834604224e1c1a30215013e051804e937f1aec3658ab29377040c19c49b799821e443658a5693670ee4365898d135f2f643c949a980e2053a2b9c637041622a4339857306592686356894b0dfd07e60e581f8932b0dd4526498d83be2d324c0ca6b06ea28a24b3c2f306aa077c187496387d20d2c2144957899e11224a5c6ad052e1ad20fcc29303f1251617c83e90696082c1948943976210a249dc1dd168d007e4cc801e92632624498492f92fa24ba496c9a1125924ae4ce892a924b2694492491b932a246a48ac985122923c64bc88f091db25c447648e79322239a471c97511c523864c088e091bf263446f409992da0262462c96b118900f6015803c80672594019489f8042227a499c02f1a89029e15e80a6809f00ac027404b8056012a026c02b0099011e04d8035008d02664b38098802f005c04c4015802a0262009c0130131007e4eb801e9263271c00f492f9376007a496c9df003d24ae4ed801e924b278c00f491b93a6007a48ac9c3003d23c64db801e91db26bc00f48e7939e007a471c9b3003d23864df801e91bf272c00f48c59352007a047c08f003d0236046801e8087010c00f40418082007a01ec03d003d00ce019801e913f258c00f40918122007a01fc03f003d018644f80608017227c0054849913e2122429c89f10a5021647680848fdf23b43f748c191da231245dc8ed1175202648d88088fe3246c3f847ed92361fb2437c91b10dd205e49988168fd724cc3f548af9266237a422c9331089209e4998826904324cc410481d928a2072456c945122922ae4a288c090bf251442f481b9286206a42ec94310b9212e4a1884a9047250c41148679276219a41ac93b106922a64a58cf8906f252c41b40bb929602ea44dc94b11c5225e4a5889690f3255c4704191915206420b3c8a902cd2036454880c90ef22a444d481591e2205243ac8f111cd11064928440851f2494147476f92621dba439c92f0edd219e495876e907324b43b74441915e110241bc8ab088120d64568440860721e4181481d90ea0c0a40dc8730605205e43b8302851f219c1474191907206420b3c83702cd205641a81668177206c05d480d903a02ea042c8170109202640a808480c320340304807900e01823f8c80900c1002e3f8800a8fdf1fbc00547ed8fda002a3f5c7eb00152c7e31c8b1e99db18dc6764b27806e2c9a575c03915d51f8e01387e29a0b18dc6824d778e062fca5d9c63f176535d61be8d1c9a7f0df469f40f1806e03c2170c09f05c106be04e81ae83cf009c0f341e3804e078a0f4c02703d1079601381e481df00dc07742158072085223cc03b08f1115e01484568a5f028429740478046011a06ac02501a935161498d44814f029c6ba4c198062))) (q (ReplayFast.packedGroup 6 0x25644ae88dd191a2e244918b470ca22f745e88c590f221e4c73882890376138c0b2880b108e2bc40f144518e1618dc36584510f66256c4ae88dd1246123432844518e161144738892111ba30a2228c70b0d96114476fc48f0e81114601d870b0c6e1b2c490891f123a23745c48b6d168e19445ee87910f261ed4144845102ca3b6c76ec7e91db13b6e38586cb056e0ab45e888fd0e85041e0cd81069db3143c76bc18f15cd031e06382f706213b563418049094d3b4e5618b0d8c7e2c32768c015002e00fa767c5ed17c53b362c98a929d97165c2c68aa09d9317b43d94ec78bd22a6a757c595145137de2a185aa9b4b36940018a4507de37da74ac27d072537de6fb8a4717720ee44ac8b890f261b2c70c4df79d2a37dc74cc94d175e373a6fbc5e5136225cc4f483b905e6330474585d10ba61fa474c887f1d8a37dc6c94e999132256c1ca8eab173e062c5734b2996520c4274ac7b712b625645d78b891982172451f87811b260d7c711ca1b0b0e167a13ec1bd04fa09826fbc35f1bed387e2c38a3c9c2f3abc4a74df78b0e286c6e68a3c97d7165450d459f947a0ed62fc8dcc80fb07040f240039b4a167c70b8df707de0d5474a89b317d60ee4179807d076a26cc5f5800310f6387a001ccc10ba63a2c2e8880b10ca0ee43c986bb0b920bcc44a8b6d1c460e4c755800304c1387e7638cc080fb020403e80830bda387a74ac70b12aa39c21dac94d128e21fc44a8b6d169a0ed41c983951d561ed40e9818b0e0a09844328e45010938963f488ef08a6232c2974df79c2e0fbc505899713aa0d541dc82f31c4a25344a3887f112a2db45a68311076a0e4c1ca87b5173e074c065818b056a204c04287eb10ca37da712c3b905e633043c985d10ba6389440587e9122e3a5436c898d10f622545b68393072a1ed45cf818b056a2b9a74ac2f31d2a21fc6f98311019638ba74ac89912b63b2270bce991c2d396632088669c2f0ee417983ef0f6e256c4ac887f171233043b98ab503be158418a459f9b4a167c74a4e119cf628ba6e1c5f11541167e1aa83ef1c22385c50789d913360ee41798dc30bda17bc2cf894d128e21fc44a8b6d169a0ed41c98eab0f6a074c72c459f8bde17b41dc82f319823a2c2cf85cd0b9e0e543f4887715ce257c7554dc39c22385c50789d91336388c4508dc29c470ee4179889516da0e547558b9f0316388a739c8c90b0a14ba715c6cb0e81385e1dc82f306ba1e0449b893d126a2e245e4889712462db466087931d160c3c75586d10d76074c5dc8d5105e60ee473987b11ce2200c715885d0b3e385a764c3930d321ed2708cac506ba282c4cb89d507720bcc1f78e1110f6221444a8b6d12a60e4c1ca87b519820ad40c5859f1c3d384656283ef0772282c4ea85e505e639ec5168587153e38446e68a6e9c230d745d583b90b0e0d741798311019639ec3da8b9f1d9233044a6888b1c213b261ae8ec785e60ee4762c56106213b0e2c38a9e9d83098415387369d7f20b47214ebd971217246604e7d8b0e27626e5c87712a536966e58e7d1b493ae616b842898470d5c6114e7d9b960bcc75c877113ba284c56383ef075a0d5473e4ebb8c8222a240cc4950886118a2fac8190be93ae66e58771158e3a661aa8e9899a7077c6694e9d8ee22b1a6e5cdcb148e29146cb8e9c9d6f23242974eb58a863662759c6050c0237a2748cc3b17c231b26e5c35505e6372a73ece7d1d213ac658e88389d5f248c3a04ead83be08ba738c0a11ce13aae1fe8ea98e261ed2753c45318753a9670381df1409305e2c28a928f57305c05280a90f5618d2751c59115213a8643d8637124d3a7e38287b49c4314bc03088ce876f0bcc1db8e209d2711543668de49b973a546e58e9d13b2283c1f78e929d3b1e0449a8b6d1d370fbc5dc4dcb86aa0bcc56289d5132e282c1f783ad0f0224dc49a8bc9112e2db41da8c2d06220e541c98b9f0f6a074c0c580af02ae0ad4042880915ce1f9c432883304c2372c09d4e9586aa3a5474cc3ef1d223a5e6da87b69d2b374c5624e939b860eb473ec8a51146228443f889716da0ed466d83951cfa0e4a748c3ad1b813a3e4b38aa69b870eb46e14e8d877a1e52745c3bb1d131b4c3c94c5997a21b2c62c8b469d0f0a2c3c94e858d921e4a5fac46b17e93a0e32182070ce13a0622284eb08c5398673081ae9c6707247194e7f90fe0c42715c80b10ca0ee41798e2a9cfb2e7c3da81d303160ad472ccae70e0a396273dc35b184539e66e68a9e9cef2f641884e75929a39b643f8c229c572d347158e6c92071c7c237890317c50b6e16d86d30e8539ce0128027062939c604f87449cdf23642bb4e6d8732074c1304db3875a36ca735cb631571398e73185b89cd321741304e67957e18e455b4e6581de15da731c19f0b81398640488409cbf087419b4aff84161e0457f8d909aa30bcc6a84e5d84163642408c2f306220e541c980cb031620426a8c3b71aa1396e27387e89cb3217c1304e57888e146c2414c3185e60edc6184e55927a2c9433a4e5384ae1aba728c3bb0f260a041c94e4f87fe0ff45734e4d8dae24ea725c393072e0c0409d4b0184162c043c04e498bca37324f7c9ef0026005c00a88f09c8f2fec3db4e458ee62732721c187016604ea715c1891c553906417813a9c7f21fc44c4e3d82c621f643e83109c77) (q (ReplayFast.packedGroup 6 0x23841f38f65104e25e47ce892b1ef21f4c3ec8781125a007c49b893d1712248c3bd89910d9636146208f9f123536160068011001e25f41f488e107ea26941f38069075610741d187430e0236143e74f9f8022003c0068f9f1efa1f3c2e285c90e5a1cbc46f8f5501313de675a897d07ea3de44d24f9f8022003c00685fd1f16237a7cec97d07ea26943eb8f789d6b3d9475a4f358c0e3cd27b2c82712f225f41a78f649d6b209c4bc8eb5112225047c9c7811ec93e2e2e487949d6b3ad47c5899c9d6b209c4bc877b13220034007801112fa0cac0708781126e3ad446f8bc31313161c4c44f8b904e1dd44bc4dbd877e36f27c2c40b07413d861df830f1e4f0a0c2144ec5819620324e1c2f106863c324d5c2710751221e287866e904f01ac0348305110e0f9441389a5001a004400789c31262180c79389711d8a26ac79fc97d00d60044007800d07ce0fa447083a11f161f3a762c02d005606cc07d8122935725f41788343001a003c0088887125a0f0c7938971138624c479f80e1065626ac4448bc91d893cfe1e1802d00560044007800d02462f0c0d488df08561724450c7f51145209e006800f0022221c49683c31e4e25c44e1897d05e20d0c4b58965005a00ac1fa8f3f0656038409181a908562294450887f16da0c443da8b9f080602b44134f3f878625ac4b280211112222c5c48bc9114a256c5788c25061e3e4421587b70f6a2e7c14584e702be0abc0c28804910f221c4d28f3f0bca25f41a18bf712b62ebc3c0877113393cfe4be8887134a0fd40068011001e0bc41a18f6101c20cac44889410ee23cfa7c1c2c50d5d3d860068011001e270c7b04f59859e106a443cf2712e20034008800f138624c430187d30f8a1f247bc82cf0ee224ac4438f59023203ec7c286329eb325b4016802b024616040d98b34910f25f4793897105e20d0c016802b024a0384443832a93873d643b889c29ef325f40348011001e00341f383e90f921f1c47086070c1217f47c14f6784e2102c1d449c39eb23e4c4d287d7060a01ac0348011001e003449683e5138625f40348011001e00341f383e911c21f241d18d858bfa36124e1c3c31eb23e4c4d287d70022003c0068f2712e2159c7b3837d11c625f41788343005a00ac7bc842b0352048c07089c313563e6e2e2862e9ef30f0c452887f061e077c7bc4f9987860fd4178834312b6257c7cbc87f11161ff41878329044a3e427cac5c90bd2391c6124f9392fa0fd4008800f001a3c9c4b88f590ace3d9c1be88e30a820bc41a1820b0652222445486371ef13e461e184289eb30044007800d1eb13e3e178834307e603b41954e2d83b638b26f5c3c11bd53e363ec87c4985f0d0c1f48c2e9f170b2404c872d04ed3cee018802b0d123cea7b3c02d005600340928129032a042a793c011001e00347938f669f131edc5cf85f49f0f0f941d14f858a3202627c1cd8517760262793cf270b122622793c10d0022003c0068f830b8a1dc449685c91e4e237a7c1c00d001e00443b8892d078625f4178834301a23e06188887f1eff25346124f7d8d961e6a7bdc011001e00343428f289ef31dcc4c84cc38756330a7bbc71b101d100e201832b1eeb06343db4f7389c61e427b8c0af02713a261e48e889edf11444c84f6d806200ac79d4f6b8b2a23b27b4c12b074522763f8889c9ecf16544954f658eea26727b1c5d10f213d862be89309df7039c0688efa9ebf181c04c4c7d90ce31f27aec437096d3d6e016802f063e1dec1a08ae313213d662c3892a9ea3052c7a885c29eaf004403686a509a53d560a585bc9ea7052c2df8f518d560ea2609cb2518253d3e49389349723082c1a88b910f013d363a0848f0cdd0576217815d08513d2e3e987c49e9307647074f4785a614a43a34f458bfa1f226a9c4011aa61ed27a1c2710d5d3d061fa83289e7f1e044954f3d8ab222a279dc53d09553ce60ef8c6b98d61e0279bc607165d3cd630480989e673cac4984f318c7618f43f24f2f80d600ac017825104aa0afc1764f2d8e163452795c02d005638c2794c451003d3c9e2fc85bd020e2f0a4d7c9af0621258e16f89629e4b077c16f8eeb114a10a2791c6cb003d3c860698f1f88aa3c762278b049e37249c4a3412181f2048278cc4830b053c5e36b83c50f353c560f08c689e271bac37480749e2301c403786fc9e1f1a1425543db88ea11dc57443d987b20f6c03a4f0d87d23bfc1954f0b929a1e4a784c6df0eb93c1e29e84a89e0b110c2444f038a7a18d2780c94d11ba194277fc8a911113bf6380875e9df70cac58bcb1711113be61d1829507513bde17883c319e13bd61d9894496cf1d045b387809de70ac40e1825e9de30f0c1aa81df1dd53bbe63888f5123d3bb63c98791078e0f1426f8e209dd7237443f8ee98ca63b9e3b5830e9dcb06640db4ee388120e82758ceb10ca13b762de85c302f613b403a4edb8c7a0bd44334b0383b22c0a712c3c90fff1b5c3c9448d8c7a0bd445444518d9618dc385848d08a219bc67687ff11fe323401484e311ea2e244908b470f2639c43a0816505123892228c6370d961144490891f11ba2e24328855f0f21316601d8edc88a31c2c24687b30a1e114401d87b51db6063c31b86cb1ce21d0440788c918b2194458e894f0f223b8626f852e98b3143c26e852e891b1c2c31b86cb12b6) (ReplayFast.packedGroup 6 0x29e2700c2dd100900360068edc87b300341ec4de9801a3aca6c5c00d1da136060068f129afb00346f44d5d801a362a047c00d011d342e0068d80811b0034046403f801a00fa048c00d012101060068040983700346be4043801a010a378c00d0de1178600685e08de700343794bc1801a357258ac00d18352c4e0068bc0960b003458a4075801a01d2277c00d09dd2bee0068afa960700345894ad182f605bc1d249b3868a3bda4d2c5e90f6526760b6814e93230d241788d0b0f0126262828ed6892300342258529008600f42488f5e92f30fd45d649758be60fe43dc497187861e6a413c455089e2c0a015c637005a00ac018882680572d1c49d802a904f371c573822d050e1fa2018c2091c0219c2017c1a90c6100b60ee802b83aa2c12010c1d905ea0c4a008cf9f0671003e0828338801b209c008800f001a00844bc802b06de0db47b5892a805700844bc8827005a00ac008800f001a1dd449585950b0e25c4718893080430044007800d00420d041ac899d1e6624541aa898912e9008601789910022003c0068031125616544b888270b0e24c4795837111c6077c3c0893711ea00842b18b628063209c008800f001a00c44ba83731e6624544c4cf3b0d163cba018c02f13220044007800d00621dc44968ad10f163ccc48a86851ef6007c4d289b313122382799c8270022003c00685930b0a3ccc4b84ad18022003c00687d70fbe2b444d24031904e0044007800d06ea23b406880309f631f443e34faf833604227d6c5e918d93eae1df81e1062d266609a83ed032122062fe8f8c806300bc4c881df0c6e00c40158011001e00343b8892d07860c5c4408b1d0ff62d243658915133214f47874021805e26440ef88f517921fec5b1831706260a341e080209f53150c4934fa7835a033c0b3496b875a0bcc6784965878e173c3ca4021805e26444b5802109ca113c4b288029f4b17bc3db4fa3820a0cfa7c1c7230f8d3dbe0688316819b0f2c06683169edb17c45f14f57843e0b347c14f358e2a1ed231dc2d30ec11136226863b0ca925964b2802105ee0bd43f24ad1803e00bc7b74989904e10243e383370f920b3479a498587f220124b6c5e90f6d237e3e887c88667133439286ac805f0044007800d0ef61dcc478892b06b20044007800d0ee624ac3c08b8b005d026632086430fd501b62dc80698a4a1ab2017c011001e00343bb892d0ef623c403489a5005e3092035c72d0c221f3a017c96d0666003400780110eee24b44138031005e17142e488df0bfa1f3c03685bd0b720b3428f819b1eae0ce4333823f043d01a603580690ef61ddc1f2896d06660044007800d125a3db400f88f112d625940188021005e2bc46128e890d6e1b442e985c90cce200c46f898507f20fbc1fb88e1101e0e8c1d084ff02960b1404c497d830606143db496d8666209c19f8011001e00343b9892b131203f47b5406d86661f3c4b6806b00d2004403685bd0b722b4428f897d09a52626008800f001a1dcc4c4892a86670f9c008800f001a1dcc4958777125a3db400f877b11e23e8c1ac83c30666238c16f8781174a10a2199c06b1f4a209c015802f1e5e0ccc1274fa585820bb27d1c3e7130b0044007800d0ee624ac3bb892d1eda007c3bd88f106b20f0c3c089410ffa10a416f89750d062614008800f001a1dcc2c8892a9f431f3c3a587c89edb0044007800d0ee63db44954f9f8596087a7cec2df078634527c9cb8911453db62c889150cf63db27bcc2f711513d9610f833e9ebf129448a4f538b8a1e424a4c9490f013c7615b8f1c9e7f07140dd830e9e3b0aac2144eb585fa36162a388a8964302b4582497d8e5a1cbc7a98098904f25f459089a507ea00340078011104e25e46c28779125a3d943ba877b125626443c08937126a2e245b687b70bca3c744cc8f3f1d6a1e5279fc8d3001a003c008882712f225f43bc892d05f60bf43b6876b12d6259401083c7078a3cfc3c786d5100e20843f5844f1eb715942ca80d49e7f2e2447a896b12ca00c40158011001e00840068791161617142e485d1122a237c403853d094a16e43f5846b095a113c41b4f1d9eca0044007800d104e25e43ba892b0f0224dc47a877b132225f46c28779125a0bec17e876b12d625940108ae30d963ad42e985d10ca20f1478e4eb5801a003c008882712f225f43bc892d0ba2174c59089a507ea3d944b5896500421e0449b893512822e245b687fd0f261ed45cf87b7085610a41578185050e2012590c00d001e0044413897912fa36143bc892d0ed63d947ad85c50b923ad446f85fd16420eac3ba892b0f0224f44a08b250ffa3d7c1f383251e7e26643ec8c510f953cfe006800f0022209c4bc8779125a3ad459083ab0f261b2c79f4f5f904e25e42fe8f5f1e7f1dec4c84b21801a003c008882712f225f46c282f911c21de44968f5b0b8a172446f85fd1d6a17442e982fb05fa1dac7b2896b12ca00843ba877b0b7a24ac4c8814b0f023cfc49b894111ea1ff47af83c50f1e201c59087ea9ebf00340078011104e25e43bc892d1eca1e4c21586cb035226643ec862e9eb70034008800f12fa361417c88e1104e25e475a87950f220eac3ba877b125626447ad86c11332246c3ec8cf70e461f1c3e2840d1ebd3ad67b2882712f225345d78f929b0b25f475a83f5134a0034008800f07d2)))) (q (q (ReplayFast.packedGroup 6 0x1a1429e878b094612a422583e10ca2278c35b8a590ece1c9c3598291048e0baa832c5250c121cac4f750639e1e12a42218c18a0c3114c82fc47119d9417634284a28b470b3c38083e70eea1dc452f877314ae2fe4394863714b227bc360840d033a10445278a4d05f20ecc41c892710ce24344a38899167a1e641ca84ad0b46170c52a505b949e0be4526505989da134a82bc3431891415678d8790a0a72a0453e8a3918f2298a828ca7d03be28e2827c34306aa28da826c5c30b7205bc0a7504b95021b2c53e50498182053a80cc0630f9240643e250478d9641166128a56a087309452d504194b630a4528503f80c6004c6c5503d858e1ad281dc6370ca140e631b8c209d673acc52d503781f615f281ace1d194540ce10d8336a063018c13886f2a05f05dc1f25029881e40a2816c40d075a2a12815c72d0f8940a639787c6a04f1cfc2145021859e1cd277dc6151a7f11fc2bd40e780c61dc43b98ab90c6e1dd452f87d7203e2a8c2a0902107ce039c3e28701059e34fc59a902309fe1cb4394851915822b1c35c8efb14e6102454282f312d63ac4524844b08a62a54804c68b09453bee31b8a1313ba267c178858914620d0c77d88f316962bf4337847519a13bee6698ea7149235d454a4d3f87ce1dc480f8aa30eea297c3b98ab90efe10440d08197081a40245428b4506860eb469f8efb14612c5e58b8b1a9a7f150481286371a7e29244e1cb8d12cd039e3b8901f154615043eb8773157218dc3ba8a5f0efe181c0d29023081e102c8048a85168a270c3b780e7110a28c44b38a491aea40962c28a94a0431dc480f8aa30a821f5c3b98ab90c6e1dd452f877f0f8e1f2430386090bfa403c557902120120bc4811872b0e5e2b1c56086b9163e20e454a8b1d0ff629246ba85891461408e0318015002e004c496502180c61dc45518773066e0cfc1b9878706ea012c51889c70b1a006c54a8489094f129c25484f108cd407e3eb901ba0362eda80ec2c104a5406e03186030afa1f142bd901983422cd280bc7d70f894056291857aa0272a6c54f8a3d07861b2c1aa8cf0a0230124129500f859a35f2806c1050af935f60318d7ca01704ac1d440038446000a7eec34d1fb93c563628f148e67018c0b580748e631cc404b87329e4b0d54792402d804e00b2413c027104d0f6e01d83da9b4b0c146d24dc78072371a79cc35d1e713e7e31c8f9e92d70d544b54dbd86aa36f26bfc5251afd318e31f8c62931302844c44ed980763b62719c2811c6538361628e0c820f03040834faf81823eba804ca730ee229c25e6c063179935f600a8d7ca00f25343ca500583a2112c333500382060042800c3c319430d0c6504fff88120cda7fec0fd06da0cea7fdc01b029d3fe61dc89ae9fef03441a3831092c70ecc4b14ff587721e4a44ec3f51da10f3644e83cc96a72d4c2524ff384e61aba7f8c0e116c93c161e18ef11e1535a66eb88a89907086419b4c5b87d2316a63cc6cb136531ce2db83a2855b10ac21882ad05c1286634584aa942b0bc41964a11878a1e4a506c63d0376194a3ffc7210f6a0adc3d543bb87761ffa503c44b0ca1280e1788d6893ff0eac4fdccaf0f6927ce7878f0509512556143828d08610a1614282e092030fe43db47ab8c6e19c22bcc201039d0c761b1878081bb1b3c40140a987ea18dc1058bbd0ce10296382895518e1028e10589008117057c215408987860bc4188408782a20e8a033c3c700cb174c3ca40638f5628645038a1100ce285450680a9014a028c044808700ca018c045858713fe0c7463c862d140617942e4854301ba15e45fb87b713e603f41b6812307ca351c6414579940e28442c389ff18e62eaa06ec5e50b0e27fc05480a5014604a409380c501ba15e44f9859117ee27ec4ad84a511aa3fbe22585649fdb0d3c1974e0185ae38027f5c6d305ba1d0a3d5c7ab0fae28442c380a9014a27fc18e86030c593f162d48791095a3f127f4c1cd07513f9e1a680d107860bc458b8fdc9fcb1c4c20087b49fc70fdc643c7210f6928366438a11140f28343b98a069f8b1adc3564a0d8f561f7c7e28a0c9fc30ecc3c94fdf8a0a144c3a04cbb8e0a335a033c7ab0fba1f6c50887d3014a019c0548cbb0bca18b27eec3f516353f6e26785b89fb30b7c2184fd78e6e1aba4bcc34f12f131e605480a518f218b265dccbb143131e62fc8c78997728342c389ff194e31ce1a78c7306ca32ea7eac28708513f4e19f823f06713f460d5842a9f9f05341d34fcd8d82194a610c6cb18413f2e2e487909f932c744a78af29f8f3e4c2154fc58fb61f5c50a845114313f0e0a685c09f832cac5854fbf9152222458d43038fda0c0a7dec129024e02f40854fbb8d6e1d827dcc4a91e0a12aa7dbc08510a208527dac6ad0a4611227d9c3b314c50f4e1e983a09f3f1ae434e4f7b94c62a1c3d18a7e8023004419d4f6b84e61aca1e8c3cf07a201d2588c6a505422c443794f5f88161cbc3e74ea9855a3aa279dc7910f2a1b441de88029e670de41bd804a9bab13ec0bd80748a9f153c6ea4f2f91ba21fc7738654989f1b546274f2b93e600540098017125d3c4e3da8b9f12fa0abc5734ef7950a33ec53946598052009c32c4edd80c2246436c4ed78c9a3b9a4f3c781165630ea476c9e7002a005c00988ec9da30bc41a183289d671c0c52c4e319cba) (q (ReplayFast.packedGroup 6 0x419e3c88bfb17ed402e397872714c236862288a5a932b0a441754753a0f21dd480586b7132a419c53085e5071a29643a98a5320d617e44ac8a5517123682805c7750ee2297c8338a61201617941c68a590f22251c5b687b707ce41ac83c5009816e04e258ac5410a86294c3068a54932b06943ba838d14b21ab4357851d058e27ba2d1c2570d3d0e361c690670eea402452d838d0faa2ccc3e487290e5627bc2d181a10a8215f4529438d8eea298458a8a532012296c8498685210a1dc452f877314ae1f7c29e838d0f1618ac31987010b8a05d48468c2714aa251c8478b6d03261ed40db83f513292c568498b15210a1dd48048a5b0afa15ec23f89ef032a42563ef8b80a12742143ba8a610ee2297c3b98a570d8218e452884530e2a19444798b1d166e253c59e84ad0d421e42848ccd717f63f82847c5c30b7a12b42e28b3d1672309a846c5c90bd241f2844c57b08d6318a58ad0850eea1dc452f877314ae1b04844870105860b241678b1514a2421c2358471211715ec5294b1580c61dd48048a5b0fbe421453086950ee2297c3b98a570d0a14f431587670b8a2c541518c270742251c5278b6d19ad42263ba900914b61f7c8428a610ee2297c3b98a570d821a541c68a530af611ac38a908714a214f4315868500c61d943ae82e51629421e2298ceca10b1dd45308715210941e63ba875320f2294c30089eea10b402c2f287750ee2297c3b9907d14ad420e1fd9081915241fe4ac87baa0fb32b4613500b8eea1dc48058a5ea0f31dd43a9860514a5402634a873b20ee1cc483390770e021cec3ba877114be1dcc52b86c10c721a5483c87d70f9241ec613894d129e237464689231d4e294481085230a322e743d58c210e8608942259008a0f70b3c3ba877114be17142e486a114aa147c2de819d13dd41e634a90770e761cc2804d009146941de3b9877514ae1dc452f845114c2405c3ba877114be1dcc52b845114c2419e3ba901f0ea6294a805c5c90ea629542fc8a528d431dd43b88a5f0b8a17242dc8a54871f071c130438d8eea1dc452f87530a8227b44bb877314ae18e4360838d12b625644338b8912121e4462085c50ba217242e98a550b7212b43508b3d056a071c1c5827f1006217412f438d80c61dd43b88a5f0ee6295c36086390ea61f14530854113da26d41c78c2720aa253c486900b0f661ed459e869f0be217a42f984ad0566295457385b910be17642ea838d04f201d21c7c69520ce018c2e287530eea1dc452f85c914aa16e425685bd0ee6295c31c86950f8a29842a087b5167a0f9c485890d10ce253c62083ab0712293c0a58145029a0e841c789ef099212fc048826700e9419e3ba87530f8a41967098a60a0171dd43a987c50e2a298247bd0650ac90e3634f87b5038e0e3412f438f895a1dd43b88a5f0ee6295c52c86c1054e1d4c3e28a61071e17c44da89ed0be62b9c4bb8715167a24344a78791188217442e983c50fd10e3e3ba87530f8a29842a0838f14aa23dc2e285b9095a419c52c90771a621dd43b88a5f0ee6295c360863912b625644338b891212310435083ab04ae402a83bc7750ee2297c3b98a5707ce1edc4ac89090e2a2cf2833c7750ea61f1453090670f6e0f9c83550678eea15043a987c514c20e3c52a88f70b8a16f42dc877114be25645c49067058e1abc35b90751fc2293a83ac063099e131c0a2814d00ea2c44047506792b2225c5c487750a821d4c3e28a61071e295447b85c50b7a04ac3b88a5f2062293c7f083ef07661adc729839691ef1dd43b88a5f11ee419c52c9031149e41ac4ac906f97122e3a835c775206241a66bc8a4ea0cf1dd43b88a5f0ee6295c61389470a1b2db4698438f854e1dd43b88a5f13da26d42e488f71b42251c5b688790f6e1ecc2d485ab0a1a12b40c48ae7071e384e38a8a58871f1dd43b88a5f0b9225dc3b98a57136a40c43568a4f0d6e0e3c09b8e1320a936863ba877114be17243b98a57184e29648188b8f149d23de3ba877114be1dcc52b83e7058e1edc4ac8b890f22309c35b86af14b11d4e3ba85410ee2297c3b98a570bca36843a98a610fae181c30485fd0f8e27bc52a840b058e103c2e48a4f149a2e3c17c894d128e219c43c86390b52296425686b48ea71dd43b88a5f0ee6295c2288a5b20ce17946d087750ee2297c3b98a5708a2296c3ef906920d61d4c3ae86b711ee27bc0d2906e91ef114452d90690c6e14842fd8a550b9216143c88a51129a23dc82e506f80c61dd43b98a570bca36843b88a5f08a2296c3ef906920d60a7435b86370a8206642ff819f14aa17243c89055128e2db443c86350f6e16ac6ea838f0746293a3a9c7750ee2297c3b98a5708a2296c16082bd05ca1d4c3ae86b720de40c452790739fc241c65fd8d78a0df1adc3ba877114be1dcc52c8f110e2a0f943d983a112b2293c5c48fe08ea71dd43b88a5f0ee6295c2288a5b05ce28d415f82bd05821e1c3a983370d5e293452c906d8e2a02a2835c76520cf1a1483350698a7a419e2c28a50a0cb162406a500b87420e2c5274da18a4a1c042f287750a821dc452f89ed12ee1dcc52b89b50c6e419c53086090bfa1f0c83289ef14aa296c164872f0b921b2c52c8ccd128e21e46d085ab2016293a833c7750ee6295c31b87010ee2297c2288a5b0f661f7c4ad88dd191a19bc235847114a2) (ReplayFast.packedGroup 6 0x17943da8701214642c452c86ad099a146c52a896d211542c626a8a61210a24d45b683e71e6942be35d8a58a15b069458a50a3a146425452950ab9e6a2962854c7dd0eb9429e0a283a6a14b09ac35750a3a14627bc0d290a0a147421449a8b6d09aa29841f382cf058e3cd452c86af214613545309085126a2db41f38f3514b21b7c5dc8a5aa14713545309085126a2db41f38f3514b224f459282d914ae1df43708a5b0e162f5c3dc846b1a55421616c8a5d210a1e02850c1a10af9421616c8a5d2136421404a809709aa106c16c8a5d2142287484c80fd181142862c7859714a6294484bc6011a7d421616c8a5d210a0d0416c8a5d212e06940d081970afa049c529858b14a201246cb509786820b6452e8bcd212e0cec07e9098a13f29741a78a4ca13b1a24808509b8b222942842c36514392c560ce85bc89ab13543038b149e9f0ecc7c54ebf8092092a58ac4d50f86069416c8a5d210a27bc526834f058e102c5278ebf14b21abc35b8b1514be32a47f04b1589aa06944f79085149a102c52782f905b229741a7877714ae2c543c08d99126d3afe8428a4d09aa06944f7840b149e0be416c8a5d069e3d3c52f877714ae2c5475f4f4f89aa06944f7840b149e421452682f905b229741a783e707661e0449b8b89112e3f841c9869b162a22a275fc7810c723d3a26ad09d210a293416c8a5d069e3afc16c8a5d09aa1ddc52b8781127a2c9431b87010cde11ac84d509d89aa3d2c16c8a5d0a46426e2c3908aa10b104420789ee9d7f3d2c26ac4d5081e10444f78409149e3afc52f82d914ba421449b878106ca28746e690998b0e294a842cb891212426c5c744d59d7e296c52f83e7149a1354842893712822e2444d89090ffa425c84c8a4f081a102c4f7908d14b6297c84d8ccd14b2293c4f6897700ce1e4435b86d10d5a1abc3f884ad099a132c139883314aa02442a185af0b5202ac0c58138a137296c2e285c914aa16e457c84ad14b23acc35d863f0d39426684b8a4d210a3afc52d8a5f07ce27b44bb8e68a12f293416c834f14b9425616c858714b942361e282dd0851421616c8a5d20d70d3c3c044d585b2297475f8a5f069e1e041a782cf0e02296c1f389ed12ee24dc49e8b891212248c5928e69149e10344f7872d14b21aec666863f0ce23fac3c987410d3e1a740b284d51de63e3642e88029cd325043fe893515fa24dc44b8b8907660be45c78fe11d1636441ca839309ce056435d88031e3a070c7344ebf94be0f9c16c8a5d13da25dc7c682cf0e461ca452c89ef081a10445278a4d07660be41a78781126e24d45c4889712522bf45c78fe11ca20e5419584e702b2200c2d08ebe9ee316bc2d4818b1ee1402e39487c48ea71a243b346a1809212921c6c59514390b6603182d90eea41ac52d8753071a29643b88a5f0ee6295c3ef86a114a21a1429e878b0c5618cc0ba8bc10eba1d9c805872513de06cc4f9c9f320f7018c123804a8d431dd416c858514a50b663ba838d14b21d4c8358a5b17f229843b98a570c6e1dc452f89ed12ee26d483d86850afa15ec070847f08fa0b64350908d13de05f4082819b0202068452683a91836293c0dc9084a11b1dd48358a5b0d0a1d4c2bd847f08fa0b64350908ca12717642de508d80c61dd43a9906b14b60e3452c87270d5e2f0435a857b08fe11f437184d10bb216f40b490948f0b0df46b346a18ea615f43ba838d14b241ac52d8785211a27bc138826f057a293c47881030182293417c86a10d521f7c3af508d8ea615f40708775071a29648358a5b17f229843b98a570c6e1dc452f89ed12ee26d40be8105033604045268c1b037209cc527908587f60be484285c50b9216f452a50858f2241544a689470a8e15144458b6d0fd60cc43da8b9f0572204a350c7750ea61dcc52b86370ee2297c35085c3211a41523c2c7530afa1dd41c68a5920d6296c5fc8a610ee2297c3b98a570e02402c35589ef0d4204140808791149a306c4a3827316da2bd452742d98ea615ec23e847f0afa1dd41c68a5920d6296c5fc8a610ee6295c31b877114be1adc3c286ad0d661c0480589ef020a066c0808a4d0b86306c52a82730a86293c16c8af48f0b1dd48358a5b0d0a42143c2908f8fbe1e2a842c7530af611fc2be80e10eea0e3452c906b14b62fe4530877114be1dcc52b870120161aac4f780fb020a066c0d08a1d149a0ea452783fb05f22bd44ad888b069a0caa3c2c0630eea0e3452c86b70d5e1dcc52b877114be1b5c36a87530af611f423f857d20d6296c3428bf914c218dc4f68977136a0d043c2875d0ebe14e415e829109a201d44f78153027e041408081a1100600345268c1b074606e45278dd707f60be44548b82a0f741ec35b9084a11b150c52a50858eea1dcc52b8a51071a29643a9906b14b61dc452f857d0af6395c356900b0e4a27bc07d8593143941ee3ba877314ae294422986370ea61dc452f8651163a253c2bd87911cae1a8283bc7830c5541ae83b87750ee2297c3b98a570d961d4c1c68a5913da25dc380900b20d6298439689ef0c6e05f48428a4d211a1f2483d840d149e26dc17c8c21129a253c82a844f191a248c2a387ab0cde1d042818aeaa11b1dd483587d714c142163a9841120f31f5c3e4506b8eea1dc452f877308a2295a3a9c775071a29643b88a5f0ee6295c3a9900b20f1))) (q (ReplayFast.packedGroup 6 0x648d651c98822103c00a51c7950e471653e84511501470e0b5814ea3832db479a51bf85e62fc28dec9bf1fea28e46f28a7ca377294c52c8d7714a146e65238abf15960b7c38186bb1a2946de092812702e2037a8dac63f0ce146ce2a08a9ea363150453c51af892a15ea8d6c14f0b8146ae1f085c0a35336bc8d251a795662a6c546847118c5469632a89e314b2077c52151a3957e2adc4f18acaa3432afc55b8acb1e6a2f844f1519f96562ec28cecdad0f69466e3ec862aa3331a1433c8464a32f2b3c5668a4b1576351479c8a60a32b082c8785193957229245398a5f11f70bc447d4c7994962aec5308c7914e9464656490f11579463e2388a909b5f18dc6d7518d959e43c456051878cbe461a8c5c6391e7146265f08650a30f0f848c2c5fb0b71460e5638acf15823a4455c4c3b95362a7c61d8a9c95db2bb40e7518194a629748bfc58b14a145f61ac82f1160145ee2dc851f0f8945e61f085b8a2ef197c233517587ae01d28b9c34106920cec7954aeb95d60ca2794cf2911cd45c627d86ac9a1701d42638d0aa2df1abc3718bc107a2429a8b6c1a103360ea28b5c2cb083545a60cd80c1021508be0ef8355045d459e60987aaa2cb161c2fc8aa4a2c7082438c8670a2c31814300912b802a44aa8afc4f109ee18d281ac63f206945763928727207d456e3b1875d057a0a4433e82eaa2b3024c04a8734a2af0c04493515583ea0c7a8a9c0fb207d36a60998da89b830d8c6e0515181ea0e128a7c4110c121f3a8a6c6bb1f39452e66986b91ddd45260cf83a91abe0a5413b514787723fd48a2cdcb0729450e07e8581176e1f142088b34a2831cac7d8513f8772353289ec21b067d44ee2078411002d44e610d833ca26f181c7a540ff882203fc19f5135899e1ab2899c5950b22288a7d1c4111f4544c61e1842aa25f0b043b1512d895a16a2895c013002e2492894c525034a0b3c00a51278206160a892c7650eba0a741755123908a201a890c6f10ec1447e267908a8b47168c1d0511d85be34520b9c173036d446e00b8013002a24c225ec4bd0a4e13c42245119971e0e5488bc5c51c0544561b59032a2272a3454a8c41151d44465c58b8ea21f10243e741318bfe04c2886c72705ce1d827bbc71d1eed442e67b87c70e5240fa883c7810b0e164454d8a8d220e0d8c520510998122f32883c049069e29ac6458ffd01fa06cc10d8c091af944163c0858706920d7c54d8a6b076a28a2881c5c90b5d44063ac8751054943fe101820b1ffa29aa72dc5bd0b720514263807496430fd4334864116410a1e1e188a5129a256c7c8842b15e230941438f1302be396a87ec3c3114a25342158c251f3706a47cd50fb86ea0dcc0254d5b87aa356a87cc7d3176d43de1b2834f143d43d61b28a2a9dcb18d4772862a96430f0c1a182f10f6a256c4ac895f10fe222c5c487fd06520cac6128af11ec20c4479f816309ce2c82879c1b3082203e40d350f18e2a1fdc6294ea19d42259a718ca671c6228f2734c3e91cd143be1378014a1db2a74875c63f15bd43a61f787811bf20e4a873c2190d2543963ab862ea1c71cd43e750e187ae0f5403a50df8e062a7a86ec63918821b046644fd5851a3f52793c2891e4d08161a582fb040a3d0286dc2670741436638287f8a1af1e0486acb6f19ad434e392872700252c4635686b305921c9471d406380c62c426eac0631ba93cce0318f32801b018c00643d980c60f626f4c0631bd1362e0318d8a9b03018c6c04d5d80c63572685c0631a15005603180148027018c009401780c6005a378c0630de1178603185e08de7018c3794bc180c62f02589c06316252c160318b048097018c025404d80c6013259ac063166901d6031807489df018c2774afb80c62bea581c063160543468678ab90ee22ada867c7770ee62b2a866c2d914ba432e3bd8ab6a193018c1d083a304d6051403a4161861e0c4c32a816109ca201a863c1e1168e0a341874c8b86e2322a862c2f306b22b7a7e6c6391f99430e1b88dbe818f0d5c06350c18fb22eda71cc063002e38e285fc7e70fd20bd46de50bd8f8e403c19f50bb87ea2b2285cc76b065939a61a78e6889e718bc31984f30a7d39a6734878087a3018c1e850b780c62bec35745bf80c60f5c1ea839b00ea2c1426385be9c77018c00b8e3aa16b147c2e18b650b7205bc5aa50b388160e8416487ce9abf06946af48fb868a082c31b81df0caa23cc47d8afd10b6221419490b1845a107418750ab991e1eaa851c3f50f71422e35986ad059209d2470c063002a004c00b88e0a093146c22384d0901b007426582768263018c26380750bb204fc2de40c98fd21f9c064813110192fa6081833e96ab066c82447a5a1461e9428e851b2116428c3d29085126a2db426a8a6107ce25b452a84cd21551e963d29085126a2db426a8a6107ce1ed438086ad21551e96842893516da135453083e721621e9452a896d0f6e34ac52947a596aa1e94842893516da135453083e717d216e2858cb550f4a1adc3bb8a572146421449a8b6d126e23d426a8a6107ce14842dc8a5512da294c23f8a510c6e2c2a5aad085126a2db426a8a6107ce42ac52f9085126e2e2426a8a6121621adc3c885c5126a2db41f387b70bca428c8598b5514a942ce52f9085126e2e2485886b71f9542c626a8a61210a24d45b683e70f6e) (q (ReplayFast.packedGroup 6 0x251c46e8b6d240619448ce524d803610542fe85c2a39723d45c48791241d10560b7819d029d037e32f924d082a037c1f091cb1f8616e492986ad0f86149400b8465012249542fc9244a4ab1a1439b5253859e2b74047524d8cbe4932924c0132491493620a80df2499494673f895aa49f2a1c5308b298f020bcc59451d9956e2b348ec8acaa49b0f848e5924b1ff635fc2dc4ffb87c23fea925c2cf0d59105632f8414a4930244495858b0bf2446a923cc8f1e69491649585871261487e591921f0b71490e009851d1f8544fe5418abf15962b1489f8a5ca4832a5c2c58aa4a47f2b0453987a3149148f617991469ef73dec51c523b8bf648e62c3911aa3c32a0c56691e1148d47b62be91ed0af548de5418a5d05e60e5291aca85159e369452f523394f236945295231953e463c2bb522f952e1614552522d959a2afc5498aa11e6a11c4915cc8f18c548a653f86bb1501489e56186bb159132061798c809b3b18fc6ce8f3496bb2d744bf5225946616545665223812e104a910c7150f75487e6778445012141468288a4ea433256c909c8dd191a19448d3520985e622545f851f78c16005c0098c1aa3db040c2408042a3d7030408451bd8e2a2b02792c9bf157a2a0455a92091f9930ee1e18f24882b0f8420a91bd23a61e0c20a83e1237a30ec06f844b23d616e48e987c10bca472c2fc85fb23ee47c28f5c41507c246f43ee91d3a3da1eb28decc3b082a0f848e580df07ce474c8f5921322f2486490d85e5089646f4232521d8026007a90cd1eb22f20f848e59219243717ec00b521987c2119434592178b8205343c3803f002148564968f291249484e06f8415187647ac1f091cb23fe1a14343846508d2005c03985b90a4a1e0c1758762a3d7474c1f091cb07ce112c8f585b90bca17ec89591f7802e004c48d88e71d22007a8f5c44b22f217942fd8017002638e4232868913520d8c71d51d387c2472c24a844b08122bdc7958017002640fc81184651236239c5b286c12236276c4798b4b0b0e38e4342868b003e38ec8e1c20b161930ee20a83e101be0f9c22582cf08160b1c16084050b8216e40a6839b028a17940478c3b0f5a1dc46d787dd0bf230e28c4c359068629c261dd1ff0896462422c8075054a07448e18c3b0d1647da61dc5e50bf230ea8e1c6850d12474a8c4c5e5238617e461d8775231147365618ac924062a9454b88f3169635da61dd1eb18721edc4ad88dd1876161c73351c38ec61e0c2fc91d52357161c8d1c591151126a68e692030f6e256c5d787812345105620a83e1239646ac8c289a89ff717044d4c017002626a42334415882a1dc41f085c1082a16e47fd85e505820b3c8ff83e70896470c2fc8daf187347c43db895b11ba30ec2c38ab7157e30e456251f1954a161c56651d182da2d528e1c7dd0ec53fee04987c10c471eb43bc8d0902da3fec233441587c217042dc8623082946f634591f0817f02fc8e1441587c217042dc85fd012648042f282c105960f9c22584150d1636bc8ed87b712b6256446e8b89241e46f416c4415882a0f842e09201093e47fc24a83e708961a3c8e8877ca42319447588b1d2362253c7f046238126480424f82c105960b3c8ff844b0ec61a2434283e70f8247542f28415233e1edc2fc862312b62ebc3c083410676030408491c30251483e55c8ac118722b1a906c9bf0f25482e5678d45240648265708fe0a3b3114456251d186d6092c0e891d10bf247628e8c57b23a1481e2c38aa2a40b1644547520397622b3a900c46508d2006c4d451ff893a13c423451ad89e21d8a1f1c07100e60f8a24ac495088611928c4cdaf235a1a1c8ff8ab9159e2b0456387b70d7246228ffc9bf1f921edc4ad895911ba2e24328879323fb0f0c52b4fc9957629845648fc9176146b68c989b30f6e47a44ad88dd235126ce55d8a6114ea292c6a289b2a30f07ac1524b0f937e2c3c55c40dfa30e00748d680df0cc615e48fd8015029606942dd8cef098e09cc23086af0cf61cda8fdc2cb23f309b40e745798816103400a40dfa35a461c00e83e70896119c1f0846500e201cc7b5849f0b72069400a8bcd04da102c20280df0d161a148fb87790af147de2f291f19b5e479c8f487b712b6237432889bf161f2b0435c8ac681bf069400a8405081609b45e685e51ed600641f38b0f0ef2037c0e781d10402091434485f9021604948f591f123e647d65508589145d47ce87b8780a3e336bc49b893511ea2db432a8dad0f7147be1cd87aca3d747ac56651ed87361702587cf6b0bca0f9c8ea8b0f0d1247ac3db895b11ba161c2fc8c3aa3d72aec5618ac914ea0d3c4f34b0f87ce3dac58791d2a33f2b3c8cf91e4a3d329045598a6b1e6a323c3d151e794962b3c5618ac914ea2ec410588f316962c328e8d1cf0d121f8431551cfa3aa36bc8e88655163a24f48f291cf063a28f28f2c31d149546b632f91aca3c70b3c16386aea3c3000c52e51df94962b34530835d14962b345808a74a35b007423383e100e246b28eec3b31a99476e5258acf15762a1c5618ac905be1c0c1d98cb0a3b336bc8ea91d123af179432a88f316da1edc8b251d5a3422b328e9cdaf0bca17e48e8865511e62c745b6893d0f6e292c18e8acca3a32a6c55d91cf8b0e46828e6c8f3163a2db449e87b70f022b328d6d1ad239706940ce85baa35b) (ReplayFast.packedGroup 6 0x87a765d2a71d96163c54452ff87de29da97ec15f08614bee3db871525254be66be903f06794bde35d8742a5eb0d645e252f39502369452d52f194fe369452c5233818200fa857d0af14b547868f08587246546e68dc8a8307662b2a704ce09150d4bb60d192eca5df490456652ed833616ea924d24912294bae6d28af5149901b6266806c96030be41a88b00a5d343bc92d52e7a1de073a034c4cd00d14b961ac8a60a5c723846bc912aa3a317e42de91d10b014afe04a92bf0c1e16f2970d1850bfe4afc2de5185899a461292dc6af201e496c39b52df8726062409d52dd809a0e0412552db87320e541598260a58b004c0a192c4a5b32d6c4bb4d89a59a0ecc6a68d88a5af11c449e8b25188d38c653c8a6707d238c296ac21d067d4b4e8da8ac084eb01bc0a1808f04e94b465418a47158a3bd453852cfa246078a966c3e914dd4b2e16f8a40a1170be45384cef85f222a21f1cc1907c602547318cef098e45da1f1d08b07c502f605e803ea11730641f0908b0b710f8e60c83e301be112c8bc85e50bfa17ec2fc8cef0b8230e63478daf230647c461c92cb07f629f453f8e9115014b2e5358a6d1d2229ba964c6ad05921aca963ca7d15ea29aa962d2bb00e93ca60098f28998b2aec31b8cc49e53408c00a8f2922554b0e13292c3011d422e60c846707c201c4039908aa587085c0e749eb8026408c00a88e713d6007a960c1eb039d4afe049873717dd4af65408cc114b54aee39792b984ca1aba95bc1490119460e8c191eb84360cdc19f837123d54abe535845114dd416e34484649ff70fd45314fb18e463ec21f1cc19255e0f8c82d87270e4a3fea82dd05b07c54ad61dc839896030fec58052b3a1de1aba958c2690d65422e2e08cb50032422a957c3e11cc54ab673184c717de4aae2ff85bc97df04fc0a48bef00e94aa60548f2aa2a30cfc19b9151007d4a766cb8bc4a4fb323c66b4b2b96562d8a05fc5b9017e170282dc3e10d592fbe6f8808c968b2d1482d462386720cdc01f821d207d0f8e1f18c1922f20f842e0819f0fba188a4d4d25923e902fe0cf80be87c749f494e84650d12112c8cf85e507c62adc55f8acb13c61c545f743e3889630642ff85fb233e33bc23385c100e601c42f28cb5017e00640fd83e30a1b14341a0831f1b2d14364d487812526143449a519fa33e2b32953ca250b16288a952cb550b8145968b28acca5470d3c8c48a4ca4072aec5618acf24062b8461352a1950a2b04539871515e94a7e5358a6d1b0e275a94ecc1922f14a6e1f78a7c88c73a0423184f70b714a661f78a84a52f1c5466b529595060fbc8ea529387de29fa948c1df14bd49f6232849d24f94a3e009814ea4fb17f43ec91e7983218aa57fca8515962924539835107d22bfa8c1cd7d207e0cfa5ffc3e10e9f17f42dc4227a3ae1e546138d0081bf197c06f41fd8e161c5455e40df97fe49f43a791830886111411380df09ee1714225846923fe1a1434581fd0e621dc494783e7080a479a947c017250b17ec29351e7a3ce2c3c6d7919d239623fc91f41fd803a102c94282ef0b8605bc1cf839b00ea0a943ba81fc9aff19e43428462844f197c1134bb995262b762c28aa0844f2ffc93e82270e9f111435991e315ba0e7c2e181a51afd089e06f85d717fe49f48c180df09ee11a48ff874f088611142e283e708962c3c11385d900ea4a3c6d7919d23962b1c56789591771391e55b8abf0c72391a947c5c307360e7c205927f002e149c380868f1b5e1df40fa82a505a64a36587928725172a6c2c38ab6a50f194458e88f5129e247c3a18ac7184e2af2113c227250b102c3088016a39f09ac359474f8e9e175c06f474f81be13dc2348bff24fa111422191ff250a1a241f3844b250e170c2ec814b073e0e6c03a8b090af61d3c0e891ce8e9f4404152912f0e9e4a262938016a50f2ffc93e8445088647fc94280df09ee11a422581a5044e478c56e8725002d089e0d285fb044e005a942c40b081a005c30887290a4d331655d8ac9198a2b3a941c67d0d12118a8c1c1a52305477e53a8a6105e2477a8fbc01523ed4a06306927f166a1f1293fc60d0af549f606f927b8cbe306293cd1e304d649de35786b3099a1cda93ad26d159549ce1cf85c2a4e3068481f526f94da1aec537526d957e291c5628a5d24d71aec934c7031f392ffe32f8bfea46748cc552524d87664932933ca8319822972932c3511601105600d84cf0829498e2ec8074a453498c9148790a4c73304930ca5b199a29625d6c71506ba2eb28ddd1bb14b5497e5608a95154635dc563525d859e1f1292dc1cf011d49662ca85871449495e5238ac5229a29726bfc525002d2ffe5ff80df24ae16c492581a5183200746bf8016a4ab2adc31b8e46a49b33046e5839295ff2a145398acb15fe29228ebcb8f14f939764458baf0f022a0c5238e5d14e144be167912ea3972c3c8e55183812a067467785c29c8f2adc5658c2115892ffe06f85d701be13dc2348c1923fe0f84225924d24ae069490d85e50b8a0f9c11386850d16476c6d79255158e2ffc90742278bca0f9c7238ab915822b3c56591830c721a2452490f11352089c8eb4e4785820b3c2f285c507ce17e430e8763161e1e4472391f0a4af037c1f08c190036105620a85c2a4ab2c3c1f3919d9b5e4672929caa30b0e2b2a8cec791129a))))) (q (q (q (ReplayFast.packedGroup 6 0x326e2318b1107c6037c3b88c9b243e436c7694c9b9e8a326a6bfc91b003e1aec340926911c533b633c86850faa239c48a87c70d8211c43808cec9937378c731919926d62cae6f18fc30bca246c90a8fc3124a1a045954c738d0e3f0c48d89251657238c90b9195125d118e58883e301be118c5958b230b7216f472d814b073a0a7c63987830f9131ce2758d7f099a4ba42758d7f099a023c7eb4b2b96221dc406f83e3255a2ffc23183ab08962cac64d801f125a197c47386370d9638dc3284b2b81be0f8c956865f23b62caa5ffd1991621118e58883e301be1dc4231905b0b71118e06f8b111e8a118c06f83e31a5e197c6398b2b9f864852231c0df07c634bc588867907c61a147408fc311ce1a1c471844b092a23c40ef8b6311e62db4048808f08c617947318d7f00e601c48d24b1197fe0f8c24a80df22ee2c4459590e709d617f46534b2b96222ffc8bb806d165617f49964b2b81be0f8c63991769623037c1f18bff22ee4ab42f2849516222cac94184eb1f86170449588f1073a4d9435887010e464d3a595cb1101be0f8c5ff9177255a197c24a8b2aa55b3dac2db93509657112c87385b7075209c43558b2b255a490a588d1770bca2ffc1f1849501be34bc588928300e201cc2758fc31cc624ac478808f01224d943c0893516da46969988d0b193a44aa588d17717fe0f8c24a80df16221c8c63986ac96231794588905b89d64322653d0e70b6e4d442f283a904d609c403a8177194e416c9214ca79256329c478517998e64cb2653c01f124a4d946534b119f86398c3568b11125623c44928701262d439e2e0839d0d65416e0d180c29937184c0a68f6724852cae49588f111ce238c6e781df16552ffe8bc865f20b64694873917917fe197c24a8c9b0fba1eb264dc5e508960eac8b2933314ba2afc5238c9b156d4cce6e7893711ea36bc94e93331c2619540ef871514854d8655d8ac318ba2b3a8d2c65f092a1df28cbc7b312b62ebc6ca8bc50682188a873d17917fe0f8c873865f1b5e125406f844b08c616e42de8ed3093a1a24256814b028a099c1d083ab07aa0a7c8cb862d036e4d8c9b78dcf234a37349b6820326c146966e7893711ea36bc99991a5252219529b7ca5d157e2b2c55b871516754db66d79197127a2c9462986730ad22a729b1d1e9232631749b151798cbe0f8c873849501be45e46f18e6326da0e846a089330bf647e29b6c3e301be125432f90e717fe45e46f185c10d1a398c1ce849f0e621a3c00c85fb0bf200548c1821722d20b4412491b713514dae1d0826d0bf600529b3c1fd0f652ffe32f8bfea64f2afc5658c5d156d439e1f1849501be487c2f28de31f8624ac478891b26ca4d9c1f185fd243d3b4e2dc85bd09d6051403a4c9784ce4d841d0820321ce0eac99392a326b61e048c8893d126a2c945b68c971da54d6e9518781126e24f449a8baf17122c945b6935b03fa1ed48da936987ea29b29adca17134627845308ac3159e4d6c8da5327957e2b149938acaa6cf37144925365807e01041a08349067a24ba8bbc5b909d645da9b1cabf156629645218a6d03be26425cacc6d0e0a2e529b0c267039d332635d8cc91a994d7e3e487c70c22360c39a4c9b83be0d5438a8f2f19354d7611a82d0a5234a44524535ba6b64d4c564535b8f620a1a9acd0bb14dd4d5e6198a64a6ab242434f5353878635327ecd26d1b2e1e0449e8941164a1ff48da8abd1fb2290a9a8c273075147a653583f523d14d3e5e28924892b49ec24a534d802a085c8fc44958eea12529a5c70318e14d265c4920c98bb31744f15333956e29046d69332a48b00548fc8d83057e1d8a3a7c015043a47e224ac65f07c61de48ff846523b63f0c2259301092a1a248cd874f248a36bc0e8928b233e19544798b1d16da24f42dc85e50f661c549a3cabf063a290a922c44b07c6476c3bc8fc30cbe4c0424a84650d1247fc3a7919b267a4c047e1928b233e16e42fd9245002a47e410e9341268b161c83653438ffe2012836ca3d153a41b45335341a3424cfe1fa8a708e9f3dac922449587c6476c99e865f0ef212548ff8fc30d1e1d3c90a8f6b03da1cc4942933aa67b052c2ff85baa67747e410b8f28a673161c54d53378e0644728fcd1f900294cd653883f524594cce1b18bc4a33717f48cd53318e46342a997cf6b01224cb635692c90e6d4c9e6a69325929a32345864ad595aa29c28edc65f07c10f8e1f1877123b54c7638580a89deb3bd4567531b9b4a295a952ca4b263629828edd32d07c6197c232868b0d0a119c03883e123fe306498e80df192a4a948ed932725414a9699292a506714cb63ba83e2a53f25344a388dd191a2db494f8af51ef54cae3858674a64f3bd49938da50766296c994ca35128a2932993ca39150e2a045278a7f0e16453264ad2c900da325277aca871592292c77a8a74a64b1e241ba8ee4a0a7414c527532394823bd453553218e5e005298fc2ef05494c7606f8f4507c54c6e365896a96ef18dc0ef8b7712cd3d163eb8f4487c7197c1f15071a0e22e3a98ccb8f17f6335a98bc35d17894c568889306a627161c53c4cff841633fa988c795261f0ecc986c3c3149d4c2e3ca87911a021aec5c78a80a61325345d793078f024c161b18e1ea6070d0409353018bf216e2950d23f191e4a82580ca7f14862c0453652a7812e) (q (ReplayFast.packedGroup 6 0x18cc3c49203067a4a840fe929f044d149e05f84f70cbe127c331846723fe0f8440c83e30b8a037c22585c30bb2052c03a91cf0e62149c00b82630e622c3c6d79203239607f447f891f0ce2080c16882d3250e1d0c55a449f8cbe02fc27b8467003611a424f91ff07c220641f185c50896170c2ec875b24fe1f345aa814f032618cc3ec925324aa4c4c5c7894d175e1e0498189a88f9b037c05f84f70cbe119c1f188190eb649fc2ec807507c2170c234849f0896052c8e787cd0d1e2c3c6d7807513521df41e881f506ee0e8414887cf04964a2c38082030ca223cc5a587aa8f9b31dc3ec87cd002d1d6e05f84f70cbe119c1f185d907c2170c00d846923fe20642e2844b0eb6053c2bd8095032618cc7e489cb26593f263f092030d123f2494a475b817e13dc32f85d900ea0f842e2844b239e36bc873875b23b22c3c8e592072406467449b81fd0f02107c946475b817e13dc32f84690d12439c1f0846707c6176403a91cf0b86052c00e91ff1032171406f844b233e41141e883a1052611943ad874b0c6606dc889836d066d444e9a0934523d141169299045264e44061e18a5ca08b373c49b88f5171246a482250e7817e13dc32f83e3103215ea659ccb323691196232821ea1cb0fbc70450db947a2a74533820b2369416e3ca92529f933f249294fd7959a4c645414fc9a62a4c4a769d26d1d323712748cacb1d03164454a4dc58f2a0f0c9304d61984a29623adc5c302961d6c6e28d61002d398e5508d971542331c5294e478b0e2afa6f1d1b50cea11c45474dc58a6a4a123adc75b05ca4a2263bc7290f961d5c29344959b8a1252588c043007e16021f1cb1101be3d141f14b1187c61dc432f8b11017e16c42f285c50896306463992c9240636bc9b391cb12b12c461f180bf09ee198e33c868508d113c653b8a3b19fe2992232c2c516210f8e05f85d707c5111647d8a7087c711142f280bf0b8a112c2fe85f909e20f8c72392030b0e2a7454f8e9115350f8e05f85c50bf217f492983e30bca116c5dc8465262641c491744f1817e13dc2ec80750c3618741f18c73088a171422582e50ec61c0427884650bfa17e42f2925324061ecc4ac8b89044d13c61f18c73017e187430d84f70bb201d41728763059211142fe85f90bca1714331845b054a119492984f1128e31da232c0bf09ee176403a85b301be3be2222c3e3017e16c49648c7287c749ec05fc3e3088a02fc3b884650b7135fe6388a48996b36bc9094c738bf617fc00b4681858a0cda232c3e3088a118c06f80bf1e8a17e423285e5089631cc3458681161e36bc917921926cd31ce7a285e50896197c3ba8c7326ce3f245674c73961e256c4ac88dd171230e455c8c73156930e661c89d714b131ce559935314ad30e64eb8de514852f8656b8a9c88cb02fc3b883e3017e119422285ff0d0a19e490085c095af16144cec58914451ef65468593145111961f185ff0bf6005c05f87df088a17040a2846501be19e4342846900e61dd41f283a08a1b1ecc38a8494817f0f8c22280bf0b711166872862c817f0f8c222801b01be116405f85c11cc6118c4ce87ad0cbe17f42258e630b821f742f285fb0bf230e2278cb6d08ba48ba24ec715240902fe2fe80be83f70fa453e40bf87c611142e08459003632d40b4865f017e1f84346849d0c6902fe1f18459088a118c32f85c1003632d40378e63133a02fc2f2801d08961ef434484f103f6143494a47bd87c6116422285c1003632d432f807108d113c69058a8688bb4bec3d9445987c611142e0814508ba197c73180df09e2184400b91410d1a1a3c22c807507aa0b8c3d687bd15ad13c61f1865f09e211645f0868c89e30f8c22285c1028a117473180df00ea0f542784be187c611142e0845d0cbe1de42318e6301be2f8422c86910bf6005c2f285f923d631cc99a8acc98e74a8c9028dc524812f861f1844508ba197c3bc84630bca112c234868922ca4ccc55f8ab7148e297438a81df0f662f845b1445d8bfa11725ffc3c319112c4615f82a48eb31edc24a8c6d26b1117622e83e3088a118c2e081451cc6179406f844b0cbe1a3422c8c7300ea0eac278c3a104c6486a22ec3e3088a118c73185c109e21d643a581450bca037c225845d07560e7432f93270efa0f4422c85fb0bf2005c90282d117fe080c62e918c88bb037c8b283a104ae11746d7844b16222b2c55f8ab713c61b0438a88f3166e1a7a588c3a11622116464dc5f923552ffe546858b15352c4603a8263002e182c91d4ad784c64d74152445d8cc611742fd8075002e098c88049db869e2b5a232c2bd08c913c61f184450b82398c231865f028a037c4ed84f108b201d41e883a104c60a4428b801689e3179406f844b0d2217ec00b82e708ca0e841d583d1264e4d8427887630e021ecc4ac8b890b22444a4edc65f0ef91e0e13183a08a2f145c2928762892b2fdc536446584c60b248d6807488c7398c03692c9002d0f8e1f191db0b710f8e588877107c6326c2318de31cc60eac588849501be276c5ff8611002a33b432f878326be0a7c232868b040133b63ea8cf697ff326c23183ab0bca112c5ff865f18e736bc9b081fd0f66256c4ac88dd171248349074b2b94c243c452c49db9bc63f0c225891b11e224b4595860d126233b400f8d7f241a1aec57089da9657378c2f28c731655) (ReplayFast.packedGroup 6 0x45f44f7449f8cfa1114330877b093e439a471c6112015127e03985fd0fb23e843e28cf707ce1024206874d0e5249146658017093d11163bb84448a6312b4351448f880e101400a42d187520b440a58014888b02fc222848f194e238c2988fb5124a05348428069265a131c56891e3034a44aa471c8e300d24cb426385b71f362b4656883d107453e6e8f181a52339329e7b582731fb2131c26686af03e601d439b814523c64d42471cfb5210a24aa298c77b091e11142988069265a16c42678ad123c606949218015003e1c2c471868324912b46034932d099e16c42638ca722f114c629884450f02123c05f8fb5210a198499784cd1fb223c4046808f007e01048b94531817e11142478f9b1f6a42149978531098e133413981f30d5e396c03a873723c62b42842c14d13962c8c2e1927923c6131c26680752332004a298c0bf1f6a024404787370a621aba7cdc93516da3f647cd8ac70e161ed41f389cb125a3ed626784490d5a148c9964f9b9fb23ed47cd4fd99ed609cc0e784cd0d5e0b3439b4fb5926e2e244e58b230f4a17146124f9b9f3613347da80909f374cb4267808d24b614c61359176891f11142988acd159e123c3bd8a60891f2b0c56487030c7e489c2478e9197124d4a247c8ff123e24dc33787410f02123c1ae8a970d06292a5fecbfd0f6914c63bd85309a1723044324c1588fa1122298c5310d0611140fe8d0b182a0f9c3da895b12b22ebc5c489091d222b145658abf0c7e1aec6668ed396561a72748c78106b24212685c5e526ce256c6468c9b15262b1455f8d77192f17e45504c158a62305464b8d0b03de439c591892b1b1716f42dc8145098601d2685c00d139605140a590e700ea16e426184bf269a24aa64bcc15157e18fc2228ac515961aec50785310d0607f41c3827903ee325c77c814d029624ac68583a10756353468a8cc9129a251c16b8c8d16da19c465193670f6a3b4c7794d0b84ae098c34f919d121a13244a78f530b7130563308c150a621a0c0068145029601d46c58e91039e085c6854e91828a01d40a5826d1a17342c00a4d8b828a01d40a589cb1b163e6c48a80911e32162c88d4d8b9f36023a68dcac119462b1a60ac5310d06111405f81f7192e3be40a6814b1a360eac1ce829b182a08fc0208e9103fa436c10d92f90992112424091aa982b07f439882d11fb2436c7e983371b1600fc1b884c9182a042286dd2a30f0224dc49a8b8916da1ed49ac8d4d26d1346e77c83a104c6052c0a68d1a9fb32a54811892d0b16132460a8aa29a3716448d589151a363c62595c5c5095a16e24e5c14d16463be48734531888a14c42f2936712b224245c489cb03fa2cac5628acb157e18fc6a686bb0756168a595d36712b62ebc64681fd178a36541a0833704064644595835d161a290a298c445139614c40a5800d9df200324e5c9cb24e914c633085309da7217c76c4531888a14c493a4d0b897e3d42298c69303fa02fc4e58ed3001a05340a280751a16007429891f90e9e465c101935a8a6314c425f90e709f9342e0fe89cb001a3f64685400d801a0e8a7ecc14d028a023c03a8f9b89863d4687385b89a17342c13b8be69da707f44e586930e6202fc7a8826307421f846e783ab053624f41688b250406436c7ec8f9b1da5444e23e857a9ea307f44e58ef9029a342c13381cf002a0e8410183ab0fc2373c49e8b251ea2436e6298ac09ea33f6476981a90b8a16e428a86309a17087c5778017207e38ec48d833f0c7e2e447954aef95de02424e5c3e71395111633e84450666411486d912b0bfe1dec19990452256052c8898f510b7a0e8c77c817b1a15444e1f3840723bd436e22290450666436c88985ff2339444e86d84450cf619f43bd85ff066641148898273002e004c924511396121abc35987010b6e238c0d283a891c7179400a801313de4c5c47150db888a19ec88990daa33306848cc50db9526436c56e519d802638e28ccc1790185444e222867b222646aa8cac015002e004c88d858b122945de8738e5aa22719ec86d4483890615ea6a5d1e31a95439e2ea9262a1b70ccc8228f1902961f342e15045a3c63f2639390309e33005c81f8f18888b111433d91ab17713a161e48e84893b12743d944458bf21112731c4c90121352626480169397365c6e78935175e2db46a444958fd62182222c4450cf619f44e5877b1cc60f9c24a4e63a45a365c6e78935175e2db46a4922e892b4bbc5dc8dcf127a2c9424a8e630406314c9024e63866e0cfc1c2811908b112566e7893516da365c5d78d49127a2c9424a87b10b0e436a6a4c7b51c263cd463bca0913a2264c1438ac09397111433d8819a6021f3672b857a8eb729245658a7322fa297a331c29f07c9127e478892f125645f447144458cf63a4433e867b0b8a1924222877b1cc6127c4a685870cbf3094866449f975e127c6e78471152511163bd867d0cf617542ec80750b8a15ec2358e57093e25344ad8d610cbe0f9c222465f8a4e11ac24f894d1a921e52293c5c3029a099c13180430902037a24fcc8d175e373c1f18acc888b3cd46128a6087c7318c55f40df802e052c2e140bf817e175c06f433d948e111455b40df81be127c7a28527017e13dc32f8469093e1a2c3318467003a006c8ff83e107c6171406f844b0b8617645aa814f012a024c0c9932d043e))) (q (ReplayFast.packedGroup 6 0xc142cd838915ce027404f8a130862335c36083ab0b4627d21c4c909171200e470788a9103a0e1c1c48c4125312076455885f10393b660348a4100621a442cd848b1db20d9c514910718a643fc99c5107964a24f48834ed9939a28144c787151b5e1e045e2893d126a2c945b68c6322c63a0c79a850f031e204c45c921f000e161c23c403180d236bc39d91f50f1a480450489d113262acc52c8a430057077c1ae8781126e23d432a844f1e72139449e8b2510b200c44a087fd126a2db45e48ed90e3e00ac1fc924880570d7440789130db6016c86382f7005549267ea86db1226245c407880b12fa0f042154ed983be0d743c0893711ea1954227893d164a2164018835d0f0224f45928e830cde19c449a8b6d126e2f143da850f031e3b646e38e0f1ef149160c9924382d206da920c5e52477175c3ee922d8a7a18aa90fc3db0be9486e17888a8a40301a46e7893d164a314c49a8b6d1e6a0adc38a929d18c6143c01c8859126e24245e488f51b2e36bc2cd921b17ba48044f68a351db21e8c74183ef1886217c4558e0f1152207640e8007096e1a7435186c51de5480615b818f0a1e00e478a920113d2203c04283f51886200c42880d300420852900cf15056e143c75283ef1e72077c900521b9b9e24f45928c6308d61c5494e85e50af64ce290cd0e70c55485e3c0893516da24f45928bc50cde1ed4909c50f031e17d2907c1df1f99482e520888f14d5480676c86550d86217c45584351de612dc59851ff92122e246138b2b167947d6034877ca3c3314c631820308d60cdc19f838502361292760c7031d81477e081847d0085476e2fc8d94a397314c55e51ad8a7601d276fc36306ca286a034c77700d13aee66b8a4e9c07380c2dc4e2f94de370451b4e03895a1a722cfc90d12b9111670191be80d301a456684450d062faa222c069088a167c3bd8a4b159e2a1c5648acd13c2268c50b8a6105e60d741dc887d0f0224dc06980cb17122f243c98cc10da2156c75d8e2e9d8325344a78c8d12463b7c6514eab8ba6174440140698ef601a48d6868315262b2c2228a831d8229748e58eab15b9472e1dc82f3141e27644cd834106e228bc1f78e6d9cda0a1a755cec100d22974755844515062b2c2cf865d239625645c48ff524ce1adc2e28fb5192a01b426392bf233a478c4dd8622a39701a42cf8ac50e16111466b8a829d5701a42cf84450b3646b4341877b15262afc562870b1506283c4ec913f129a251c6468b6d07c635dc9b387b51d5611bc1ff85f4a3771924866511d87664472760c0690b3e2b143858445150629c41fd8af512b625646468b89112e34d43bd8a8315962b14507899b227e29749338e8b0d2a3fd48df90d509ce1adc0ac82570d5e1acc40584cd10ca3b028d6c0690b3e11145418da50ef629728d2c0f5007d36562c38a9c80d31dec0344d938c8219ba5abc5870be92c067ef850f124232346314069888a167c32e8b01234a122c3418b5723c217e432d86611f6a01a25c8cf57224e087493b406980d215f25abd2f3168a364c6ca893d126a2c945b68afd16ae369470a92ea96af26f44fa8a3914c61c2c5c8820b1fca100c3d98641065a19d42ba850f16ad4696222919880d3040c082803f25d21334034904c960311142cf8b010d0646668d585f91d2315ec2be8e571c2316e42e185d916a92c0691a8b011c2236948f08e5d876a0e32708d2f125e628e4527835d0f023a4449b459f8b3e19ec5668beb8b222a5a2cfc77b088a167c36f867b0cfa2fac5658a9314ba2a0c17983b9148e0fbc8cb887f1cba2b741da8e109cbb291c53883451cb9465e44c895b07261ed449cc25712712fae222859f0dbe0ccc33d867d17d646aa74cce991529449e0e68f56a1ab0ee4179839297d743548c885f9076a2fac8cb87010d5a133c72b91270b060414959803ea32f435c1ae8367143946462c88a76a1ab365449a8b6d21aa17e466b87010f9a1ab286acb451b26365449a8afd127a2c9451c8a6304160cb407090d50e021ab472b857ea1ab03845e28b730ce9167e3bd859e9ef706b44024e998b162a8a5d6c59114c9197632e80be8b3f111433e867b0b3e2b345438acf1586292c53082f307720d7443e8781126e2e24494855b1981167e5d68e990b3e2afc52e8a8307de0ee49168f350bf225642de8897025648da2cfcb010b3e293c7098a51146a43543c083670b1628741da8a528b3f2c047bd878106ba0d7c51d8a1b0b16167a7bdc59b126e24d45c48bc9112e2db47bd8cc123224a5c521519187720fbc1ae8f350f6a1edc5cf8d51141227444084f7b927a2c9453b8a3914fe0d7438a8c63178a2fcc23585e50af629e2580cd95127a24d45928b6d1ef64a5c5804e998b8a3a645668a87159e292c5308cc106ba32a274cce99175b2b2c5428ac11492297c1f78bac9d33171474c8abf24ce2a0c4a383ef23813a662e28e992621111632d8444a2fb170435483a6a2f31edc3d9870b26b12dbe5b7917383fa1ed286dc2970741329e4ad8959191a2e2492f8aed95e246ea308d33f1599127e33d867d088a127c330877b21b60f9c2058409081a08846658ad1194e184457650db8bfa3e82842c14507c9398e8d591f49997490c5914ca795ee005c7958e391c7640fc48d8915008618fc5b2906b25ae24c257bce6315ed2b467958e391c76) (q (ReplayFast.packedGroup 6 0x2a842f9854115ce249c455830105fe12ec3f383db089e20d2456c3d1115a2c8c7ed85b9125613341399045074e052c71c48ada1ce09ac5848fcf074e24ac2da8f6a83b7133c60a4115813a027c21740318a720e22015c11500d200c4348802b115a1b842eb87dd0a7a48ec3d685ff0bf6076c39390d318e600544734e3b802638ea711c5030cdd374e37084c70a72176c27e4955a192356c8ba48ad8dc2175c3ee853d0ef248ec3d685ff0bf6373c49e8935164a2db40ed87010e4e434c80787b90f5631cc00a8e3b07ce082c8a8892e83b71d8c35782bd05360baa015c11500d200c4348802b1572290439d853d07122734502869506c6374c3c08bc514fa24dc49a89410e3e1c845c48bc916da1ff403387b707ce0fe4573880f115a20ec86483ab07a21e4c3ca8a570ba21b640ed8955062e03440d7402b822a00ac52489e9136225cc746834f06ca388c51b4e8d8f022f1449b89350e3e1c845c48b6d1422441c3db422b8ba63a32015c363006201a4348853d0712045411585f900563dce2c389fc80571cec3c08637127a2c947bc893711ea2f7449a8b6d0d2a1edc90b8e4d005508ae034878112821ff40188691022a08ac31b8781127a2c947bc893711ea2f7429e83890d2a1cec90c8e4d00563dca90cc7810a7a0e2439d9217927a2c9490f86371ef224dc47a8bdd126a2db434a8be30f6e441c015d2170055441e5c48e5d1309045603486910bca48ec08a4e4785c205721c4c6e3017e441a18dd2010fd1045618d806900621a4408a8a490bca0e2470f8575069e28da1c4c9e9136225cc39d859b0f0224d45b6893d164a1ffc4a087fd126e39745c4806714220e2440587e9173e21c457382e1030b06142174a118dae28422bac53d178604148ae85750dca1d4490c4cdd94e6373451845758af615f423f847d02064acc5884115863a01a4348853d063618dc2f28031126e250447a87fd190a391c18291070aea045490b836319b9487e10487210f55485e1f3929922df0f448644cdd8c6e1794903893f19ba29ca7b9c9410ffa24dc47a921e96af139c328493f876a20ae2ca8a30822b14f488381148aeb0d8c115c09f013a3dcc2174115926e397449a8b6d127a2c943ff86371ef2166c1c487b5173e1c042c38b5712fa0d8c2f2818d02fa24dc31b893d164a3de44a087fd127e20ac49a8afd0b3615d447a8e4d0c6e3de45ee8b890916019c217842b0fd2200c1d988b7242e375c454881b016202ac00384790ce608941158653022a1adc8b78a79144a49248738075036a1162924c26b1be22c24498516f8af611fc23e92b30085441e37184c70baa13f27b9c09f013a0f9c1f7843113ea0eac1d08d2f074609ac0a690e71fb62312045c9410ffa24dc5c483c701161e5272ecb8911ea1b547b9903a9c8f18dc49e8b251ef224dc47a8bdd10b21a5439d8e471cba00ae0158a5e9cbb18dc49e8b251cba3de601d80390ce5397649a8b6d0b360e245cf8637127a2c943ff8afd0916161c7bc8a531b2e15d472e4f798c6e24dc47a92011c9a2f7449e8b251712077c03286550fd2200c403844f116e485c6eb8f790fd5397649b88f517ba2ebc1438e5d14990e2631b893516da24f459287ff0f62063c3d5866f00720e22723c9ed06ba3a9218dc5e500d200c43488a4124760c6a198cb051cb50c6e2f28331126a2db455c831b0ef90cc63c085870b2a0d4454d8a291b9a29aa18dc93d126a25045928afd0ffa391c7f1859b06620c6c88350ef87ee1ed218dc5e509fe2e7c7b685130a1e0f9c54d86750406082c535857b17d22f0c19b847d0086041418d92e686631dac2f2817d12fa063c2f9818d0f6a2a6c3808669066229ac1b1842b0af60ecc5e1847f08fa29f4081803f21de45ba883c9cd140a2d5a723c3630b3628144e68e470b0e441a8edc4c709f9441e2f28a9b19ba29ac1da8eae9c8f24f459287b1031e19c433782090713143c5ab406587960192018c06900620e247239106990b112c64280bea20f290c5598daf0ef2441c49a8b6d24922b02883c78123b6441a924c7b70f661c845f1899313a2282449b88f517123934900898580ce2612723c38900d22acc0188daf0ef2391a90fcfd51275391e90f8937126a2db4723521f8bca290c88387809c8f2b047238a4299bb24d457e893d164a082c3398cdd065d391e2f28e47220f0d441b38a6d1456161c6e68a9c9c8f23d4900893d164a1ffc49a8afd1c9a2e244c989d11412166c0338e470fd22e7c57385750be6441c54e52178012081c23c8672a403115436a8650a20f29b41da8fcd8b2a28aa2bac20b0ce60cbc2ba818d0be9391e4e88a090f62391c90b4ed98a163d721c4c03100d2166c38a8ed9071225cc4f491070f66256c6468c631b6e1de45244db78f6625644848b8912b6237483e8fcd13c6310459e84e3051205942848db71eb9441e3bc91068b471c543c09167126e24f449a8b2516da318c79a8c330a1e0fdc0c780851026214445c82150b46071445451078bca1c5452491ff11fe318c23585690af628f2707c937127a24d447a8b89164a2db47e689e3184e310463187ff1e6a0a24271816518b10e266d783630ef21e0449a8b6d127a2c94631893712821ff438a916707122f122d1c50f0ade10f423c43899e6a063c28788f517ba081c10582090e2a310c1f389090072) (ReplayFast.packedGroup 6 0x14ec3154295806201a42368295156e18dc18d85b115061d344ad877914ba0bcc4338541192d1d3656e85b18dc202fc2d88967098e476c7e187570e9a474c89a49678dc2438486483331f350c6e0158689052a00c4549858506362a8214ac02b103a0a522d8cb050b62473a40ec68919351fde87087ac852b00c414a802a88db00c437080690bca11b455b86370fee2a842eb87dd0ef215047ed87ad14ba0eac86e8a8305e60fbc43391968fef11b401885e50dc200ac34485d71fb616f42dc84c71cae1fdc3a58bef23c224ac06085828fef16f47ed86e10f5a05b42c190dd16a9127647a88a91e921952236c03108da00aa241c3ad06b210a2236c5e50d12120c24e438994f20bcc52942958dc21a242eb87dd07121eb4199846d0b7a05b403a829509de1d34393863103264a3a24ececb0bae1f741c484590c5606d40d9874d0a6a01d48ca8265216d120e2f2831a88db1b845cb833107aa0ba413589668637175c8c28fdb090500c6034859b063600c42368ab7103a2b2a236c02b0d120c6c01880690b3611b474c849d1b5a1fdc8d3449d8aa6162c24e49e382be0ab224eca9d130e27f424e4553930627e4547849d8e2a1ecc6db922a88db374c740849d12b248142fc871523fd00c634a831b00d200ac344859b13c6266c4ec8a0f156e2a4c5658637120600c452e846d12b2154c3db4add9af22a0a2a9ca930b2616145178aa1076a1842236c4530c6e23d45c48b492402389403281d91006201c45f8dd7097622a417b87eb08da20da018cacb0c6e00c454186891526164c2c28a2f15420ed453889d305f22564454855320e100c6018868915ba2a4a585c377145d2b762c28aa10bf245da4f1c0690efa278c8a843898a760e224f1c02b00621a248d585f91c1d0c6e034802b0d12166c5858a9306362afc38a8ab715961b0450789d908a6421c8d089e320be143c0c788f30bea2d2c15b8c5286372c2c18d802b0d1217945498e9115b900c63728030a2df3cfc10a4b0b80d200ac3448dd300d245bc015868924262c2c7405213a35644cc1da9212961736bc5854e0f8d1246ac8738818961724dc47a92050d82196458589f91c1d484e8358baca3eb0adc90951e1866647568ea8014a23f007488f51d58e4e4aca8ccc5d11db945f60a785bca2eb07ac13482a4a2df0c6c8a8c02b0d12466282dc4cf12953a3658880f70af90c6e2f2831b0dca45da6e9c591151931ce2638f6a982b05e403a4b97899e0ccc82280de960f05142e1431b8bca01a4015831b0ef9259e1528fcf03d6164448a431ba2ee00c61e782e904d607d4152402b80d200ac55b8a4700621adc18d86e1157e1c544b387b312b623743fd895492cf0c6c01886f7160a2c4c370802b00d217944b3833d828a16f218dc02b00d22adc2cd8acb063600ac19e8acb00d200c435b8ab70d222f04583907315052c1e0a98a4715962a0c507899b1c723f8460a89470ba22db43f48e8c867b00ac5658069156e166c18d802b00621b945e086e300d22adc523833d028a439c8bb85f9172e29740ef8acb1c7244041aa8b06972f0f448be433d8bca45da018c02b00d200c419e8b9712cf2a0c5238ab7157e1c5466b895b10fe259c4aa4b9780560cf455f8715006202fc52380690d222e5c87887b30416256c5388c8d0a7a1de491d85ff0bf631cc8f04b978bca01a4018923b0d210cf601580690d2200c49208a47156e0cf45418b9712ab1de452e433d80d21a440158031017e374c3bc8a5d20b60cf44aa81a5080a0ccc8ce505b805600c40348691017e374c3bc8a5d067a416c4aa433d948e0d5455b81df14e2184419e820b05e23b444448bc90ac60c4a86ec33107aa09ac7e7892b1a5e37c482d83a702963d62018c02b00d22adc2cd8acb00620c6e18d881d957e1c54507899b1b6e1ecc64783e28637291c0348ab715962afc360871521222a0c7828069156e2b2c2f2859b070e0c6c8a88aa086372adc55f871501522b2c71c8637141e27644cd85f10be6150440e83f715ce217c18d825f1d06071c49488fe86371b0434f90dd12160f1c46e831a903b2afc38a8ab70c6e283c4ec91d51e6a11544ad8959191a219c4848c5322c63a0c40e8ae6a2a32afc38a91ff0af623fc23583e2a26b357489a892aa0b7101c202919d099a1c9493986b0806300c48fa4b07959618dc50789d913362a842a0905b0c6e2c1c4ad8be322a12c1e43f8f2f1db6219c18b844f05ee2c1a82dc5d124022b8482d5151929a0a1c4c2c3f71309441e38f84770cdd00c60158069156e00c434850d38f5622b6101833680631a545658637148e283c4ec899b0b3638e401888ad150641cc6bc90710daa256c4ac85d311163234030880719fe231c53891071542434c25d85090e3e19ba883c5f90ae9434e31b854111520c0417f87eb089e11d441a4dc3880e31ce202919c915b14f41c4916f115a17ec7cd403180622b2c2f28e390d2a283c4ec899b115a2a0c1f783b3182a174c2e887e91d1a256c4ac888b191a33fc90f8a7118e615d46e14e8d87660fbc2f28695141e27644cd8b9f0f6a1c846398ae7111217cc67f8aa10aea29c271cce4d15c22842639c8f5112e393440587e910ca2b9c0c5838f872e0e3c1ca4c1595060ecc2f286950c6e283c4ec899b0b361e5498c894d128e144c39088dd1116480467f8a710aea)))) (q (q (ReplayFast.packedGroup 6 0x1a434680bf0f5a3b2c7da918525c246746a58a8305e63d2446e8c8d10ce2f5c11a854108d618842bd8aa0817b02f408b87a700d200ac3468c95017a3e6c3478049198a045c05f8ecb21c21c2c56d83dd036a05dc094812306820dc40708781126a2db457e8cd7149e090c5314adb95b61c2c31b829b053e24dc49e893511ea248c5928b6d15fa2f747388bd117ae080c235824b23a20dc466b8a4f14f2298c883847507ea2c9c7124c95817a3e6c662811700d200ac3468a5b0c6e0d643c08937126a2ebc47a8b6d190a32543d08afb160606d4540862f0bca35e264acecb21c22d4e7a48a8084870fd47124161828a359485340bd9f36331408b806900561a34347824302c202f435b82e380d200ac346868f009233141718adb8f021cdc1da92a28e6f32fc84c42e38e1624dc49e88f512462c94137c7410a5208d631b870b190a2d4a0b5c1271f7a40fc20290c8817b05ac0da8071009202fc7da918525c208d405e834106e21e0449a8b6d0e16099666b8c0514c502f60938129207e035c05e826f24b508d6038846f219240fc56d841a82d72bec05f8fb5230a3254263807525c20b8c152825704d609944f788e106b23d4a0b0c06900561a3c08b8cc51f36090c346804903a224cc11a824502c201c403781ff003a119c0b586b70e6d2ca61ac83ad16511cde31b870b168e23cc47a8b4b123e19bc690874082d706d4094816b00de1abc35990930a3e1cdc09885f92252397c7de416183a22bec5848c9500da42dc26387010e6e01d46a591e304f207ac19b808f25462d140558781126e24f449a88f51792248c5928b6d25b239c466b89bd149e298c31b8b4702c219542278d350fd5090e2cd8a0b13aa296c1ac8781126e24d45d788f51792225c5b682431f6e054c7e08a8107de0eb466b8d79173e20427e0c06f1cb617e47614fb795f632547a484c7150201d413582e30549090e52d81d11266090c6168b4715021adc7e78b09003e429c8ba8c7300e93e6e2eb811685c71bbc05382e3216e1acc28f87369ea70eb417990e89e930fbc1d682f3232d3cf625f84c30911036e1bb80db036a359a765c53723b533163bc8116998716545194117805601a48ec811719861e04835836514ea28cc1da8adc998700ac08b8ac900d22aec56786cb0c6e24dc47a8cc5173a3b2c182811719862b3c0348abb00562b2449b88f5173a18dc36589a3142e1a3c1118e0b240206fe5c4879300ce22a41e28807037e21140f14cc3998624da765ca6117121e4c3c883091e792dd65ba862c998701a4015868d0bf2045c55d8acf15922e2436587e11ea6330a74dca9b0b1e28a274cc9bb19064852727c5290e810ade3da88a9056e07147db4e25869230da707c5951459377613981ce822f00ac03491d9022e17e47079338822f045c01587e100d247643468ddd1572295c88289370b0e2e2454d8c250b8a330a6eec117005601a48ec8e0f00d200ac3468ddd0fc2330a6eed1d90b8a3774707c5870ae937768ec8ddd0f02165495183b51bfb0d6450e4ddd8ace18dc2cd8937127a24d45c48b2516da3de46ee8ac714261c2c5eb8bd10f6a47d43d94ddd88a2410a08bc02b0fc201a48ec868d022e377455a8ab914fa1c2c98c85870b8a330c54d4ddd822e00ac3f0806923b21a3434785870aea259c69f8cc30afa15ec2ec90e716aa125c23e81f50b8618cc2698195036e40fc07b92c29b6f2b1c74d8a84998718ac5bac4970af5045e01587e100d24764346868f022e161c54d8b750af634fc24b847d0afa18ac31981950bb206dc99d8e8c822f00ac3f0806923b21a3408b868e99373d644d041178b0e045c2ba87810682259c1e88b75063e15ec69f857d092e11f405e8633032a4cea5bac1f503da439c6c58b232429259e2ea85370c55045e49e8b250b0e16542ba857b0afa11ac24b8bd70c5618cc51685d521ce0ddc08b83d122a915d654f8451154500ae01591650ae91d5e6eb91570fc915d62ba802b159a48ec5f54575805601a455d8967129a1d5c5ba8574992f080c8b34b75959e0eac6208ac316ea325c1519176992f2b3c1d58c4115863f6c59189251eaa47825baccc3159d1d5e3ab857580d200ac5678967129a2a1c7f08d45159a15d45f54b05800a0bfc0de839307320fb409d45758d12292c8f2893515fa33fc53a857515bb161c55247a388ea20da3abc0690056259c4a6875715ba01a401587a3157618dc5828acf1a8a2aec5668689152e3f049094b058abe467a56ecb231fb624941398d2f074e06740a28bc123c11d5e56785c50f462e3c3ab8a8692cf00ac5668baf23ca1a245f547a38f462b3240ec26b074d1d5e2ec90e717821d5c13587250e4e44ac0a583a68f472b3c55d8d4524061e44229894d152e2ebc34491e48eaf09ac5cb8df11f9e24923a6c65516ea328224ec2f10c6e077c1a287a3006223fa237d0a7028a11b616383a287c70bcc493431b895a16ea14ac889065100c647a8bc91bba22a2015c29508da2afc38a802b0d122a4c0348daf00621794698895b191a2f2c64b403180d200ac3448031052a11b42eb8ab71b5e0c6c5418a9308a62afc50789d913361f743bc8a5d05e64a5c4ad895911ba323444b849d13ae0f8c35b846f1c9e37f22d8c85d1de511b6015881d063600ac3448e9123550c6e01885d70fba0cf458987ad21c2) (q (ReplayFast.packedGroup 6 0xac2fe81170eee31cc54181170cf62a4c33e8a4700562b2c1ee860d154211c44718c4714e20be43a48b5307d218fc4448abf0e462632623cc471f4210448ce4c47881e3e823a4ccff111a311a24fc49f0e921f12668c751093d331620689cb011932560c98169251d31ce015811707ba183433d91aa95ff1dec52f4adb8b663be208bc02b0bfa00ac7d0811700562b6c205840d233a0f744714adb80562b6c2fe802b0fa22bfc632c7d109f92c0e5e0833295b7045c5658a83156e18dc01585fd0fb22b6c55085411f420ecc1f38b0314e20be44338899129a4462626c72b0f8d2d4e67f8a709607104420788e3233926361d98b89112e3f841c986b71ca52206207919c8adf0d744c6411780560f743069339022e00ac1ee88810ef218342b7869116a617149039309184d15be01583dd0c1a15ba0dfc4e30ab206fa08bc02b07ba183408b8d94910300ac2fe888095a3005400b88e6910322041ee8b030d1200ac7d083e70816102420688e300262b42306c60d18990c9e3398327124d220608b802b07ba22042fe8aff8bae2bfa626c35f0afa238c7d0872b24e130c65448a510a820f8a5bac095012e1ca420987ca95ff238c3e28fa10e921cac3d687791a1216e48568d4909a522061ee8117005617f456d8b030d122d4c2e28b7515fe238c4404b75a612089a5a9c53d23352c0e01583dd23562b6e5db87a12501259e39588b5881e1f1a440c7c51f421cac3dcc41120451e8630690a08ddb290467f8a6a8bb7102c6ae808e8adf1a248d544fd8e461f12231c4cf08c50f763ec802a86bf18343e242b781ee00fa121c60d1d19045e0158723110101b6888906a80d32c94491870f0f560aac3a140578196209a015c06900ae2aec0158ac9159a045c346868f044601b456187030d7218dc4f08a1709161de453092e5197e31ac4f3916716ce24f449a81d908aa113c4918b2515fa1d0c65182d70a0614bc464884b116a203c10a8f8f08f101b602b8069157618dc0158acd13c2285c08b868d00da1adc57d8153198a298465f893711ea10f417b8d8480db1de453092e5048628cc03680d1150e0eb4927424395921de45308cbf12821ff449a8afd126e2f2447a92e5157627844d18a17021a090c54382f3075a37b4863924f019610f436687e9107a161c55283b514ea30bc82b816b830206ba02bc06900561a3c346811700ae2adc55a816b1b5e2acc38589cd140a088c2cd877914ae32fc1ac8937127a24d45e28b2516da318c5868f351866143c0c783f7056e15bc2fa416b8ef2295c0b58a2906be1e0449a8b6d0bae2ad43858cd714fa01b43778d2d1cb501b62eb80bf1d960f7487084fd1f6a01b4244416b956a1de452b85d70e16012465f893516da335c53e82430dda2bec3778b03036a396c2f285f90bf617fc851816b06e229aa121c5d7017e3b2c87084fd21923ed403692e11a96106c1da8488817b319479a405780ae00ac08b80bd158a331452e82430bb50cc606383308bb728bc068870b06ae176c54182f3075a494466b45db8bae2afc38589a90bf20cf435c93010bf212b42de8f9f029624240db891f1c9e18b221ec6370879058657d85dd02c110f65a388270ca10cc661888268487015c0158ac5198a02f408b80690d1e088c21e86ef13521a5452e85f906622a0c1d682b080af00ac034868d198a02f4347848b04861e840fe838d0d6e088c7078cbf0c6e24dc49e89350bb623d44918b2515fa014402b805d168e40ec3a187411ef22f5c5e881d90556140c29784351192212c45a87e5101e085423c82f7069e0fcc6684161960605823d0c02b00d21a3408b8cc5017a090c35b8afb02a60e342458e0f197e176e3858937127a23d44918b2517ba2d1c81d8e710e822f5c0f084dd0a063882121c0bd198a00ac21e8f9b071a32fc70781fd04863f3221ec0bd087a26a22d1cb5314b513f67da92e100da1eb48648d4b24f200546658331007a1884252443d80d200ac3468f9b017a0f7605f81db1d9617e497085bd24862dd2171c26b1f9d09be4ad87b8848724dc49a890916da3e7c63684ad189908d60a68090817b00ac11a8ac5017a2afc35c81fd00d21a343478049198a045c2eb826f19ae34c479a8a830bca0f9c30883b506e2090c1d090e10a6e259c3d080bf09fa3cf4252424384ae029c4998b3f0496242c1018c8d18a508d6034802b0d1a0f7434782230916331405e8daf048607f4024811705c61ae452c8cbf126e24f449a88f5164a2db411a8cd70a6e438453f43dd87ba1adc034802b0d1a1a3c111848b198a02f46d782e304850f7608b85d70f5a00ac034868f04461a342458cc5017a36bc12181170bae012417186b914b232fc49b893d11ea2c945eb823508d618a431085bd0af6351c094812306e245a2121c1fd1416275452d8abd06b2168c97a40bd998a045c034802b0d1e088c3468695017a2b1412183ab05622c0c1ee42b18e1618dc52e89d913362a0c1f782f319ae256c4ac887f191a219c44b8bd117ae10f491b83930172070c15887ef10a2219410a827d19410f7605f90e10bb6131c63991db1f86125c224892a848702f40158ac50e1601a4346868f0092045c2eb82430d6e2bec37783dd1506335c137c95b12ba2374646892304dd0f760a28e5b0bf617fc8ce8271074d090e08b85d70c6e331452e802b158a) (ReplayFast.packedGroup 6 0x1a863d08d288d2727bc61688e08cc302fc01587d30bae18bc7a5872d0e5e32542de41eb827e052403a81eb0119138e214842b055205fc5a744d589c62d5a0b4c63714ad03ce1d68a5a817f045c07984d50d26122c05f8ac7133e27745098a8514922b04381863f06c60b7c3c0893d1282248c59287fd1b721d0c651916309c21afc281852f1192232c40787e907da057205fc0bf022e135434980f300561dec33086a10e0245646e78937127a2e2444b892324523f842e285b90b7a147c09590210e6a403c5f8833f162a2d540b4862d0a52331c35d91b314b60bcc4944cc7957a36e45214c6786da04225f8cfe107662d149378d8907292c562be83b524fe040c1c2847d1cbe010a350c7cf07ce0ecc6e7893717121a8452c8d4d14b519865408a3914fe49ac52744d5817e1a0c26a8e808cbb328c32dc46b24fd1356015811701e602fc341865b0cc21dec26a8b150cba0f7c8c08bf115aa4a8c3c0893707d21a825f8d15917e2147c810873523060b2416185bd054a439a5f8d04d0b72170c06085c502563f4c91483e72412251a58ac49b0e6a0b2416183df054a439c2dc8e5724fd197632e8a4e89ab1f3c1f384d50cba1a84572c937197d1a861798b89112e48a488b8bf08cbb2a0453b8a7f0d763b049a942458a46147c224809083b707bc0e740f3817e197408b802b01e61a4c0d3865b0cc21dec122872f03b61cbc91c868d05de365c6e783df054a24d4355912715fa16e466385c3082a066c19f85871c61069e39684cd01fe3d42079c0bf0d063a0401582450e5e02fc32d89eb0ef61a0c32e8ae50d1a2c542438957198e1aac07985bd02921a82079c245005602fc32d86830ef627ac3978ae50d1a197458a848712ae331c35586610b8a319c3e4862707be16d415281a704764b0404680f31351331e2e192b1256d319e26a84112546331a3fac7f5126d2c5693f8e570b86066c5e14ae59e324652122c02b017e196c4f5877b0f9e1ab435791e309aa131c2678257162a2a14811824505e62fbc34681a1205a4a8c6f8887d15ca023258ac02b0f9e0f9c58a914f0f422fbc5a285bd0b8a49349894b1591c243546fc8cbe93d71cb46b8468da1ce04c42dc449b8a4642d2110c0c118ce170c27685bc83b7076c2be903f03360404082803f0b86088435581ce892311fc93f4269a5664b1404741bf8c7e33e207fc4cd129502fe01580ff017e1f1424d9206817f00ac08b868d01fe1a3c134849b017e06fc3c08ec313520d0402484910f920b3c58a841289231c0425087c9129a253c167913b2392104446e892300262e5c4f584910e8106fe24d8223126e2e2425081be8f733b4c3c844a18f920b3c89d84111a5902fe39685190a461be405f860c8937089c3e444978f920b3c3dc426981fe1f140154243899a2682113c2cf0f4215f459a90b5207d03fe07f8227240e16548358cdc844f03fc55c863700562a141138243240d09168a7840f2045090e49a8afd127a2c9493f857d08d6038433787010f9e0f9c3d09023081e29cc17c8cea81ff089c08b80ff0df22c3c05f802b022e1a3c34682430f020d046d782450f9e1c0439a82c301260b34134927f0c1a1cdc4d484a10c5244547de426988d6126c337824b11fe074447a8b891e4a2e7490683b314f909163c083410056045c1228ec3262636544d487031fc201246c2894f0c4e243470142458f020d0401587a124fe15f41228bcd0936125c160840f1a02092c95181f521cd090e6d789371712127c595930a81ff00ac11381170d1a1a3c121872f0f7e03fc3c08341048a26a41348c85a0d62f762c38a6684d34be407c8fd2848b15f481f810501f647ca07fc72f0e02088c49b893d11ea2e245928bdd037e4ce439787010c6e1eac642866f040611ac4ab8d2d066e3f4c07f8245007e073c355826921ce4bb25eec93d164a24dc5c491af03b615f493f8d2d020a11ac5ea898c837f26340df8936931b263c5028ab514fa39a453541bf971223d431b8bdd037d090e0158227022e1a3c111868d0f9e090c4c6878113520d040248d850c4e18a47ed85b909120f843064d85962a049c7de840f207d2c560cb81a1024d26363e78937171226344c78a05156a29f48eb8e690b8a29ac7ed914f081e34b24c6cb8911ea18dc5ee8cd10b8a3f6c58a8d2d081e06fe0df898d1acb1b2c7f041bf971233445408af3037d2c565c48cd10b8a2c520dfc63711ea2a044fa904b173a06fc81d4d2d91c22e5c7f04243822e1a34347802b235e076c3d0857d24fe2f3481f849b092e0b042078d010b8a34b43c091f306824a8c12181ed049534b649b8b8919a134062de862d16aa06d40834cd18f221e541d9904a98e7066c2be4c47a2a615f261fc4350cdd2e5e00980151e46239a4c6d1b319de29ba3a8c4c722e11d2e81f857c8d4302341ef81eb83d6073c11d917487bb06743e74227822e1a3469f853307ba1be405f868f240e089c2dc851b0c1b1a844d4449f971224243c98d010d3a1c0c7f08a80844f1714113894d191a3b0c6ca89a91946012461f43dd822e00ac39684cd07ba268427d85b887bb1334015872d0d590cce2c48aa2822f00ac2fe802b022e0f7463983330e96127c39186df0c191d2e08b8c7300560f74471833380561d443a5833319a218367af8b970d5e46741398cc486671d441998cd087bb))) (q (q (ReplayFast.packedGroup 6 0xd1c73a4ecb90ce0a1a746c2871d03222c82b4e6d86ae39b273fce7f050d393e2298c5c9c630be445488891fb938861a18b829c0b15046f8cd7919ab368c4ac4c89912e381261dc0bf0f1530c600e81fe97e329145408ab514b62e1c5f849c394ae1ae452c41a798e228d205fc0bf0ee2069a052c6b90149069e05f8773034d25ae51e914d1539250e4a18ed0892f1f1439684968cf340fc00991b6834f02fc6f881a7097f15f42bd84a18fae40620d3c4bf034e2d146f88679017e1284345896b150a2ae45248a7314be0d141058b871ded25ae05f868b12d6340455a496b817e1a2c3eb87c90f131f141f387011385128621c8679034e12fc5a28df1017e128455a8a8d153611c42a0903515663d143eb88cb0f8a1cbc20984f3832e13ca250cdf1017e12fc33c87890d9630c453c8a7708a6128482f478999aa12863809016834f37c405f84bf0cf21e247a287d707ce1f14644868b034e2a1455c8a4914be125c4b5872d161d069e38089c3156a29f45208a57223a36cc4df88a3034e2e2425049c393861b2c70b8a391876293a70bce170a820ecc36586371fc234544a688dd191a219c5ce867105e6089451a49c38c6e2a048d98a4514b60bcc4e14c89887210442078c89156a29f45468a57153611c41798541206a2acc396913b2392387600988e699131c0466a86cb1862322266ac63715022a7c8d98a9114b633541798e1c8f1302fc748857d020604142bd847f08fa406481f8b110f12103c72f4e1794a60bcc8094c318d9618dc7f0894d128e23746148c309bf337e42288cf9210e2a5a6fccac9152207f48434df1817e37e434586791d2210e48e3895505b20bcc6f88dee9c0715d42288a91231e421a6fcc4bf0cf2369a6f8c63708a21b2c54b8e0b08a63ac26d3cdf1246a471c6d392a5157537c69798ac89bdf2a7c2c28a909923324455d4da788a24c6a6c4cac70e162b3a6b8cab50e162aea696d04114ad0cce1998a309a034c8c53e4cf983fa1c0c5614ce9802a487229fc51509d214fa658c453152d324654b84532399322653c906114ed2fbe16e8cb0964f131c568c5d50b711d4670b87908d4b004c56846798d4a02fc33c8ab90c6e1a1454a8a850d0e3a4455185410eea297c94882f30ea12be6648832e8d4b02fc3428e910cf21a944aaca8d1223161454d46a5817e1a1474884bf0d4a18dc3438685122228ec6188da714a1244634383b30c6e16143cfca3d14a60d541798c888ea3249c4798b488d4b29e4350c58514ed12fe3ba80be8873409455144378b0a2a721efc453235109a65528715153907ae17982d88293368c16c413f951e1c5454b412d9b5a2aea08bc5d5097e16e207fd11b002a004c00b85851229032617c86370a8220e43b78eb1164a1154227866f0ce234d423b8213164e032457340bf822e02fc09680ff158a2a0c55f813f02921a0c54981eb158a2afc56586bb0e0618fc134438b8f8a2edc24d902084d32a0c7f0894f121a1a7425682279c222f0a0f5cacb0d761c0c31f8aa117e611c447f8b8912121a7c56585411a9a0e2c81a4149822e02fc07f813f23722b1209fc777025903fe0968777025a02fc08b802b01fe1cb4397919d044e3f6c2de85b9029204fc26386a50d5624ac03a81f30ef60f7c0f5931e844f00ac08b80bf025a2b2c07f872d0e5e46743808a8307662b1450789d9133617143ca894d129e251c43f8c8d12463fac1348aa10a82089c523877b223a3a0c52e86d106aa0bcc6f68311124e201c06586410fd509a605f8acb025a045c015927f178604140cd92d10b861a0c72b40ff817e2b2c541802b01fe3f6c57c85bd0b72220409584c714e2331c35b826881ff04b421b80bf01fe089a21bc0bf1596045c01592d1034e2202113c683177103fe01586a121ce1bac07f92bb233904b605f802b022e089c2cd8ac515061a3c1118b570259089e21c8779087202fc21b802b0e5e1cb48ce8ab70c6e045c3478a8314ba0bcc11387510b7a42b4095819b1fa629c464a83e9113232023a8c5d70871089e21b802b044e43e221cc0bf086e1a5455b8637022e1a3c5418ac515961b2c7f083b3129a251c33088dd112a2e74328843900561cbc396919d08222adc64687010efa0dac869431b85e61dbc41c8877121a32040df812b0635015e0698056886f00ac08b80bf1506166c562868f04461d440968ce9156e2afc35c84370b7a16e409584ad037e244443b8c8112a910de05f859b022e2b14541868f04461d443cf812d956e2afc35c87030c6e283c4ec899b15963f841d98cb1129a253c9938cc90cc20b7446e8923121a09745ce8741037e137421b85011eba231c42480610fe6002c0f183ed025a0bdc8a3475180563d2c3a8426997de09a48ce4ceb91320e523cfc02b0f3e1f1266ec8812116219a3a8c0bf156e045c5628acb0d962a0c015875115f216f4440812b198e29c23a8cab7158a2b2c3658a830d2a18dc2e287510f224954121894d129e251c44088dd112a2e7403483b30871331e17c83b31fc20fa48a24881a29e22043e7443993b2266c53882f907d20e541c98867037a09f421c80b9092932566f78aa08cc30b5c3878cb0817f045c01580bf0cc22d5a622c51f09a52fc65378cff14892d5e7a585d70fa616e428f90210f912d3e1f48c44962b0d3c53648cb812a488a3d0c40f0f9d) (ReplayFast.packedGroup 6 0xbcc4ec8a0f133602ac566870b2122335c368895b10fe3ca2055cabf156e2b2c1d682f313b2266c2cd80ab0ba230944a6894710fe222c44a892b10c2157496d8e6d025629c46f08939099a27ac2dd85d91b0124e6440872f233924ae4228f250fd5157641888611c864b6a055cabf15960eb417989d9141e266c2cd8f290fe2200c43d887f106621743f28afd112a253496d80ab0f262e3c0958e430d6e171473689eb1fb629c449588811bc24c8213ac1491a8618fc55f8637156e190c3208acb15060eb417989d9141e266c36f8f2304ea2b347a4887f0aba17442e98f288abb0fbc98c89391d8909d636f814915063c8c56683ef05e609e4873911f0aba2c9c2de868d0e0201d48f082750d5d35ae29e8d6a9e53200c40387e5108a3c960658311062a0d540f24f238fb213f26a1c14915062b2c1d682f315421504507899b017e166c493876f1072251c43d8877164a308c5178793171e019c27385610b0a0c4418a8a9306820d540e8828b148e1fc44038049106621141288b05040607943658ac50ce614f46a14bdb87da320229cc53917b53c4e36781e1168d3bfe7458f3a868f0bc41a34efd8032400a354c1a50d513bde2a191029c630bdc7184cf98e7633e2575c32b01da03ac57548118a262042776c0a11dd91d663d78758964300e45904ed9813e3c4a4a1c34312853b16179924c9d1b024c8f54e81802e3ca2354c09322911776354907480c709cc0314003860a000a107c643041d0cf62ee833c9cf718fc8b14e7585e63fe2736c2f120ad38c62a38ec48bb71cbc2ed4275828a09d270bc2f32569105620a8fda9bc318248794dd58c06450a6d3c53d20b934061c390e4897f17e425f4c898bfa3d2a26bc4d71db1312e3019160901b025c4064c3b89ae3d725f8c2a31ba92e5e04e809f08612c6e31b90d0841f1c3c1078670962f1c3c78e867095af1c3457347198e32084c8da41498ee205224f9c3ef19ae3784640479f8afa477c2bd478986220f8c43d41498ee605221a3c0d1068e2c5a2aec3b30ab91d261f783b3114a25344ad84291fc21ed416986b71df9168e1bd878a8abb335c98c89590b8a3222250c37d0f1511161f78c3a871f24a44ac42c78c7e3c6a0a4c2c7029212fc2bd846b0afa2ae454280bf071e0cc4748438f959e2b1c6c4927d17ad0cc63ef853d0f3e1e2a0a4c2c71546150455c8637150a02fc1988acf071e36dc0a48958871f2a8c812836f8fbe1e2c77b89f28663039c163c331097e1d242bd857d06de0b1c4c78ab5140a0ecc55d8d7125364c648488cd70b8a174c2e886b7137e1aec36989591fb64614593880b112e4afc5cb85bd10ca0a9c095838e86df12848e342c786623a44198857b08fa11fc2be80e10e9202fc22287d70aba37341b78103020a2c4479486230eea087416082c71b4e094c960849921ce18b492185bc8abb157422886cb14ea3f843ba82f9129a3a04530455d9592265c4ea8a0b14de4b3416c82f906863a32222c3310afa1d2405f878b0eea0b6480f834106de369c6ba81070b7a17142ae433186622a6c53e87490b461f5c55d8d7125361ed498c89590b8a225c22282d88b4729f41d98749156a02fc3c583410b460c843ba837306de260452b8a411e8a0bcc73d83e710fe43f22d1c34114fa29ac68082f903f60df41bc8a2914ae2c6c44590fc86631d2405f8331238e29e43eb8789238e1f5c3c5877520a616241be8a2086631d2431b8ad70c6e1d242d183310e9202fc3c5837d06f62fc46d387c50e02385a61dc3b305e639b25ffc2f9069a312a198c7490c6e0cc456bc7890b471f5c2d191b308a2382a1b7c37306de369a2d1c77505b20ecc1798867129a48347f086b70d96168c56447898e9202fc3c5877506e6369c3c48f44866318dc3a48ad7153e27f44e28a67144a1b2c1d982f9069a1e4c908894d05b221fc1988eea95af18dc5ff83410c6e1d243ba854107662d1443389271132253443d8ad71e8a0f9c16c8395062204ac06885bd145a17147be4bff8e9202fc3c587d70eea2b5e2a08b4510ce25347f086cb159228b45378fe714b51d2661d87df017e1d242be8e910a7a1e7e77b86330c5605d40ca81b68e9330ec3a483751cea30ec3a4836f07660dcc190879f131e273450289811536295c520854105e639ec43d89271b5e2fe455d929b1cd91e7e61d874906de0ecc1ba8373017e18dc71889f315ae1e7a3a4cc3b068202fc3a48a7d0c6e39d41bd837d1dee293c5a28a3917fe29da73aca7919ff1624510474998760d0405f8e75131e27345028a6b15360fa477f837b06fa3bdc52b8a41151a33fc238888b0e920a1c6d78bf915753bfe54d8589145139d661d80bf0c6e39d41d98eff06f60df477b879f8f3e2a2277fc0bf144a3bfc2c98a889dff1f7c29e89f30c663d1459988e3032e1cac88d4e758c6e02fc2a08e7506f60df45a288a911123bdc2c284f09def1f7c29e8b810c56047c8314e75817e39d456b89f38fbe14f4319862b02ea439c0db8095012627cc3b387650dca1ce273ac7df1e8a2ccc3958413032e18cc29e8ad698771f7c61d4e318fbe3d145fc8b3311c6103c20884ec935f1504718455d968a18dc1d98cc11cea25343658867135e15746104ed39e362bca622c2f91dfe33fa276c013002e4134622807109da45f273acb4514b629bc51692bd0772)) (q (ReplayFast.packedGroup 6 0x3e6c3314c5d98ba2a5c55d8e4f158531768f490dd08a641b462e8d0ea2eb0eac69ccd390f6d45c686e850d22c6256a8b2cfaf0751458e46e8c8d07be469a6f1ca89027e2a3c5468de323fe23fa8b0c3f51b0d386e54b8abb14ea298452583c320a60bc470d5157878627ea07fc5fb0bfe03fa8aaca950b2628c28a9c8ed0b262c6a86dc2eb05220a6c1d04bf18a6a35b431590e717e2436a8a8ce3b25521a920ffc2a103fd453e8098782a29b024c04b82c9201e0ea41d0824f028a198a6c5c2c10ec9350e6a18aa496472c8c13682631b16023a7f3d023223644ac79588ed1fce27ba8a2ca7d150e2a042288a849a5b09ac6c086b2936f37c48bc857512b6150446e8d2d05e226dc4334ff786e62df45e683389a1f16145474aed90f63282498d36712b625646468b8915d914b6368852d0ea124b61f3927904861adc3808bfd22890b8e87382e31a5e451a492c2f11fed245651684511451018e59185b9230a396c8a3801500c6352c14f8fd891e323c4496892f122a007c44f803312622314492870b08e215041fa8b071642343a8a4c4cf1fb6439c5f891cea28f48542678fdb0baa11a44d08957048a121a8a2caa5152e418455d4b858a822e12653c1fd194e1ed28a1c3751f5d44d64be842aa24f49e41358bf1074d447e0fe8c049be337c453a511785e20d0c7c040df81be052c4e593510119037e049809501bd44460a584071df2439c9554ff9961e3fe455a510595921b2c55d4da194c2297c6d08a56a2070b3435a4805932627445048804a1fb263c4e68a051009401607e8375200943ce173821b04a540168028dbe936726cc567446d88da0e9a4d9c9b3225543a62028fc8a1cb1d9c3ae82c305d54376546813f147602a453250d395722a542299192a1431b0452c506386e6418c8509033216f34fc082903e97070bc41e183f506862e0c5c48bc911522c9c3ca50a18afa418e1b9903320c523e655c8a9515822d2447c8c52a08315ec2be904108fe4282816c57b0afa395c81650b587ea0caa851c5570621428608390598b8641642de509386e634723acc1fd0eb2256c6468bd4a0eb296455e8eef1485418e305860f23ed40ce2029032a0bf491c631505d95662ef463150578d7231c2829c343069628d2821ca4b158633e48a549c39386296a61bc343186d41062bd857d088e40b608385c2a04b10142038e80a04332bc8bc50178742404e15183e4981703f46055005979a0cea801c03f00820cea649cc930f693ed656791bd1f693fe65208ab9266e2aca7eec40919053f0617e87ea9aff35fc5634fb7a3d22aea7dacab9159e29240548a72998b176c00a8579198923f65678ac9158629d4525922719f2470c47e8c70999f35f481f8ccf1e553e8677c82769b2711d46c94f9b828a0ea26f0c2f1068637845834f5f8c263d7620687c89ea70bc44334495892a097a7a8c7fd085d3bbe77787fa9e930bc41fa834315d53cf616b87429e77103466245db8bb605347b34cc582964d446624e1d881615e420680171c3933160498613198a037e26780de8bb71cbc13885db099e1ad2792c40b0e5e40c2791cc8d11160bc47c788670a9615341ed87eb0cde1c344094ecb8f6e1ecc1f387011ab92c1e17883f506863b2a581c4cd160e2c0a762c2f120a926ce53a834305e20f0c55d8a4b136633c435b90448aeb15d454d4df1a55e29ca6cfc7450d9a14ba626c2f91b3d1a862078c4c815709d405585fd15062a842a085e50d4218dc3208643156e1ddc56683ef075a0bcc4ec8a0f13362b2c83990711af2139c2e9895b12b221fc5c488971ca23ca2350cdf115990c6e1b8913884eb02ac18d86a10c6e09d2702c4e71e5126de31b89548e9318dc71446a18ee218dc350877312a91a8631b85e50bfa17ec2ff86a11c5235e44ad895910fe2e2444b87730c86190431b876b060a2ae494d8a05139a263c55a89b70772019472885d11e511a8631f86370fbe1a143c586a10ee60d0431b876b157228144e6898f088a1d244c0888b1bc32c847a046a1a2562aec56186df1821151e34384a0863702ac2fe85fb0bfe0c6c53c91b111c22a1c3b886a1150a151c3b991c48a8f2a1418287df18221a1435b878b15e225344338b4506ea33fa18dc771015617f42fd85ff0bca0bcc18d89fd154a261c4e28aa320e20fbc1d685d10ba635e44ad895910fe219c5c488970a8e15142ad8e5107260c5440381bd0fd50c6e2a082f30636249c454894712b216147f092e30d6e37846088df115921b2c7144c118fbe1a1429e8c109bc335e454b4dbd984628a20a9c2e702a5350e2c48a32989b1f546264b278ab60c4258dc013002e005448a493991da40a4515492b8ee22a122aec6df23c50c6e5518e05159d0ac614d876284eb1dcc53e41538d0e1d7a055c0ab0f1a2c6c055878d21a202ac2eb8149154215040a98275157e0ac45668c890fa61cbc396919d135206cc31742b1958a2a0c1d6830500060ac213acac50bae2a0c34a86b916ae0c6c1f78acc82a7175c3ee8585245a2a4a055c1491a8618fc55f8637156e190c3208a8315962a842a080bf0b0a26a45498275158a1574055815301a6174c0338d81129a235443f8565200a0eda2aec637156e0bcc13c86d305ba3a2c873894d129e21fc4918dbd148e01243a385290c5a12ac0da845f00e902ae5628acb075a) (ReplayFast.packedGroup 6 0x2f8214bc337040612f2020c2e308c500ce03187730eea0b643b882a3008200cc14b90d30786317214bc0330ee6018c020877105461f7c3ba82d90d0e1214026843908920f9c8be84870b8a176487382e922ae1c043af82a120260a5c12783a7029645aa243c4850fbe16f4922862e8893121434387df0ee61dd43b8800d02960514922836f1fce14d4319436f85ce45343af84f5229e1bf2019c77300c60104151877505b21224019836f07ce112425085c5090e48ba250c535012e1f7c2dc90770a3e4492243d157027e458c4a687151ac111263b8843886df018c3b980410066122404b90db08920ce43b88775054610e41b7800c88931f7c3c38bf086df3ebc1ba8337040616ca020c68506dd00ce3b882d90ee60a8c8888489006610144e5800d00c61f7c24384a1248a3ebc319862f067e14ec2da821d08d2112402044a189121dcc3b882d905464444019840506ea0cdc101922f0ee61dc43ba877f094216ce6f184bd9b5e24441ef88f316962f4c338847104d112866d790d1252223e2019c01720461a9481f8015225635f40098e3b0786246c44f8033118a0cfc0ef83550d820f9c77582868913444403187df0ee61a1c171848506de118c29a8489029a49147d7863116fa1754873821908d20ba41228764891316f42e190e705d2241a231d03f1fed0a8e03187730eea1dc458188f1054645dc13586e5239e2c2482286af07c212243808da708c612148698e1b22a2052c06f85bd074e0f9c2e289fe890b1f7c2a3446396063f9c0a580df0d1a16f41f3826b0dca171419983a70d5e45f41d5870113f50a8e3b990e92222005c81f8d7d0912119c19d8da706ea454a031c7730eea0b643b88063090a17942fd85ff1d020a8c23182e31be2128417886231a85118e587862912624d9c4ac8b8915e10b8e1b9903285471dcc2ff87710bf63a043ba82e304e2118c7e1918f1eb20a8a231c3a1075205142d985b72026118a242c7710ee60b642428daf097a37c417886231c162b2455d8ed3159d188e6f88daf0aea150443383f512b645ca25ec4850e62018c3b887730eea0b6488884bd07ce10148128d490c46437449846238ee21dcc81285330d16188c0a6839f125a485428d82190b724b0487346238b7a170c60c851b094512f63b891110ee612145878daf0e62018c3ba82d9001a272c37f8629126207f4311892d08d6146c2dc85c5097924b62998773250a0f842da90770945188e16c87730ee224c40fe87750c5244445878daf1d0224b431185c508d612f68c9879106ea253419b8c8d097924c656490431575188e3b889cb001a44443b98b0f1b5e1dd416c892d0b8a439c2da91930f22098c1ba894d0742188c46e83ab0892281c7fc492d83fa2c3c59185b9074212b41d58ff9167641d2314cb0f159e46f431446ff86e6460c7468c831a924852242c7730eea1dc424288f10cc63d548c782cf05471bfc15189a10bbb1774236466391e200344e581452192452480986631fb24852478c0730baa396a33bc04906fa46da242c0630ee21dcc3ba82d9222219dc24283e7204a14cc8c284cd0b8a175487389a124f21c0459a86b711e23ef45648eef157523c634584a30952112c0249193159240e455d44858ee2444403187730eea00340a28d47090a23c48c284cd0baa439c8649013239d23c6740827120620e848078f9a8cef1dc488880630ee61dd46c48677204a14cc8c284cd0baa439c4d09279166a1adc314868b0952012419946778ee2362488880630ee61dd40068d47090a18a435b8b91067e450c19b44858d160dcc8c1878b0672461431387851f5d018e3b887730eea10e403185e50bf617fc9178e81136e0b8c587893085c710148188271201e2f9c19f833706ea271a031c7710ee610e43ba82d900c61cc46488daf161e07f465383e707ea0f0c578800d139637c44a6814b191a12141b982e3066e11ac25ec2030ced12160fe8b0f1c063fe2171c7730ee20dcc8c18c83242a132425e84690891018e3b8877308721dd41718063090a121c4968fda80c742140318fc31eaa463c23482710dfe0a84151895723f63f3c4784063939641b48a380631a5e3574496900f1c9d42168428fc31eaa463c23482710dfe0a8415189571f9e4b0a842c9cb20da451c03182731aba439c496900f25810b8e3b8877308721dd488880630bb2439c135892d204a0b8c4e590130cc6452492d492da1ce09ac2ec85d50b8a24b426682e320261aca358d15d17821ac26fcd0dd11f90b4616883a107520a6c8424dc5961e37c48cb8dc51bf22aea6e2c3f51b89465e56791bd152a421c55c5195922a28c28c9c575202f162448a42478d0a35d41238fe70eca1d9c1648f11202d362e7ac8d8b083540f63428d75048e3f9c39387649f871754263933d1eb240f420d44639f86118c99751278c7e1a7a7aac41b0bfe052c7aa91270d19463e8f192790836439c2ff8e5a92870f0c16f820b128546065678a7314be29246c4905305e2082c649517d954a29d45308a33068f0f0c1a34dc5a2e625645c48dc4a1bb2c3c0fe8fbd0c513bbe7778a4a9f7b1ed44ac895d1712248c3c983c3034e296a314cab9158e297c7778a4889431a2c02484a106fa3ee43148fbc9a9314cc23d8d4925092bbe577845b012141b62ff80de9f37272c04b9149011e393e8fc8d0f83f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29724dbd2071d8636544b5c6bb0e6e24dc5c48fe1261a3532110c5fd0f420b342078093012e088240cc5fd12e21e8416682c90e02103c3e987d90126272c1d488191d1a25ac55f9257159525ae9038587153e25ac52949718fa61f644b88abf154229c45658ac50a8218fc35d89b715060be478d8fe0936f25c455f87d9158a1c0c3e98acb0d7618fc53885fd0c2642cc4a6894f192a2434178869d14ba12b456883d092e31f4c3ec89711367161c4c389fd14f22a7c5518e6914cd25c63e987d90b0e2a7c54e8aa314ce41ac49b86639712184e2fe8ccd1a9a17141d5866289a7184c679414f802641648268013029e134a465c49b119634a2398c1a1033a1cc45b2495794a61dec54d49559d163aac77f49078e1e241a06fc321081201ac06f8cce873304ec1cc494b882244ec0099002928710442bc49318ef62962496ce6914d90a4e149827692371de452d48bb9176211a35fc2dd0d7e1d0a483c2130f5515e607c857883f707ec53548fd9526114c55b44c38b86130c2bd4487a09a121c223857a91f30be437e48f181c215f2462cb89112e1bf61d99118890f025c24386fd011d1e763ce92b2913f24f449a8b2515fa328c195846b1fe1206619b8c67067d1e7e3958b2c84430cfc19b836d044204223cdc3af0fd11e5e4f78b7b1c751e1e38787aa8eab0d0489c8d968e9f1de452945b58eaa16d22a9c55315051cc626185c28dff10343e7424f8092093a37ec40f25a91be61b8804921e51bb64f68ea513d11ac63768a7c8d4b01247dc438187020932346d189213d19de207913c8987146c2239058829f01c4261808d029d198e5918f848c531a7459c920c8c47242489345dd94b2296c6a68a5e8b6f3cec8ce45b5857a1aba2d9c2bd0ec1167e7458f93211915e61b6833887bb45641ee455394e22d4c5ff8b0b148d149e17481f504a90a86174825505421d8227ad349126d041e0838582897f320454244bd957e2adc3608aca89430f0c43e4489958a2ad455e8a5b23162912243ce1109a641640388b54885b299452882f1078610b2237cfaf067d11a61aa8a1a88c70f0c88b4449a3fa3fe221cc013002e00f2216ce7712e10f7e0348f228737232c2098bcd20390a5e14b8a5686ff024c19a436f995e1eca1a3c3f514e50cd67d083a886632b245618abb1d4e2a5a177ca57153629ac5018a2885a3047c02542a591ba195c1868866852f05246de427584d61b9435742479bea2aea122c0711ae5085e38286b90c721a742cf87b48293295c1788a6a81ff2a5c031c5931465003600684bf0fae17f47a28149081610343b882d90eea1dcc073803311c62fe41e18579199e005c352801300c6246c1788343090a1b046788e3a8067003407387730eea0b643b885fd02923d143eb87c50812102c25f80ff006614cc396851f0c5618cc37c85c30b8a439c0a6839f22d20e6c922867705de0a940e881538786054a019c40d081640fc00980330cee018a07fc00d01ce1dcc16c87710bfa1f5c3e2870102923d1420483e7097e03fc396851f0a322c3c37c85b90b8618cc2e285d521ce05341cf839b03520f0c234824512e2254c3fe9131085a413c169918683f324844a68c71199a290a0a9cb0f1b5e1e6c6308ff881ff10342058b1b0af2005c35280132046446c00f86cb20c1018e206840b07ce27bc667902322360d1c4764033881a102c1f389ef0af2333c00b8013204638ec4a1801e801b1dfc16c800d04ea17e40a4400d806617e42be877300c600343428330801b00cc2fc80631a7e15f4006903f01fe15ec23e87730eea0b643b8815307ce45ac7ac82c103f241046fc868b06fa40420fcc8f122ee49e44d0806f202617720a9cdf10bf215f4006903f1396198c58887311b5e09b416882171f6a2e0c47e400d8296068400640ff8eea1dc43cf9063020a123c3a781f91a1e0e82031c0330bf215ec235857d0ee61dd416c87711032395c2e285d50bb2439c2e185270296018c8168153090a1ac486983c301fd054e2e1814b1b8a326c3314063806617e42bd8e570b86052c40c90e70a4e17642e2846b0afa1dcc3ba87711b9a06dc03187df0d6218cc29a8f19008210141d083ab22aa03fe6d78795129a237464680ff07be04fc33740ff9b5e04b43374063806617e42bd8e570b86052c40c90e70a4e1714235857d0ee61dd416c877100c60f9c8128b35066a47b44a581cf258236bc58781d10c5224c43c881fd18c24172031c7710bf215ec72b85c30296206487385270b8a11ac3b9877505b20e8433183ab161e465c3cb894d11ba018c7fc83df1de228ea031c3730082120474c40338ee61dd43b880630fbe00cc2fd85ff052e03fc342853d0f163ee46c5815306fe047c7818adb21cd054e3428d8b207a091a07fc297006617fc2fd85e500c61dcc3ba82d90ee2054c07f90d3136645c47e4904507ce1adc5e08d39075611ba0a9c297006617fc2fd85e500c61f7c3b987750ee21a1c242804d1fce0b9c21c836f1b1645ac7ac853b049e054c15086fc86df0b9c34387730eea1dc48a6836f1e22054a21ccfc9208a09c41f386b717820ccc8be9175214d0a5e01985fb00c61f7c14b86850a7a1e2c87d8fb8852f00cc2fd85ff00821794031859b01fe43a42028297245d0a8e2c28a96852f1dc43b984390eea25542a9916312b61ecc14b83750e2a) (q (ReplayFast.packedGroup 6 0x2a841c58663150602ac2618fe106020bfc398438b829e29c40a78aa10a822afc39d822115961aec381863f07162a0c17c849e8717053c4cd8abf0e7608845658aa109860bec17e838713b2125439d8221029e2afc56583871542283c4ec899b09d908862fe8b5683b7076c0a78abf0fa62b2c3ec8ac524fe11ac1c588ff1945076e0a78abf0fa62b2c3ec8ac50d761c0c28d8a7103b6291c16f8c71223a345448f8a83075624247718257224d076e0a7851b14e2266c55f833d0fb22b143e98acb1542130c38186bb09fe27642cd8221129a253c46e8c8d121a06fc89381c703b62a0c055830114ba197486541db829e2afc19e87d9158a1f4c5658aa109861aec381851b14e208844a7890d224e071c12b894d191a35dc54981bf11ba13fc2fe859b070e10244e587b9156e2bbc10c81da8f73248c81d80691fd630ec685825e8443053c3e98acb157e1f6456286bb067a02541109353199a3f8452e85c515060dac6658fdd15ed146e0a7899b157e0cf43ec8ac50fa62b2c55084c305e20bec17e87030d7613fc4ec859b0a361cc64a6894f11ba323448681bf0cba433224ac6bb0e06253c4869127124625346468d930e323fac24a46ff90ca097a32ed03b1b26366c61d451b829e266c5078abf0fb22b143e98acb1542130c17c82fb05fa2764276cd4d0dfa019c1e2880310ba1f9423a87030d76328c47f8c8d121224848938b4325ed130e381863f0a821aec24fc867121625343dc415582fe0554730449b8a52315a19ec14f044217f48ce833d09361cc45db449b8936053c110919d067a3d7c54184d314e20be45508541157e24a444485fd17fe28bc0d98b81182d126e0a78221233a0cf47af8a8309a629c417c865d1542150455f863f10ce253456591dd15890cf6110814f233a17f43ec833d07ba127a19ec14f157e1f4c56587d9158a1aec11085fd1542150419e8a831fc2253439a863f19b90cf6110814f233a10343ec85fd21c5053e2fe833d0a3613b40a7849b0f89053e6ca833d09da161c28d8a79130e17f405f84ff029e0ecc47187c5153e437c26186bb12d635348738ec1223a34544a686ff147a0b4c646834103ea34f458644ed867a08842fe84ed176e1cc43a5492d9442249452744ed829e146c19e82210bfa24b426984ed0f8924b62fe892d0b0e29e453383b305f20fa4462834f114610ac0d4859117022a22462c5fd118924b639a87c48a370cf47af851b11974a045db451b9b2a08840a7833d0a363d7c91c88e31d85227e36386c9100d1ee62fe87b88a3717f47af92390cc6146c642466388121f2228dc5fd126e2e2466685c522f5130e2fe8662867b053c11085fd0fb20cf424f851b113e1f6455e849f0bfa052c3a584c324fe29b458a852308fe1e046948a8f126e24d41f388f515fa15f461480e115663894498451b867a127c3ec82210bfa146c44fc3dd0e9612462fe84911d21146e19e85fd0442127c0a5874b24fe11fc0a787d90a363a8a261c5fd0985146e93f846b0a364c042e28ccd129a3234651433d9b2a0cf43ec814f0f1a17f42c38a79153e0ecc35d8d4d129a253c64689230b2a16445128a89017e26cc4b590df06da2c3463892f71c3e080c16990108f3f14bc3a0433d867a365237ec6d11ec50cf619e84ff0fb2053c2c3898721be2a7c2c886bb0dfe0d041a78a6708123ffc10193250df91bfe5b3878117163bb237ec5fd139633346a685c50756350457b44879dda315a19ec7d9044217f439a86ff2471053e2fe8487029e2edc3989280829f121c903865d044217f419e8b571e6e005c00a814e867b19742fe87c90bae322437e8735002e0cf458991ef20b11bf62fe85d71912198e28f85b88cbb17f43e4865b8bae42b2243c2210bfa1f643e99207093e0f748118487127e232a243c5fd090e130e887852324fd121e32d897086bf17f464482cf0f9108862fe82210cba184c1af848709862afc5508a711506150431f82f9124e219c4a3889923ba2b1439587cb07ce1bf232ec40f0f91184e92e8bb6898717f4110835f090e02fc3c689b30e561f2c16087650a7a46aa1c5c6bb0bfa2e244848ccd165606fa1afc221090e130c565838b0e560d7c903438b8bfa0e2c90344c38bfa1e7c5ab4487844217f420587c88443024c2fe87d90fa608842438abf15962b1435d849f0256130c5418fe1198e253c538890d081e1e841668be9037e12b482644c384421f4c2438acb0fb22b1455f8613129a323432e449f8bfa130a243c221012617f424f840f0f420b345f48487093e08841da87d91c1e1f4c110849f0bfa1e841668fff068224fc1da8fcd1952184a24fc2210fa61f64331889f11f2127c4c98a09125a29fa47cca8114de0be41a788f9111231244dbc0e1178523e654092cd1712225c47c449f8d7618fc24f88ff0cb9127e5c4849f261612b42e2930091f317f454088f914dd227e5608a8514e62b1c17c83e9069e227c3c0466384421f4c3ec840b1a521c0493f846b12e2198c4c989d114122af45368b150f0224dc49e89b717122f24491876b1b5e18dc320864300ce3fac3bd8a59078630947028af08cc71f64110840b24fe11ac69487010cc629bc31f89b78cde2da483546638fb21f4c110927f08d625c4651866311fd25c65608a73158e41ac40ccb69194508863e987d912e2206411089b70156) (ReplayFast.packedGroup 6 0xd0c17884148027228400a8017002600f4462911b0b1223b400f87750cf1007e00a8013002e00f402188a1118a446c2c28b1b1196007c2c488ed06820dd41bd837d1e5627bc71d82f105be238c33f88e703be082c31b822d00622152471c8a1002a005c00988c5223600f4021858516361dcc25348cb8d0a3c1a462c0170026005460d48a1802a004c00b8c1b24724672440c6eb2149152e2a58645115121260bd85e281ef24cc053824a807f01241bb80fb01ee00fc02141b78c5618cc0ba81b68f7f148c254471789661c5c34e47b9800e02bc77b8df70f43142c25c479b8f222b846f2479787621e6a3a4ce0b00d6090a398cfb314e51aae7048d011ff51a4e6c38a728cbb3514567465b954e2abc3608aa88c8f2a542298ab88bfb14ec87245db87ea29a22e1c6050af916fe301862a8b6f297c0628acb16522a122bacef9205e0e8a2a9ca6114ea0224567451b95022f5c53e44ed89da164456640dd8d9a037227ec00d156113b646e84ed0ee213f456744ed89da2aea27ecabb18522b22276c8dd0c6e2d240ef8a4b090a018a269c1df0d963baa261c87f06ae04344928c2301a229d41798317150e130c52581df1c51130e1718d43189642dc2be4435886a11e2141cb470e8628341418225259d125e6e6833b067218143008bcc892b2f24454848d062e0bdc248c7e50782200a21cc647115110561e18e7e873710a421582d51ef50e2e706910286bf2a9c1a6c45115550cb630a857a864b2b145868abe805701ac01542438a86150454c403f803a07b43bd8c0d002a00fc23f84a6821715d4552403f807e042c11ac1ed04320942113c5190a4a18ca110c2eb057a0b041d041818a862ac20b0c00d06f229841b98a7505e20df45198ab10a861dc456783c3184621ec3a48926829f1dc4567411787860b7c450842882030f0c1fa8c25050e3e5c4a940df91160a1a064ca831cea297205fc18303020caa059c52f03c6212446740ab99622aea035c00d0bfa053c03580b30e5a13340808c89022e1f143ec8227015608d452e40b380d602cc2fe814f01be2a843e287c90e5e1c8c8ce840d0822196c54180ab14e22b2c0648a5c816701ac059814f0bfa02fc4408131092a1efc8ce80ab14ba15e44d440bf80d61f4c56580b3150629c41f482f9017e46740b08bc3118a038407d88891892076e1a68a2e82c31f6403587d301662b2c96885fd017e46745418a7105f20fa455080ab14ba03243e788c5032e22245ff8553145e2a840b08d84819305f41d98ac50e021dec55b8bef158a283c4ec899b156e1b2c06440bf80d61f4c0598a8314e20be41f48acb0fb22b140a785fd01261cbc3e788c51112228c4b18a47017e076c5e180e118920d041a6839b145e012474841db94e22a0c55080ab17fe29745178553073605860248c16816701ac0a785db0b6d01ae0a785fd00d640ac0a7806b016617f406f84fd1d8502ce0a7806b0166037e2fe8bb70c261d2c0d08bc28167037c0ed81610bfa166c059902909a64c4c3e48015065a0bcc4a58341071505862fe849714e6481c4db822081bf17f4632835f0f92196c24f86950bfa175c3bc835f0f920f9c06f80bf0cb6238400a89ef082610e465f83ad06b224dc4a0859517921ff449c86931b8210a40e88e3b05a60dc412a40df82c216fc3d6406b829e037c266810100d6089e2fe822680d7053c06f8243092201ac49b8b89064a3f82035c1010bfa02fc0358415022e1cdc98392590ef6119c8d585331a7512460a780df02024c4a192c6b713d5090e0808491064908d63bd82428203133439685fd168245dc2e1905b0469037e3ec814f0202125406f8ec2893f005c67440df829e040406f84958bfa04c45e181050e95037e2fe814f020204c406f9313064a0cb4179838b06820d8c24a8411067203e44d44495a07e35f43cb438b8f0224dc5c48fe10d96161c4ab432d8bfa04c4196835906ca161c88d8a531286289219eca050ef627b2196c3b30bfa04c434a859b0f0224dc4a08b891792225c3fe8fe11d16019c5cb86cb247205f42c3898715362554416885d0ef6294c43e830f01962c1409d92da864b1f4c903424d85ba0a2c3a141318e5e1e8206fc5fd0bb6037a080c7d30fb2053c0ed8101158e23e476141018fb21f4c0ed85fd017e166c0598bc31c22133c0808a7314c60ecc126903f0e5e34a41f38bcd058204c45c48b8f1fc2171435b85bd256603044974131914624dc71781310f0109362fe80fb033647cc2de89370b8a41ba098c34115a643dc129824d01ee07b401e41018b361f4c0ed80b3178603841a7822102020be41f48c49118a2222080c7d90fa6076c2cd80b317860384110834f12fe27d43c08937127a24d44a088f517122c9457e87fd02020bc417d8b450dfa019c098832f211a082c9678b9d0ef62632098c76b07ce0c946288d2882030d3c2fe8e11099e0384195832d07ce080c1058d2914721cbc35588e1026204049608b1084430d3c542878105f22d3a059c695240e2f7405982f9262502ce1a7878112821ff449a8afd126e225c98983b307d2167c67d8c4901160e4c1ca81c30166138a0edc5db198a3cec00b903f0026010c5b29238829f076c19e814f0442238c562429592520a52110c33d03b60254465814f157e0cf40ed873b04422b2c35d870309fe27644cd85fd0b36))) (q (ReplayFast.packedGroup 6 0x2bba1bfc63f0e2d0b0e3aa8ad282a30b0c2da4141828e0dfa046c1410119051e0a3808c8207040c04640d981b202320a6c14d0119006e00d8150803300640a8410980320422399ca271f1628c2375c5c9147d1ba6987822c8dcf06a431640d78ee61bac6c086e90dce1b7c35b8ac7159632bc66287810b2a164449e8935128228c454a892316da2bf43fe80d7149235fc16f87011b12332c1f38aff0ef61d6a06bc1b501b6012452f8c8b14e6035c2db88f10c061cca478c72f0e5a2282399c7cf07ce23c461b45b7959e36241a387b481af06d402480db0c0a03ec2c0812308fa035c0bb8733196216da665cd890c0634da57fc6e71596180c8878a8509062bfa662c35915fd32c6568808c995f1b9c3b99252994f00cc5164347868e2b3a62ecc5d1499326e30b8c899eba004a4b1d0290822258a633c7d715221034205896295231f5c3e487c70e5e2c8a4ddc9bb190602320a1c143011921b628186748ab311b400940878ed21e442ac865080671dc40438a910066161454f4033a03e00ca3c2c0fd06ea013c77e8775236d00ce16c8ac900662aac56385c90a86021c50589d5132e30944a6888b11b2378453783750f0a0f9c19c8dbf01c22a7c2f492308f0b265c5058ac713aa2b240198aab0a861724612894d11163784537894716da3e543db8e49153d125e737895a868b082c1a28eac855b0e944ac40c581fa125a043ce9d0f1a32241be8d75018a29bc3b982d9156a00cc1e186371556150c7c5894d128e1f5c4338b6d15920bcc8e380870bca17a473c40c58ee60b646338ab50c6e3a740198aab1912088c4ea899707860bc41a18c25222e2f7c4a68953018a07840ec88670ffa1e142a781a910da0ab2633cc670b923a7206fc0df1da131961a582f118c932265228e9d141627544cb8773156a1dd452d83c306aa077c71c803319122aaa648cfff08121f5c3e487c70c12181c8074c898a863e2c2e4894d17be21fc76d8f2f05ee3216790831698cf00cc5554c6583be3182576c2f103be249c5764bdf97be0c3a630c2870786358a62fcf5314dd31761fa8a6091db23b45324c51881a004a060c4090cc61f1c29291590e6a42f41648ee307520f5c0608150808728d45308e1507ea010a3cdc4530f35312e30187c498930bc4080c355020130f61aa8af30786134c4a6479b8d961e6a4cec99d0b5530ee8ca8a3298371b4c1e28f2c88d3306c2348a1c98370d5c1b08a34982f18548054bf18e5a1cbc0094bef8bca2fe25f4c59314352f9e1f48af68347198c1ba84090672068c8854be18a862a9a5e1ca6115762a1c5cac01f14952e4654d8a7914a6007c51e4b8b812a024c39c4b7d9e6e2d944b3893896f70fbc53d4b6992da294a061c0c301192d968a08b2311bd24b64968a6296af1f1c0d287c496ab05bc1d14b4f950e0bcc5304b4387f6488248ecec7154d1ac65a286b089671ae46388921175e0c748a58a5d0966003452a44b3a29624741fb83f9136a27b435c8c71123e242459f8f9f09662b9c42f8b4303ba075412f491d8d7231c48e0891c9183142c12f8865118202142f784d6968718e435c8c7118be24821d2cb8911361e542d583ab02560e9259dca430d82290259ccb4914ed12460108fab09220c5a596ca91151e4bfc74f490f90ea243a595c25d1b512c8e3038b2296531b446d44b238c12004a58dc80f162321a415647258e4a1c9c0094b0b9f560c4c010831705ee0f0478f449586aa077c31b88f517921fec32a8fab06261394227876d09292c260cb8195067d2c163868e230e812316452894d211a019c4624b038f6a27ec4ac85c917122aac68f8aa687031a241c04af785f230f2577c3c31edd26ae20289aa918718dc2278455005232342a18bd10e162f5c4338f790f6607144ac895d113624244918df70b5239c405b85090fd6218446184b90d722e5459f8c1d16850c260e286370b8e172c14188071e3e213c32a92cf06122bba141cf130d9e0a0a577c1c5259e0bc41838b1704292b865488a9508a22a3256dc8dd11aa219c5a4830d0ac906761d383a1033a106a4d0c70b134903d6206840b0025021e3ef93670ee61dd400687b70f663b2c1f38701067240c407a80f90026023426589a100e2091404345759a8e15d2568c273074d2a2639083fd0f6928663208dc8942b3f5c5654a0da2663b3451746598cb2263a048c5c91531023e3828ac4811b0234048808f0025281e2e48aac94072b9c72e87e8887f137c62b4281863a28e20e4c89911ca25341ca83930b521e640e4843f09b60a046d449ff95960dbc56649ef8a7a33d21c0c24f070127ae53c82f914cd272e1b68dbe938f1f6430187ca936f012405149b38a86415201fc47d007d267643c89468c2f185c30a801292e300dc01c8a15137125ae3d982bb0f6d258e00986072055255e53a89a514cd252e4f289e9141e35d44fc49438e7e10c249fc6371f5124e6208801292633a3c51f46b19116219c31b86b0925f114c51148f980922862476ca6d1d4e29aa473c99d1511184e301861291c717443638790918b1bf43f442ed97c61c7c2878674853b0a74176467f97123e2a33cc4e710060a2c7b7441586b20a1a1bdc869035a0ab2116c5c9196d028e29e86890951010e10587b51926256c3b580a2807b1ed46da8f90803f0bcc75040178ea2348c610401587ea) (q (ReplayFast.packedGroup 6 0x44d221bc78d001a196c3c284370eea150c3c6869314220f0c4de8daf1719326e7e387948e9b305c64d4437886e068c22983c303461e343c286931b5e26fc3a681df090a2cea694c0710a7613dc77247858b0a244424589bf1a5212143c24d298b2626f2691c6c91a623cd462c8c62973336bc7bc8c0719a220145cc8e7b15651d4e29e8752971b0bc45c689249a3f193c2b24d198fb233dc67dcb230f89229e1e387b513f6257c0af88a699d30b842174cd18daa1b1c55942958ebe35b439c41a38efe28144c789cd137e1e346d781a30d260a542a387d5001a2f8432e8b07960e10de3ba8a1083471dfc3c6800d0cb617240d18437193f0f0c86641a386ea068a21bc78d0cba04b41b785e51b9a24720d1c1a3040610da62ac6970b5110de4df87d50f161a1419d8b2101fa10da0d1c9bf0faa00345f08daf15661dd43c58a110d0a068c590892b05e624a480f88ff18aa244214ac78d097a00345f08daf1676280c55989bf0d26082c668865d0faa1dd40a48929052a23fc1f38c9f241533463c68693097a00345f08daf167636b444788ff0eea0524454443985f610e2402ccd115661b5c4024cd18d921b0487e4b998d821b5c5048cf292232a743608a9a886f2444360843696432a3c3608a8c94072c845018a4896432cec501c36306aa280a508d0a114ad280e16c84bc937b28ac3608a288f972c8c3e5496792ce066c00c4967a466066c00d492d85d21d4a470cbe30e3e221a10ec92b150608748c8481987ea105210ec92b150608743c0834119ba161c2ca8a791a46288210ec92b043a00ac53d897f13ea26f449b893d126a206447a8b89164a2db4527877b0ef229f454286370b923e2c9008791051a412c470892d150e3b3c5c4898500ce1edc2f78cf291c324ac10e802b14f624dc40c8a4f0ef22a143bd8a7d171217243c8904b0d1228e46138a7f0d6e18dc2a1893d164a226c5418cdd0416223c682870108d61ab425685a90bca15ec668481991c228e44b38819150d259e49a8b6d127a2c9410e868915021a0c495802b14f6268428d870b14f211ac69587b291c30c14495821d005629ec541835d0f0224d45b689670642238433d892d150e3b3c67d89018bde2402470c21d12562a0c1ae8781126e2e24111802b11c229ea4b3c21d12562a0c1ae8781126e2e24111802b14f6259c470c8e10d1d259e4958a8306ba1e0449a8afd14c60c145a28b19041624f442c89371792088c33d9051216120664958a8310324c4a10ec21d19a124b63ec8966843b2064543892b150625fc4fa89bd043a0c8466e86ab125a29f431b906b126e24d447a8b8916da2bf44ef85e50af615f423580e11a0a42d4712820b04222d1417e8779150a28440458e5d1e3e4b3c32a492d950e0c844bf89f50ef61ddc5278a85125a2c845c1421d92562a0c10e83411a4633fa10eca63103224ac5418b9915021e0429e8819150e24dc49a8b8916da08742f285f90c0a11745f187b712d629ec39283f911c229f45c4892b12fe27d44de8ce90ef22a140338a11140533a63be8d19215123863bd8777149e2a14332c3c31f15087640c8a871a7e15ec2be846b08fa041408188e1043a24f4592893711ea318c53f92e70e4a074495986b70cca2d1c53e4b99950e24ac541870b178a17946e68cfe903324ac5418efb0c0615ec2be846b20321f645408b9914c637340828a2111c20d940988781103229fa5ccc7d3150a01ac53d892b150641ac49b8b8917323e2c3bd930e99bb24ac1a78a8299a324ac9898a82973301ac3ec8a7b166717246684aef8be22e62495c77312552a464b18a90925b2a1c531897f13ea26f435580de92571dd45998a210b2629dc4958a631a3e24b48288a4f06ae1dc46748a8515de2f64988492da1261f7c66e492b9666003453d854314fa18dc1908775168a249c43d892d261e24aa599c00d1a3e2a1c53d854314fa2ccc31b897f13ea26f43b88a850eea2c1c5274b339666298c1ba8d23818a298a599cd1f150e003453d854314fa18dc53c897f13ea26f43b882d916662c1c5424d1f801a29ec2a18a7d0c6e0b6407385c9203e29e459982f110ce3dfa018c1d900621232688cb4521d5343e3448cf49a172df439186e11f62478c5ab8412980b1c2c60245138a260abc4074d019ffa373410d8de899ff165451048e380ce238c40189851eee1ed267dc93d164a24dc5e488f50446293c4bf89f5137a29f48288637243e1fec32a8ae709ca12543b4844f01a642fa588c15f162133ce72e934299e31b3c1df81e11dd1333e1fc8d1096731c4c877496794c6259c59187c919e21f12599ca630ee21dcc16c8a7d16721f5c66786a116461f245998cf188221ca44704ccf950a2a0461e85851472424c53b4b398ee22a146678b3899d31dc45428ccf8b92333a59cccff0ee22a143b98a7d05b21dd45318375261e30944a688dd10fe33743ef84850f1628e4828868506aa3b9c59c4cdd8ee22a143b991c6999f003453d4cc58206160a658d30f196d1da617b80cb062500c63b4876d006132be3e98c8b92c640a4582cb230f912bfe7fa8dcb21a92b4e43f8c2282a71e340a9439b86c20e6a408cded10210a0e02f828281bf0d0c06f46298d2a18a2478c7af2041030603580c08eab1ebc8bc47178c6e2c12224c78d0891045e1aa811687bb067c1ee45b586ae) (ReplayFast.packedGroup 6 0x253446e800d156206042e484ed152e13f47148acf15921aec31c8cd3149605840628ec514e913f65678a6114660f0c26144ed94c21dcc276414f829e2b0c56486bb0f22172427e40d981b2030a314c62902a633e2314c1fd02a62b22304c5431251039607289988a3b2b1c3818ac0891f03f46df801104e6123c60191290a3a1ad22f3c7051f3d0b561e48e871dcd00f61aa82d507ee1c7401e459f9202203c7bb8ec88b1b179c2f588128a8f26846478bd089e71c442f68bc4893f0b641c68a5c881b2c8c64440438f5e010a1efcacf15762b2461e8a4a860f172461041f998163402021ca4d20a6010a0f5c347230107264958ef5246a36941d9932882a71dcc0a941a38e1e2b5a0a9c77503d60b6407381a316461f0c397872b059236bc01581f91e161ebc80f874902a6237443382f305e224ac0e488ed18bd068e3d7901f0e92039c16c815303d6068c3eb87c9059e0f7c20680130e5a089c28c8daf005606a431585c51bde0f9c579894d12a6415446e87fd22620c1c5ce440d812a13ca1efc1eb059e1f5c3948bf9002636bc0158197082210343178b45261e171463e415383d6054c591872f1b5e0b2439587c30bca407c03587af0ee20b640738749161e07e43c9894d128e219c43c82f305e224ac0e483a914d204ac2e48df683f30eac1dc83a11255054e245901f03d61c040d187d70efe41e416782d9093e319c204840d01ce004c01585330e5218ac0db85c5021a35d40198547005636bc5798f9d02a607e44a78a37129625cc4d881d907bd151e7ce8a3c893f151c16c892b05e61ebc80f87490eea07ac83c82cf03461f5c0738daf00564c3c49389470f321714317862b15e6065c299853d093d151e16c892b0eea07ac83c82cf0fae2a4420980e7032e4c3c31785c5200e0bcc3d7901f0e92068c278c63710cd07ae3ba87d70892068c0f5858d05b2407c07387c70f8a179459184f10c6e01ac49583b90f5e1d240d18867124e23944a6887b0a8e24c42e485a90f3212b435b924b0055151e1dc87d70d162bcc61189ef194d13c649583b90f5e1d240d187d70c6e219c454894d111213c42c28a6717222bcc5c68ca70a8e2892278c4f111ce2bcc24280328b1b1f5c13041eb8fae11240f58b4488931f1c3e2840b164507ae0e481eb125509863e288b5164507ee89b8b57116a004a0d1c7d7034607ec2078b230f8a068c0fd840f0822004c591877514ae072449582f30fae2a4439485190faa36bc31585c50ee22ae4587905483f71f5c6aa87d70f8e068c3eb87c903f618241ba900f066d07ee51487d703461f245db8b2315361a842c68a8d21261f5c0d18a910eea11243b88ab883931f5c2048c910cc61f1c5db83750c122c8c30382c90cb9068e13081c9034634643948e1c839309843b88ab90eea01ac55387d7203e1f5454d85c90b1228a42a38a4103f624ac3b88ab923fa295c53583430292263c4e68a0500d62a9c35884371b5e2fbc0e4426184c21dfc86842618eea47f436081fb156a1b04495877514ae29ac1a1859f00d62a9c0a4898f139a28144a286290d2a1f5413086410c86228443f888b06220c3c73680ad0fc5228644c894d19022ca457842618686167c57b88a910ce249c1098211114622644a6887b185e0e4c578831102b609843688f8c8fab01ac5f0462986862ad42cf898f139a2814559802b1b5e1c0c3148aff198e12d42578b2a8d831dd4035814918ce36bc906894d17c2219a349ccef14c919768b290bc886f082c5f341a38fae33b45824125951a28ec7828a5080571e343ea865d005612f409289bd03461b0450489d11b5e301c006865b0a862c1c3c6802b097a04944de8437164226fc342869306ea423a3eac78d005612f421b8b21024a26f40d189bf0d0a36bc03587d50cb6151c3c582d90a862cec1ba83c315da1a4a092c78d005612f4092865d0b12407c48841258f1a0494349802b097a36bc2c4891117060b62092c7af086e2c844df878d005612f434286b70fbe14f4608878b0eba43ec39c8523119500ae3c6802b0cba26fc2c389110fb2180c3098c17024920161698762824b004c3c6802b0cba26fc3ec8437164214f42ca8633036626f2015c77f086e2c846d789bf0f1a049449b893d126a2e245928b6d100a00ac34488e10cb62cec48089651731201621b8b21137e14f409289410ffa24d45b6893d164a24dc6d786b70f1a201459d8a03114223845cc83f912fa1ed421787010c75228609289371712019a402c80506ca34e44de48058446049449a8b6d1fc625043fe893d164a36bc66889bf0e763de44708a1107f2228440289bd00b601441e381ad16352846092893516da3f8c4a087fd180e33444df873b022a022c7ea87e9100a21ac4be8ce8914322841118b11142210dc59089bf046a4582588c125126a2db449e8b251b5e23847bc8fe312821ff449b8b89175e301c66889bf0e760f0c6128b97082a0fe4402880f00b62c42450c125126a2db45d7878d06e20ddc3499161142230cc63b4125886e2c844df878d11421a2409248a194061e02092c595137a34e43c0403f88fa11fc024803f024a049c06c81b303da30344504d39886e2c844df878d06820d3c1ac8693142208d602482350a7a35ac255844301b246940924d2b8c0a403221bc78d086e164425e42b98ce60ae4337478587f2)))) (q (q (ReplayFast.packedGroup 6 0xbcc6b440b9862a2e247fa828b07721e542738349004e202c4328807108a1fc4419889705e6079462092db017204ec03f81890fa90ff66a8839985e60d2418a802717120ee43ca8ff509ce1a844548bc9164d0d7618a8b891fea0a2c1dc879509ce009c001834917920bcc2b7835d0622354476e855b17123fd444b82f311520fbc34d90d4862b2f2417983b9062a2e242b0879481331c94357400397120d24268809913361bec39d895510ba20b40328acd1d7a0ee43ca8ff5112e2f2417980030cba0c542ad80cb07fa22a41cc839481333af404c465d804e2e247fa86cb07721e542738e891a9a0d2444b82f30fe2202c3508833108e219445481e50eb202e432e40998132009c5c48ff50d960ee43ca84e71d1235341a4889717920bcc0328955101620b442e88470eb20ff4188835d03ca001432ec1bd25bd0ff65c4806507721e547fa889705e6156c06588a90276062432e409997120ee437d87951fea139c7448349112e2f241798315004a058c3f8880b100e20cc432855b019622a432e839913c202621ccc3fd07fe38cc1cc465da1aa46fc32e8e328df70d2444b8bc917120ee4179806b0df63fd43ca84e70e660d645ad8b4d0622354414587f1101620cc43287c31a9a1d6405787d71f1604ea3ebc07f07da1f5613e90d48f873e2c555475987720bcc1ca8e17056609f2399cb8907721e5403584d1140d1bee5c483b90f2a01ac2688a070df62e241dc87951fea139c39d834917920bcc1ac88a916b6354416a8ed712523b7237dcb8907721e5403584d117920bcc5038359164d1b062e48aa68d6b18dc54d46b193b2266c57446a18516448c03e44d1801a13445c483b902a63e2c55846638d0e05843c5465d80fe04ea268c4d10cba19245e48b8907720bcc6118f8b001a2f245c483b90f1a24c424287328cbb134439d8b89184a225c1f791bf02b22bc427382f31ca20d245e483b90cba2d6c188880b122e1b642ad8d9c8cbb13445e483b905e6197424287731b7919761aa8e1889a32e24612889707de46fc0ac8af109ce43541798e5106922f241dc84d1004a02bc405880310ca20b47a7855b027601fc71988a889a30c4418a835506ae009c0de8ca710162bcc2684349971233042e48a010692003450743498b9228045e483b905e616544f2865d0a82156c4fe8311076a0d244f8465d85e60ee42e4859513ca28045e4865d01960c441a489f1076a3dca32ec2f311522e247fa807900ee014444b865d1062218409d8e331c2d197617988a9134e25a404c407d8c9a01f22d1c5cf196d1566039806f0bc514a67b885648a430dc47d744fd802e292c1ae8acc89f711e4284850f0b5113b631e84eb85fe249a268c84703c901c63bc8a60803b0074038445f8d8e348a1efd21f0e420fdc5de438b8daa307c90042d1835a0f1c64d426f821624742f4824388a22aba113cca70b122a7a100cbfb1f9507ae2e485e920e1072629b845f095505be0ef8355078630947828bdf129a1b5c17b82f510fe321479740ff87723e0200bc017245e1dd4530800d0302005c5258773157602ac07f81df0c6e2d8c479814f06ea03120a7cc7f14e9046e07d85c2802f1dcc00b87df0fb60f7c16c401785b21dcc00b86850ee20f7a038c6af0d66147c2684017802e14a4061815300e2046a08fc5c9023b17a41b7411b8ee20b643b9877f001a30ec06883df02362b1c4cf89dd142629246c490d105be1d1424a891e82370f0c08d8a45156a2aac0ef8f8b17b216d208dc3c308a24b2c553870b1f161bec3a240718186054c3b882d90ee61dd43c58375006600340f58df107be0fd422883c31ae22c0a021c3a1080e10140094017802e01c427d811b0096010a08dc0c300661e2c1ba85a3002e01c42e281530ee207ac3b98df11b4231e422883f5022e2902038c78b0c6a0b4425584f90085005e3c5801700e218cc168804280e3005c3c5804300963ccc08f863521f61dc4061815300661e2c1a081eb00e217ec30087731be23684178814f07bd01c60e4800d1092178c6af816f0ab1010e25584a9088613b200bc78b0186054c00b84ab00963ccc87d811f006618d431985c50bbe17940f580430ee631e2021c8f10786010a00bc0710f16030c0a9845f09ee13ac8af862b1dca047c0d985e51b1e0dd4254801308d64b2400b87591f6d030e34287df0a7a030c08d807309f2439208dc0c309fa1a143ef878b0a7a046c781862b023e06cc0da8d8f1196004c2218c110de2119a08dc0c30d0a1f7c3c584fd06ea168c29e877102a61dcc60c8443001a232c424811b023e15fc3198243012e089c89240c38d0a1f7c29e878b09fa3c3c08f86350cba1dcc6d386330a42046c08e83750b461dc40a9800d209221242f1806f02de43941008f11048611f430280c30026362c9a8838b25cd090e2f282430c32024c6af912517861c04137465d80e613ec872426f8d561ac413744fd8a7a1f7c342804b119612ac2218d2909db1dcc233414f829e261c54c89fd138a28f42e48100829f0fd40a78f95147d053e1fa8f99163225b44458a011392262c14340178ee2053c4a68c8d15862b242768aa51aee2a5c3ba8a61002e1dcc1ef4017829e25343ba8a61159e0f0c2618a3315862b2435d8c8d0c5200340248ab10b921dcc55d8639194611ac00b44ed95862b3c3ba8a61029e) (q (ReplayFast.packedGroup 6 0x10f22fac051006a17d23f3c03500a226123f2c03500a236a2143c051006a0a1a3f1c0351e611f6e01a80511eed1f5e0288e68879b01441e6454f806a153a3eac0351db100b601a805100591d6601a8051104d1cce01a898887b701441ed46fb80a23162376c0351bad1b66028803510211b0602880351b551a6e01a87ee801700d40054663806a1fb232ec0350fcd193601a80511b75191601a87ea8adf00d43f24561806a01445734521806a014440944fd80a200d440744c5806a01443f944c3806a01444044085806a0144042449980a21fc2209c051101501860288060881b014440343fd80a21fa21ccc05110050de60288dc686bb00d43f14351806a014460e434994821144522433d890a030a0a4c051006a294454a898314763124532410180a200d452b8a6b0292263c520810115710c0e01a8302846308c455b42d593b63382161c72b138d0a8e3b1912f05d508c631b8180845f1c8c81489630f9506065418a47188a29c20b1d08b1505058634484a282b32b345418ab714e218dc626413d8b922aaa01dc5c915c500e63bc877b1be100de300865c806b00dc01a86371c8900d601c80351ef2241442d803b139a056409e822f136104f60ac8f7900762734482889111fe23d401b813d02c234744e0877113ba1e2c614868713a905861a0837312e1056616c803680771dcc01bc9d9030200ec4f0813d02c227146ea89b9069e00da01dc159137200ec4ea834f02c500ee0ac89b9054600ec49e906a807704f401c8035007621645928bb317a619d44e889cd0e021b7c3b1875d05a619f44d8835104610a8e29e82a283ff18046e64159830205844e281ff05460564724813d007243c45e289d10e021c2c4ea853d0cf63c220ffc9cd03fe0a8e2c889c083ff06040ff8159868205844e280fd027a30240ac81b30c0a049c31984990b0105660b089c501fa004c0ac89cb058505665e68ffd02b107fe01d80391a0906062ca89ac827b06044da813d13b205844e28039007607fc682834106ca0d8c1a789ad136207e44dc4037807200dc3c0893d126a2c9457e90b91ef107fe4e681810ef626d20c0c18113c201ac4e4813d13b200e401d83591a0a1e044e6893717121ddc33289dc830304f44ec8181164a24f465f418183fe2f245c4813d13b2060401d8039176625845e98f79139a1ddc4ee805100ca0d646128af105aa46620ffc13d15ca27620c0c03900764caa0b1c03900761c2c72a8780827b1dcc4e6815313c21f7c09e89d482c305844e48549007200dc01d858713b2058c2bb88db164a2f4c72241638bd2054c00b4161801a39f20acc359136904f6228877113b9027617d8fc0813709cc1358147027a131403a407b8f1a434203cc07715e61b0203bd0470f21015649981ff0d5d014e3ba8da080a302745078181013627a404e8a0f00a20de44f6837313e20bc41be89e506820f0c0b18ad3114901460ac809d141e01dc03c805300f6014402a81530fb61f7c50b8a1314161dcc22890fc82b30274507807700f2014c03d805100aa026c4f4877321fa054c50b878b0d0e1dc45058451142504563818b66813b02740ac40a18d722d9a04ec2a313e2027450b83f502290276050809b13d21a2429e809d14261f741518b6519ea027c2098b23032e336204ec1611746027204fc7d91a3233dc394840c813b0a8c4f88161013e02742178d8d07ce0fd44fa8a170fb233dc58240a182c2027c0508a0b0692284c3c0893d1282248c3fe874702c61b2c19e4349854627c40b0809f014204543c083e907ea24f44fa8a1712461f4c3a287010891045615189f102c241ac5d28114811b023403a431b866e148419f42a39ee60a8c0b0809b13d203f46958dcd0bca180c3008a1700260c6c1f38e9702290c560f1865483a70dac0fc41618682026c4f48365069e0d644f289f113da07e47b941598b2227e204dc161141e0d8c04d89e502c21654507409b813e026c0b08a0f02b2284c3c0893d10b208c410589f1040625043fe81d31ee50a8e2ca89e483a73ff40b189ec82b3074c0b08a0f02b2077c6ff41d38ef227b20b0c16103031dc4509416387862e5a0b0c2d904460c141aa83c3172e229442b87730dd905663c08b611c0d053e741820717a6144423c40b98172173c2e6880a81731e543c883c70daa202a031d1f1002f018c00b8771159e0b641e180b9001a2ac47c5894d098628cc024894f12462374564868b02c21dcc55d86cb20762e7422581d111f23d1c12a40638ee62aec54b800d0c6e06041518aa501722b24031877105b22b3c614859311e628cc062814e80c72a5c00b837d00c502e600b87df0cc5000e26886fb01722b340ac8bc907720bcc27e8311062a292c0e98ddf0ade2784013800306922e247fa879509ce058c76e85610c8a3ca20acc6fb09a202e4566830504460564972839882b31bec05c84d1159a2f245c483b9060a1e549728d5081732e240ac822300ca02e20acc15917120ee43ca8bc9060a365c1ae83fc81732e247fa83b90f2a139c18a802706920bcc35088a907de2e241dc8795062a225c86a91bf037a168405c4159971213447fa83b90f2a139c18a828b004e000c1a4889705e627641f790d5237e06f40ac880b1006245c6b4828b0c9a1a6c36c465d8c0a004a2b0c315004e2e247fa83b90f2a139c14583491006) (ReplayFast.packedGroup 6 0x2db44a7892301720b7c22881171ae20fe41fb8c711d9e13f43a286d11d6d23ee01480250ac91d3667b874c90c31f94181477194a2034451146298c5232b448e45c3827620bc2b0437b8ade0dea00ec7710039158e179856319ad16de5f48a3a84a712d425782591195039e3228860803b094c47d87df05b21a143c5833d146214f4073800d003a150c3b98ab90c6e2b3c061837314e60d1c1788b8d066622a41d68889150a30dc0708c090afa170c2f280131b1642047e491bc8ac7256c2a1886684a723ec1298ac701ce1dcc55c8acf001a00742a1856304461dd452f85b706420dcc0628d2b146203441ab899905e62a1484b8040933318dc454892711fe256443d88e117a22ce4480802112a916de3ba8a5f01ce003400e85430ee62ae453982f10c6e16da2b1c8fb01ce1dd452f877315724a445638a49001a00742a1848b159e267c6c4854711ea12347358f131d26113c41384948a8f18dc47f891f12b2238490f87b30bde13f463882df1192367a129c00d01ce2b3c00e8aa3158e23ec3b98ab9133e26644ad895911ba32342c48a310a8e2f5c101846b04a629243ba929114be129e5b185630929094e345877500920df412882531862129a4ccc0e7003a2b3c6c489a49313051c1d14985920225ac2b048fb91f645541ba8a950b0a03145514983930606ba47dca730ee6191c55c8985149223ec16c498581ce003400e85430ee62ae431b915514e6121416c82f10b6f219c4ad85b69307130c42048cf8a5e018446749739b9a2b642f2846b19c525c60d28bcc92d32b2c55f8ac50c7e1c0c664496190be158242dc16d12cd209e06580d311951fc625b87c88eff24dc49a8a1915fa1fc2388c34f14dd196e55d8ac313ce2b22277c371234a0cea14cc41310e1064e0c9819b024d094e128829904a50d361b88d6685631dec55342358d1208d2121c779147e0884556836315561e0449e8923126e2e2447a8aa713162abc3658c7118ae141c6148eec8443054c00ec01d1256005c1218a3f0ee62a9c3bf898b1bb22abc5bd877514aa077c1798355104d007600b8243147e1dcc5538961155e196c3ba8a5504421c4461e8aab0fbe3c1435b801d080e101439280130a6a0ac4151401d92c22abc3b98aa7002e1dd452a8243147e30f45558f050d6e1c4411082450cb60d3403a826b1df213bc00e89670e4e3d921a6c961155e005c32d8243147e1dcc553877514aa30f455582210e22030c545816d26a226ac10f833706ea164c5134221802e2584557877514aa1c441a687df048628fc3b98aa70eea295432d8961155e3c1435b8221080e101439280130a6a09d415142218fbe34bc1d083a304d609c4110821f067e066c3928b9300250d364b0834c8cb70b644b087730cb62aa45578243147e2a9c9078b1d129e2bc2388c773154e090c51f898b14d2176c42d435f8e2215821a6caaf002e1dcc1af42438ee20d3451384851556054c00b877304862a9a1a6c34d05b1120685587b4869b1dcc553898b01a2164c54581530ee2005c557801514d2424c3ef834c888f111c240496587fa1cca4b1c56f11e125863bf8dd88903120499649558a42252e42782149273144c1cc46f58dea1eb2008c103002123b62028e5e89b30f9c82f446f881211bc5e744b7881e24e2210c15508550c8e27e8eb6845341a4530400184fe18fc3858229064631b4000890b1212323448f8f4c8647256c4ae8c8d12463d3213fc63f0e162c043d9895b12b23234484866f0a1206fa114c70b129625546368001121a24244a7891f0f223b843a0400191da10840c78521109e131446385610e1606fc8938001129a253c6468baf1246314c3c087430646070c114821480031e4c3c8816504fe13642ce83fd000212da4aac95912ba2e2448489230f2206fc3a084d90a5d252e21088ed11920fe427e44218e161ed45df895912ba2e24491879308421d0a476c63f0e16252c4ae8e9f1d520acc47692f692971c2c4918b250e860aac62949458e1624f449a892316da3aa43a1408f8c52023a499c36b0b0e165454e81f9145524c61e8846c923b00ac3c84917959a459c55d408f811e2afa488c70f1e7924167a590f90e5e1cb462848f982c6249a478c6c90d8e0e62476d355123d1efe28c87be91cf191429048e396320d7246dca530a9229521a1c343050e222c3f548cb8ade0e62462c453169219441458802918323fc5928b8912ba019c480826f89fa0e6205cc4511481027608585e904de2aaa01ac0350139014602880b88d63014435846a180a21a8245ac0511db9206601a80511031163601a80510b19117e028845e914300d40288f888b3f00d4028859e82df014401a816e834700d402881a28a27014401a8512913f014401a8cf290b7014401a8c6481bf00d402880de904f014401a8c60902700d402888e2902300d402888c085070144141479780a21e5a184c03500a20c2206ec05101b9203e02888c48923014401a84909017014401a8e2c892b00d402884949013014401a8b0a882b014401a8414900f00d40288f1e802b00d402880148cf3014433c439b806a01441cd4155806a01440aa480380a24b3a3f9c051113d1fc60288aea8fdf00d40288f288fdb01447a447eb806a01446f047e9806a01447004445806a01442224757806a1d5a02bc051006a015a21ec051006a))) (q (q (ReplayFast.packedGroup 6 0x342c5348aa918b618fc2b883e2857329ec49b8003155e0884556835905e60eb45e48311185a25043fe893515fa2db44c58d7915621f74685829d155229a42a58cfd18b630bc5ff81bb01d6056c0b5866310810a9607882e110de20a214ec7d116f90a5e46f8b2f096d095640c887f111602242ab87ea848b088455681f90f0108ce1108781155907e61108aad06820d8c1a78a3f03f229a2113c595144d07a611081831559079e1108aad0f0241ac1a0835906ca079c534416f80d60884556898b0fae29a40b789370f020d041ac836503cf295451381f90307161c54c416f80d61ebc5c480031aca29543bd816e82f30ecc1108aad06c6008c65b416f954e01ac55d40458c6e2f4c15c8954803b18dc385895b12ba237442b8c8d124619541198bd70e8a112c0228d20801b003400e415388aa113c47a84951e26209a0a4cb8911363f12094cb8716a5049e51f806b1495049610983f10651045e08b822112922ab205fc9410ffa24d457e83f3017e10aa08bc221155a008c2e985d113161e3c36986cb022e0ff4553884d0f0225043fe80df024a1dec52a41258f0225043fe893d164a24dc5e48991061e3b9c17a8b17042a19c208bc5d313161744369840d108a1b2c1108aad004607a435081e505ea0406250855b15bd037e39f81a3019b10a40c18430818f08842ca8aac81030d8c1058ba8804703341b182df0f0225043fe80c7127a248c06f88590046020416d8c7107fa1e3c41e8431030616540d740c7878e4bf2040c3630f0224f449180df05be216401189410ffa24dc5c480c70102060c218878f078a0f0c62b8487081a211424983630f0224f442c893711ea0b7c63a8233040e30a40f340df8da210fa011c023004e08ca063c2bb06c61e0449e8923126e2e240638c570da60ff40d140cd86c61e0449e892312821ff416f84290f1e31c462b8507126e2e242e4898b0b22121a063c73d0a0e1e4c27e83c5073102e60d78430813b1cbc30b4077895e171c2d4405587ea037a029c9011d9e13f2006c7750019013e16e8c1a808302b4195403380e617f2010c0130c0206da006c0410ee60084029804f006601dc3ef82d90f1a054c00b800d0442172402a83750f1601e405c809d0e4a025c29a80c7178206d409481790c69031e35789950ec5027603c8619002602740da87271782478c34086ae817300ac48e8125129a323465a8453234d027609484590c6615640bc91ac80f306cc07c812680ef0104029802105b21dcc0a98017001a088403b80fd00a901de00682210042046c020805305b21dcc0a980170afa180480280558b92150c3c68149020218dc2298054806700840198053021a0b643b980410f1a054c00b800d01722b8411085c900f21e6c4a3811707ea26045b683e714d626846df824480a700840a98017090a00cc2288021090a00cc3b9800d04420df416c8153002e014c7e5894716da2534445898f0a86268454d80c50fd629aa029c021090a00cc3b9800d04420df40208153002e1adc0158d7100a6251c5b689a10f662a6c2f280c50af615f49638e57088e3dac15b40538ee6003411085c90042121403b803280431dcc02087bd0ee60084020878d02a6005c04e8053018e164c570800d0442164c2e482d900821f7c343878b06ae0dcc21640c7801a08842e4854305b2031c4a688d510fe159432785b4818f0034110866505b1014e04e800d044217242a182d9008224bc2b288d500a5027600682210a860b64020877108a602747e5894d0c6e0a9204ec0410ee2114c16c80cb01a6009400682210b92150c36b86d507321f8c02acadb00a5008616c8041013a003411085430b9200844a6805481870c4c43d8883124e235c32585648043237446a887f11f616dc0ef80c301a20d6c2b28021062e1da406683c9100d030e0ef88fb144624bc6f285651692113436b86d50c7a209a04ec77300821ef202ac6650441014e4a6866480831dcc0a98017008224ac029833d05b20fbc04e800d04423e5402a8a24813b014c00680c30441014e0a980411256005c0298da5008224ac02982f3013a0034110878d02a61dd498780171f16253443f8b89184624544d6837d018a37c2029c78d02a6014a04ec78d02a61dd46d0878d02a6010400b892b09a22564006809d1af101562228589130d01063c681530082031c3ba800d044217242a1801702de1a2c1138077128e2db443c829706fa012404e91790c523b2c2d482e3095a327402a86ad053a095214bc1530f1a042c0a99017002d05be0a980170f1a01040638775001a08842e4848b1b42269c019846902de296a122ca9b187a28f20b7cc250786253443f816f0b1216d454d81df147905be6538a1b09a628a2063c00d067a14f43ef8775018e18ac31981b70ab249140ba81971f0d031e19e87df0d0a1e2c0638775001a054c30c8d5f033209144248f02818f14f404a81b71ade41ec6c74041801a088402080c38fbe054c0b786850f160d0416c833d0e761dd400b80c3044617242a18c25078625344a98b8911aa21fc3fe89ad11f60a5c50f8edb01a216d406385651f561d64227837a82df1f7c84980c280831e343ba800d044217240a9801702de36846128b89212e26b46f88d2b008126b617883f51c4105be16c800d044217242458153002e269c4cb8ab502de29124d3cc25128e) (ReplayFast.packedGroup 6 0x3434771417b833e102403580a1039a05ec19f40a1874202841d4417b80d610241b98fff033e099c1648013066611a4084836d023200661ba817b16aa00645e7446980d610241b98fff01fa00342344333801a2b2c035840906e63ffc1b8882a833f067c07c8105066511a63bd8384833f102419f8459221e1aa40cf8fe888b30034204833906820cfc1018acb15821c0460991b4811b023435744538812111e818843f96461f3a218c365146505d6024868900d614f459186330c5612ac0ba84f70bc510b605b84b5095e2182211c2f91e1910760358088881722944ad815d085e2e7c4808982879318dc78d8d64852704d41cb41cb83960a4a1bec96104bd0dee2d88bb286eb149428c862c82f705ec1f24373839a06946a0433d9ab201d216ccecf13090aee179813510ce33aa15bc025004e0c5a158c92b1505005e00b8acc852f12d425788ca84ab352c35986af033a147c02142278e123cf2110c3db05ee0dca0fcc2150386002461a41e984460e144568c52808302c402041b787de1f54211882f07fa09ec7254179939612dc07e8615180505be17b8644827719c433a864108f1045e26188ea8203444c15b40c78802321a050c16d003102261108aad0276045c52a80a114f605e40f483590f0224d457e893717121cec0b781b714d2031c51381f9155e4d4c55480890f9e40dc5f84089822e29540db8a6904422ab41ac813b0f0224dc5e4816f0e7607a40508a7b126a2bf40bc81f9155e0224065900107860bc44a087fd17120f9c84688e302021e520fcc90521f23d2c8ac83e7166a32f461b41b7836e07a20bcc221155a05bc0f4817914d237341134179956204ec1908296822f05e409d8a690ef22abc08b82b082f307e43bc8aaf04422ab409d8a3f06c61e0449b8b8900463334554817914f607a40b7898b04aa2ac48878bf11f4632e42048ee30d4e34bc7ab425586c61e0449a8b6d127a248c49b8b89009e1c2c37e80670f6a1ecc59c89651b7107e63bc8221155a04ec0b78aaf03f21e0449b8b890ef62a9c08b8d6508a229a453d8ab106d6443c7ff8701192d091629083010c89060e1fc85f4827708845568183027629a40dbc16f1b9a0cf20c6c53d036d04ee555825514aa088455685870b2a164454c8a27151614f4122893717121de4557818d156204ec3ec85bf13ee29ea0c6c221155a1644545858715321654513824512821ff449a8afd16da0d3c1fa8bf71fc622844be818d085e02047f682d3147e080c1bb909c84ab08845568aab04aa2abc16c80a114f614f43ee816f04422ab42c3859519b218ac54c8a27036a06cc3d490970afa1d2c4b3846c84ab028453d8221155a0d3c555898b0b0e2a6412a813a852f08845568a69069e176c5df42339e7e25520b7c1e90bca180c558816f1556326411942438ebe18843b041e78086069642d83a882df05bc01b86031562088455681f90bca2f141bd8b7b1f9236c20b7c5e504422ab41f381a503ce025c0b78ab106ea18620b7c2bb1556079c207840b14d229ec1218a3f02de0a5c553416f8eee05bc557429794f6028452a8117052d090e55580a114aa088c0bc8aaf0eee090a15dc1e707ce0884556837d0f82103c2058a6914f60be415d8a8b0a7a343c9328a3e85770884556837d0c060aea1bec1e7012e06942f2861904422ab455883e706eb0dd4534834f06f708845da8aac86eb088455682cb080a29ec0508a551ffa089a0f3c3e70bca08845568b231562079c6e88a3e83cf2ac42f28b9b03cd0dce2a688a886b70f9c74f433d818e289a171c8e10be9026e29e867b0eb9023604686ac80af21f402b8c6a811b09c4135809b00261304406808c846707e411942d98b222a2a15dc58b15310ae636a83fc85530bfc3ab42978ef22aba0fcc29704422ab41b28a2703f2060a152c63711c2227a14bca5504420d6455641d7806e373209dcab10fb21d3208bc221155a0d3c4c586cb052e04ec3c08b1d12462c9410882fb126e24d481d8b471a6a2e2457e81d706520fcc0d182a5022e3df2152c3c7083a0ff426e8746852f0884556893d063a079c51f417f87e6158209dc221155a41ac49b88f5069e2b8c09d863709a904ee4c58221155a41ac49b8b890d962bc43c983c5069e2b8c0b288f5168e008c40140c190b60e82056c7d3195e0302050c38705c624dc0018aaf01420f9c5bd8ab121f207a2050c3ad04422ab41ac82e312821ff421582f3126e2f24188815b015a36cc2148f61185a225c4c58393190206f40bf80af0552138c09d88311066211424c84c303ca14ac38380a0815b0eb41c38221155a0d640568ab116f6043c66b8d7905c624dc5e488970db108961d682f3114a228c43f889706220e4c64082b5031602bc0ab85c2821f0d645d540ad95560e1c1108aad06b202b430182bb153102b655583ad05e60e1c1108aad06b20b6414b8a6907d20b8c49b893512820ae405f8bc915fa1ff4616831119fa316c7b084291e3a0894056810f05490b8e1108cbf15590a5e1108aad06b20a5c55782db8006300216cc221155a0d643c089371282000c3fe8aaf185e0a5c53442bb8f020ae615c82bb04422ab41ac8a7b05e60eb449b8bc9062225043fe893516da225c5588b7b0be610a42158c8102b61f540578e40857729ec49b8003155e1f742f2893515fa08845568359052e)) (q (ReplayFast.packedGroup 6 0x9c40145bfa3ca005a056c09f015916ee01386a08b731a2437c45b78e2208f22d8cbdd04d901f6145807c83f71f4c0fd458b9c1e08f22b8d207046115b658a82768abb46441584559a40a09da2a6d2e5002d152e87a82768a3f065c0b94519a18625c426845038b72022227bc5bb0111138e2038338884b45dc04443b5897a365c1b28a1d032242621c8c0a306ca287425e834117e2104468140a386ca28746cb84bd014606466e6803704361342051c3b514a60d9450e8d97097a028c8328eb302ea45fa051ca5309a60d9450e8d97097a022446d80a314c2006c98781910cfe23fa0c8c365143a028c530801b149e2964111832117e629440c881758d121be43ec81748323296431f8a5b0bba42bc689866f236a3454664894d12a6140c155841f084a09744338955072217ac2b68190814729644d2895b0b163234528804918c611ac0518a5b215e00021dac365143a12f41da909889a7297c1ac823089a303f41b8833a83d3070c271400d801a07a2260c00d1c6904a60068128897b003434644af801a245a250c00d11f1124e006896882c700340b14489801a1ac20acc00d02b1121e0068e66807f003401f4485801a2852238c00d13fd11be0068a0c870300341c04325801a0c92064c00d019111a600688fc88cb00342444461801a12f222cc00d0c1911360068dc2886f00345a943dd801a32521cec00d0eb50e160068610870700348804375801a46221b9c00d23b10cd600692368667003489f432d801a4b7218fc00d268d0c66006922485df00341c242d5801a1f82162c00d148d09ee006899a84ef003455f426d801a29c211ec00d158908c60068aca845f003454941cb801a2a820d2c00d14b906660068a2e8303003455b417b801a1a3a0b8c00d0d2104262d485af03164022050c00d04610246006877c80d701ac2a1808880db1c8c3ec87c7001a0f9c39187d918960284084806b0112069407a8d0b039614f40368a7102c62a845418ab70a9218dc454818111122ffc10f8a2e80db1c8c08480a10fb20f9c0d280f51a16072c29e8c4b00d60224036897f150a29e45318a7d0a920d3c31b906b011624dc49e8935171222a459282fb05fa02443c88f170d6e1b541cc875d0ade1a2423a8a39064e0202048c1a501ea01b43ec8d0b150a01ac2e4808880db1c8c05087d9034a03d46858c4b00d605c45518a67012201b20b8c723021202843ec83e7034a03d468581cb189601ac0448549045e171411e800d039a01ac04485490a7a0f9c3ec86350c563b940cc8173164605c4687912f07061adc74d8781126e05ec47a8ca5063d08f629e87d90c6a18ac0da8b23178244ba117c22f05f214f41a78ce1157218dc21b8fbf1492087c518422f8a7a29cc3988cb705aa073410fc6890d49072e6258695039501b60368aa283b704cc1cc41cb801a01ac04481cb021a1ebc0ed81e7043e266c0b18aa115262a0c5658ab70a920ecc31b8af7084622a449388670426084407680eb114623cc44c8c4f07260e54099822f10760e640d7827b084d08be42e856f04fa113210fc22f0e92087a117c6b50c6e162c546421f843e162c53b86931801087e4f58ade83cf003456a41db801a2b541a7800d231201ac044899b02c62a845498a8315962adc2a4847107660d2c31b88a9124e219c47f88f311322f4c6278395042204cc46241cd801a43dc0ed8a708397003473141a58e461f6430387c4833f24dc178877f0d6a22a20bdc93515fa24dc5a28d9905dd04f60068bb882131f6439181090aba33ea084c7d91f0502863ec822e8047364c4b1401b801a00643be806b0812008c050801b06e63ffc1b68319087e2f3c237819b0026148c19640a180461024035809703ce0b147ff810901420db418c846e821301ac0118409012e079c164813c8143003400c877c8047102419f806b004607341d480a1013e0f72011c00d00460064204833906820cfc101821f013e0dac21f870108b203044a6920d2202459c8fe40c1801a32345d787810649008e006801908120ce419f82c507420c643be401b866a04240604019813e008c771840900320cfc6a082c504ee01bc03981cb1aae2f3c19c806b07ba119400d80131fa608f4333843f0f7e1182011c40900320cfc01181cd058a0e7419a4023813e10241d480190672008c33b837107ba10fc00985250a46160c0b6c00d1351008e04f8409075204ac1d58019067e067c0d283dd201e443c2f2840900320ce41a0816d00d61ebc3bd8749004605ea0d2c40900d6025404b80a1043d067e20483a9067e01ac1ee80a1254e102419f900f027b180c8874019881201ac00c81a50741006600c840900d604241648d19001a01ac204801902120b24162813d07460eac7ff910f04ae05b4301819f06e226a20cfc00d068201ac4b480238f0224dc5c4879500461f0a09ec01900d604ac2048109058a3ffc1a082c9221e17940b680890f5e027c3018e8d1f5e1d241b6817b0f0224dc44d85ab027a008e01186ea82f700340358089157e2b148808a07133a3532084c33504ee01bc4b34019881201ac084826d003104268b680a080331dec591910f04ce01ac20483731ffe042407c81190032004a084c09f1646443c8ac8735202a04220b6c00d02da443c5658603240d05b6204817b08b205b45dd833482db01ac4b3806f02da) (ReplayFast.packedGroup 6 0x2f2457e892711460ca41028541041a072c17085f9005e109a02ac26d031212f4057841d070a09dc00b8649219e0694178827b0d921b1c1c1828700aa005443f8df31e7e034c3f740af822a02bc86780ba815f084408a82310a8609dc136827b0e761ddc04f87790302121c00b8385034a12f436186c505e222a44938889114621ec44e8c371bd60ff441e886b015e0eac061c92502d60aaa057c09f070a09b43bc81a50a860bc44548889186e21cc43a892710f623cc25e80170eee06043ee838704f61adc3d685c50bc2067406182c5015e1d4c0e88b49045d02be13d826d0302069425e854305e222a4444892710f621cc43a80c3058a1b0c3628deb0732208c416889d040623441c0822f08d20cb42b2810d0b0a032c05785ef01e1030e36186c505e237ac1cc882d0a86077c10280c30ed215120cec29105ca0672155caed084e0aac170415b91aa056c2b24545852e3dc208ac545002e13042a285c90a8608441c38277002e1b24136827b070a27ec3da83c712b223c441681148a8b01ac04f821088e702ec03590ce84b722644ad825a8423062425e81a504da0ac41f4827708e61184118800312b2151420e8543000622243648649075a09b41f4827b1da210dc31f821107c6183c43d80d30c1640022a2cf35002d11ce1588189034a0eb425e826d07d2058c13b878d08e6175c3bb90d1090e1b0c36286630a8a076412e8b5f1941198e0d282b10622183c43d8541112a072c19a85f90c9d151615881a5075a0fa413d80d30bb60e646f98545105a22642118e43066911ce3c682b1031206941d684bd04da0fa40b1827704f6150c31f860909420aec307886715ee23fc43d80d31132084c1088ca107260a2c34c90d10d86176c1cc866f08e613f20c4c77b0311096e1ca8393026a04cc34c825b07321eec2f684fc8c9f04ac2de464b9bf616f2305c1e5108a1fca1bec2b306f917ae3f38f34820304042be45ad898212122a8c2f10562006c136439187220ac226fc4c108e1133e256850288a721e462a41898ef21182057c54310ce23944ad85a91bee1a5c057813903121eea1dac60b099e004a1c8c2f305271de40d2422782c6420a107c3ab072d05a638d871d0d2e16b409a813304dd051e34c82930fb503a644d80e9096a16a2074c89b115237dc17f87e4808328b41d98040817709dc11e86b90301028e54e86b9153501ae13b86bb047901061b2822c807711e445b88bd0cba083c2624019808200640d2864b0f0224dc01d8169195e028c5a2806b1151028e01d87d300821e943e48f25164500ee325801914ae01040368a5b14be069401d841c8083006452b841d0146010405d809f028d02ee20e8543034a00640518781126e296420e8929008202ec04f8a4e81770e1c14e8b44808329640d28a5702d225dc52d8eb313861e048b38c6b126e24f449a81bb11ea2424491806915fa01647cf8b3f06fe31c40f184b51086212c42e84fd0ade085412f813507da154417e804101d202ea051ca59034a028c11387d30c9d089e0d284bd015a028a0a3ca59034a297c051930f1952310200cc1a5003201b40a387770146297c0d28a4f083a06162e48ce0828f027c00c4115913610e449482fd052e042200cc1a512ee296c0c2877714be0ed4527814714b2028c00c90af0c7e198c3c08115149a32ac1e383c5126e24f426f890912462c94209869f044e34d437f4147876a293c3bb8a5f030a069452d864912ee107434a8147097a29343c08937127a234c5c4889b12462c947f58d350a86161c2e48f8b00ce1bf452983ab0732103430188bf11660e443d287cf17e22624219856f0bd615942c8845687231e946974147876a293c3bb8a5f030a069452d897708a62fc41c88781126e24f45c4889b12463fac2048695083a150c2e48f8b00ce1bf41d58399179e34bc45f812b028e16ac2d784330f410ed63bb8a5f034a10742e483b519c1198e52f81a50d2a35340518ca88c9f10740d285430c9e16542c38a1d1baa294a327c4bd1a2106163bb81a50c961e0449b8b890309192e1da81a4830b25043fe8a5f0c9617947598a5b0e1e1c3438081a50f9e0f9c0c28453149e4c3c1da90271fc1061638085e50f9e0f9c4a087fd175e297c4bb841d097a172440787910ac21cfc0c2464b9d661c0420e909514a6180c7a58a5f0c96052449b464b834a16543c08a1d0c53373425e41498b92150c0a446198a863c6c7c5434b93b609b41a582c48c1f0bcc3c444e18e8613843a24537a12e004a165cffd0596272a252c1b50bb218b20a9c049094a3b5429b853301ee438402140298052054a02cc05b00b104263b681088aa715342a940e583560392046cff30119000635d80008bc701bc696459b8b3618622e0c59b0bc502262e080888b7b16f4044414d829a02220a1c143011113262648088828b0514044414b82960222305c60f011117fe2ff80888bf717ec04445f98bf202222ecc5d90111175e2eb80888bab175404444cd899a0222267c60b0111131e26780888507131c044405980b20a0a310c2b70cf10d0e1fa8342829f00240a7403f86ee00fa193cb4b064d18563b588e28c2300a440444b38e0a12ca2f5c5c90f7103962f580e48c1b0d6467845fd931a06022eecc0f04f501de2a180768bb70094413423586da08d2013c0271015171e01488068b87))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc82f40e99b9a34ac0b9862e812b00f435b84610fba1eb404a809701d2149430080d5027903a629a87dd0c55025623087790d6e11843ee803d0f5a0464017829d0e72025406ac53d0ec61d7414d868905d502560178461053a046439c8013002e130435b803d0fba09dc0c086c50d861eb41178469012a058406a853b1a121d74203824904760cda06ac29b075618fc870807501aa03a40d88177033208dc11c812082c31adc230803d0fba1eb42348095030208bc017829d02321ce40098017098209dc1d586c50d8618fc14a87630a76438406a80e9033208fc1208078823300bc230829d002e130435b803d0fba1eb40c08277012611a404a877904361adc049822f0fba0a7400b87ad07561b1436180e921c20f5c226853b066e0dc477240e9834a18fc15882f301aa06642688b85039503560d282b105e60fbc13d8c2301a20d5c43f825b0cc502563ee8181058a05c401990e107b20ac45bb81a481271f7429e912f012a1d4c3b182cd012502563ee853d225e0b9c15f80938a7a1f743bc833f066e0bbc08c8634807b00bc049803d04ee081406a80170bae17142f085df098203a42f481cb0fba02540ed40e98c7e150c13c87dd0f1a14d427f827b0d6e062403b82b10eee43843bc90d1034a1b0c17b82f501d21eec1f383f707f20e8c244837d025612d4598890f1bed03a631f854304f209ec4ad895911aa226c0cd85a9052212d43b185db0a46159424a844b08d2058416240778a860fbc3dd8959113601dc074420584ee18fc06a8017098200f42eb85e104f21f7404985c50d6e179428b829105361ddc0c086c3033625643dd83e707de0e84158419b8a8609ec44d80e91bee0ac409583a6807b024c0cd861f0c0200f409e419b84ee00bc04980d508c2005c260819b0c4e00f411780970b0a072c2c9819d83ae066201ec2770c7e035400b84c104621b1c3648461012614d427f85c5005e09ec33d8485028223540ce877b034a0e0c23889fb07ce0fe42ba803d07ee17d41a68589033100f627f809704f61adc162803d21b617d427e87610a8223c429180d31fde128a0cec5c509fe150c433877b0462005c98c81a50706309417b82f508e227ec4a785ef07ee24341be8489096a1a8a0cdc63f04621b1c36480170a6a13fc04b85c504f61adc2428141191a066c0e58bcb045e19ec6b68205033a0472102c5c5022a24b486d83e7033a27ea0cdc095033608ba04ac095181203f40c641db812e075c237419b891605a66e6846e828325344ad85ea81ab024c29a8097005e1adc20e87d9053a1ca423087cb0eba19f403782a28127035430d861d0bca171413b827b0d6e024c2fc8603006e150c00b81690bc209e417287630e0218fc0c4877703021b0c0a041698d6e44bc00b827708c208c42608d31090a25641d282c922b5024e06a861b0c3a17942e2802f012610742eb811502d2005a049c2770c7e072c2a085e504f61adc0b580170b3613040498b8b0ec61d742c2822f0cf61a24230818105d6062436186c50283050415883ef01d241fa0b5c02f0d6e0a7459184610e56026c05740d5805e03541068016828f13ac3ab4073929a251c154886680df01cc03785c081ab05ac06a8777046219240e585c5005e09dc0a385d5022a197c01782770462051c0b485f10be61ebc4a688d50b5a150413d86b7089a3be40a58013054e098c27e804311e20a7c1e881a501a615942c2844b185608ba0b4c2310f5e41c4158844d1df2052c009826300860eac26f41478a8209ec2f49071056211340a383ab078e23c40b4895911363da42d5416992d6167a0a3c5e9023a1e54229894681ab05ac0e585410b8a00bc13b827b08c20604243829d0bae178436186c5002e17a40c4814105620fbc07482f306020bfc4ac87bb0d321c7438d816911ca23a446a887701aa0e5c0a381da81ab15041d88797081a171c2b088210aca039406a414184ee1b14361802f04f611341ea87791df20e840d2812b04ce098c17b82f51bee004c47281410336235443f84330672176c1a08d1f0921062643388e50b5616a4095869721020f9c1f78ef9056105ae017816b08c234ac6e687dd031a11ba0b5c777005e171413b86b704621b243638189022a081400982a702d6005c31f84c1090a11342be80fd03320aac16482bd0af611ac10882ad0c4a1d7a155c27b19ce0aaa156c63f054e1b1c364827b0d6e084415582c90b650aae98c863f0a861b1c36482ab17660b0c15687b285871b242f685ef010a13f443288f11de60f1c03380cf035a253c4a88815121a169c35142ab8a8623fc46085ed0749084613d867b0cde08bc46085ed1205081601785c5020a0814106c7d90fe108161188277002e1304242844d067e080c0ce8cb30f2906763248c9e83131714039806f0b8234ac20e80170462159c13b8013054e130431f8485089a098c1d083ab06de27ec3ca83f9129a17d4646888682d712dc16141158baa176403a40bb8952148c7dc40af8b0a08ba02ac14b0bfe16f2017c277015e1074108826d0d6e0e140c481a5097a0bc402a84610302121c05d85d70d721b0c36287dd0f5a0eac870853b005e37ac43d8afd124e0cac2a080e10396030e2fc857c805f0bc413d839907fa20f4435802f0dda219c4548927114a222443d832901860caa017c2f1083a005c0ec8ca110f6) (q (ReplayFast.packedGroup 6 0x1eac17b830d03be0c242b2414d8bae0aa415e85f90b7a083426383d504d6052c009814d07420b3c95942eb8e161adc3fc903a858704f4155cbeb0eee0b0c75191ab07ea0f9c2378591151a0aac532893d032203f44e588591476365c19f8a5105be077c6f342c99356004a155c78120d60aaa161c2c923562dc416142e5919e1d12164c70b1d450b0e2c8906b063a11bc51d819114c90afe06e852f0fd21d1a15ec5f90047175c0118283098e438403a8177028a2b42079c42b0ef203ca156c17d120217e42eb82a90b7a0834141814500262bec95c8074815715643bb80aa8547242430481bf04b312b415440ab815609641518005002e0ac4234818107de43644eb42a385462fac8d5846f0f021c142c8897905570d8c1ac8a651476074c52842a3926e23d4198893516da24dc47a8b2d1d3e3a9c94d42599d4608f2055c77701550676819819c815702ac00b808f047a09dc0028259070e11a40c0848713ae23cc47a8b37123e179c35f84ad05460694154854313ae23d448f88f3166e2db475882f5031d0aa62fc8022854702ac13b823d0302005c047800508d2275c4798b37167e095c5b6835b07a502ae902877701550a7e2978db881571de414f854d01550a7e3bc8ea304b21c142c88a5106b225e45e28a650bca3734899429b806a148212cd1ab0279063e6368e9f0e0a3f7c0c78258815702ac32d416f85ea05ba14ac13517b50a461f58eb8838307041ae800b0cba0b7c48c81a30e86138436e4271920e22340924117822e17da133c283011a0222114ca530bd208a2130c3651bf9096e62e8b6884b30df459f425395920fbc5404251a3962b22124c76d0b5d09061208a9d153e32ec53c42418bd225b46bc92931f5a2a020d0c1ed0341029e128824b0d12029a10cc3631495068610c8c830676092c0d082c1083108fe34d885082ff0fc40bf423b8d2a001413d869d04a61a7a113c26d044e0ac211cc07b0fba08445a180e78bca48b203bc3ef0f7601dc4ac82590c4501ee2f086f704f21f7403d853d125a0b1411c83910eee060438a863f0d2a001413d83870ef2069417a82f70ff623cc5a58b37243e318c34e912704be10ec073423980f6178437b87dd0a7a24b4162863f0bae150c34a8005124e23cc3bb877903021fec0d2407b8bae1a54002822f04722c7c03d4239845e1c5434a80050eee1de40c0813d034a421c178846b08de2b64136421183021a54002863f08d23ac2106c4cd0a05082614186b2840f17244d94205898e1ab20f7c4010e42084c24041db84e21cbc357409d8c2e02747a141c78a9e396432241b18ba60ff20cdd2c9002617fc28140b5899a178c05a41898e1608f20b5c71306bd05863568275050601d20a0c037188d02360a58725011903b6327841681d703b4075848882430bc4454892710723ac448f895911e624343a18c6d15ea194c78a869f0bce3aa40ec8810823b012434184aa81df012434185331ace363c6a740b5822a02c626685fb0a0502562b780dc810729cc00d8a84808708c42698bc4800b0014239403d9b720852017c6451199008e2eb8502800f12dc87c4005805e09dc04a877704621b24002800700461f64090402384ee00bc04a87770462001436480071b9a066400b84c10046323484440278a1e318a011c6c70d9218fc13d890b129a256c0a0806719ae1ed43d984ff0106142c47882b10df61a8c42e82571de6097c0218bb3038e0eac47f8bc9184646ea003c77704620c8413b827b0bca180c2fc8017098234c44ad8959191a2e2444d86090a8617243328df70b5210b40e291b4800b00140038016800b00140e587d902d5001e0e5802f012a1ddc11880050bca09dc36386c904f605842c28007045e0b14631846b136e05b2003c1cb0b0a08bc33d853d064209ec011846b0b12001a011c2231a62256c2c2822f12b22e24033887f0a822d6436386c9064209ec254804b021a001c23a877b034a0e0c1aa82f50bb60bdc0138316800f34c44ac8b8900ce23c4411895b11b215045ac857720be02d41fc80ee800b09dc017803d012a1ddc19081890fb2005c260819b002e072c11886c70d9218fc13d8161000a2f2c11740058462005c16280230562072c36386c90c9218fc13d848b0a7a19ec003846b08ea11dc25181410896116c46a83dd01623cd44ac8b8900ce1fcc41080050c8a0bdc86640058a8206e400282f502ee172447b40b18562005c11886c70d9209ec1fb83f90fce13f44a388f116da02c44d281b902ed001e13d82310d921b1c0e5801702c218fc5d98209040e06c40a083dd20be0fe4003811c8363005c13d82310d921b1c0b08bb3040e15042f881b116b202d482f811d802e0fe41fb854104621b2431f827b016223c440d84fd0ade0f0c7b685f1096225641b7855f106d02c600b83f90462174c1e38067023a11c44a785f1121a140c1be8530800f150436386c9000e02d405881b1028213f446a88b111e2115c2e9856483633db42f884968047072c31f827b19ae256c4ac8c8d17120f74033830105fe008a0cdc017046206c40cd82b08363072c3bd8383023e16f40a58503036205dc264844d230506c610c81ef039e0e7c18d419b8c92066a0c4c03d0311066e66b8959000643320c4c1cb245a02ba0bbc14d0b7905865928c8d12ba3db40a041218f92098439484b68233) (ReplayFast.packedGroup 6 0x2ac3c080b3126e23d42c58191148a123c1b68a5b03be129a07bc2bd0dde0532059ca6f26b21c0455a801d00ae1e0449e893512822c945b687fd055a1c8404284fd10e220ec0598595018206bc02d8e46818310bc142842a8167020410580e117a62dcc3aa406389fa048402f82aa803b0074031402f85ae3c741e0818e803b02ac245801d016609ec11e818103960ac42a080c119ae256c4ac895d191a248c07b8153058a0b7c3a284e10c6e364c7419107115214bc180802e82a70c8411e8cd712ba248c4ad8c8d11ba25640c0827b0916088c31b8bd11b26016488388a91b460bfc180856f0d36210c464885103c608545a382d71b3d03de0c0816309e103060c480b3803a3b0c2c38a7907de2efc1ac874e8147029402e829e803b015c055848b014609ec11e8181039615040598779034a03044ad895912ba257c46e888b191a248c3fe863717aa2f446c9910708d6080c3f6826d01ee067424683dd05ee1974426821505be077c00e40f7834a06041a0835706aa0664162804902a603dc22583e10ca21adc359419d87ee0b5c0ae87430d9e063a060c1a5030208f402b827b0d2a03020c7c4e105c904862b084fd07fa037422a903a818325d44d287b316722bbc06088ff0ad22f52060c5611156148431b854111ea1234454822102de113c41b865109b612ea059c18901474ce43bc80a31d861cdc49b893d126a2c945b6858714a60d6447a87b5167200c41fc83f50d6a459c470895503be00a45b140a5838a0852051c70b1d85023e2fd801280af02ac05180c100ae09dc00b823d011e060424382b1014a06941f782170ac60962052c0ab0146030402b80170562121c0c0808f047a09dc002848b060a0fbc66b8217014a256c4ac895d11ba24244918c430166194a02bc12115862b2455d8a870d7218e40c78b4f14c215341d680570cb5063e182819d0ace122c0c74121824206ec55a929b14ae0d645df41bb83fa076452c81bb14fd07660ec848b0d720baa0ecca5b150207f40ddc35921ad0486090824714fa335c4ad8baf0b2a28a44bc878114d60d8c0e98a408243122c0dd81d925262dbc09041d9860a1c1435c81d912b625644ae88dd175e24244918c4318d20c742f380b3967e1d0435f8501037a02ca0ecc6b90e0a2ce466b82651d3e0f9c1fc89cb059e0d9451041bb950207f466b897912b629bc5d78595063a069e51681d31489030605180ab0ef2018c060808f090e072c0d282b119ae150466a40c1a6723654761848b0d7203040c1c359213103063828781178a279c5b38937126a141426e852f12122db446485e7048222fc26b40a38156122c05185670182005c5618ac915761ae431c81a70a9a1e0432d893d08aa248c5928cf90e8219bc38b8182834f030400b80a30ace02ac2458305031e067610c8365069e28cc0e98a74831f2b2467c8ac3157618e435c80170f0231ac32d84af126e24f40dd88f512462c9402c90570cde1c5c0f188bb0869030605580a30ace122c3bc8daf03fa030400289c306b21e0449e8935164a2db40c7819d15662f5c602846b14da165456c8a2a833b1e0449b88f517da24d45b6893d164a248c4bc8bc50f6a07e459c83f9044619c447085f50a4225542a18929001205ba0c7c0050f0224d45b6893d164a24dc0fe8daf156a069c12889790f6a00c47f1822311c20fe44aa40c18156028c3bc8daf070e122c0c782c303b206040d280c106820d5c0ce8374818309dc13d822304fe256c4ac895d11ba0304151803100d2194417882f7042a113c11f427f84ee09fc13d822303fa159c3da8c6d16720e141fc83f50bca17d42908dcd0a86066415f80d111fe266419282f512a907660c7822303fa36bc2b3830d156629641ac8cbf18d6459c49b893d126a076447a8923164a01a45b6865117ae1c5c602844f08f2085442988bc861b07f46d782eb14ae0d6465f8b67178a2efc49b893d128a1ccc4848923164a217c34f86bf1de619c2175c1fd05d6256c5d7878104c225cc25e42eb83fa1ed49b38b3907f21794167862904c10b3e5b389e711de115419142c3870e063c0fe823d156a296c4bc835922ce29bc10184d10b1507e638286b90d7a3a7c59c92cb07f21d144778322834f2f2447a8abd156a2914362863903be00c43b486550b8e034c308418f88ca063c13b818109660b120c7cdcf1b2e24dc49e893511ea2f244918b6d031e2acc52c8a431872183479c81df1d26113c3b5863d0bb60c4a0c7c9090e0a069c3a182dd259600c40c74183886a14bc45c88cc82431e0418f89330ad9028e05587790242060c0518a9e83071de405581210b0e0012090c387091636bc0c1827b04ee005c11e808f0302072c0d284b304fe1504090895b12b2257446e82bf1246310c466879e824309dc2a0823d011e048413f827b134a25d459c8561010a14844558851057e23fc192895503f23b6c48542bf91ea22a44eb844f02dd060e56e81fd0b0e2a7454f8a9b14a609fc1ac8cbf057e2efc5e289450a86060a15fc937127a24d447a8909091a248c5b68f15031d0aae46482be81571ddc155823d002e060416180ab070a1c2c4b9846e81570b0c155818108d208f400b822f04f602ac3858779034a0b3c2eb85f90b7a04ac4f982b105d60532167c6370e16150c3da895b12ba257c46e88d5191a219c49187fd1692))) (q (ReplayFast.packedGroup 6 0x8c136801703021de40d2849d058a0bc41c28541042242042f480a28047007401180470ef202ac3bb806314c22aec2a18135150e007c0978a4a826b16442ca8a9714661b8482290970281018e00e80230156011c3bc84bd00c61aac5a2814d026a24fc535414d897a2e9a09acb6d15fa099485a83290cda19a42a1832680c71de425e86e10fba411401b81350f02018c1f38d5b0bc248b45d641358ef212f41fa878100c71b843ee893512822db43fe87b50e0209d42f08062825f00743ee8591152e165429e8689146626dc024847d007e12ac2338c191a121bd2023c023003a1f743bb8779097a04bc4d18abb14ea2b0c530863905e202ac2a18929124e164442a88f310f62a5c8638c431bd614f484b859507fa28cc4008141008e0d145258689009226dc17384ab08fa14e4233412f803a1de43bb8023015636bc25e812f14d625ec5368a4d0a861c545e280290f0217b42f783df1e7224dc27e86c50d8612540698398825f36bc25e83f50f0224dc49a8b6d0f6a150c90d906481571f742eb85f9055248b472b815280471ddc0558779097a1e040118add003a1de449b8bc9097a2d1496c86ab126a2db444b8b9f0f6e179407b822912da299c2a1819e81ef1b843ee85d70f5a192c10e402380462b72079c6e10fba175c13387f68047007405586e1208a1f743bc84bd0f0224d45b6802307ce356c2f087ad21c2099c07980d50e020fd44ab40f387ea079a011c01d01561b8482287dd0f6e1ed42f2870104ea178401187ad12da03548d140ab8eee2b743bc84bd0f0202ac2eb893516da00748d5853d0fba18ac2f2850c815712f449a8b6d0a1a096c2f485ed130e299c2a183f5033d028e00e86890a7a1f742eb80711b1618ac2fd801305ce14e43b290e117c902563ee816d0366336431a87a91abd01c62eb805480c71eb41d590e1085214ec402401d8eee007202cc5f91b99015e13080fd1b9a302428c402fa18610140eb40298f022f1449b893d126a17b42f78929164a2db417a8c531fc6255200ec01d00e200a4017829300770d5c1aa819903220b12017c0f3005301c40c0823d002e09ec0558057003a159c245803b06421c2c31b80290562335c4ad895912ba2374646892317ae2f44235820300b2054c2a18da310ce06947fe802f04460b7c0bd804b1a2e1d12017c3010a861c2c66b895b191a2f445eb895f0ffa257449189591136237418480a28053060431b823d04f6122c07b85430ef20694014886719ca249c490895b0bda17bc479887b167237ac03140298c6e1c2c17a802f0a8e00a40ef8b78805f0bdc17a8543064209ec1628191033203440178bd111fe2c9464688f511a6257449089011d9e2ce403184890b960532017c2f705ea150c385809512b625644ae895f11ba2354646889b12461ff47898bd7061202cc2b2802f12aa17bc461409592023b3c59c8954807701c40c0823d002e0074136803b0562058c31b8ddb12b6222c646886718b62f5c2a180e108d617e42c0403b80e209b41c28181047a005c13d80ab00ae00742b3848b01ee150c09a87b512b625644ae895f11ba323444d89230ffa18dc98e81ef17ae2f4469a88671d6a0c2402c82f1016600ec2f785a91bee230c21d812f012a194201dc63709fa00ec421844f062904d6385801680e301c400e81350ef2055e13081911b2d04d603880f38ef212f2051c0b3014617bc09a8df6816717b428485a881470c0417f895500760b5c21d818f02660922038c01d0f0224f4592807101462aec0ab80b3095e2f5423580f302a717e42bd40f3840624dc31b854311522d3c7fe8cc28167028c0558057003a055c0388abb0166122c38081890a861c3c31b8a8713461e0449a89370ace054c27688a914c20c04079817d0b2a28cc4e582cb083106262eb85f9055216f4695820d1b9a15f4263924502061e743174157803a1e0449a8afd00e2028c5438a7518b62aec31b80e1150e0be449b88a90a86030a051c071003a02cc3c0893516da24f4592870b19ae1ecc2f28ce70a3501c60558057003a1e0449e8b250166028c55d807102ae2f542358ad91985055e55d80f709161de453081538e1e18dc2a189a30f0225043fe89370ace22a401882f701e61654519819114960b7c24a830b019901c60518abb00ae007453a80f70f0218dc2a1893711520bc403840f38e1a150c49e8923126e226c46988f50346045c031865d0b96113c2d581570ac9028e02b801d01ee02ac3c0893516da24f459280b30ace122c27989011672148445c80f3014635c45df813b07ce080c19f80fd1d5d028e1908781126e23d45f6893516da2ce4279890109fa2324290884f127a2c94491848b0e16028a0a6c44f0ac903ce3c0893516da03cc6028a6a81e71e0449a8b6d126e23d45f68b3909e6240427e88c90a42213c49e8b2512461c2c3da83f5014718dc5e8854300c6028c45440b3803a02cc2db835906c60d940d38a5a81672ad4564801d0166094c54085670f0224d44a08b6d0ffa05344be80f2829b18dc3c0893516da1ed439089371142150c6d1891a8167007402b80f70f0202cc49a85ed16da2f8a059c0b300ae007407b8543156a159c055848b0f022f1449b893d126a17bc47a8b2516da1ed485d83f70ef2148452d884f117218dc5ea87ab115210d463d80a481672ad44cb801d00ae) (q (ReplayFast.packedGroup 6 0x238447782ed109a190c01e40d5800e08c471b8656819b001c1798550815b17441c540ab8796174c0698f80813317142e485f91b9a024a048c0070121025e1e58e3d196d02360a28bc1011902562ab8014812717e429e862d248a16f2047ca4d097a14f42b38a610bf2129462e8bc10f6a2284380840302c22d1203dc55f0ca101c628184c702ed018e02a8ef90229015e1da8032808f33745314033841a16f40a58012803b34ac29b40078eee00743bc8019083a015c13d81810a86011c056829d03f632bc158823d0e02001413b848705e6001c0e583dd206a3ac4472890b0065011e00e841d00ae150c0c0827b0ef2006413684bd05e2018c34a806d008e08f415882710c6e249c43383e9075a23cc43d88990622336c1c98deb019609f421e885d01b9018e00e87790032015c13682f1097a10742a181810fa6001413b84870c122c7c4938839111208bc479887b121a04943fd8deb00e20dfc162901b04f600743bc8019039605b47c78121047a018c03bc53d043d01c60f083bf1941015e00e877900321ebc02b80ad000e01c202bc01d0fa61de400c87af00ae011c80d80718e92161c53c86b52189015e00e87d320361de400e801906b21ebc02b40639e6e007202bc7490b620bc42c390ec808f1f4c792844916463d745f84033967e157c2b483508043181c59184b72229001e00e87d321f237540038613082211bc2998020805f113c2e3856f05ba0ebc06682aa80533ad42e34023905203c200fc6390d8a0774329401d803a1f740118029002e00bc37087770ef206040d2863700660ac417983ad008e03a42a1801f0ede0b14442819118460662023c779034a0ac41d682f307de18dc37087dd03960f742a0889912b6007c1c982c504ae018c04c80f680670074014802f0eee1b8401187dd208a011c3d690e10a7600cc0e58585012a04b411740338fba1eb4870853b012600dc6e680330c6205cc28f8b09032a3f4c19c82370ecd011e00e802f0dc204ba017c029002e008c00e87dd04ee01ec260802f008e0ac403885e50bd218ac0e5853d02d1011e014801709820014011801d0f1a434402b8093045e11bc023908680af00740118029002e00bc13b807b0fba072c0b68585045e14f43158635012a06d42cd8b13012e149406a87ac805f130413b807b000a015c01782b080e3150c13b863f07de001413d807721021eec2e582ff06022564484823a80af09dc31f84c100f600143bc81a505e60eb402b82a90bf212b46e6869d03322b4c485405785e618fc1f781cb07ba150444c890b2102320434e85e5025612b427b404788d62b62017c78d21a21ddc3ee808f008e02ac038822f0f5a14ec0199061039617e401781730c6100a6011801d0fba00a437087790eee015c55d8a610b0e16540798aa514662a1c07481910a862e52074c5d70bf203a43d64057804616442c3877900ae007401180290b0e164407981190b2a1de437086950fba24dc49a8baf1792225c5b689011fc63b3c2b0885f026a08741f78128826b293c1148a511d760fbc0ab853d0e02201420541198ef2046402bccbf00ae294a08cc937126a225c5b6811881e7007401486e101e604be2f087a904d60952079c6e1208a1f74079412d8e4a0352094c2f3075a3a5461641198dc21f7410e83ef1af2335c2f287011ca6175c2de87ad0256083a079c7ad21c20f5c29d8ee50c6a18ac0d980370e4a03548d540298eee00a4011801d1576161c2c88aa5152e024c543877914c204bc5258b770aaa007a051cbc9214622a2018c44f0b8e19143f285cb0b1a37da014c7770052028c01187790061039e2dc81d68063150c6d780310b22165402b893701ce29646d18a7e80af373c3c0835900ae2942073c715127a24d45928b6d18c6335c2358ad9144100c62a1803112b6219c2c38388806311742f48a9d252e29e2014c023003a1de401481570b2200c4049cd2b0fba14f484b8013080a039c31a809316261e9c69240e78bc21ea43c1403188de04fc5e38dcc80531de40c180a30ef2150c01183210f0224d45b680e701e6161c54e803104d2088c01440f3953604b44d240e794a641944d240a3804600743ee85d7014617e491681688157175c3ee80470fed028e051801d0ef202ac6e7816d2356161c4db8a9d14f211ac08c40ab8bae1de449b8935112e2db422e85e50b7a087409583ef19ae320483240a3803a008c04791aa806705c4019408f8bae1f7402387ad21c214ec038862b0bf6024c00940318c72387c0ef87811e7224dc36286c311ea2f240188655089e176c308404780e2175c58987a7028a11b404785bc804700740118017070a011c3bb826d0ef2069417884bd0dc21a543ee81810c6e028c15883ad02520b14055854310ce1dbc5f38423171a0aec44c895b110a084c19a839300c6336c09b80f104fa218c41440ab856209b43bc81a505e21b8405583dd11320e4c07b8257013317fc04c40a3830218dc3bc81a505e21b843ee80f3208a150c433876f12b6224458c832b058a038403181cb006e15f2031c5e90b0a1eec11787010a7a1a243ae40478eee008c13b826d002e007424384c1008e0ac40b18063039602ac2a1860912b208e2031c16300f61f742a0822701ce0842023c023002e007403d826d070a1f743bc81a505e2011c0e580ab0a8608440739080808f) (ReplayFast.packedGroup 6 0x94231897a812b150c3328095068625344a3863f191a219c5b68bb305ea3b3c480895481331b7c88640638b2e05c202fc06300be05cc0a28a6080bf017c0be800d0132028c0db819503760bcc3c08937126a2f2444b8a1916da30b4078820f15123b3c0de813711cd028e04c800d0122192439d80a312ee058204cc099001905a6302863280bf017c031c1a504e2005a02fc05f00c609620a8cddf0295017e0a881e102a242640a88add02a2024433d853d0b2a017a0a8c091001a05440b98a61150e2d3c1dc86190c7e026c5614151801a018c0db8195027e06ec1d68ba3085610a42a182f30f0221f449b89350196368c50c8b6d0c8619743ea406380c61714658409b8cf614f436f872501361d8484b8151002505861f7878119c224dc49a8941011617340aacb8916da1ff41298fe0828b0b6c543406380c6426c031825900c602f616d855c80bf02441309313261e228c02f83ef1f221b7c392863a80c714f400680bd14c20654527930f0b920fbc8388063193502f600680bd02e6061454340bd8122003404c80a305e619ec29e81bb075a150c5d1848308560b4c0d4862d0bca2d640d386df0e4a090a051c00d05b60266374813e80c71794373405fa626000c45189591b2a0fbc241842b19ae1c745cf82d302aa1c047dd923c801b024402f8387001a067413d81a5002e02640e58541068609b40318277000a130431f8af1129a253c4a383dd121a2db417a9127199e3db43da837d04ae0f9c13c83a1075205140b440638dbe023405a9045089a018c0094099801a06741c18017034a017c04885670bf2058413b8005098218fc5788033129e228c4ac890d0f0a1ed43d9869d07ee09a2019cb8912121e4434e85c5099d003602f800d15ba30042fc817314c22e2461285c50b7a0234561803301322faa019cbc914c229d410c82f10ab624a2006c033213200cc02f809102c2384c52c87810c7e17e42b3819512ee24dc49e8935171224245928b6d00ce3f8c3da87b318660f9c62e83f91b9a17d4006850b0a1e1a743518bb30fe6070c4a540338066028c05e8781126e24f449a8b89164a2db42ee806515e23f8c22f8d94814700cc05181df034e09642fc80910a7a19ec1288595063a063c0a58dcd094a0124112819f03920bc403a81f7192509462fc893516da30cc0cf8dcd049f16540c740a38bf200cc1278591151e11bc1e1863f1b9a4d5c532895905e2028a127c24f0f0102564c9809514d9093e02f80330ace0e1c49b8b89049e0264612424f926e2e2403289410ffa24d45b6893d164a24245e48baf0a1a0f0c5788fe30f0a0adc45085f504a21ec4285850f0c7e3a14478837b0d4500ce048805f02c2078436f90450f0202d400985ff126e2e2461285c50065058636f808d0bf216f42ec811502c209ac392916d0af9017e048805f02e6005c5308a870006222449b8591152e14f433d83190b0e0c745528a4b0bf2373402484a514ea072403a8cfd03ef07dc1748203049d017e02f81a504e3023c15842698a1617d2133c5c504b5023e0ce800312b2228c1dc82f304f602ac22283ef19ae1e142158b9f0e42260a02fc05f011e46aa130c0032625023e02f80910a7a19ec04780bd8b0e05aa047d099261e02449898003114625640b683ef1af2335c21485e50e020b4c252912080bf1cec02f808f017a426a129cfd51e6a22d205ec73b04a6017e2fc819500be088c2ca81e71b9a063a047c53d0bf24c3c1308a4f07de023c7098a59263202f42e286e6811f293c1338a35063a338449a85c501322db457e80931512023a133c0910dbe19ec29e910d0b2a28744db847f028109863c08937175e2e245e4800326222d7404c881914c5096e2fc80b10a06395c2638583020a475408142598b2205c2129c781126e000c10e41e7844a079a04ac0950685094652c93690829092613a833c848f015404680b10591010e0c585a8800f001c021406f800e01ba0bac00702e9090600384d28477001c8a2401b800e006a11cc007092508de0038d888463001c28e4229800e30ea113c0071995089600383468443001c2424219800e154a10bc0070c8d042e003810a842b001c68d4213800e4b4a108c0072319083e00384be841b001c6bf41fb800e37c20fcc0071b6d079e003839c83c3001c2b841df800e46f20eec00706e50766003923e83af001c58741c5800e0cca0ddc007253106de003899e835f001c16a41a7800e2b020cfc00714e506760038230832b001c52f418f800e28c20c4c007158d05ce0038ace82e3001c54a416b800e2a8a0b4c00707c905360038ab88297001c524413f800e2a1209acd3121e225647799354825f1b5c15c412d88123a347b34129800e0bcc1788a8514e6322c00d41218f0224d45b6893d164a1ffc49b8e5d0c6e23d45c4811912821ff4090897d07f2022c14c80c0824318dc47087ff054a02141e3887113c632da08cc6d70f260a24329410f8f0224d45b6893d164a24dc08783bd0b45043e5c483bb0c6e238472e889f0d823e9207bc5f90f9a140a079c781126a2db40298399078e168a078c2f316fd020e0038937126a22a41f182f1010503a636885cd1955017e003899f150a4a6417983ad021e335c6bc8b9f044a120c3c2842b055e144c43482e100b6017c7b08e3f036d03762b0816b11de38aa01ec7e707fa)))) (q (q (ReplayFast.packedGroup 6 0x24f45928091004e04fc204910f006e00ee5f88fa3020a080c33a846b0afd009e00680070022062400c8cbf083a150c0128695127a248c49b8897179206dc1ac80910c920bcc8628c2d052a28642ca8311031e032c0c881510381009649e8b25000e00640068231042a084c3358082802b0b7c05c4011800e00641e18359045a1072003c00d000e067413d81a5070608f400b870b002a001c01381cb0022005c006823d0e1600944a7894712462db459c89750f6a2bbc20f84fd09c239cc3a24027800e069401d8011800e005c00681dd034a023c1588011000e072c00b800d047a1c2c0ce8383034a09ec012894d128e21fc6468b6d1b262ce44ba8aef0a4205bc1ee83110c86032c3224025800e0674006823d002e013c0e5870b08a20e0c0d2827b00ce1bf4032840d004a256c43f8c8d1b2605bc1ee86430fdd009659c897515de1582008c19d070600444a6894712a6235443f8c8d16da1ff43c2800d047a1c2c3d98b390ace0c840ce8383034a09ec02780250b92150c76785610a42009c1fe8deb01a61dac0b78c3f0ac9009e29088b90da214b47ce8233027500962b380590bea0664470876b184500460ce8383034a00343c98c250cca01ac2e285f901de009a003c00d000e12f40488649004a05cc5308ac9134629d465f83c305e224dc49e8935128202fc65b8991012e2e244918b2515fa1ff47448af1024a1b44008840d07fa34d4422856103ca082c4368db8804b00f400384bd004a046c1e184bd0e1632fc0278bbf178a32dc49b893d07ea0fdc2e885d317122f244918b2512f610341fe86fb15e22114399866f1b7201f4773403d800e12f4012811b001a265c5d080fe800f003400381730a9a29840488cbf078624dc65b8b89000617145788a870d6e489c2e480b50336131c56e80278bf203c402b8177110207cc6c140119286037c0af83fc800f00340088237000e0784120800d03122efc0ca8cbf127a2c942f283e70b2a063c07e80fa8023009c0088182804f0c8401e80270f0200f4058800d1d8500f6006897714b638543c0804f177e0fdc49b893d126a2e244918b2516da1bf4033803c804f009c3c080b1926e2e24744893516da24f4592892317921c2c5df83c3184a2bc415b84e70fce019c47788e11b7216ec77340278f0200341e189970122192449b893d126a25045d78b891792000c5928b6d0ffa0a1c0338665184a2bc45408fe30f0a0f9c02c85d1145a02c42da86210f660a2c27e8027116900561368385068600542ad89fa804b003411280248237003462e8bbf14b503fe0069359050d03ee19f8bf50b0503c62fc842481df131c28140e985e603fa073c3ff1f49034627980e904dd02f62c7816a81631c040fe90310de6027604c809b84d60452032ce890dfa01941fe409980aa02c4009406f8be60ffc3db4037846234dc06b809c804b2efc0c4401d8b9226743c8400d801a00dc0d2801d06ae066200ec01d006e072c0d2800d097a0d541628091004a02ba01bc037003a426201bc3590019007600684bd003a00ec0d2401d801a00460ab84bc801b0034036801104ee18fc0ce83830032033430c841c802300440f0801102da00448d5800d013e14f401b8011001a1f6400c806d083a007410f860716e900de008800d003201b420e80910036007401291aa803b4c3c33f893705020bcc00e8d948023003400c80370fb21d3409f83ad025201b40d38603083a024431f854307c6183c2c8887b01a205c4187818f0cf648b45c081d100de06d40084037801a1f64301803708de017e29e818d02d2065c8604037801a1f643a6930f0c06006420e80911baa2d1405e867b245a2e042e2806f036a2f7c0e88010803b18fc30c40118de234cc03a400d801a024402f8011033a069400b838301321b7c00e81cb0bd215242e4811f0cca1c044a386ad10f244b200ec6df208a09ec0ce80370a860d0c136801d1a56411439280131fe61ab472b84cb1989007636f90450039026613d819d04ee0014260863f15e2253c4a3890d16da449c1bf869d120234c479a82b3096a1674290816f0b49025610087b2802300440069099012a0782012c67b0a7a01dc4db804906e2148c0e482a100ea06d407740118022426c0128011812219ec29e801100be003404c809b0236039c0f3409b8136093a04cc0110132046c24f40e785de028e08284e2813718140d980fb009218b403781c9182a048a008c00d002205cc04a8a608023004484d8011004b003404a82588023017c1c3800d002225dc0ca85c90a86009451a831d196e32ac49b8935078a0f1c469889b16da3f8c767890101e6158427284db105e14a2012c0910022026c8328a59071a18fc00680910a8606542e489770a7a039c4db811d149a3174235844b186636744fd88a717fa256c17e82fb078a1fcc322829710690046048867b0a7a017c006802501460bbc02584a908fe11f40098011012a079a008c8ed0021028e127809b044617242a18595145625bc1e186650e2a0d0c4a6894713f621fc6468b6d07ee0fe47678d310a421794427857b08d645bc5d9402581220034012805f0132079c07e8c090026101419f8dcd04060b342f290310421026600680958f0217243fa40258cf614f411180e7136e11ac23f8013054e02640128225033e069c2a18f3505e20e3a012c5c9012a) (q (ReplayFast.packedGroup 6 0x276a01cc0030ef6003401c804506ca08a201cc003001a02f4022834f007102f6001877b000601140e980b18b0e042a035c06b016224541b383488173165411440b182960d9c0c74045808a02c400680b5869e16c2058c00d015707344ed803f012f0d3c5d6403f800626dc344803e81230d3c0cf4045801a0d040228edf018a4c12022c003001a01141b2818f046a023e0e991aa808b01140b68003008a08d48d5404580061dec001800d03a610c4047800d0862088c1908365144228a41f783b30c6e17244fd87950c3241c438f894d05fe17942f78c8d19ce0112047c00d0006074c2378d2b02a6009c29b846b0a96136488a408386ca28a203ec363029501be001800d1dbe0b2c4e58d071b9901ae52583671465019629b846e80c72dac32c402588ea0f6c1bc8786801b0094006824e80bf04cc2e583b11f4d003601281e1004a0964001800d004a04fc20e804f033e0be43c08543126e1dec454863702990096001877b004901060208a80804b0094006841d0f0224dc5c48b3280bb13d43c0403d807a05b2012c02500ba063c02f800c80bb009402e814b001a01b40d3863f027e1074031819f0a863112031c7d91baa078202ec025001a01740c7805f80be00f4031405f817a063a02ec0030ef60094006825900af1f6429e8689136e012468784ab08862c8c8f3404f82f2000a012c011004900f630187d900bd00ee695818c804b3004006806d171200ac7f0821c80330fb47e8400d80061dec00640118ef6000a006c00d03c2003456e803b001a18dc3c08937127a24d44a088f517122c945b687fd17da04643ff9313021e0044037822b054900461d983ef0f0a2282006c011007a1aac0068abb14fa263c00c400d802200f4355800d150e29d431b83b305f218643c08937126a250404588f51712225c75a8afd0ffa04646208393072a07a46c8400d802200f400686ab0f0224dc47a8bed00490036355897f14c600343c08e39010224dc49e893501162c945b68f75054900f60088567027e05cc0a6819f0c6e0be43c08937126a22a42a183fb05f22db457e89d31aa62e7c20185f4802300440a6863702e604fc0db8781126e24f449a88f5164a2db454488e1037607e466b81df007a40ec2278217004e150c07384ed048a22a2013c059004e024c2ec8bc0807b001c0a68781126a2db466b81df1e6a2efc31b893d164a238454489410ffa24dc46988f5036e3f5401e854301ce014c27688a90ac2207c48983010cba1b6c227805d09aa3d6a01ec6b700b2009c237401180222aec01dca7d131e4a6c00ccbbf0f02338449b89351282022c2e88154802300444d18a870032338435b802b0d9617142e48ac900b2024c12d402587661e046708937126a250404585d117122db43fe83bb1af2335c3c28939085100462288781126e23d472e8bed004a043c02c80110056162c0878781126e397400886b7004e096c2e28ce0804f34ac0a980c30e4a11fc23e92b30205009631b8781127a2c9449a8b6d0ffe24dc47a8b8902322fb472e80f300b233fa00cc6370f0224dc47a920100231e0449b88f50c6e2e2408c89350f2640ec1de844f0732021c0a3400d847625fc5438a7d0e760482003c30500070034003841d0032000c25e8011033a09ec1c1823d04da0bc404886490cca172430c894d129e254c2318bdf0c82190c44589230ffa032c2b7865d10860094321803b03ca18540138f9c807742347f580278e1a05fa012c6d10da6176a008c01103c2001c00184bd012200440068189083a150c00c8cbf004a035c324819f05e243ac49b8a191152009c1d6813f03b616440b88595031e00de77d8140804f190c65f893d12460bc40db8991017e21f4065865d0382068c12640158e061aec89387191a6a097a001c0070032009c00a803b007a0d041aa82c506ae066402782b105e61a540e5800d047a06741c1841d0c3219942e486410c8625344a3895310fe225443c8295006e000c09b8e310ad637da001c19d001a08f4001891f1fd6190c320827b0ade0d741db83990da224443a8852b091100de179870f0e1a00dc7138488809f10240968339087e03e45f8403d8076009c00a81cb001a08f40ce8383000e006420e86650b9225344a78953191a248c3fe8589033200f41588409088e1c045f88d931fd605f407c804f067218647c083710c86176c16282df09c1013e6c9876b05ea0bdc58b866f08ee122201ec007083a009c0ce85c9002a072c00c800d0cca25342c489530ffa251c44a88d90a9208f41c1827b06420bcc07482950522186406586410c86071c1ed865d0b1a2094732403b800e107401380150396152400c800d04ee033400d82c7038900de0ce870d0346122442f813704fa385a00ac027000e0064301801506ae37340cc4015801a009c0ce800700321074332894f121a248c11e838304f600540358277019a006c11c80c90e0606fc35f80ab056209740658296802b001c3018027033a006420e8665129a323400a82b1221e1c0401d4015801a009c0ce80070032107433289530ffa251c44a894d10fe172411e838304f60bcc6f680e9052a186461180cb0c8606640e38191107e00541624027802207840038011003232fc20e8543004a180c01383ab075a04fc204910f074631cc5f84027800e00340088019197e10742a180250c06) (ReplayFast.packedGroup 6 0xa6c2b940378c6e089c4474021800e008c0c482df036e00341c38dc102ba025a00fc021003e088c0118007003a02443c089410ffa24f45928923126a24dc0a6819f031206dc2a188f50c6e1c5c5a3903b124e3ad422782fb0d361974423817f1e4e020a010c021000e0782010c6b70046075c00e800701221e0400f8021000e00342c8807b02e1008649a8b6d175e001c0488023031204340b9822516721ed439f840a803f008c003801d0122062420e8173044a2efa00ec00700e20782003c011000e00dc006801f00420074020c01b0812027c5f88446800f00dc003804100aa172405a8caa80ab004400f4041800e0034020801b081204b404f8bf1087d01060088020806f004400380370d964ce201bc00700463b0a010c023000e02c200fc007004610740584007802201c400f8037000e00762e480aa800f00dc038801f0b921e444a68baf0b22001c8358a64800f007c03880370b9232ac02a86030ace0124080834f00c606e42a180230f22253446e8021128e21e44a78923191a32ac2db80410f5e00341c38a6b0c6e01a481d871720aa113c00380b71dee0074256811702fa01d42b68703236a349c97b407597e22d0202ac02303f6172402a4037804601c400f800d0b92022c03a89db196e0eac04491050c0642cc01b40758046022c0eb86b7001a01d403dc60300f5022e0118ea30d96374a03dc041009204047f9872d17e203d40c9935080eb008c882801f0046172403881fb001a075c35b83f520d60d3c0458937126a32dc47a8b6d051a00843aa89010f6a17943808ff302023a8c7f280d080e3003402280991b7e028c0ff8bcc803f003401180bb00b210740fd801f00ab0d3c655401f8046016420e81fb035e17e400685c50ba600f402a862f0c5606d429f84e90a2a023c03a801304c60e848b582c120d624dc49a8b6d017a01c488f801f024d01c6038807b1bb902f6020806f1d7d02ee20e86b703ae03c4135807d04a902ae4ed8caa800706840014007800e0c0a053c2350005029600385c2813f15e4001409d81b6000a04dd115000502667fe8002812f001c1e6408f87a2000a043c007102d020e00381e28103001c1b4407d879e000a03dc1f1000501be0fa800280c707b4001404786d6000a022c36d000501061bb80028073172465540238046027c0064029822a0102011c01100520964014814d008a01f40a58781126a2db449b8173021a011c112819f173e1edc01c89010bd23f8c31b808109863ad4011403980fa1e0449a8b6d0f6e17943da8701008e14f449e8b25094a000c0cf814b001a076404080391782023410280e101b1011e006808303c100a603d8beb008a01ec01489db0f0224d45b6893d164a24dc03785c9196e32ac1468dd311ea2fb4023402980f601140318beb00060db4062802880f701140068387091601ec04389db0112268c55d85bf126e24f42a185c90b0e2e2444d8b251e2e32ac03386d5025e273c24c88b70c6e20cc27d88a908760422044c00313b604343c085c9005224dc49e89351956159c47a8b2516da2bf45f68089148229ac87f8901018e3b3c1fa8f411fda130c17e80228113276c65b828d008f2404023408780f60114006808300522b72041c00306da3ff46df80fd01464422014c5c9260a17743c08cab196e0f1c49b893d126a0a345928b6d12020a9499c401f95762e2447a802b15862ec40438639003e10e401440418082000a03dc04500c6276c03789a31576292c2df8a75126e24f42c388f517122c9455280670bf2273c10586371c9a11ac25792010b0214441fe80e102fe0202037c9db001a1e0449b88f5171201bc3ca891d075601ce046846d013a0e9a037c0030b8a01bc020c08d008101be8f4802b1b5e01ea031c04500b24c1456e800d0f0224dc49e893511ea2e245928b6d00c61e5448e83ab011a091c04d83a680c72fb400685c5048e00ac6d78d950f26238479a83c507f2204a023c3c705490116023804504b1011e0228beb00c6088c39d80471ba61e0449b88f517da0482031c08f000501160228587007e2a92022c6890a7a012425589b708863064001868906ee012429380db00ea14f425584f9136e110c11a803f016a35ec2d880bb0f0218b41fa8761128206a41698f508083022404c8283126100f62fc85028073000c046827315a20f4437182088043018c4cb400d80061dec0038045001a008476f822300721074041803d00821b2c7e5846f129a253c4a3848b06ca2374646892312de288431b9201173a40ec38b8543089e13b4039806e808b00840068365031d00f601c8021007a11ba010c0030ef600e4006802113b61644982804f06c628ea010c00d0042011404b4047815602d2022c00d004202441118039083a122c02285b70bfa1b2c7e5894d129e251c46e8c8d1246196405a86030202150c0dc8047000e1b2c5ce863720761c5c900844f028e01be42188c903c614bc66f404580ae00e2010c00303a646ac00181d303c2000c01c81d3083a4c4c7a7894d129e251c46e8c8d121a2fb499c800303a64c4c1d9803902ea3b0c20e85430642088c006834109da0f243658637173a40ec330830103a2112c0108d95161a06fc05284b5047d0086001804900f2074c0108131002614cc22c846b08f619cc10184ef014e073a01cc00d00724c14006803900de))) (q (q (ReplayFast.packedGroup 6 0x6641c381810c6e005c237802504da07341c280270bde17b40f7800d003a172401485430a4202142b08871025e081c7e58035129a254c22788d50ffa159408880c080530b440064027801a00742e4854317ee419c4ad895912be1b5c36a88d510ce2e2444d8eb50ffa0bec02880671bee21c42e384990aca20cc088813900fe0302012c0471a5640cc29b4019801a00042b38003030218dc00b85f9000e006413b800509820fe41fb803311fe25641718d308043000400e800d030218dc00b8021058a38e41ef80ad004e150c2e4802504da0d2c1c280a90e02130438f802b08d200a42f7856107fa019c1e3894d02b6326a014c001001a00a400b402b800204342b3848b005617bc29088af0b3100ae006802997ee05244ac40278002000c0c08637002e01641c280188043000400181810c6e005c111819104da0e1400c80210bde17b401f8001001a060431b822f08d207bc2908561108a009c7808fca804f007400686d7025e019c1e3894d0c32237417d80831691008600680010b92150c0c8826d044618dc5fb906712b6256436b86d511ba219c5c48eb505f6019c05285c70ca90066000800d0bf2001c13b800509823cd4019895880070004006801d030218dc00b82b107de000c1628e3907be00a40cc8019039600842f4896d20e641c44ad895f0daa173c64680e507fa441c2b040218002006400182c50056060200cc001001a000c162802903320d840c0801707be0ac41f783b30ace00841368437014222244458b89112e22944ad8b8f082e00642d088a080430004006801d005206640c0801700060b1471c82b107de0ecc31b80ad004217247c5822120e2254c38f85ef0ffa0e6a010c001001a0ac40108003058a00a42b3819906c2060400b83df07de0ecc31b802708d200dc35b825b0b8a088401e9070806f00347808fe0805300040068003058a0ac40c08017021a00a401281cb03d600ae006801d0002072c2a08637002e02b41ef82b100421a54015822120e22e3c38f85f3129a253c4a384c507ba13b4463830107b6122425d844f088100ae000800d003a18dc00b80ad03960f7c71c85d307fa00ac016c5f30be21582015c01d001a000431b8017015a38e42e98399117e072c2a080210d2a35e44ad89590abe237464683dd16c6441c180802d09761e8a014c00d00020b141ef83ef076609b41a5843701522224445871f112e22942108416804b0114062400380020ac40c08637002e00a40cc800304da00944d781ca804b000400680290006073413682b10042060411181990056005c1f783b30ace17e4012803703de00e42e28221007b326c38f81ab0be900e62fc803d0b7a395c0834037800214f40498689006d000e014800302d900de2e2811504421b941748c6e8007000402380290302088c0cc802b0562008400b8567004e013400180370072171408a82210dca01bc17487010e3e1c8412582050bea086c4dd817d083100e601385f9007a096c2de84c702862f0201bc001001a06041118029033200ac1588021004e005c83990710d6e099a015c00d003a000400b82b107de0ecc31b86190b92150c7c5830105fe0884838894d12a61c7c39085ef11aa1ff402f85210ac21224422812f089e03542b2808302263c9a014c001001a007400b82b107de0ecc0c086370052072c2a0802b02c612840ac83dd128e17cc2f8889912b63f84033839304ca04bc15a85608057000405380ae8053000400682b10766060431b80170ace064413681630c3217e401181ef004a03dc2e28221171e1c7c4a385f5112a062c20b40258002003413682b10766277c83889590b8a225c07640238a7a1a244db80490956110c1f08c190a050086000800d002e00142609090803f0004006801704ee130483e401d800209ea006c19d000300440004007805201f403940018002001c1274001801a000420e801d000e3b7c01c80070b161b2c011400d8002107400e8007001a01b4015801b06a600e2000c01d004200ac6d78025000200dc02e8cab0f02059449b893d126a23d45c4890912462c945b68bed0232194426a83fd073222fc02a81fd26ce45cc00f84d707f20fdc59e80dd157901565258ac926962b0a01bc00700d50096012802100560074003846f02da024c2e28edf1955008600380b9000e05b40108025803a001c76f85c9196e32ac1468781126e23d45f6893516da24f459283c70046007c6614023800e3aba010c00d011a03c403e881c803f2404152401d800e003400f841d003a00ac00d81cd0071007600f841d000e01b42e4816d000e00742c58595039a2b8c514401f800e05b400380b90446001c39d801d039a47cc49b88f517da001c2ca8a33024228a200ec00d008e40cc051800700c9000655a8abb00022aca003c011000e007401180910f022ebc49b88f5126a2db44a087fd003e052c01b8189127a248c62b820d0e02141c02a816b15fa2c940a6819f036e082c5a380210ae62f4c0ea83f305fa009202ac0070046062416f814d012204342b3805500c6180c3e783e7004324ec81d84dd0041018e0b982251672102a02ac19f083a05cc1128b3917ee10bc4be85f4806f001c00f814b00460074048878112821ff449a8afd127a2c9449b814d033e06240db86cd0d9e00841f383f107e618dc1058037111e2f4c0b5870d08ea) (ReplayFast.packedGroup 5 0x1e004816d00060034002801d0002077420e80090396152400382c5030218dc3658041056235941d98037079225344a789470cc20c0417f88dd124621e47268c5709ba00c2004c003000200340028007058a05ec0ee841d030218dc365804f009617243c88c21129e112c491849b0955001e001800103ba00240b68003001a0004002801d03ba107400481cb0a92001c02382230916060431b86cb06420434020804905623f2c03c83b3006e0f244a7894712a6004c330844f08aa0c0417f892310f2051c3fe84ff0062224c02d8081005d002600380470a6e10440074007881e026a002c003000208f2001c0110002000c00381cb00da060409e800500ae05b2002c00d0002007420e85c90a9209dc31f8005058a0024158801b04da0d2c1058017129a23744458c8d10ce275c38c8b510ce60bf417d844f01d60f6c1f9832e802f1e440064009801a00742e485490c7e0ecc3cc894d129e251c46e8c8d10ce0a3c43c84ed13ae310c73d83010061001e006800100061f643a682b10766180c03682770c7e001420e87930a86251c2508dd5007611ba001c0110002003400e8017030218dc00183870032072c00385490bd2172400f869500420b1471c83df015a009c004895b12b223645c4889b1f96019c6fb85a9025e01842b088c7030e12e423a85768013003400e80010b92072c2f4854917ee333c4b682d90a421f9c455894d128e0f7443c8df70b5202dc25c8009010d0086006801d0002060400c81cb002e001c2f485c9003e1614117853d00060e1c31b86890042047c4d2809507560f141e3895b12b21adc36a849907ba226c88688331bee04ac05b83a3027205f40b680a70835008600c870102da003400080190396005c00385e9030217242c2822f003e000c03b809d17820922003c001001a00640e58003070e060431b8017000e09dc00284c100420b1471c83df015a008c00f891d129a32342b48c628047003400e85d30046104c432802d0269008600c802102d9008e006801d0ba206c2010c0010006001c00280190396060400b84c120c208bc03b85fb00450066000800d003a000c1c381810c6e005c2b380210332006401282c51c720f7c1b085430b9202b4013802b07ea082c01483fd0732158402980e315f100ae00e800d0c6e150c2e48027015a0d841ef8e39005600a41fe8399081a158441688bf00a617bc4ad895910ce2e2444d8df7021202dc0438009184e12e2015c01d001a38e431b83f90fce1584290894d12a60ff445c8c8d10ce0f1c0d680cf02ce164c05b814f010d009e767871f12b62564646889b016619ba012c0190042000c39d80010446)) (q (ReplayFast.packedGroup 2 0x1a443c8865118e1c5c244800f09721c0c35f8014801f00342e4854300863bda004c00300020034002801d03ba10740c086cb000e09b415881631aca0ecc1f48cc7079225344a789470cc223746468923112a2d1c38b8393037a1932003c011000600040c0863703ba10740038001001a00140c08469060d) (ReplayFast.packedGroup 1 0x88003003a00040068005000e09b40c081dd0d9618dc20e8009070e17241038c210f220bf417d844f08aa25344a789470d36002c6468923121a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465175 : (runProg 6 (evenMask 217) (s2465175,get4 s2465175 0) p2465175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h42 h44 h51 h52 h58 h59 h61 h64 h112 h115 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465175 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z3997,Z897,Z897⟩,Z1552,(R u112 Z2413 112)⟩,⟨⟨(R u7 Z296 7),Z3568,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1783,Z2688⟩,⟨⟨Z513,Z3787,Z513,Z513⟩,(R u57 Z1235 57),(R u7 Z1962 7),Z2806⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1424 u96 96),(R (R Z2221 u108 108) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨(R Z949 u115 115),Z4018,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u32 Z1598 32),(R u112 Z2469 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3614,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z4129,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1844,(R Z2725 u61 61)⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,Z1322,(R u71 Z2002 71),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1476 u89 89) u125 125),Z2283,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,Z4041,Z987,Z987⟩,Z1661,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4160,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2758⟩,⟨⟨Z612,Z3864,Z612,Z612⟩,Z1375,(R u57 (R u42 Z2067 42) 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3955,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1493 32),(R (R Z2327 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3521,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4062,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1741 u106 106),(R u122 Z2582 122)⟩,⟨⟨Z474,Z3733,Z474,Z474⟩,Z1186,(R u6 Z1921 6),Z2781⟩,⟨⟨(R u6 Z650 6),Z3895,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1392 32),(R u44 (R u42 Z2130 42) 44),Z2908⟩,⟨⟨Z863,Z3977,Z863,Z863⟩,(R Z1530 u96 96),(R u112 Z2371 112),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z905 51),Z4005,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1573,(R u112 Z2418 112)⟩,⟨⟨(R u71 Z302 71),Z3574,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z4103,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1798 u115 115),Z2692⟩,⟨⟨Z522,Z3803,Z522,Z522⟩,Z1274,(R u7 Z1971 7),Z2810⟩,⟨⟨(R u7 Z700 7),Z3920,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1429,(R u44 (R u42 Z2227 42) 44),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3427,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z956,Z4025,Z956,Z956⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2481 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3620,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z4135,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1850 u108 108),Z2736⟩,⟨⟨(R Z579 u108 108),Z3835,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1344 u59 59),Z2011,Z2840⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,(R (R Z1480 u89 89) u125 125),(R Z2297 u61 61),(R u122 Z3203 122)⟩⟩,⟨⟨⟨Z187,Z3496,Z187,Z187⟩,⟨Z995,Z4046,Z995,Z995⟩,(R (R Z1687 u105 105) u113 113),Z2541⟩,⟨⟨(R u42 Z428 42),Z3689,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u71 Z1152 71),Z4164,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,Z2762⟩,⟨⟨Z619,Z3874,Z619,Z619⟩,Z1379,(R u57 Z2076 57),Z2886⟩,⟨⟨(R u1 Z811 1),Z3961,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R u42 Z2335 42),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3545,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4068,Z1037,Z1037⟩,(R Z1745 u106 106),(R u51 Z2607 51)⟩,⟨⟨Z486,Z3741,Z486,Z486⟩,Z1202,(R u70 Z1935 70),Z2785⟩,⟨⟨(R u70 Z661 70),Z3899,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1399,(R u44 Z2175 44),(R u57 Z2926 57)⟩,⟨⟨Z871,Z3981,Z871,Z871⟩,(R u32 Z1535 32),Z2394,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z913 51),Z4010,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1579,Z2422⟩,⟨⟨(R u71 Z310 71),Z3579,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z4109,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1810 44),(R Z2697 u115 115)⟩,⟨⟨(R u44 Z540 44),Z3809,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1292 u58 58),(R u7 Z1977 7),Z2814⟩,⟨⟨Z709,Z3926,Z709,Z709⟩,Z1445,(R u44 (R u42 Z2237 42) 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u52 52),Z4030,(R Z976 u52 52),(R Z976 u52 52)⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2485 112)⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4139,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1864,(R Z2750 u125 125)⟩,⟨⟨Z586,Z3841,Z586,Z586⟩,(R Z1348 u59 59),Z2038,(R Z2853 u115 115)⟩,⟨⟨(R u112 Z769 112),Z3945,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1484 32),Z2304,Z3231⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4051,Z1001,Z1001⟩,Z1705,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u42 Z437 42),Z3707,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1158,(R Z1900 u69 69),Z2767⟩,⟨⟨(R Z628 u69 69),Z3878,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,(R u57 Z2083 57),Z2896⟩,⟨⟨Z845,Z3969,Z845,Z845⟩,Z1513,(R u42 Z2346 42),Z3292⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3550,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4074,Z1045,Z1045⟩,(R u51 Z1754 51),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z496,Z3763,Z496,Z496⟩,(R u57 Z1220 57),(R u70 Z1944 70),Z2791⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,Z2183,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z876,Z3985,Z876,Z876⟩,(R u32 Z1539 32),Z2399,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4014,Z926,Z926⟩,(R Z1584 u96 96),Z2434⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3593,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1832,Z2704⟩,⟨⟨Z559,Z3817,Z559,Z559⟩,(R u122 Z1308 122),(R u71 Z1994 71),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z721 71),Z3932,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),(R (R u44 Z2248 44) u48 48),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3467,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,Z4034,Z983,Z983⟩,(R u1 Z1649 1),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z386 1),Z3645,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),Z2754⟩,⟨⟨(R Z601 u5 5),Z3860,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),Z2049,(R Z2858 u115 115)⟩,⟨⟨Z792,Z3949,Z792,Z792⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3512,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,Z1720,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z450,Z3719,Z450,Z450⟩,(R u32 Z1174 32),(R u6 Z1914 6),Z2776⟩,⟨⟨(R u6 Z642 6),Z3882,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1388 32),(R u42 Z2122 42),Z2903⟩,⟨⟨Z854,Z3973,Z854,Z854⟩,Z1525,(R u112 Z2359 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3559,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,Z1768,Z2684⟩,⟨⟨Z506,Z3780,Z506,Z506⟩,(R u57 Z1229 57),(R u70 Z1950 70),Z2800⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2214,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z892,Z3991,Z892,Z892⟩,(R u32 Z1544 32),(R u112 Z2409 112),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z3998,Z898,Z898⟩,Z1553,(R u112 Z2414 112)⟩,⟨⟨(R u7 Z297 7),Z3569,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1795 u115 115),Z2689⟩,⟨⟨Z516,Z3789,Z516,Z516⟩,Z1237,(R u7 Z1965 7),(R u51 Z2807 51)⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1426 u96 96),(R (R Z2222 u105 105) u123 123),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3422,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4020,Z951,Z951⟩,(R u32 Z1601 32),(R u112 Z2471 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3615,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4130,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1846 u108 108),(R Z2726 u61 61)⟩,⟨⟨(R Z575 u108 108),Z3829,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1327,(R u71 Z2003 71),Z2834⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1477 u89 89) u125 125),Z2285,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z4043,Z990,Z990⟩,(R u65 Z1670 65),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3665,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1146 71),Z4161,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2759⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R u32 Z1376 32),(R u57 (R u42 Z2070 42) 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3956,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1494 32),(R (R Z2328 u105 105) u125 125),Z3257⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3522,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4063,Z1032,Z1032⟩,Z1742,Z2583⟩,⟨⟨Z480,Z3735,Z480,Z480⟩,Z1190,(R u6 Z1923 6),Z2782⟩,⟨⟨(R u6 Z651 6),Z3896,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1393 32),(R u44 (R u42 Z2132 42) 44),Z2909⟩,⟨⟨Z866,Z3978,Z866,Z866⟩,(R Z1531 u96 96),(R Z2380 u106 106),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z907 51),Z4007,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1575,Z2419⟩,⟨⟨(R u71 Z303 71),Z3575,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4104,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2693⟩,⟨⟨Z526,Z3805,Z526,Z526⟩,Z1275,(R u7 Z1973 7),(R u51 Z2811 51)⟩,⟨⟨(R u7 Z701 7),Z3921,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1433,(R u44 Z2231 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z957,Z4027,Z957,Z957⟩,(R (R u32 Z1610 32) u64 64),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z368,Z3623,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1851 u108 108),Z2742⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,(R Z1345 u59 59),Z2014,Z2841⟩,⟨⟨(R u32 Z745 32),Z3942,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,(R Z2299 u61 61),Z3204⟩⟩,⟨⟨⟨Z188,Z3498,Z188,Z188⟩,⟨Z998,Z4047,Z998,Z998⟩,Z1693,Z2547⟩,⟨⟨(R u42 Z431 42),Z3690,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u71 Z1153 71),Z4165,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,Z2764⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,(R u32 Z1380 32),(R u57 Z2078 57),Z2890⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R u42 Z2336 42),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3546,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4070,Z1039,Z1039⟩,Z1746,(R u51 Z2610 51)⟩,⟨⟨Z490,Z3754,Z490,Z490⟩,(R Z1210 u96 96),(R u70 Z1938 70),Z2786⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R u44 Z2177 44),(R u57 Z2927 57)⟩,⟨⟨Z872,Z3982,Z872,Z872⟩,(R u32 Z1536 32),Z2395,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z916 51),Z4011,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1581 u96 96),Z2424⟩,⟨⟨(R u71 Z311 71),Z3581,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4110,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u44 Z1817 44),(R Z2698 u115 115)⟩,⟨⟨(R u44 Z543 44),Z3810,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1293 u58 58),(R u7 Z1978 7),Z2815⟩,⟨⟨(R u71 Z714 71),Z3929,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u61 61),(R u44 (R u42 Z2238 42) 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,⟨(R Z977 u52 52),Z4031,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1640,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1866,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,Z1353,(R u112 Z2042 112),(R Z2854 u115 115)⟩,⟨⟨(R u112 Z772 112),Z3946,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1485 32),Z2306,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3506,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4053,Z1002,Z1002⟩,(R u42 Z1707 42),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u42 Z440 42),Z3708,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1163,(R Z1901 u69 69),Z2768⟩,⟨⟨Z633,Z3879,Z633,Z633⟩,Z1385,(R u44 (R u42 Z2118 42) 44),Z2898⟩,⟨⟨Z847,Z3970,Z847,Z847⟩,Z1514,(R u42 Z2348 42),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3553,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4075,Z1048,Z1048⟩,(R u51 Z1758 51),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z501,Z3775,Z501,Z501⟩,(R u57 Z1223 57),(R u70 Z1946 70),Z2792⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2185,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z878,Z3986,Z878,Z878⟩,(R u32 Z1540 32),Z2401,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3403,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z4015,Z929,Z929⟩,(R Z1585 u96 96),(R u112 Z2463 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3596,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z4125,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1835,Z2707⟩,⟨⟨Z561,Z3823,Z561,Z561⟩,(R u122 Z1310 122),(R u71 Z1997 71),Z2820⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2276,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z4036,Z984,Z984⟩,(R u1 Z1653 1),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3649,Z391,Z391⟩,⟨(R u7 Z1130 7),Z4152,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1876 u5 5),Z2755⟩,⟨⟨(R Z602 u5 5),Z3861,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u112 Z2051 112),Z2859⟩,⟨⟨(R u1 Z795 1),Z3950,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2324 u105 105),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3515,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4059,Z1019,Z1019⟩,Z1722,(R u122 Z2578 122)⟩,⟨⟨Z459,Z3721,Z459,Z459⟩,Z1176,(R u6 Z1915 6),Z2777⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u42 Z2124 42),Z2904⟩,⟨⟨Z856,Z3974,Z856,Z856⟩,Z1526,Z2363,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3563,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z4081,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1773,Z2685⟩,⟨⟨Z507,Z3783,Z507,Z507⟩,(R u57 Z1231 57),(R u70 Z1951 70),Z2801⟩,⟨⟨(R u70 Z679 70),Z3909,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z894,Z3992,Z894,Z894⟩,Z1547,(R u112 Z2410 112),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z4001,Z900,Z900⟩,Z1571,(R u112 Z2415 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3570,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1796 u115 115),Z2690⟩,⟨⟨Z519,Z3792,Z519,Z519⟩,Z1269,(R u7 Z1967 7),Z2808⟩,⟨⟨(R u7 Z695 7),Z3916,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1427 u96 96),(R u44 (R u42 Z2225 42) 44),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3424,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4022,Z952,Z952⟩,(R u32 Z1604 32),(R u112 Z2475 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3616,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z4131,Z1105,Z1105⟩,(R Z1847 u108 108),Z2729⟩,⟨⟨(R Z577 u108 108),Z3830,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1333,(R u71 Z2004 71),Z2835⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2287,(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z992,Z4044,Z992,Z992⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨Z421,Z3668,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4162,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2760⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,Z1377,(R u57 (R u42 Z2072 42) 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3959,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1496 32),Z2329,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3524,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4065,Z1034,Z1034⟩,(R Z1743 u106 106),(R u122 Z2585 122)⟩,⟨⟨Z481,Z3737,Z481,Z481⟩,Z1193,(R u6 Z1924 6),Z2783⟩,⟨⟨(R u6 Z653 6),Z3897,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1394 32),(R (R u42 Z2142 42) u58 58),Z2910⟩,⟨⟨Z868,Z3979,Z868,Z868⟩,(R Z1533 u96 96),Z2382,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z4008,Z909,Z909⟩,Z1576,Z2420⟩,⟨⟨(R u71 Z308 71),Z3577,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4106,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,(R Z2694 u115 115)⟩,⟨⟨Z527,Z3806,Z527,Z527⟩,Z1277,(R u7 Z1974 7),(R u51 Z2812 51)⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1439,(R u44 Z2232 44),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u52 52),Z4028,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R u32 Z1611 32) u64 64),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u1 Z370 1),Z3625,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4137,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z583,Z3839,Z583,Z583⟩,(R Z1346 u59 59),Z2023,Z2846⟩,⟨⟨(R u32 Z751 32),Z3943,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),(R Z2300 u61 61),(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z189,Z3500,Z189,Z189⟩,⟨Z999,Z4048,Z999,Z999⟩,Z1696,Z2548⟩,⟨⟨Z433,Z3691,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4166,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,Z2765⟩,⟨⟨Z625,Z3876,Z625,Z625⟩,(R u32 Z1381 32),(R u57 Z2080 57),Z2891⟩,⟨⟨(R u65 Z830 65),Z3965,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,Z2337,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3547,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z4072,Z1041,Z1041⟩,(R u51 Z1749 51),(R u51 Z2613 51)⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,(R Z1213 u96 96),(R u70 Z1940 70),Z2787⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R u44 Z2179 44),(R u57 Z2928 57)⟩,⟨⟨Z873,Z3983,Z873,Z873⟩,(R u32 Z1537 32),Z2396,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z4012,Z919,Z919⟩,(R Z1582 u96 96),Z2425⟩,⟨⟨(R u71 Z312 71),Z3589,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z4111,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,Z2700⟩,⟨⟨Z548,Z3811,Z548,Z548⟩,(R Z1294 u58 58),(R u71 Z1988 71),(R u51 Z2817 51)⟩,⟨⟨(R u71 Z717 71),Z3930,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u61 61),(R u44 (R u42 Z2239 42) 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3456,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4032,Z981,Z981⟩,(R u1 Z1644 1),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u1 Z382 1),Z3642,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1126 7),Z4149,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1869,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,Z1365,(R u112 Z2045 112),(R Z2855 u115 115)⟩,⟨⟨(R u112 Z778 112),Z3947,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1486,Z2311,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3509,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4054,Z1003,Z1003⟩,(R u42 Z1710 42),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z442,Z3710,Z442,Z442⟩,(R u32 Z1168 32),(R u6 Z1909 6),Z2770⟩,⟨⟨(R u6 Z635 6),Z3880,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1386 32),(R u44 (R u42 Z2119 42) 44),Z2900⟩,⟨⟨Z849,Z3971,Z849,Z849⟩,Z1516,(R u112 Z2357 112),Z3295⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3555,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4076,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1760 51),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2793⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,Z2188,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z882,Z3987,Z882,Z882⟩,(R u32 Z1541 32),(R Z2404 u48 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3410,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4016,Z935,Z935⟩,(R u32 Z1589 32),(R u112 Z2464 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z4127,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1837,(R Z2721 u61 61)⟩,⟨⟨Z567,Z3826,Z567,Z567⟩,(R u122 Z1315 122),(R u71 Z1999 71),Z2821⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2278,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,Z4038,Z985,Z985⟩,(R u1 Z1655 1),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4158,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,Z2756⟩,⟨⟨Z609,Z3862,Z609,Z609⟩,(R Z1373 u123 123),(R u112 Z2054 112),Z2862⟩,⟨⟨(R u1 Z798 1),Z3951,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R (R Z2325 u105 105) u125 125),Z3245⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3517,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4060,Z1022,Z1022⟩,Z1725,Z2579⟩,⟨⟨(R Z469 u106 106),Z3722,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u32 Z1178 32),(R u6 Z1918 6),Z2778⟩,⟨⟨(R u6 Z647 6),Z3884,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,(R u42 Z2126 42),Z2906⟩,⟨⟨Z858,Z3975,Z858,Z858⟩,(R Z1528 u96 96),Z2365,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3564,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,Z2686⟩,⟨⟨Z510,Z3784,Z510,Z510⟩,(R u57 Z1232 57),Z1952,Z2804⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1421,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z895,Z3995,Z895,Z895⟩,Z1549,(R u112 Z2411 112),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 Z902 51),Z4002,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1572,(R u112 Z2416 112)⟩,⟨⟨(R u71 Z301 71),Z3572,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1797 u115 115),Z2691⟩,⟨⟨Z521,Z3801,Z521,Z521⟩,Z1271,(R u7 Z1968 7),Z2809⟩,⟨⟨(R u7 Z697 7),Z3919,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u44 (R u42 Z2226 42) 44),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z4023,Z953,Z953⟩,(R u32 Z1608 32),(R u112 Z2477 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3619,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,(R Z1849 u108 108),Z2730⟩,⟨⟨(R Z578 u108 108),Z3833,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1336,Z2005,Z2836⟩,⟨⟨Z735,Z3939,Z735,Z735⟩,(R (R Z1479 u89 89) u125 125),Z2291,(R u122 Z3202 122)⟩⟩,⟨⟨⟨Z163,Z3495,Z163,Z163⟩,⟨Z994,Z4045,Z994,Z994⟩,(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨Z424,Z3670,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4163,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2761⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,Z1378,(R u57 (R u42 Z2074 42) 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z809 1),Z3960,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1497 32),(R u42 Z2334 42),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3531,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z4067,Z1035,Z1035⟩,(R Z1744 u106 106),(R Z2590 u113 113)⟩,⟨⟨Z484,Z3739,Z484,Z484⟩,Z1196,(R u6 Z1925 6),Z2784⟩,⟨⟨Z656,Z3898,Z656,Z656⟩,Z1395,Z2170,Z2911⟩,⟨⟨Z870,Z3980,Z870,Z870⟩,Z1534,Z2393,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z911 51),Z4009,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1578,Z2421⟩,⟨⟨(R u71 Z309 71),Z3578,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z4108,Z1079,Z1079⟩,(R u44 Z1804 44),(R Z2695 u115 115)⟩,⟨⟨Z528,Z3808,Z528,Z528⟩,(R Z1291 u58 58),(R u7 Z1976 7),(R u51 Z2813 51)⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R u44 Z2233 44),Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z4029,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R u32 Z1612 32) u64 64),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u1 Z373 1),Z3627,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z584,Z3840,Z584,Z584⟩,(R Z1347 u59 59),(R Z2033 u48 48),Z2847⟩,⟨⟨(R Z761 u48 48),Z3944,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1483 32),(R Z2301 u61 61),Z3211⟩⟩,⟨⟨⟨Z190,Z3501,Z190,Z190⟩,⟨Z1000,Z4049,Z1000,Z1000⟩,(R u42 Z1701 42),Z2560⟩,⟨⟨(R u42 Z434 42),Z3696,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u71 Z1156 71),Z4167,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,Z2766⟩,⟨⟨(R Z627 u69 69),Z3877,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1382 32),(R u57 Z2081 57),Z2892⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3966,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1512,Z2339,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3548,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4073,Z1043,Z1043⟩,(R u51 Z1752 51),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z495,Z3757,Z495,Z495⟩,(R Z1214 u96 96),(R u70 Z1941 70),Z2788⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,Z2181,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z875,Z3984,Z875,Z875⟩,(R u32 Z1538 32),Z2398,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4013,Z925,Z925⟩,(R Z1583 u96 96),Z2427⟩,⟨⟨(R u71 Z313 71),Z3591,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z4112,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1831,Z2703⟩,⟨⟨Z554,Z3816,Z554,Z554⟩,(R Z1295 u58 58),(R u71 Z1993 71),(R u51 Z2818 51)⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1452 u61 61),(R u44 Z2243 44),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3458,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z4033,Z982,Z982⟩,(R u1 Z1647 1),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u1 Z385 1),Z3644,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4150,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2753⟩,⟨⟨Z599,Z3859,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2048 112),(R Z2857 u115 115)⟩,⟨⟨(R Z786 u96 96),Z3948,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,Z2317,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3510,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,Z1716,(R Z2566 u58 58)⟩,⟨⟨Z448,Z3713,Z448,Z448⟩,(R u32 Z1172 32),(R u6 Z1912 6),Z2771⟩,⟨⟨(R u6 Z638 6),Z3881,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1387 32),(R u44 (R u42 Z2121 42) 44),Z2902⟩,⟨⟨Z852,Z3972,Z852,Z852⟩,Z1517,(R u112 Z2358 112),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3557,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4078,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 Z1763 51),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z504,Z3778,Z504,Z504⟩,(R u57 Z1226 57),(R u70 Z1949 70),Z2794⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R Z2196 u59 59),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z884,Z3988,Z884,Z884⟩,(R u32 Z1543 32),(R Z2407 u48 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z947 u115 115),Z4017,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u32 Z1592 32),(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3613,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4128,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1841,(R Z2722 u61 61)⟩,⟨⟨Z570,Z3827,Z570,Z570⟩,(R Z1316 u89 89),(R u71 Z2000 71),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2280,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3471,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z4039,Z986,Z986⟩,(R u1 Z1659 1),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4159,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2757⟩,⟨⟨Z610,Z3863,Z610,Z610⟩,(R (R Z1374 u89 89) u123 123),Z2060,Z2863⟩,⟨⟨(R u1 Z800 1),Z3952,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1492 32),(R Z2326 u125 125),Z3246⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3519,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,(R u122 Z2581 122)⟩,⟨⟨(R Z472 u106 106),Z3727,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u32 Z1181 32),(R u6 Z1920 6),Z2780⟩,⟨⟨(R u6 Z648 6),Z3886,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,(R u44 (R u42 Z2128 42) 44),Z2907⟩,⟨⟨Z860,Z3976,Z860,Z860⟩,(R Z1529 u96 96),(R u112 Z2369 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z4085,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1777,Z2687⟩,⟨⟨Z512,Z3786,Z512,Z512⟩,(R u57 Z1234 57),Z1958,Z2805⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1422 u96 96),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3052⟩,⟨⟨Z896,Z3996,Z896,Z896⟩,Z1550,(R u112 Z2412 112),Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465175 ok2465175)
