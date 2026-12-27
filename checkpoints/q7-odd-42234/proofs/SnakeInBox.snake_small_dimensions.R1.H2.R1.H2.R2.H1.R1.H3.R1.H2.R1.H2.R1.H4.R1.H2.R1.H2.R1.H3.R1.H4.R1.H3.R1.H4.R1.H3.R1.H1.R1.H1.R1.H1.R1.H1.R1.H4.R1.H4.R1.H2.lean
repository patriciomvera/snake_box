import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 3154436131) (lf 12080701492) (lf 3154436131) (lf 3154436131)) (lf 11806208975238779568176) (lf 121510733455565)) (node (node (lf 647199) (lf 3522861) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 119858042454056) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 7181459523)) (node (node (lf 118209782210711) (lf 3162451) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538930286629) (lf 123159530176596) (lf 33538930286629) (lf 33538930286629)) (lf 16040730831) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 12617996332616565440534) (lf 141303419347153))) (node (node (node (lf 873787397950718084) (lf 3293453) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061861) (lf 15033491552) (lf 31339370061861) (lf 31339370061861)) (lf 111063963566275) (lf 53332690034719)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 128654940913716) (lf 4228243495) (lf 4228243495)) (lf 58829979623499) (lf 127558718357668)) (node (node (lf 32437539397651) (lf 3490139) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339772698647) (lf 131956025983066) (lf 31339772698647) (lf 31339772698647)) (lf 114912858317001) (lf 132507057873101)) (node (node (lf 15100813471) (lf 3441023) (lf 15100813471) (lf 15100813471)) (lf 35738221977629) (lf 8120967241) (lf 17181909224))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 12215001142) (lf 128105521225897) (lf 128105521225897)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 82814444134824463330082835) (lf 3211583) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622121) (lf 12482773050) (lf 35737416622121) (lf 35737416622121)) (lf 6241755211) (lf 136905372803273)) (node (node (lf 4093878299) (lf 3539301) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (lf 5839151123) (lf 9298240007368015970476)) (node (node (lf 93469629776035) (lf 12214902838) (lf 93469629776035) (lf 93469629776035)) (lf 851282596235411612) (lf 12765570287955625001034) (lf 208915598770236))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 14295474325) (lf 3162439) (lf 14295474325) (lf 14295474325)) (node (lf 1080961228892078224) (lf 15301640256) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15906611405) (lf 61030076801099)) (node (node (lf 12684861589) (lf 3375473) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 121510330671253) (lf 909359)) (node (node (lf 125905692565667) (lf 15301910628) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 51133398294557) (lf 210014103650366)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 12483354682) (lf 96218610196643) (lf 96218610196643)) (lf 11806208974138999439392) (lf 139103322218709)) (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 128106595147913) (lf 59930162274341)) (node (node (lf 12416376981) (lf 3424597) (lf 12416376981) (lf 12416376981)) (node (lf 11363446580124630417428) (lf 136353669906516) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972615) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 14430027926) (lf 9445818464107210014896))) (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (node (lf 10920724719606218145800) (lf 15704580202) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55531042021443) (lf 6376087639)) (node (node (lf 1450129) (lf 3178809) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 7449665575)) (node (node (lf 50031738740763) (lf 3211615) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835947558) (lf 128657893703776) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132505178579145) (lf 130307900350637)) (node (node (lf 2617548835) (lf 57349) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 1549304248956272712) (lf 140754200363192))) (node (node (node (lf 9740205138888510980100) (lf 3244315) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8560118009301034123400) (lf 1187904) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 84672462880915) (lf 3375425) (lf 84672462880915) (lf 84672462880915)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 1117024664621449416)) (node (node (lf 6241394717) (lf 3457383) (lf 6241394717) (lf 6241394717)) (lf 66524816023607) (lf 1744981) (lf 7584211051)) (node (node (lf 55528894275619) (lf 1089600) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022027194524) (lf 12765570287405265141786) (lf 17249050845))) (node (node (node (lf 1679493) (lf 3375401) (lf 1679493) (lf 1679493)) (node (lf 3288703019) (lf 16107315312) (lf 3288703019) (lf 3288703019)) (lf 927851487757353094) (lf 1013431976714698912)) (node (node (lf 1237015) (lf 3408201) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 16912449600) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 120960574849172) (lf 131957436268718)) (node (node (lf 125906229469349) (lf 16107217008) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 68725987057749) (lf 141303956250849)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 13422878792) (lf 783718705347707014) (lf 783718705347707014)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 1695879) (lf 3277107) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (lf 936859236700815496) (lf 13134568224772871192612)) (node (node (lf 828750302433935496) (lf 3424599) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103366442524836) (lf 125358687682646) (lf 103366442524836) (lf 103366442524836)) (lf 1712209) (lf 68726792429645)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 5839167561) (lf 9445818463007429755056))) (node (node (node (lf 1351813) (lf 3424531) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 16644104312) (lf 97318121824393) (lf 97318121824393)) (lf 97926090784102505085681668) (lf 6376054815)) (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 196819963920422)) (node (node (lf 102814874558611) (lf 3375457) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 128658162139236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 95509714816837451367415836) (lf 52233044189259) (lf 2072763))) (node (node (node (lf 368657) (lf 3178785) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 6510338081)) (node (node (lf 10182836931262867980292) (lf 3547567) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91882494582086001678942224) (lf 131953878499386) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 100344827939109294114947140) (lf 1117024664621220008)) (node (node (lf 85837127663781805736280084) (lf 3391851) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119913) (lf 51132995625029) (lf 7584211023)) (node (node (lf 55528894341157) (lf 14228168788) (lf 55528894341157) (lf 55528894341157)) (lf 4362592315) (lf 999920078253801626) (lf 141304224522429))) (node (node (node (lf 918828892453732484) (lf 3522857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 16912621692) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 1153045214430625952)) (node (node (lf 10256777031044682629126) (lf 3195211) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840803) (lf 123158724870216) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 3424627) (lf 2080595991) (lf 2080595991)) (lf 34638710399027) (lf 5839151175) (lf 62129856946225)) (node (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015844126878) (lf 68725718556749) (lf 141303889133792)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 14362402902) (lf 1384489) (lf 1384489)) (lf 97322144410151951708749891) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 128108474179749)) (node (node (lf 101165808402568) (lf 3293529) (lf 101165808402568) (lf 101165808402568)) (node (lf 846777897163456660) (lf 138552827412566) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192781) (lf 110016824868412175078228012)) (node (node (lf 53330676293661) (lf 3539325) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 8120885321) (lf 203416228479026))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 11275477032) (lf 101716705222821) (lf 101716705222821)) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 3422740499) (lf 3195197) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 128655075131446) (lf 16040583343) (lf 16040583343)) (lf 1053962173398221003) (lf 132506789388457)) (node (node (lf 981871590655615122) (lf 3391845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167352037526) (lf 131957099724906) (lf 101167352037526) (lf 101167352037526)) (lf 5704933443) (lf 139104127590605)) (node (node (lf 87650737709102135901454371) (lf 11275378728) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 51133398212635) (lf 138554170359994))) (node (node (node (lf 630813) (lf 3178789) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 14630920282) (lf 96218878664867) (lf 96218878664867)) (lf 5302181955) (lf 12986944728738600452128)) (node (node (lf 14295408787) (lf 3490115) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833321) (lf 14227767360) (lf 132503030833321) (lf 132503030833321)) (lf 14832771277) (lf 61030211084331)) (node (node (lf 14832345243) (lf 3195245) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 6241820693) (lf 7449960495)) (node (node (lf 95119098552483) (lf 14630821978) (lf 95119098552483) (lf 95119098552483)) (lf 4362592303) (lf 68725987057755) (lf 25636487230))) (node (node (node (lf 253959) (lf 3260715) (lf 253959) (lf 253959)) (node (lf 7315234853) (lf 11274813480) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 12282224791) (lf 3391821) (lf 12282224791) (lf 12282224791)) (node (lf 33538930286643) (lf 136352864600136) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 62129722712141)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 5839052823) (lf 1657386792527724592)) (node (node (lf 2751782947) (lf 1187975) (lf 2751782947) (lf 2751782947)) (lf 35738356228145) (lf 123709890978005) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 3691307043) (lf 12214255623) (lf 3691307043) (lf 3691307043)) (lf 11806208975238779568160) (lf 139103053766869)) (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 123156577386536) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 7181459491)) (node (node (lf 7896026205551422750854) (lf 3277139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661720085) (lf 125358553464916) (lf 33538661720085) (lf 33538661720085)) (lf 13893198023) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3473785) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 122609976533143) (lf 141303419314385))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145828) (lf 15301640199) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1613893) (lf 6510338135)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (lf 58829174300739) (lf 129757741613220)) (node (node (lf 50029725442067) (lf 3539291) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638307680295) (lf 136354072559706) (lf 34638307680295) (lf 34638307680295)) (lf 123709085573321) (lf 132507057873069)) (node (node (lf 15100813469) (lf 3473791) (lf 15100813469) (lf 15100813469)) (lf 68723839311925) (lf 1549291054145634376) (lf 140754200363192))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 12482723857) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 1008928926708908190)) (node (node (lf 10134659219) (lf 3277119) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 109963645616186) (lf 62125695688745) (lf 62125695688745)) (lf 7315497035) (lf 136905372803241)) (node (node (lf 6241361947) (lf 3359079) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813353) (lf 138555109113976) (lf 31339772813353) (lf 31339772813353)) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 1135011022429913260) (lf 12765570287955625000986) (lf 208915598639164))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 15704342545) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 141302345490593)) (node (node (lf 14295670933) (lf 3211591) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 15704342592) (lf 3691421747) (lf 3691421747)) (lf 8707854109071898132676) (lf 61030076801067)) (node (node (lf 14832345237) (lf 3408241) (lf 14832345237) (lf 14832345237)) (lf 16711622839) (lf 14765695172) (lf 132507192090831)) (node (node (lf 125906229436579) (lf 15704342533) (lf 125906229436579) (lf 125906229436579)) (lf 4228309039) (lf 68725718605901) (lf 141304224751857)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 524295) (lf 100616656707747) (lf 100616656707747)) (lf 1597507) (lf 123709890928797)) (node (node (lf 1695889) (lf 3326257) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 136350717116456) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 1603340847750594628)) (node (node (lf 12416458903) (lf 3473749) (lf 12416458903) (lf 12416458903)) (node (lf 11363464594523139899412) (lf 138552693194836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714439) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 122060220711062) (lf 8892402629997261095088))) (node (node (node (lf 565253) (lf 3260687) (lf 565253) (lf 565253)) (node (lf 10920724719606218129416) (lf 16107044871) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530505183301) (lf 6376087631)) (node (node (lf 1712273) (lf 3211577) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 12214337590) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 196819964149830)) (node (node (lf 50031738707987) (lf 3277151) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835947542) (lf 131956428636256) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132506252353741) (lf 139104127639757)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 1549304248956256328) (lf 140754200363192))) (node (node (node (lf 13490266249) (lf 3277083) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034107016) (lf 13422362641) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670170696942895236) (lf 6510338141)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (lf 6241755205) (lf 1117024664621449384)) (node (node (lf 4093878293) (lf 3506535) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 6241820755) (lf 925807)) (node (node (lf 29140078370853) (lf 13422362629) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 14967087323) (lf 16980484317))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 16643981329) (lf 3020251173) (lf 3020251173)) (lf 963880284776317062) (lf 1153045214564941984)) (node (node (lf 47830836371475) (lf 3424585) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 2214846487) (lf 3539313) (lf 2214846487) (lf 2214846487)) (lf 16711622825) (lf 120960574849172) (lf 131957436039342)) (node (node (lf 125906229502117) (lf 16643981317) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 53332555767837) (lf 141304157634800)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 819747502366670982) (lf 14227767303) (lf 819747502366670982) (lf 819747502366670982)) (lf 5033746499) (lf 139103053717661)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 12080119860) (lf 3288719403) (lf 3288719403)) (lf 1044945627757707400) (lf 1603340847750348836)) (node (node (lf 87970997764232) (lf 3473751) (lf 87970997764232) (lf 87970997764232)) (node (lf 103366442524820) (lf 128657222615126) (lf 103366442524820) (lf 103366442524820)) (lf 62127843434569) (lf 68726792429613)) (node (node (lf 1318945) (lf 3441021) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 8120885333) (lf 811091))) (node (node (node (lf 1613957) (lf 3178773) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 16912449543) (lf 128104984289447) (lf 128104984289447)) (lf 97926681079912863791333380) (lf 105784551419033653416149022)) (node (node (lf 3422724115) (lf 3506491) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (lf 129206375243971) (lf 1612349146315407398)) (node (node (lf 120407194820755) (lf 3490145) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 131956697071716) (lf 105015777091735) (lf 105015777091735)) (lf 8855446076609906966672) (lf 132507057823917)) (node (node (lf 3422871587) (lf 1089553) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 52233044189211) (lf 1925339))) (node (node (node (lf 630801) (lf 3211553) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 4899528771) (lf 53332689952801)) (node (node (lf 10182981046450943836164) (lf 3391811) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494649641645491191824) (lf 136351925076026) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 13758980293) (lf 1925227)) (node (node (lf 10805813403) (lf 3441003) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 51132995624981) (lf 7584210991)) (node (node (lf 88253503491431971867082756) (lf 14362001413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211759) (lf 1810525) (lf 1153060608667254972))) (node (node (node (lf 253969) (lf 3162411) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 98967321215016) (lf 4094042157) (lf 4094042157)) (lf 4899528773) (lf 827491)) (node (node (lf 10256777044238822162438) (lf 3244363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959840787) (lf 125357748158536) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 1941613)) (node (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 5839151127) (lf 1657386792662171728)) (node (node (lf 8412526040113757855876) (lf 139271) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015575691422) (lf 68725718556701) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 14630469639) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 43435877294147) (lf 130307497435301)) (node (node (lf 101165808386184) (lf 3359067) (lf 101165808386184) (lf 101165808386184)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (lf 62128917192777) (lf 110016824881924623227781164)) (node (node (lf 10625612834976808796176) (lf 3359103) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723570860077) (lf 6510256201) (lf 2039929))) (node (node (node (lf 319495) (lf 3293461) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 12080021521) (lf 97318121808009) (lf 97318121808009)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 5570224147) (lf 3277117) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 136904835899593)) (node (node (lf 1286173) (lf 3424613) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 136355146301546) (lf 855785096552431766) (lf 855785096552431766)) (lf 5704933395) (lf 139104127590573)) (node (node (lf 11208532131) (lf 12080021509) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 52232909905995) (lf 2072701))) (node (node (node (lf 630829) (lf 3227941) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 15033171985) (lf 102816082665643) (lf 102816082665643)) (lf 5839052867) (lf 123710025212113)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (node (lf 797232803100295312) (lf 14362001472) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906513101) (lf 59930565173323)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 12416639157) (lf 5704818709) (lf 7449960527)) (node (node (lf 99517145063587) (lf 15033171973) (lf 99517145063587) (lf 99517145063587)) (lf 4362592287) (lf 53332555816989) (lf 25636356158))) (node (node (node (lf 385031) (lf 3309867) (lf 385031) (lf 385031)) (node (lf 7315365933) (lf 109962437656616) (lf 7315365933) (lf 7315365933)) (lf 5436416069) (lf 876643)) (node (node (lf 14429708439) (lf 3178833) (lf 14429708439) (lf 14429708439)) (node (lf 33538661834789) (lf 138551887888456) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 62129722712109)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (lf 33539064422427) (lf 52232641470535) (lf 141303419363561)) (node (node (lf 30239724216359) (lf 11274616839) (lf 30239724216359) (lf 30239724216359)) (lf 35738356162593) (lf 123709890977997) (lf 3227907))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 3691372583) (lf 12214919222) (lf 3691372583) (lf 3691372583)) (lf 11806208975238779502624) (lf 121510733455517)) (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 128107132035271) (lf 1876069)) (node (node (lf 10805764245) (lf 3375445) (lf 10805764245) (lf 10805764245)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972619) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3506553) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 14899929286) (lf 141303419314353))) (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 10920688686960707141640) (lf 15301927012) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55530236715075) (lf 6510338127)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 50031738724379) (lf 3277149) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (lf 132506252353743) (lf 139104127639781)) (node (node (lf 1008894837821505680) (lf 3506559) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723839311917) (lf 1549304248956272724) (lf 17181909176))) (node (node (node (lf 1630343) (lf 3162395) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 12483436602) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 1008928926440472734)) (node (node (lf 10403094675) (lf 3309887) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (lf 5436448837) (lf 132506789159081)) (node (node (lf 2214830101) (lf 3408231) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 6107586579) (lf 1957999)) (node (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913244) (lf 12765570287955624935450) (lf 1711436585126035516))) (node (node (node (lf 1286277) (lf 3309863) (lf 1286277) (lf 1286277)) (node (lf 1053944578930204834) (lf 15704662122) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393167559) (lf 141302345474209)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 16107044928) (lf 3959857203) (lf 3959857203)) (lf 1695823) (lf 58830516477995)) (node (node (lf 14832607389) (lf 3441009) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 14765695124) (lf 132507192090799)) (node (node (lf 99517413531813) (lf 15704563818) (lf 99517413531813) (lf 99517413531813)) (lf 4228309023) (lf 68725718605853) (lf 141304224751841)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 1105984) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 1302663) (lf 3162419) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 138549740404776) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 1603340847750594596)) (node (node (lf 12416458901) (lf 3490133) (lf 12416458901) (lf 12416458901)) (node (lf 11363464596172608667668) (lf 119861129461846) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 122060220711062) (lf 9445818464107209818288))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 16107233392) (lf 128104447402149) (lf 128104447402149)) (lf 55531042054213) (lf 6376087583)) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063703115) (lf 196819964149798)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437233557518980268054) (lf 136354475212896) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132506252353737) (lf 139104127639725)) (node (node (lf 3422855203) (lf 1089543) (lf 3422855203) (lf 3422855203)) (lf 95507501207548606221221916) (lf 1794139) (lf 2072811))) (node (node (node (lf 7379454313395251101828) (lf 3490077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 13422960712) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 53332690051153)) (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 7315497029) (lf 1080992018976014504)) (node (node (lf 6241361941) (lf 3539303) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 5704933445) (lf 7584211023)) (node (node (lf 55528357437477) (lf 13422862408) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 14967070923) (lf 16980353213))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 16644186232) (lf 4094009387) (lf 4094009387)) (lf 963883583311200390) (lf 9445746397716005126304)) (node (node (lf 47832446984211) (lf 3457353) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 117661166649416) (lf 3691405347) (lf 3691405347)) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 4228128799) (lf 3359091) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740264) (lf 1761367) (lf 131407344681134)) (node (node (lf 6641602578041397330052) (lf 16644087928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015844192430) (lf 68725987057741) (lf 141304157634784)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 14228185172) (lf 819750800968704134) (lf 819750800968704134)) (lf 5570617411) (lf 8265136760400524181660)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 109963242962996) (lf 3288719399) (lf 3288719399)) (lf 1044949476249747592) (lf 130307766132933)) (node (node (lf 101165808402580) (lf 3490135) (lf 101165808402580) (lf 101165808402580)) (node (lf 101167217803412) (lf 131955757547606) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192783) (lf 110016382146554406048989228)) (node (node (lf 35736342749213) (lf 3473789) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504365) (lf 6510272585) (lf 811059))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 16912539772) (lf 128105521160359) (lf 128105521160359)) (lf 117111478853827) (lf 123710025195735)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 120409073868947) (lf 3514795) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954168998) (lf 136354743648356) (lf 104465954168998) (lf 104465954168998)) (lf 5839167571) (lf 139104396091597)) (node (node (lf 3422904355) (lf 1187973) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 51133398278219) (lf 1925307))) (node (node (node (lf 237573) (lf 3277089) (lf 237573) (lf 237573)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5302198343) (lf 6510321745)) (node (node (lf 10537312403) (lf 3424579) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 138550948364346) (lf 132503030849709) (lf 132503030849709)) (lf 14832738507) (lf 61030211084387)) (node (node (lf 10537361557) (lf 3457387) (lf 10537361557) (lf 10537361557)) (lf 11511308765289750364200) (lf 46734814781461) (lf 909419)) (node (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 53332555817045) (lf 7449862207))) (node (node (node (lf 385041) (lf 3195179) (lf 385041) (lf 385041)) (node (lf 7315267629) (lf 100066832859176) (lf 7315267629) (lf 7315267629)) (lf 40136939708425) (lf 7181475939)) (node (node (lf 12282159251) (lf 3293515) (lf 12282159251) (lf 12282159251)) (node (lf 92484965266054652776169490) (lf 128656283091016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6375989319) (lf 62129722712165)) (node (node (lf 6375596059) (lf 3506547) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 6376054855) (lf 1657386792662171696)) (node (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 105180088500219139439820828) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 14630838362) (lf 31338833174565) (lf 31338833174565)) (lf 13624713411) (lf 1826911)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 50032947060803) (lf 129757943210180)) (node (node (lf 1269787) (lf 3391835) (lf 1269787) (lf 1269787)) (node (lf 34638441930803) (lf 125358956118106) (lf 34638441930803) (lf 34638441930803)) (lf 101553310987325458780586000) (lf 132507057873125)) (node (node (lf 10625756950164884652048) (lf 3383707) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860061) (lf 8120967253) (lf 25233924152))) (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 12080783412) (lf 128105521160357) (lf 128105521160357)) (lf 125908377182403) (lf 123710025162911)) (node (node (lf 3422773267) (lf 3309885) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 136904835899561)) (node (node (lf 2214830107) (lf 3457381) (lf 2214830107) (lf 2214830107)) (node (lf 104465886920854) (lf 138554169589866) (lf 104465886920854) (lf 104465886920854)) (lf 6107619411) (lf 9298240007368016167116)) (node (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 52232909905947) (lf 68726792364093))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 5839118407) (lf 141302345490653)) (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328720) (lf 14630469696) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832738501) (lf 59930565173291)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 51132995510293) (lf 7449960495)) (node (node (lf 125905424130211) (lf 15033475168) (lf 125905424130211) (lf 125905424130211)) (lf 4228341815) (lf 51133398294605) (lf 210014103650366))) (node (node (node (lf 647175) (lf 3326251) (lf 647175) (lf 647175)) (node (lf 90673421238059478307651620) (lf 116559507521576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4899512329) (lf 811075)) (node (node (lf 14429905047) (lf 3211601) (lf 14429905047) (lf 14429905047)) (node (lf 33538661834773) (lf 117661971955796) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 68726792478821)) (node (node (lf 86441664369572614550798358) (lf 3408249) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051498) (lf 47834326425623) (lf 141303419347177)) (node (node (lf 3154452519) (lf 11275395112) (lf 3154452519) (lf 3154452519)) (lf 35738222010417) (lf 139103322218715) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 12482723847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238511067168) (lf 123709890928845)) (node (node (lf 1302673) (lf 3260721) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 128654135607336) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 59930162520101)) (node (node (lf 10134659209) (lf 3391829) (lf 10134659209) (lf 10134659209)) (node (lf 11363464596172608782356) (lf 131955623329876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714443) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3539321) (lf 10671579287) (lf 10671579287)) (lf 12819341499) (lf 14899929238) (lf 9445818464107210014928))) (node (node (node (lf 172037) (lf 3211535) (lf 172037) (lf 172037)) (node (lf 10920724715757726105608) (lf 15704342535) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530505150531) (lf 6510338079)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 7449894951)) (node (node (lf 32437673615379) (lf 3342685) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 1549304248285167688) (lf 16712007864))) (node (node (node (lf 1122313) (lf 3195163) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 524305) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7822338331541218279556) (lf 1004422578034032798)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 117660227125306) (lf 35737416605737) (lf 35737416605737)) (lf 6241787981) (lf 136904835670185)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (lf 35737953558569) (lf 102157552558725185994768402) (lf 7584211051)) (node (node (lf 55528088969251) (lf 524293) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429847708) (lf 12765561280206010400794) (lf 1711436585126035516))) (node (node (node (lf 1417349) (lf 3326247) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 118211393151171) (lf 1153045214564942032)) (node (node (lf 7822230220957683957892) (lf 3342663) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 16643981376) (lf 3557187619) (lf 3557187619)) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 14295793812) (lf 131957436268750)) (node (node (lf 125905692598437) (lf 16107044869) (lf 125905692598437) (lf 125905692598437)) (lf 96111964126363120197550110) (lf 53332555767885) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 13422362631) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 1433735) (lf 3195187) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 100067638165556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476249747652) (lf 1603336999258325028)) (node (node (lf 12416458889) (lf 3408215) (lf 12416458889) (lf 12416458889)) (node (lf 103915996881045) (lf 123159664394326) (lf 103915996881045) (lf 103915996881045)) (lf 8781650092566125297862) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 6510272597) (lf 9445818464106941382832))) (node (node (node (lf 1220741) (lf 3326223) (lf 1220741) (lf 1220741)) (node (lf 101716705222823) (lf 16643981319) (lf 101716705222823) (lf 101716705222823)) (lf 55531042086981) (lf 6376054863)) (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 196819158614054)) (node (node (lf 10404368998033204142098) (lf 3342687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835849238) (lf 138553498501216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 6644080675) (lf 139269) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 52233044189267) (lf 2072795))) (node (node (node (lf 237585) (lf 3490079) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 14227767313) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172896167501956) (lf 53332690051105)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 128655343566906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315628109) (lf 1117020815994978472)) (node (node (lf 6241624093) (lf 3359083) (lf 6241624093) (lf 6241624093)) (lf 66524816023605) (lf 5704933397) (lf 7584210991)) (node (node (lf 55528894308389) (lf 14227767301) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 122610245001371) (lf 141304224653533))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 16912449553) (lf 7315234859) (lf 7315234859)) (lf 1646665) (lf 1153045214564843680)) (node (node (lf 47832447049751) (lf 3162443) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 119860189937736) (lf 3691405331) (lf 3691405331)) (lf 5302214727) (lf 13355938164155175485482)) (node (node (lf 6375612447) (lf 3391859) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 6376054867) (lf 1974385)) (node (node (lf 8412490009117514285188) (lf 16912449541) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015844192414) (lf 68725987057693) (lf 141304157569248)))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 14362001415) (lf 819750800901554310) (lf 819750800901554310)) (lf 6644392003) (lf 9298167940976811278492)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (lf 1044949476249731208) (lf 130307766132901)) (node (node (lf 101165137297544) (lf 3178841) (lf 101165137297544) (lf 101165137297544)) (node (lf 103366241058964) (lf 136353804124246) (lf 103366241058964) (lf 103366241058964)) (lf 62127843418185) (lf 110016824881924623630434348)) (node (node (lf 53330676293663) (lf 3506557) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504349) (lf 8120967255) (lf 679987))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 11274616849) (lf 128104447402121) (lf 128104447402121)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 132506789388489)) (node (node (lf 837756402579759250) (lf 3375461) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954168982) (lf 138553766936676) (lf 104465954168982) (lf 104465954168982)) (lf 6107603027) (lf 139104396091565)) (node (node (lf 6644129827) (lf 11274616837) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 51133398278171) (lf 1794235))) (node (node (node (lf 368669) (lf 3457315) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5839069255) (lf 6510321697)) (node (node (lf 12147925139) (lf 3457347) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 13422362688) (lf 132503030849705) (lf 132503030849705)) (lf 14027432133) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3178861) (lf 12684861595) (lf 12684861595)) (lf 11511308769138242404392) (lf 6241820741) (lf 7449960527)) (node (node (lf 88255274414894044026257412) (lf 14630469637) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4362592311) (lf 53332555817037) (lf 25636487262))) (node (node (node (lf 647185) (lf 3244331) (lf 647185) (lf 647185)) (node (lf 4094009381) (lf 102265856147496) (lf 4094009381) (lf 4094009381)) (lf 5436416071) (lf 6778806339)) (node (node (lf 14429642899) (lf 3342667) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 68727060930667)) (node (node (lf 4228112407) (lf 3539315) (lf 4228112407) (lf 4228112407)) (lf 33539064487979) (lf 6376054807) (lf 1657386792661942320)) (node (node (lf 30239321546787) (lf 1105937) (lf 30239321546787) (lf 30239321546787)) (lf 35738356260913) (lf 105181121531399715324264476) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 15033171975) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 6510338139)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 58829040083011) (lf 129757943210148)) (node (node (lf 50029859676187) (lf 3440987) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638441930791) (lf 128657491050586) (lf 34638441930791) (lf 34638441930791)) (lf 101553901283135817486237712) (lf 139104396091627)) (node (node (lf 123705863954589) (lf 3408255) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977645) (lf 8120868937) (lf 141303956185273))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 128104447385737) (lf 12214255633) (lf 128104447385737) (lf 128104447385737)) (lf 117111747322053) (lf 122610245099727)) (node (node (lf 5570256915) (lf 3162431) (lf 5570256915) (lf 5570256915)) (node (lf 26941189365801) (lf 138550679928886) (lf 26941189365801) (lf 26941189365801)) (lf 5167996997) (lf 128108474212521)) (node (node (lf 1946378261) (lf 3506533) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 5839151171) (lf 9298240007368016167084)) (node (node (lf 11476983971) (lf 12214255621) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 50033349713947) (lf 208915598770268))) (node (node (node (lf 1286289) (lf 3326245) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 98530627489893313900199942) (lf 123710025212065)) (node (node (lf 12147990677) (lf 3342661) (lf 12147990677) (lf 12147990677)) (node (lf 1080961229026295952) (lf 15033172032) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15906480325) (lf 59930564976683)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 12416639145) (lf 12544200348022960848916) (lf 909391)) (node (node (lf 99517413499043) (lf 15301640197) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 68725718605909) (lf 210014103650366))) (node (node (node (lf 385055) (lf 3457325) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 117659019165736) (lf 11879686315) (lf 11879686315)) (lf 12101424440460528091144) (lf 811043)) (node (node (lf 118209782145171) (lf 3342673) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 52232641372183) (lf 132507057856721)) (node (node (lf 3691323431) (lf 12080021511) (lf 3691323431) (lf 3691323431)) (lf 35738221944865) (lf 123709890977949) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x271a2d3c9d301d227ac2c385890a1211440158025000226a44df80f3107a1fd448b85a717b2225444c8805101223a449e847f197a31825eccbd713862f6419b4cc38052009c17183091126203c4cd8cc2991300a40138c88998b01544dd80e90052009c1b189bf138e0b8c1848893101e266c2c38cc38c3a33061eb87da997700a40128cba997f26044884055938e0154606c3690f49015602a836901d232fc4df8bc7181a1e9c0fa89db10da16544e54cbf80aa15dc014802507ae1f6c4cd880f10d224dc64b8cbd13ce0c9c4db8cbb83fe089a64bc3690f4d30160148025059a08aa02ac055138d0c9e35e8cb913be0c9c339874b180a3202615cbbd126d01561b487a70f4a03a400089a9197626fc0798c1f178e20f41e581f50fea214443689cb00aa0da43d287e5176e276c605c59b139d21b635d8c971855015602a89af0052009460589b7044e21ac4368805100e24e44668cbd13ce1fbc1668649080e05ac0ce4cbd8d6a328265dc3690f4e32ec3d24bb786d21e940718bb70ac932ee1eb8029004a31043f187e513ce276c65c89b7059a08ac434886d101e201c4cd88cd0fb619442034cb98d7a277c640874b193b24f43ec8809134531061eb8029004a302c4db8c4113ce1fbc166822b193a21a2620c029004a310435a8227192f325c4ef4c0b8d7a1b0c4ef87ef1902323c6054cb7810a0f9c415895f118532d60fa86b0996707a4658c6b90d3d22e64c588b8995f19ec656c4570d5532ae0f486b90e3a1a7a634c4eb18d132a6497882f810a200c4174ca787320dfa652cc8f0fad303660f8bc706ba1e9c1e581f51819328e62f89d6994332044ef4c9f85c60c2264ec80f1336302a64dc35d0f4d326620d8468992f31cc6404c958e6201c2438c80d10e1324e3af87d6992326044364c8f97ce24da646c191056a0fc2645c3a319130c34643cc7f0f8532164cd880f190724dc3474c81805600a45ee473788861a7239ac7350e6e056c0384c5b8e6a316a63fcb69112d31f63a58c7b8ce61aaa63cc6730d5d31de339874b0d5931d631187da98e7317443549318fae2f9c4984c71856a0262637c6b50f4131b61ae87a498d7319c4654c6989da1f5a45bc8b7075d30ae01480250d8e30aa5fccbf90f39319e4c8889498cb1874631cc490fad318628d89e698bf18d42c34c5d932224e262dc73700e131663ce874b17d5315e5e787d898ab31243ed4c538d821e82628c7550d65313e21f8562913b22744ce88c8989b201c4bf484593122112625c7d91893266c4078c4792f61e72622c97f13022332620c6c31881310e3638c4183fe26da61fc8cd187b201c4bf879c98771b1c5f94c398fb613e43ec4c37810a04bc41388479316211a61ac707177130ce617889298631d443eb4c2f901e266c3ed4c0d984e30344db4c2d861e1a8a615c227136d30a64cd880f12c21dd2612c029004e0e8c1868893112a309444b4c278d7a1b1c4ef89cb1816115c33989a3172e1aba612c80f100a201c4cd88cb13261f6420087710f81308e4c18b970d5930862228070983f0d7419b4c1d87261f0a60dc80910dd30663cc8893133a25b260bc4390ac5305639d8070982725f4608c991131d303e5f38892981b00a4012835d0f4a302c5cfc227173e266a605c7e90fb21d2c4f34c098052009c17183090652301e5bd8892980b24e43568c03900a2512600c61f0fb52ffe320858c97fb203c4cd87d897f70e341be489b901a226a5fcc97d132222541844bf786b20ce2486c80b12192fd63f287a4921724f44b4890a920f26444834bf386ce1e9a5f8c68f17df2e4444c4bed8c12158a5f5c7d917d325ec5f3c99d13352f965de897a97c725fc4c0896497c317643e14bdf88aa1aaa5eec6730d1d218e4bc886297b70df4456c80f11592f664d889ab07d60fa404c4bd785ca2f56014802706112f4e221849697a324445e7c981134123964bc88e4979b19ec3cc4bcb88a21aaa5e4c537139d2f1e1ae8338978b1fa43d04bc3909621e64af887897830b941cc8304977f0b8c1a181ff06121abc4498bbd933a250a5ddc42d0d1d2ee6339868c976f038c1b487d106252ed629b879897670a4c12a4bb191de262446d4baf8d421a7c26f873300e12eb633a86f50dd12eae0e18316975319d437e86e6974f19d437e8b750dce2e964c6899d129d2e8e33a86ee9743250c5cfc99d10d12e7649c899112f92e6e19486ad1733228c5cbc96912912e560e186a297271a2c5c8c80912792e3e0ff8328971b16145a24b8b8d461a7435e81ec9713209c5c3c05d0ff31fe440d4b858e8e1ab25c1c7f300192e06006805d0fe6262440c4b7f86522df64bd8b7b933a2272396c8ef131223ea395c72d0e5601c25bcc3dd0fb12dde3838b7587461f025b9c79d16592dc6101820516df003404287f71316209a5b6c82701092dae3df8b69900e264a5b3c3490f321e744b6899d12f52d961af811896c703f42c44b6181ba159a5afc1db06292d760718566969f2d3c5a64b57869e2aaa5a7cb4f16ae07a45adcaab16b30d4c53a4b57969e0d2c1a481e914f12d565a2856308862d4e5a98b0f0b422bb25a9c5970b322bc25a8caad0b322ac25a7c33f06222d365a58aab069e2a3a5a5c34506922a4a5a4cb110b2e2c9a5a2cb45168e2bf42cb8b00968f16742c98b0e968b2c2458b858f1659) (q (ReplayFast.packedGroup 6 0x35a632e8d6a900f358c538861d0ba6022c043835d06c2292451e8a3907461f0c4c68993101e201c4cd893b0fae1d143a58a691ad21fa46b5c5cb0c8535a605580a90f421e3435a86f31aae29826b3c0a7014a359607e83630231358e405808b010e180c30486429ac31d1c6afc67b0d55357617183049ab3032c6ac4d5b814e029419f83491a5629021b6c0e306d9356621185669aaf073c5dc4d558b422932405c80b00c6017c2e586149aa716745364d51928e201c4d087d69a9f203c4cd8d4b8e961f5a6a4c6f30d1534a63ce8a6c92db07fc356480b9016294430e865d0c6a296429b8d2914da1e943d08c0d147a35244b6836b147125b65308673039e353c53486c1149a2eec49b880f12da1e641718d4a9a9f2984339874b06c629041718d4d83fe1e643568c03980625ba6a4c6bd147235246a5c3631481352619f82e303fe29246a3c3d7198235161948d43934222864c088a09a831ab469fc9a11a7b26044a34d2d839e0c145f78bba9a5334b451e8d29149134ee33d8d398f5a299269bc0a7014a0cfc6954d299a5218741a78c47101e266c3ed83d10f62291269ac74b14d134b64058d2d148234c430e8d33988e203c4cd8cc1149134c61a48a489a5f032c2af4d2d814e02941ad8d2b81fa0462694c80b00c6017c30d86350c31349e1c6837e99b7336c194896f1322227a68cc80f12da1e6268bc0a7014a0cfc08c480b94a2295468b80a51016029c68c81189a3f0e2c3e14d199016295452880ab014e029404589f900be26d41b4811301ce007468f846d092a346268fca5114aa02ac052808b13f2018c4da8d27089a164468f8a4c9a4f1aec68c4d25839e0c32691c1ff1a430b341144d1b88461144248480b94aa294440588a58b1e2972405ca5114aa345c528861d0cba346c51e80a7014a017c4da880b01ea0d8c073811a901703a45288a550a6a02ac05380a5010e27e403189b51482040c171801d0186046c19f836b14723374452880b122a16042c88451149a125435d844d0921346e05380a51a3634845368369023534862c98a549a3f11b42484d1d814e029404389f902060d6c08d4d1b94aa021c4fc80c3020631b468b4d198b22293268bc59314d9345616687749a271d243eb4d038cea1bd46814d1186c20ce2687c3670f45206602e84a911de2062686cb9d0d19340e3a48d030fad342e33a868c9a131ec43d78a4514b2341e1e88c00998f02ac054808b0112331a682c9a7119f100c406c80d119d340e4cd880f126e1a32680c7550d5533fe3a48cfd8c461f5a67dcb6919bd33e6175832a99ef086c3ba4b6996d224ea67ac35d062133ce28d877299e31d543564cef8ba615a2676c42b0d1533ae1e6832a99d32974673c5e90f7d33963f387d299c707fc3574ce18cea1bfc217868a99bf1bf43e04cdd83fe0cb266dc2eb0f31336633a8b898dea1a2a3fbc98b0fed21f65c48084900721f4254880311ed335e171832a99ab1bbc37484c30951334e3aa893899a30d9c1254ccf871a100a666c1f50d59332e1a782e5071a0c12664c6f51989331e3b6878c96d7206402e497f96d625fa662c42d0d152e0e17487f58fea2e0a661c6fd0f7d32e61d187c2994710b4644c68b18c32dac49d4c43849e094c2e185c1024a04ac25384a117011f761e887dc91df262447743c5883a134c22643c3878a01ac1e14c418f862634407899b16f1253e26e844690df137422647c58f5e187c59145bb8f8a2634407894f12da1b9c2dd87989013089c4378809184f260c3ce4c258f220ab43c34c0b8412091a604c20b067123b64b488ec980b18ec474c4650b152256474889497fb198c08c4bd9888615aa5dbc3dd18e924f64f186fd13bd24e61eb87d891d32014454c97d0f3921b63a58cac80ab0da43d1400193d6015400083f88b4b24dc3a5880f13361f821fcc33f0f490d560fa8338800301544f580010642271c1a689b70d7a1b1c36189df1396279c640893912762014403896313262ddc4f787e513b61d2c28d877707f232e2193c2250f7d0c8619f87a6844b2f9c4c64001937601544f58001138e0cfc3d380e9136226ac014802500460c844df8c1f178e0f2c0fa832713ce0d544db82cd044a21ac402893911d2272c026811701c616444e7435583ea30ec61389cb0b2a276a193c6c30b490c861908347136e1af461d89df139619cc22b8c8118561aba000c001138d03ce3a58bfc8003274c4f58055067e26ec3d380e9136226ac0148025004600044d48327137e03cc60f8bc7107a07d43fa88a906aa08642d289e7059a08944358805127223a44e5804d023221b44ed86630b0d21b64368bb7181523a635d8ca090db19243f745a581d226c44d580230fd21b040268119022e056c0c181a4864f0d1c4db86c3064e279a02ac9eb00aa21b43d2405593d601544dd80e90b4a21b447489db0fca1fa44e389ef13ce30941e583d7066e26fa474c9c710da16544e587a70d8e1b0435d89b713ce277c6408c73180921b602a89bb06c60dac4df89c7136e0f5c0ff8c088b4f188c66045a593d6274c6628055137603a43d385a50b4e272c2cd89db0fca271c4f783a31912177c65145a790da07d46218339137d16964f589d3198a1e9c00089a90b4e276c2d287e5122e271c3fa8c41107a03ca2d3c9d301d227ac2c38cc500aa26ec3d385a71986) (ReplayFast.packedGroup 6 0x24ec6cd8a610ce61c1c4078d9708463222407ca710e0e19cc2e9880f0d55365e05580a508a2115c6cb493b94e2201c05580a700be018c528861b127619ba6e9c7471ba524ee620856d015602944fc808b0ba61fa45348de3149a37a453086730e0e370c3df8451132612444c0842312761a2a6f4c6bb092e125421b846c9bc716446204909930224226dbc9811275310662087af0c2925264a489a29883378c5208a710c2a174c6db8c411479373e1eb8de498831ecc3db8a65148a0e643aa8c409b6f36dc6e78de79b1a29b26dbc8071b9e29b46f18a4114e202ac053805f00c6174c30d866f0fd229a452483d71a6a1f644cf8991131e36da6f2c2e319720d046ed4de394aa373c6b38a6c9ba31ad43d34dc38e0e370a475c98111d5373e52a8dcf1ba2201c6ea4de194ba17e45284dd1948218546e883dd1bbd377633d875512d937466ee80e91ba137765208a710c2a174c52483491bba377e3db8a449bbb30741758ddb9326228419548a791a2229a6ecc0fd1481375e33987071989375607e85869ba71ecc5324dd1900e161a6e7c6150bfa180c52e876b8b3a294230ac8070156029c02f80630ed6185430c87c90cdd37362b081129b9726044a38dad8d56331e2288584922302ac05289f90116125424b843508d91f2e05580a90e8a1d543c6871f14c91dae6d689110c1229743b58a6114b2201c2e9861f0f621eb43e58a4514ca331c53487490dea19d44fa809b1362344c4d0899f130226444a3891d12a231f437484511886161429e8a549b8f1d545324bcf8f321f5c5e789709b5b1f244884d7b98fa34fc3ed4d5f9aa231f2488c76b14c2296440380ab014e017c03185d314e2185c3378d5f1b5a29a438387bf132626044a3891114da35ec6e34dc99b1a28f2488ca71100e02ac053805f00c6185c337876b14c2174c6af8dad14d21c1c3df89931302251c4888dc794aa16142288c7c92231dac530805f00c6185c40380ab014e19bc6af8dad14d229c42e98a590e0e1efc4c9898112220cfc052853d0b32293408c811b01d2158424884511b8b18a42c04dad8fd229245368d1d869e356c68e4d5f900e02ac053805f00c6185c3378a5914e21dac53085d31b5a29546bd8d5f14d935ee5388a610fd229a438386291af536b640380ab014e017c03186170cde29c43b58a610ba636b453687e914d2161438384511b871efc4c98981128e31f26d6c76b14c229c42e98d5f8f3a25f44c8898f14921efc60e86fd1b59202e6b88c1c8ed71dac02f80630c2e1864538880b100e174c6af8a6d1b8628f469b879d12fa26444c78cb91491370e40385851b86106c5ae4dc393f2022c2348d7988862d7269bcd791a6e29026afc0ab014e19bc3f48a490b0a11446af4dbf87960cd26afca691b7e29146af8d991b69357e5348db50e96264c4c089471abd266e4ce899b1b830f5c6dc4dbf87a230746dec0f3131936e63a587d89017296452a88070156029c02f80630ed6185c3378629101629b43f48a69149236e44c6899d13361f6c68983d11b5936ee3da8a449b73201c05580a700be018c3b586170cde202c5368a490fd229a453885d31b6f30746cc8dad9b6a2912405c76b00c6017c30c88070156029c30b866f14aa36b44054db58f6a29926d6cbd30d761adc3f54d9b8d762f4a3b5c7c90ed534ee2d08a5c8f9f1684536476b8f9e29b43b58a59100e02ac053805f00c619bc30a8d9b1a7629a26cdc0ab0152366a69dc0ab014e19bc52e874b0156029430f87d7134226044a385a1149a110c24884511a761aaa3e7ca59100e02ac0538da514d21eb453287cf0e8e36b452e8a690d76293428d86bd1472292430f87d7059a36ce4d1877712cf25a44b34dad8fca19ba3e7c80700be018c3d087cf0fca297430a869d088627e40458c990b0a36b452a4db18b0a36be2ca8a549b5b110c6d5c5951499347668e8a3c8ed7022c6d580890ed536ae40380ab014e017c031872f1b4a29b46d38a5d0c2a16845268da98d6e1cda6d3c7e70cdd369639780ab01521f8c35a87909b470f443ec4da188ae31ea6cfc6f51a1536763ca8328905320a4042494992d225243554d9b8e5e1e32499c9351265366637b87be9b2f12445264ba5974a1ba26cacd711971364e1a48d889b23174c6c44d8f86c61e926c6c0a7014a0da46944d8b8de61a7a6c2c3990f8535a61a7879c9a3b0d2468b8a4101ea038c68e4805900a263c65c4d63838633d25e9c0ab014a2f4a699c6c30f41203e4a1880f131a1efa405c5991499201e403880b0116021c32285f90c8d201e6b48d63100e1e945364807900e2904405861d1af234ca6b1cd69100e29046b18a710c3a174c19f8d851a6629b24bfc79d0e0e25fa6c4cd710f85361e3eb8d3f0d6136165208c0d149228f466083a31ad9360e5de898c9ad3022c0438d689b031dcc6bfc99b1afb26744b04d7b9ad61efa6bcc0a7014a0cfc1a28a3d1a53038c08d4807900e29b46948d5b149135b611287c29a5335b44038d289aef1efc6bac2250fad35b66b68a691ac629c430e85d3015602a4045808712f625f440788051336263c3eb87bf0e8a1bcc6b4878c9ae725fc3ce4d6d9ac629c430e85d31ad935c661e89929adf1e746a7897a9adb352c4cd880f131a1f0c3df86f714ca29243da8393148935ae6a7898c900f022c04388070f4a))) (q (q (ReplayFast.packedGroup 6 0x231e01188c692ef00c472c4099854e3a62026c02d0099009604e80370049006600c8098802f005c04c4015802a0262010ca2d004125d650c802092e728540104971941a00824b4ca050041257e51a802092b32884010493594620082496ca29004124865088020923b2804010491b944a008248cc9fd00412456504802092072874010490193f2008247cc9f70041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d401048c793560082048c09100410106020802080bb231c02e400d918e0032445c8c71115217e463885e90cf231c4334085925a02123ffc92d0ffd23d6496891891e324b447a483b925a20ea40fc95f103d20064af88008ffb257c3fe488792be221a40bc95f102d1fee4bc87fa90b725e442d484192f2210241bc979106d20564bc8814905b262c41648d99316256246bc98b11e121d64c58874906b262c41a48579312215a415c989105522fe4c488be90e72624439483d931220f2440c981110121364c0884c8183260406048d5932237f2268c99109a1213e4c8884e91a7264448e48af932222ba468c99d123509f6468827c916b234445a4831926a20c20bec93502f9054649a8150912324d4490488f926a245220cc9690831208e4b48822837325a40dc479992ee1e62446c9750f3122064b8879890ff25cc3cc45479206151a42bc9010a8d134647c84d08833235c20c484f91a61062426c8d5083120c646c841885eb224417a482d911e0bd2415c88d05e909f6440827c904721fc13e41b990ae06e20bec84f02f905464268150818320c40604085905a021240fc82b01090176411805c903b207402e4801903e0172006c80100191ffe3ff800c8ffb1ff400647fb8ff600326f5c6731bd52dc601d8b7096ab1e6c5aa47f380521fca703c6731c0d395e3a38cae98a319ec6284e3186d638c228ec36b1cad03c601c80f085a7028416942d181420b420cdc09f0335067604f819c81a7009c06942cf81420b3a0ebc02903ad074e01481d283ab00a40ea42078076081a22fc03d08bd10ce0158432886300ac218404981461472012c0250091147e051851e81a3009c0684e9b8d761e9a72cc2811cb13a660548e989933011464c494f8066253a437c03310dd11b6022846c88d701142354469808a11a2225c0330895013601f804c8a5f02ac2974533815614ca298c0ab0a61039e01780e685b702a416d42df81520b7a170c0a905c12ece1348bb2842b010c10a41038082040a223c033088d0b7605482dc83e700c40f941a5814e0692109c0430425085e02182168423010c108444d80661132224c0330891113e019844e83e300c40f841ef806207ba0f6c03103d9396e0178e5a9bdb134c6f643c580660f123f9c6730cfa19fc00681d50fe6262442c4e9984fe0b7274bc59515d52f366bf87d892df26444b78bcc8a031e2428087909d2b11c43b94e93809612524aac96912a93a4630e86689d1f012c08d4e81860a225e4c0889692a318a457f48279322254240dce850eb60214413898b10363a04382870300b93a363aa8b049d1711043524e89931e25f2391c53d15f91c86390872300e1209641280849d0f16845754e858bde3a0e1d587c29d031f043df83ab075217b402e4e7f854a0a8c1944e7d87ca39ee31387da9cf30534183482180ba24b44104e778b322bf273ac1630cd139ce37986a29ce31bdc3e04e6f95d616845804e6d8bb22bfa714ce290ee539ae68982251b3139a635e87a69ccf1d2c5834e658ce62c0a3fbc7f70019398e07484510b151fe6167805d0ff22212730c297052a0ca272fc0cb060d23764c588dc9cbb1bd45824e5b818a05540734e59837a07c272bc04b023139562ec87be9ca7012c24b4e5180960922727c2250f8109863da8260931f26444c787c09c9b080c33f86ac9c97187c724c7550fad391e3da8b049c8b1144721c7d71c8318742c24e3f88c6161271dc4511c7538f62118e3b8a22124271cc6c30f4538de35e87a29c6b1c1c3e04e338e0e38aa6bec773128735f44a14e318d8e1ea2717c6c70f4d38b629e8afe9c571dd4714c7c11c4f30444b14c9588821a7239fc73319291cf639e806f0e7d23864c488e09c4b1d2c67e49479302251c3564e2385d60f741bf4e2196f21f6470fc3d115550fbe0c681910b0d0fb61f7809307d938761f28e1b8c621f6a6c0cd8116f138663ca89490fb1385e3588c5798ae251a70aca8316562b2c16683d10801384e309861100e1183e306860f00e13846036806f078138361b180fd1c1a0464707c4890b1138360ad81a5030a161a705c19107e1382628d87470dee1dca703c79d17ca1aba702cacf07262b8a701c0330d4138061a382eb079a0ca2687c6c31a1d37fe2cd8ac49bfb25bc3cc4dfb83fe2e6e33d8b9a9bf3077434f4c71808631c26fbc02f0066159a6fac59b15ad37ce5628ac30b362b2a6f8c28707812ed617282e315512e4e2168b93176937be0e78def1aad300e22b879918061aaa412c98910492e4e5c989729bdf2fbc1824ded883a12da6f5c6ab18561a2a6f4c02f006615a26d5c2e5060924ee5cc8328901f1854407860314a231042fe88a4901f203c5348615188224ec2fc8a5d0ada36ac6e9c6c11221203e30a8dd3101d378e0fa86ae9b2f0b343bc480f988224ec30a85f914ba36ac2e98c4114e2) (ReplayFast.packedGroup 6 0x1a7414581ec9e872a2c7898b3e9e830b342004f3f8f3a0d4474f4f3d81fa0cda79dc3951e73072c1824f2b9d861e947958b25165e2a9c546861f1e3e3cd61b18abe9e571e8435a8f2b0c3a16142288f350c3e2cac3d6874b165219ec3558b9713461f6479bc3d115bd3cd6590874b0f5a2c7c33d86ab172e268c3ec8f3187a22b72795c7a10d761ad47958a73153a2a8c54a8ecf0e96146c4d189670eee0b345494f2b85ca1e9419f87a10d6a3b3c4d0899f134e225c69e88af101a2f543d68f2b0eaa2f3c33d8cf10d5600ec22885850b12063c32184e51e620f441c683071b560df41bf840103520a4c20180a1016a10540b48b6e9e6715142a1812916dd3cc653c8f2f9e3e3cb66c78aaa9e572a1c78f836315713ca616687769e4f2ce428d8af49e0b23bc5b54ef18aca158c0658695060e0e2c3e94ecf8fae1d547824ec39d863bc47674f258fb63c8e1e88ae89de33ab47788afd161a2a6429b82e50f5a2f3c5894ef19de22a5c780c58f15393bc63d68ead05ca3bc429a858f1e013bc657f8b050a7a2f3a76cced9160216445784ed98b1e3a5a761cec31de23b645978b190b2a3c5457d4f21901a269a78fca2507ba0d0c78ec1ff1e393b66756836f1db229cc54e8a990b2a2a5435d87ab067e0d8c4f881ff1462387c78ecd431d513b6675682e51db22c6c587853d1e2d3c6e35a869e9e2f1eb4780cbcf16513b667568ed914fe3c044d08d3d0f5a3c5c5894f1987ba2e3a78bccf103fe363c5584ed98b2a3b645778f158d761e8276cc2e50a9214f476c83d1071a31d44d0899f134e225c44088af101a0df41bf81b7024a04ac78a87ab067e1004183829304d2034c41c88790cf6095a78ac6b50d762bdc53d8f13859a0d342004ed985ca363c76c89a1114229e470f8aab06862e3a788c30706fe100c09e80b102d23c3e09780d31e1b20dc4244f0b87ba0caa784c341060d2f3e33d8755179d3c1e3d68af49e0b1d2c779c7ad16713bc67788a011d5a3bcc58b8a7f06a23124780c7d71dfb1eb477bc75516253bce7798ead1dfa3bdc4d08c4d1e023c0e7768b2c9e03165c33d8ee69dff10f42104ef79dee234c6338eef1dfe1eb433d8b1e9dff0d445eb87db07be0f843eb87930b2e287c52d87ad16521a0434186e10eb61724414812b0ff53bf677e8ef39de62a0a77ec2e51dee235429e8b1b0b2e2c8a77dc755163d3bde4be899f1dda3bbe77787d69d873ab47618b37153e2c4458e82e50a7a3bdc4d088810f5a3be633d8b309def1f5c3d68ec58eaa2cc2761cec31d8a3bc65978b431dd3165c58c4ec59d5a3b1458b8a7f13a6294c50b8a9906a23bb40e782e512fa25ec62e8c6717ce1eb418287db0fae2c4c1cb839507c20f7c33a875b0d1a2db437f8b869d8b280475682e51d8a3ba477889d71436295c5408b23039e0d44776897d12f61eb462e8c6717ce2c7c34683050fb61f5c3ad86ff0e020e5c77ac3e107be21f2778cef11de7165c5454ef185ca14f446a899f0fae34644bd8eed1ddf1d547734eed86a21e72774cee91d893bae3d68a869dd319d42cb8ee78f5a2cea762c2e515062c6c596853d06a21e743d6897d165219d446a4ec39d5a3b0c53f8ec515313b0e7618a8115363b866198adc9d8714f47708aa705ca363c7618abe9dc314f477086731b1e2a3c76c82eb1d7d3b8629e8ee09dcb2644771c8930ce63462770c2e51b1e3b644d08edf8ce6220276cc7db0fae1d5476c4823839a0e3c163824f10453b760958b809db720dc40e4ed987ba1eb455c4a5994b2006400a801712053b5e1c68ed5859a2602769c433001a237a768c2e511a93b3e5858b2f0b1e2c62766cacb158a3b2e2c78ac690471c044114ec98e0225e2763c84110513b166198ada9d8719cc760ca251d7f23544cf4ebd8336200442a4ebb8b1e2c3275cc6731a993ade33988d498670f4461989909d6b211c5b64eb39d660d4c1a78a729d6729e41a88a929d631e74757ceaf06960d445474eaf94e60d1453a4991871a2642756ceab163618a45874eab8c3e188c58647c58f8a2cb2754c2eb06513a9e59685d916453a9627f850909293a8e28c851510f93a8655c86fd156d3a7e54185a114f53a7639f8071088a1a8a74cc0450082162272cc50908d933c633d8cf0946338345184e1f87a20f745554e0d8fb6289470f4e03944a2aec6898ab89bfb1d1c3734a358ce61bf43454a31958233045544a2d8cea1a2a50aca1516721bf45994a298062380a512c3dd0fb528860498644943b00c4017831494331d1c594404d814a013250ac6f70e0e2cc2508c56702c6158a506c0ff066d28264ac859712e926ae00d89aa940b36143df8707153d280654e8a990b2e2a924fecc7f0f8127e6036813693ef19cc0ff88d50d5e15f62be832c850306f414049f186c62a3a4ecc1cf178126d61b18ab6935703744cec31506260a240f7499185ca0d344c5c1cf0609120e3d380fd1c1a162408b84830acd26261e6834708010a0614081ec93030bac1e6834703fe0ca444ec89d080125e60e68bb8804327a4010497593aa25d24b9c9d112e525c64e4897092d327044b4495f93e2257a4acc9dd12b124d64f68934925b27944964921939a248248ec9bd1239246e4f0891a923326e448c4915938a2452481c9d9120524064da890091f326cc47c403f805a00fa01ac9ad0069)) (q (ReplayFast.packedGroup 6 0x225c79ac3071e4b032c2b24857882216b43d78a8d1f2a215c30e862316321e842c380e91e4a3cd459b86b51f2f2d043a58f230fb13cd63d28f9515d20b941e8899111262dec1958f349e4b3c445744857951a215c59b8f971e493e561a18f949f331d2c5a04f979346259c7cb4f11934e20344cf88af1342225c17283d1071a3c427cbc7a10d6a1aec5a08afb0a361d2c3bb82cd15d13e566c78abe90af215c5464f93853e30da78bc30706fe100420180b1027a0b04069883710513b8e0588f0e9b5b180c2b24411882236b454b8a73153a3b8c2ce8aa49dc72a7454d861f07f21e944f882eb152607fc6a34dad882236b45978ee3165a2a0c58d835114b6276c50f8f170c5618b47adc7ad1eb53e4633f8b6e9e2f2c0458d853705ca3c5a7c7c35118913b8e2088dad16022c6c29b8a831dc63b5e59387a10f4a1ad41b18b2b15be3b5c55a4f7f916a269a771ca8305ca3b8c4c88ade9dc31ad4761c74b165536b62088ec31b5a3b847bf861f1f1b167457f45eb8bd6179c5c34f8586a23cee1728f3a9eff16747bf455586121e4c2aa868e9eff36b41a88b0b0f3a25ec5f387d71ecf1eb47464ee19dc22c2c5928b430c3e3c9430f85d50a6e27bc51982e51342267c4d289a71102234c499880d0b82170c092812b02523d9c59b87a10f4a3cbc35a833f07a20e3420082cd16813b867708f7f0c3e2c8c7c28b1d1f171e843d286b506c62c847c4c74b1c413e1630f861d05ca1e942c3833f06c603a45598add1c3e0cac603cc0713213dfe3ed83d115ce1f6c1e88f2e9dc3267c46989a105ca3b8458489eb145e29ac59185370baa187c44085c30b82049415fc12b02523b9c13ec417133e234c4d38c430d06128425286db0fee1fd45b58b6d072a072c15f827c9ecf105c61986750cf21fdc006885311ee066c32c84bd09ce12aa770c2e51dc2187c313862515fe3dfc58e87a11ece295c50d89d7134234f44cf86bb15de19ec6808cf111aa114c29d8f529eff268444b899115b93b867bf8aff1dc23e1458e4f878a7214ec3fa4f858f421aec2cd8aee9eff3dfc7c28f2e9e3f3c7c5554f85934e20344cf88d3115e268444b82e507a20e341a6837f1b560c1c201837d08022f54092812b038a072c04f82c104ae21ec43b883b1042034c2eb85370b82220420b87fb1f071eb45134f7f9efe0b9456c8f818a6e2f3a7bfc9a7101a268469e889707a20e341a684011b56086c6784dad94fa36b47bdc59d151536b65408a7d0baa14dc53c861f13f626dc172856d07a20e343ed89a1133e228444088af11a60dfc1be85c1025604a40db84170fee20fc3d280f1067e0d8c1958a74882336b42088b2f15062c9c54e81cf05ca3dec59683510f3a25f43d68b290cea3b3a7bdc7a51ef63df63d68b289ef70cfc1728a83039e19d4767899f1ef33dd456f4f778c3a03a42c34f7587a21bb63aa87d8882336b42088a9f154e2a6c37687ad15411bb630f8a730dda2a947b9c82315253dc67ab88d51ecb15143fd482387a20d4c62a46ed8c3e1e9472489a11b6e34f441186ed15253d8e1ee8d0383fe3aa2411c6751a061a3c5518c53152a11cc68046ed8c3e39244d1882307a2269c40689a1133e1bb417589f08ddb071c450833f0cea28ec4ff89bb11023d5c2a287fb0dda100410d832913e11bb641388d30cea0e4440e86ff0bae1284376837b0b8910466d684111eca3d8a7b7c3d118a93db663383090196234c2b28ecf0ba61e4c2e14f6b8e2e01744ae4f659eca2cdc7b4c7ad16613d967b2861f164a3d9e3d68b1e9ecb30cc5748c331e913d8e2088eeb15193d86759879c9e7f095c43c8838882336b47618411150a2a0430f8f3f15161e9419f867505ca1d543eb89a1114234f435584510b1203a4785836314e93cfe33a861f0eaa3cfa208cdad08223b0a42bcc3315d1104617288570822187430f8b1d164619d40e785850f4a114419f8ecf128a3402208c411133e3922208c8571ec2073c33a8c5d0d1a1bfc34782e511aa30cc2a487550fae268469e8cf10d5600ec0fc8add082200ac2a287f511b611cc2184f61966a1e9478f89b490af0b942a4856d06a23d7c30f8b1d13ae295c33a81cf0f3a25f462e8c6711aa1a343478305061202d437f870108220e5c42b8b6a9ebf0d447a84f5d92f62f9c7244f2b839e3b3e62e8c670d1e35641844dad9e563b3c6d68a1f165e276c52d8a8316362cb454e87ad06a218ac3168f5b83722ca26d6cecf0c3a3cac761861f15022a6c5928b2306a21eb458f87550cf61e744c18b971b593d662d08aee83731e744be81b913053d5e3408f558a8623520dccb9705ca19ec46a85450a863d4c356875910521fec12981c503713d4e0fe81f916dd3b3e7958ecf165e2a0c5968a9d0f5a0d445948f518eaa318a767cf2b1d863b3c5538a8d16860d443ce897b17ce1f5c3a5875516822cf438e8da90b422bea767cecf154a1eb455087550cf63cfe3eb89a11a7a3134355879d08a22d8c7574ecf9d9e3d2c4d08d3d189a3d446fb8f3f08862f4c2b18e130e761a727a5c7db0fae0f443aa8f489d9f3b3c4d08c4d1a7a3d2c7a8ca8b1e3e3b9c55e8f4f8eaa19ec3558f4d88a22d8a7a5cf3f0f3a1adc757835115121eb407e874b150e1624777c67b17953b3e3eb8ecf0eaa1adc77785a11e0d3d263d68ae29e8f070c34f4f458d42) (ReplayFast.packedGroup 6 0x40f63258d84a05740f481f8343205540fe1728399207e2abc8228fb79d0a264c4c68897115a3eda822ca4f139e16b41728399208a1f6c4d0899f112e228460888af065636141bf81710bda215a822ca13149e273c2d682e50c46410c57e904198223f9a81fc5ad207e31d482050438c4a189c17283991b0a1f042f68bdb170e20845b6895b20861f644d0899f112e22bc42b837ea0870b941cc875d053e1d4c1be87151162225c4ec4bdb85ca2f6a76dcedb01a5410618d85ad204e18743ed903f9e222b6281eca4f139e16b458483510f3a40ee172839912fa25ec6088c67115e2f9c6c28e8506fe1f6c2f6862710ad151e1e8854714f140e630e86231baa29fa81ac5971e7a29fa2a3c7a90822151c19f87a508221ea481a8546a06f3c94185503587a20d4457350338eaa2cea818c1cb061540be30e8623205b375458b4547a012151a815cd8f155d127e1ef83e105ca0e6431287d510522db43fd8b871f62127c38186810dcd40a636e8256a04f2abc6ea8afca04b1e7453545478a8e264c62683d120471e74573502188861a925b9c0fd022d151e17283991b0a174c5b98547112e313418380cb0f3a15945844b73873229ac5278fa114be168480b8a4a8a8f151c8108b730b2e27aa810c597145d2dce4d086230ada36142f685d307321f0474283df07c22d142cb859515f2405c59a871316e5405e2218562983336ac79d81c51701151e1e889c71416151a40dc43d0ac5151e4d088b11b0a17b41cc87c11d0a0f7c1f085ad05ca151c32587d71036405c1c1826f170e20845b6887b12b61d4412b8715036e30644ec50178fae0f7c1f082e50732215c44c8893183634645b981cb04ea1a9c1114b73970e324c5b6485785ca3cec18388010162212c0974547934222c46c285ed07321f0474283df07c20b9432587d71036215c1c1826f1042200443d8257000e002c2a3485787be0f8405f812f1096324c40f47a98822215c3d48a8316e6405c80f82e5073240843ed89a1133e225c60883070ab23612810c2e5073205d41bf88b11daf225c4ec8ed6a02f2a0c2d69021203e296c4ed82e507321d8480b87d8a0432a0c52d89db143e16b480c901f869a2b7a80ec2e51326263444b8881115a0dfc1be81b70dc6095c02b81cb025e406e066830aa0330b941cc8f7b1872405e4d0899f112e30444578fb51e7636141bf85f1201a21145b54f7b85ca0e6440f882510963dec6c287c10be217cc5b58bdb9e7609bc5ed88929ef70b944c9898d112e22b4806837e96e72a0c1728399165a0d445b9897d12f630444578be70f820df43ec86d910f31ecc59447a98b5a0b941cc85e91b0a264c4c68897115a2f9c1bf837d0fb21f6c63a829f0c3a189c3128f7b0b3621e451b89fb14f6207c425900d067e1ea43a586c1151121e64c985ad073221e480ac343069a404e55590119baa2b6a43cc29f112e0b946d58f3b060e40340e2854f1096220443c900f8dc6095a7ecc0cf06153dee31286270c3a3dec2f48d851326225c2a485ad07322d142ce8a2f14d62db4423900d06863f62806c2e51f6a0c1c066812e90af10448048856a0172e5c43f50099b1e387a42bc8571ef62a0a42bc3df07c216b442b8a1f13b6296c596900786a21e74802c35105ca0e644be897b1822319c4578d850f823e146d58fb5060e133c0e280cd0aa62dac40e87fb1a3221144398681025e400e12b838290af0f442ce8ae68823104442b90018f5e2a9a7ffc67515413ff6550874915453fee3a58aa29ff30f445494ff78b3a2a727fac6790cee1fda42bc41110ae1ebc5974ff38eaa2ca27f8c34d071a0f44172889318ce22b45f388cb06fe0df43ec87db080605d414f84f91fdf04f47f6c82510a206727f1cec702f20caa7caca191655215e42b8fe31f293fae29c853b0fed3e565468feb06a23e545a14feb951a0b942ce8b4315d20f441c68fe913222cdc6c787a1157e1ad476a8b409fd3224c6338be718ea1f6c58c861d0b0e3f9c07e8abe9fcf227c4cf832b1eee1f6a7f2c86b04453f8e3d784109fc3033c0668b6b103a1fd47efc81503f200941134fdd813a02841154fdb85320a8c1114ec7865639fc76380f09fb3375455e4fd79092212c3fd88791fab3ef412b4fd394823f466b38a549f9f19442014fcd885a1a4a5e1c12f1786095a7e5cae31a262b927e4cae10d6a3f1e3a58ae493d32784392872f13ca1d244f44fc596661d245984fc395c61d245724fc18cea2c4a7dfc1f519e13ef629c8fbb8d0222022f3cc6b060d126e1e8849b0fb513461c681970805126e4d088971f6a269c406899f115e0b941e8838d1d6a10041bf837d1b560c1c04180b1035604bc424884b10b61fec443880103aa10a416885e709361c2428c84d09f7314d44404fb585ca0e5c7d5c0cf060d3ad64d3880d133e22bc4d0889705ca0f441c6837f06fa0c1c20080b1025e0a4c75a48578822215c3d78faa9f5f006400a80429f573ebc311861d1f563ed27dbc307027e0dfa7dacb19151a2d0c1a8879d12f62f9c5bc8dd5157d3ece37484c30ddd3ebe5a18a8d06a21e744bd8be71f5d3ec6423887504ae0e0c058812e9f5f3eac3eb4fad8e521a8a7d5c7551f531ecc59e4fa78e1214643b94fa58cea1bfc3744fa38336196278bc2e507a20e3478b4fa1839e22546d54f9f839e1a4a7cec9a11f37)))) (q (q (q (ReplayFast.packedGroup 6 0xa4e78c89a1189a0a4c7818a8285273c6414985471516421c1498f190a8e2c245358a2f13d62d0c545899f11a6268444b82e51f6a3cfc8398b230a6e175446a85c1057e170a79fcf190526151c3d78b428a8f26846268eed0a8d0a4e78c908105262a2c5918f3f210f0d345734f3f94d628bc2a489a7101a267c45789a11a7a225c1728f3b15ce0f441c684d11e2e0dfc1be84011b560c1c04181250256071410d80d319e23cfa842c87304ad41f62ed907c9f1f2cec33a8b3485273c64840854903363e3c54082930ede1fc2841c5090c850a4e4d3880d133e22bc4d0889705ca29e475983d1071a332c1bf837d08020c1c138812502560a4c16880d3107622227c7cf8f1e31420678c89a1189a1ebc5468f5b9dda2d0a79bc34d1e213c6678c8b2f15063d6c79b507f8a2e1be43b94f5b8f5e2c6c316862b165a0d4452d89db143e3d6a83ec1250b853e8e2e184c10b913c660cd8f190fd93d2e7518fa29e333c647a5503b841e0cd278ccf190f8a2d0a78cc6230c3a3c645468b1906a2375481d8abe9e33187c78c907b8f5e2a0278cc3511e321e7283cc3d120f13c6630e82e512f62dec3d78ead1baa3c64559507995b641de6ea8e1e9cf30b9473c4f379e6e1f6a83acdd515693e4e172830706fe0df406681751f2541ce30f8aff0b3a2c8a73cc3971cf1410e2678b86a07f2db47fcc87504ad340e3ce897b16f6340a7b9c1c50611151e2ce8a7c8823260c5cb86b0833710440cd8547153a2a6c2ec8f73207e267a7b9ca9d1536187c7fc45478336104454e85ad1ee6151c4d0899f11423044457903f1b1e2a3c2f785ed208541861cd87c104de0df2821c3dd05d628ec4dd87a10f4a410c549833f16d60e4c195884520ce388a825c3e107be2db2821c39b0f821c4c3878a9f0d6a2a8a81fcc11207d151e0cd84111ee62a7482185469e171c4c4bc4bb785d63c2a2a3ca9d1b1e2a3c1ee8a2516f22edc30e8547153230441fc8f909ee7066c82589a1189a2a7455290611ee629ca825c19b20961042838c37d07020bcc097504b954a2a748258993189a3fe4830c61d0c462a646ea8eb0a0972a7481f90438c963fe67fc87daa07f3074549503b85d640d61ee8b7f83fe2dfc3ce45478f861efc1cd839d0a8d408e30e8dd49f2337545478f3185d63f9a753ca3d002a006400b891c8a8f2a743128627147627fc4dd876116da2e1c381849d8f662a8220bc49d0b81066e2a3841103360cfc20b8a8315021b841e583dd14ea412c541833f2069105e0cd854708220d0c1a884171d4e3cc27c5cc111b093a9e3708ea71645105e0cd83510686105c798cab51b1e2cb220bc19b067e1e9420b4ea79b1e2aca20bc19b067e0d0c1a884110a8e40fc1ef83e107960b945918ea713d628bc5358abd1b0a264c4c688d117ce1f5c79e8b170a7a22042e085c309e6105c0958f909cdb17a4736419b8a8e10440cd8a8315021b8476bc3d114f1066e2a382e508220e640cd8b1b1e6e3b5c449889b115a2f9c4cc837f0fb616cc6c24ed79e6e3cc476b8b0105ca0e6418389d901962c9c830898d17ce1f6477087a09daf2c6c2ef8d851dae264a798cb1b165a35c41cc82e51b0a1e744be897b115e2f9c1bf85b30fb51ea645787a89e5f177c835419b8a8e10447978fb70dc2275c50d8a5720761e74591819b1126226c5f3899920861f6a0cdc6e10336276458e86e11f3a26345f38f8a9e5f408c1e88f310c3e3cba811c3d11e6217646c28993189a408a837c4430acd41a60af811a83370b941cc819b0dc2275c50d8a5715fe17a46c2898d115a2f9c1be87d90fb630e414f86271ef51b862ec861f1b0a127e11287da83370f448348ad907a20f7c1ee83e105ca0e642f48d85132626344cb889711a22f9c4998bd51b563ed479d830713b20714066849f0c3e14dc3eb85c1110213cc3708417033612f625588f700ba27cc006419b80a612f432c859b033621444128a031446283c836c3631d35127e06685e91b0a2634456899512aa0f4450d8a57093e3cba834d06915fe2c242ec906b9ae23612834c3df07c20b941cc85e91b0a16744c9898d164627ac5178a6b112e23445f3861f0a6e36ac18387d70b8222040e280cd09e6105c5b7506782e202dc097506587320b94831c307019641866c2905f8ba6159282ec1ff0d61416e14b8228a03f05cc42b47a9816202d41c188d5053a40a22a3c7a90b5a10442a38a831e6e407c61bca5b13b6287c172839920ae264c4c68897115a2f9c183837f0fb21f6c61c813f01621d840ba8c36a0b3211c097505785ca0e646c287c1099e2f6c8288143029a0dfc82ac30720a7225c45850518bea2004492504f829a40f644a8306a057133c2fa892700ba225479d45478f5216b42088547205640f419f8eb32095413600b8918a0971e94545503d936e28dc17283991f6e40f43ed89a1133e225c60888af1b560c1c6c2837f06fa09ac0d580b10bda2074410880110b621ec42581d5025e337c03f8256a07b3edc4fd8a3705ca0e643138625207a264c4c68897115a2f9c183837f06fa1f640588f92a05740ac19f8351069a1e9457350498162034a823c017126940fe3d2902fa05e2af2815d02b0b5a0b941cc8fb7207e3e7617283991b0a174c81e8f9d0fb53ede17283991f6d40fe4c9898d112e22b45f3830706fe1f6c05886271e1d) (ReplayFast.packedGroup 6 0x337c80a501d8dc236e45408399133e30443e086f7202b1ecc5434fb79dae3b8e13e839905260b940cd8ee3202a1b847db85e91b0a264c4c68999114222b45f3880d06fe1f6c63a8c390fb205d430e9099203a0284523898921053ede3708ad915fe0d347888fb70fb631d4822861d204d426601c803b142e0cc46ea8a02a03b0b944c688ad06fa0a7c1bf8993112e422c042881f16da21ec425901d0a763fac09781c51fb1425e34f86a30d76111a80fcc7f1b0940563dd83d10fde2b6470f8f9d86c6166c56b8f898d821e9a79bcc7f060d3c665e0901f1f113b8e13e83990f760a4c172819b0a921fbc78c861d0c3e189c3119079202a3edc7ce8993131a225c45683071dc60dfa78cc54907320b9478c86e10fb626844cf8f37112e30446c285d31f3a159419f80cb0616073c3d386b515c13c661cc82e507c20f7c1e88e1f138e291c50583630f4e1ad43608ae115ae073c3398949104a3c644c98db7112e1a3c6ac830a92931d7c22a8949192540c600380b12062095a848c2210eed423e3d98b1285930b243878774a117009c014830aa10728fc6ea8a52a0f7375455d506381421dda82fccbf0b013fa63a587769faf028c751413d80ae0b940a2813d06163e261c181c504ad3d2e2ca8af69e330e646c28e850f8217b43898b6a9dbf26844cf88971822418a24dc0cb20bd09f614982e5033609f45468a3713f629e41e8838d1dbe29f424d861d0c3e18943118a7f1baa161c53a80e906823f9c1958c67115e229c7da8f93134e1f6224dca79071a0f443f18a8913f626dc51b82e50fb6267c45788d306fa126c54085370baa310c775449b94f20f444fd89b7146e16b42c78a7f09360cfc1a08a751baa03f478c8641009a045c08c815b0349126e172838d07a21f6c4cf88af06fa269c40689a1112e36ac268826b09353c661b180fd1d36162454284511af53b7e13e8a8d1dbe187c83d4edf8a9209f41498a8d14f20f444fd89b705ca1f6c4d0899f112e1ebc5408f1914ea0d8c76f8a7b0b2a29fc6ea8f3d01fa16241f790829e330b941c683d1115e0dfc095812506fa0d046a38dab060e0a6c0d8826b211d3b7e51c83631d36120c5428a7f1d6b19cc29e88d484fb0a4c172819b1dbe09f45198a6f16162ba43f783d1071a0d347a5861f0c4e18943118b191fd23c647da8abf1d6a2de47f388af1f253d2e1a683d1071a30cc3ed8b371342269c35a8897114220346d5840104363aa46facabf17870d8c3d345eb9a962d0213ec2e50fc617ac5e1827d07a20e341a682cd0802233446588c9112e22bc5f383071b563cec1bf87db0fb230e409f81c502ea187c3a987491436295c7d88b6c84fb0b9456c8add138e291c505861f0a6e175479f89a1133e2204469907d0b82170c095812904fa3d225e1c2e5160e2c8451589e714ce2b94845861f0a6e17541e8838d133e22bc469837d18863bca2f5c5ad178626844cf89a7115e20347c49095134222841728ad90bd618743118adb1baa161c70f8aab01d20d0c19545eb934a24cc4d18967134234f444b8c911b6e267c17285eb1e961d2c6fa833f1416271c2378fd70f4e145435d8ae118ee19cc6bd81f911aa14d429c8feb1fc3238c22f4f4b8e9637d44d088971e76268c4b38d3d192236dc1728f4b1e3d17ae5058a47138e0b941f083df1c3e0d8c2f5874b1fc2145428d8b6d15ae1e9c35d8ae118ee19cc0fc8feb11a93f866fa8fd78f4e1aec3bb8ae1043e31da2f5ce1f07be0f845058a47138e0b9479d8fb50bd61d446fa8f4b86c6282c52389c708de1e9c35d8ae1039e19cc7d38c7d06121a3c2068fe08bd72db440f85eb10aa3d2a7c4c89705ca2c1c51589e715ca0f441c6834d09a210041838dab06fe0df479d82c1016207147eb900c978716b417290911a96187431386231f120f441c6834d059a1f6420087530e9223344658897115e3cec1838dab06fe0df4058813f038a2f0a7c4cadb1baa3e22848c5ad05ca2c1c5158a6715ca0f441c6834d0fb631d43ec8c390c3a2c546ea8abb1fce319c4578fb51f253c5e28d87769dbf0b942a48f171dbe28cc4f78b250c3e2ba41e8838d069a1f6c4d0899f134e225c457880d1b560c1c79d837d06fe10040e2812502560b04847508d8b2a2c6276fc5490526066c3f1908d1342267c4d38897101a424476f909587a23c4e1c68f129dbf15243f1899f1342225c4d3880d2122268c4b382e515ba187c78f8d3d112e0d8c3a58edf009a2b5c28d8777212a032c84b8309043e1eb46788ae2a12f086c358845708a22d8c56d4edf86c61e9c52484830d762b6c570853d1dbd425608b80fd2127165456d5091915e0b945908a2b13ce2b941e8838d069a100c20083071b560dfc1be8f3b03320b0405881c5211f034c41988730fea3d5c12b508d83360a4c3f182e5211642341e8838d069a0b343ed84010c3a187c75688cd0b0e22846ea80e906562aca846c19b05261f8c8458f3f15b9422e5908d0715c942261e887daa10313f42994f3f8c3e352a78bc5490b5a3cfc3d78f171e6e2ba278bca6f1466152417287db18ea30e430e86271632161c0748dd5157e0d0c1958fe71fd22dec45788c91e2e2ba2839cbdd166d40c6172839520613cfe1e887af15d13c6630e86231e07375458c4547a022388225bc503096d0a4e0cd82930f761fb215fc71d0d39)) (q (ReplayFast.packedGroup 6 0x299c51582e50f5e2c84315862d1302224c63388ad17ce232c1be837f0fb210042de829f058e34645b686e3036e3fe24c0c7e50f420d341c68a6713ce28ac17289911b560c1c59981c51de22c1c29b80cd1b1e2aec4c081ff05823aa45b6889f0fee19f446a50e98902106c224448396da412c2414f1f8bf21592654cca90c653bce7ad80eb1de62d048548ae89de73bcc85490e71e3d42a61a690a8a1cf1f946c74ef18c123bc2779cae507a20e341a687db1342269c44b8d3d101a36ac200821b19e23bca6cfc1cf1b3d3d6e7ad8a8b151229e475990e587a23162871c8fb0091438631e863b1f5d437e66c8c8f1a2540462c98a7c9eb7421c7ad908705ca4042771cee3213d43761b987d8a1b72e4443f50d992ce1dca86bcaf30b3e2c0a86ac1cf044d418e0519062a1a72bd42cf8b04a1a30f7c867c7530fb1305639c8c14a19b10b466c50cb9fba073c52f50c98f5a1ebc58f50c38e4a00c401986a2900f201c86150c7805e00cc4e886090ad5201e05380ab100e19c2862c59f160d3d6e5a08ae91eb60f44622909ea187029c055866e9ddf1d247778584a18318242b250bf8e921f6285ec7af14ad20464088024a177204c44290b9804a42de1158227052a0b4a85ac53712dd42ce2c98b06a163012402e88fea15f17242e0812b024a17745c04fd985ca0e5c7ec50ad885e1c247cf50ab86a235ba850c7af1641404685390ab202228bc5358ae707a24282808c79d12f62f9c8088db8a157421c1728b3f1456279c5338ae507a20e343ce897d12f6319c4578be71e76332c183837f06fa30e43ec81c502ea02c409f829f010a207c5b687f710f6212c12b8f57025d429e84390a7215235bc57350a987a2427c79087daa14f2cfc4118ae4a14b166457d508786a2421a808c61d07a2387c80883d10c521ebc56e50a183360e34771c8cd1196232444b88af17ce3cec6d5837f1dc60df284fc38d1e813e4630490169e87264458e438f8bf2405a0cdcae7071a3d0a075c36f04fa29cc54e80eb071e066c54983d12142187430f862315362a6484f90a5183a30446ea8f90a14b174c2f48a970aca161c2b18585018603ec07081370ba2140c64c509f95260f4484f90a70fb13e467c88347151d428654983d107262a7453987db1342267c4d38db71a7a30444068c1d0ba617a42ec8a971536158c21190a7214a1e9c35a90a1153d429e3aa849ca14b0cfc851c6570805427e549899f182230742f48a970bda174c1c987c12136269c40689a11a7a36dc1e88a3b1376405c54f85630e26108c5c3909f214319cc5ee86ad04360874200509f87a228ec4ff875f0ec22f745b6819708060884202419b81d61eec3f7819a89071d4c1618482a13b17b438687bea13717bc82ac39d0f853a8e1cd8cf78e1e1f0228ccc770e0e33dc5dc438f81d61eec3f6819a82431c143e040eb84fa2a74539819b154e41543f18a9315460f4416680eb0c3a188c54c8121152a146c1c784839b661f621c7c7e31ff504862c284510e961f644d08d3d18fa1ac454f81ff13e23a6a075ca7315260b341e88a9d0fb6268c4b3838f0a322a4c1a38a8f067e2a741e882cd0fb6269c40689a312ce267c45789a11a7a36dc4d28a3b13fe26ec54a8e9b153e1d2c8418d7b0ce63e9c63b8d150eee08740fe870b0a2a2f7420680eb152e04840cb840507222dac7c387f505e62202090c51503fa3a8c7a983910242049e179837e81d72a545498a3b13fe28f44dd8a9d0a92120c2188a9911b620943fa8197024e03ac0be438f87a21f6c4d1896714e60b341c785198a363fa21c7c3d10fb6269c4068a73059a101c0cb8401071e0e444d189671342324451d89ff13761d2c3bb85191d462e1c409802503fa08a282ac27d20aa2a9a84cc4511969420e33f81f90d5941d620e84d30891415613e8aa504fa2a745398a931046187c3d78a9aa08b168454a50399b6e355a814c42317b93fc65c3819705822db276fc9330cb138563018562972b2e541844de5819615a261bc0af01e1215e3019016852703842b2427d85ca066c149827d143e276c52d8a831c2a2cbc1cc902915be0f441a68c371602215c3ed8c390fb21d846f28993131a266444b88ad101a3ed41bf840302ea3fb26f2ca5b069a0e6450f87c10de63fc44c88bc1164e070c78d4857869a0e6417289a1133e269c44b8c11115e20347da8d8506fe100c2ef85f102d2215a61bc34d07a20e642a48edf0c3a30dc2d68ead0b0e40740748de520e93b7e1a683d107320b9476f87daa05309f40cd82931c2a1fba813c1b72051407617285d30b6615941bf80cb20a9406e44b8306a01b17c42f982c91de93ede0e7901b1fe93c66410887b07320b9478c4f118732224c44d8be713321f5c6c287c10ea217c42f9870f1de938565418a5b143e0b941b787e315be2cac1e8838d069a385446688cb1192225c4578be71e7636ac1bf837d0fb63b8e61c87d9038a05d414f864f96da1d247fc427d85ca09f41cc8ee3146e27ec3278a7d0bd236144c9898d112e22b45f38ed70dc20dfc1be87db18ea30e43ec8175053e187453f8b6d108e403453c83411baa29d2327cee304fa0e6414982e51f6e1b8480e8a8914f23c443ed8c750c3a29fc2c380e9207229d41a0832b1bca2dec32788c908053c4653c8a810a920e644cf8f1118220cfc3d386b5150a) (ReplayFast.packedGroup 6 0x22b45f38fb517820c1c79d81c5019a23d43b9870d0dee3bd43158f1891eb0f7c1f08c692096209477a87f7122e145c7de85a90c523ec23d4c3991b0a1f042ef86f70b570f4457187b315b9151e1e8841707f216ac52383d114161f5430e839905ca2b6447a8993131a225c5f385470c522b7478f80cb0616088471586f70f5123d61e889c7073219246c287c11d461c3437b84830bca2b743d4c3d10c9f1ecc57145ab87f21f541e884170c3a0e641728ad90b56264c4c6889717ce0c1c0658f1f15ba18a42a345ab87a2291c50589c707be18741cc82e50c9236143e08ea30e1a1bdc24185e51cf2050c44988ad070616ac317904b10ea095c0db856f1a3116ae83b908f1619120e828862b1de9105e1fc90eb14ce279c51584170c9e0e6417284831326263444b88ad17ce2f041838f3b06fa0dfc3ec8c39038a03340ba829f105202143fd887b1fa9120e1cc82e51b0a1f042f885f317b620845c3895b09061c544ec8893115a2f9c1be837f0fb230e40ba829f16d9120e1728483112e3ef418380cd1831120e45889a12009105e3278b0714ce279c515839905ca192420b8993131a225c4568be717820c1c79d837d06fe1f6461c81c5019602c40ba829f105202143fd8f1f10f62c8412b85bd1f75105e5838a6713ce0e646c2901d20ad0fe61cc82e50c920fe485484170fb626844cf88971a7a3044457908b1b0a1f04751837d06fe1c3437b8143148e20044108b87109621ec47e8a0b0b56177c3d488f504ae01fc3a9829b0d62120c23b804891eb225c0e281b70616154c44047a98102020c818812e8b5742a45058143148e2dac69e82e50c9241443a590830b55105e1fc8d6b07be42a41cc82e51b0a1f04751870d0dee282c4e38a47082e17947fc882116d61d4443d87d71342267c69e88af2106095c1c185ab825616dc77187f4882f42a41cc87c1148e271c50586f70e1a3a8c6c2841707be0f842d585f320d63c444008821109621ec3a887d71346259c4cf88af134234f4172908304ae0e0c09780cd0616087411086b109d21dda2d5d0a9148e271c50582e50c9241440a681430e961f5c4d0899f112e34f4457830b21060e0c81f8221038a1e6c17286490ea21f5c4cf89a3115e259c1c1877704ae144c43d88f50b55105e1ef83e121520e641728a0b138e291c3d48993131a225c45688d117ce2f041838f3b0fae344c0e2875116da21d412b8383027e02c45c38fb10fee178c79984168f530e643e086f70e1a361475190a9138e282c1ef82e51a9e3bd440088210ea220e443d87d71342267c44b88af17820c1c78c81c50f52177c0694d4f9cf2353c44943f987320b943248a2b13ce299c87587db1342267c60888af1b0a1f04830837d06fe0fe4327c34d15c90fe60a184cf1042256c40e889707320b944ec8bc1060e1c540e280b10dba1fec7b88fbd20a1066e07980eb214e0fe4801861d21de066c1a18abd0c9e18a4816464f87f2400c591864f131a2f9c3ec87491eb5193e59183990f821bdc7ad419ba1de0fe48018a6b145e27ac1cc82e5033618ac31690f51326263444b88ad17ce2f0479d837d21a21f640e2864ea1eb18b4315839905ca361475185b30bc617941bf8b87116a2db44d390d083370fe48018a6b145e27ac1cc82e51646066c4c9898d112e3dec1838b0901963c7a0cdc3f9200629ac51789eb0c92415c7bd88c903353dee1cc82e5115a2f9c1bf90d1187205d47bd50919dea42447ec50f387be0f8441288fb0b220122878c84705ca0164262855f019a3ec409781b7070543be1fc900320f70f44573500387320b941a8879d12fa260c4bd8c1118ce22bc4b38be71b0a1f04751830521a21c3437b81c51b7239e4172839921161f548318b6b1e3221cc2d99002a00b0df436c87d89fc725f46088d8507321f042678c6706a239e41f083df1dea18ac802902a87f32cfc1a88a6713ce28ac1cc82e50c9243ac1fc8893113622b45f3899906fa0dfc3ec8d85053e05d42d9901920ad0fe659f90eb06a20e645338a2b0c3a0b9418380cb07f22c1c2c98b1520f60d4462483990b260d441728307019a1f6461c90ef1b0a264c4508fe2a1df0d44876c2e50732156418343f986a20fe2875c3d115c9427e2c98b14a0d717cc2f88ef49ff3178c2f28ef49eb71ecc59d4f1d8b26284a779c8b513313b8e33e8880907b04ac09280d287f315942e9906a81e703ac7ad80f3151a2a2441e861d0fca27ec51b82e50c9229e43d783d1071a0fe4540862b0c5a18a453f8f1d14fa14dc771889318ce22b45f38d1911960df486887d9036e10045b6874905963fe2771c38d07a227ec51b82e5060e3ed40668d8f14ea3b8c4508ec706561f6407889a71086203440f82c508013b8e1e888cd1342100c8688fec907b29e41c683d105ca1f6c4cf88af06fe269c40689a11142225c3f2864907f20c1c2018ee3027e02c40b4819d1b1e214453a883d01e20caa771ca79071a0f4417287db133e22bc1bf837d1342225c4fd83071b56032c058826b218229f429a87f3110103ce7ad82e501d63bcc0798a3314de2d0457483d1071a0d3477146e389f614c2079c0f30dc53c763f286092182161c082866a9de30f4484f40f38fca0fe4079498181964302079c7e501e61d2c6c78e1f15563c7471040f387a2427c07988c88dc72b941a6838d07a2))) (q (q (ReplayFast.packedGroup 6 0x407622d845d16dd0efe1de83bf00e140661e69007065540564c987c0a0271c743c3500d8a5a1252236c41b08d940264c98db70d15401e46a889ea00b1d143c45003928a1ab27f1c3931da92f8e3b98be30f393f660bf866885370a6c0d882549fab07a434f4fc987460d340e78fa29bb70f5c1718ddb16e93eee33a87490d163ede68a8fb198ba258a7d1cdb7112e3e863468f7b8f2a0c123eec7dd1afe34527b9c4bf0861375e86d868a92b3297400b801512b1370e33c82e71101238e1d4864d8e261f0228cc67905ce2352215c7070ce61d2c28c87d708561aac6f58dc3128a34f401584cb18ba30444b28bb90f82418c3b9814f04ee0174634864d11fe11ec024442b8e9614643eb86730e0e10ac27a8dd712ca258c6db8c110d161efc2068f7311c615d422f4f73899623742ab84309edb0d7419a4f35807a3db26ebc74b0a321f5c27a842b007a1f6479a817b0ce61c1c8318773104a20bc47d88e71bae1a2c5c889950f7e3a56263864d0091375e27a840d098a117c31180488a331d2c33987071342267c4d18db71a7a30444b38bb90d16320463b85190f7e1f04831877504ee06a42658295029e2e1c410888510ba0b3c5ba81d288571d2c339870708561f5c4d089a31b6e259c74a868a88571d2c6eb874b0e0e10ac7b8c4770ee510ae01e874b0ce61c1c4b2896312c236dc6088be717721a2c64087bf0f821f6413b842b029e3cd47b6cb871e31375e339870720c625944b18db718221a2c6eb87bf0846293c79dc5d30ac53cd63a5870705420a5c63b8f2f92861dd278cc4f51e2305ec5b64f0386560a841964c218aca159c0b28c209de31afc0258492970b19ec5c24ee38c12199a76bc61d0ccd36e600b8019008135ae3158c92890718ec64c41b789060f440db8ae69a9f167c56b41b786a206dc1e883df07c23cbc4e38a0b148e401a60cc3511f41120e0db839907a203cc3b780eb0c92421c4e48a49148e282c5738ad9138e3e845708c1915ae1e744be897b1822319c5f38d850f823cec73c902b1ff2120c7f1894898331adc22190170ba6182c6c2873f13261a9444b81c317812f6e6088c6720c9265e17283991e69120e26788210906256c3eb86d50e2923d63d98ded0ba120f62c487358a1232620dbc0f301d61cd40db47a98846158a39ac7e9201116ae31587d68a8f108c6f243958c522c420dbc3d1036e2b9c1e88ae905ca0d441e887af0f5a2b7429b8ae312de22a21bacb1d0c52375458841b98a6e170a0dbc3d115ce03cc07581b706ea2c2c4e78a13149e0d441f087ad0f5e2c1457f862b03710dd61a882e506ea0e543ce83dd157e18741a882e512fa319c18380cb1e3e2c943148f02872b0d441ca437587a20e2c30e8ae90fce182486390c1100e19ac39a87d2836f0d4407982e501d606dc5378a4f0fce18243d78a57072a0d44172838b06ea1f4c3978a5f039e3db445441b787a206dc56c835107a20b940758ae9072b18242b280cb207906de1a883d105ca282c1ca8c3d036d0e561a8889517a906de1a8879d13421f5c48f8375072a0e5c1a882e512fa319c0db875f20963bd441a8fa30a8a150c0698f730fed06de4d087d70eaa0f448648ae881e703ac079808115123b5c0db441787f20df20dbc1b71b720e644cf8c111b0a1f042ef86f7202a2a020dbc9fb136e28dc32481b70a8e267c6dc43f9835609ac12b41b7936e28dc1cc82e50fb626844cf8897182222bc6c287c11d460df41bf81430e1a1c1c8288801104216dc41c885d110206dc0ea883d061506be86c8994833729fc0a8c6351ba904f60d781d4810303cc075819b07f2105c09e8081069a271c523815085873edc5b641519b7a02041a6834314160cfc0a8861d07320b943248d851d4617c42f9805d170e23fc80986310c5e2db43a982c321a226844cf89a31a7a22bc4b3837d05361ddc3588457009105464e38a4714160e6417286490a8e267c86887d9187205440e787070f82264c4c68db7112e22b4346830b06fa0dfc0db867702ea02c45b7454787320b9460888af1b0a1f0475190f506fe1c34164c14320a105467e487a681030b240a885ab07320b94040854702a216ac47a88930f5123d66c285f31d4617c4410887b07321f0437b85df05ca22b45f38f7b06fa434400282568f5305448768d848103020403e80830c5640620a8c5ab059205422d5c2e517aa319c4e388cb1de10b263a58bcd20c505461cc82e50c9205441648547932626344cc8897115a2f9c4068bc11e760df41bf90d10fb23bc40e281750e92095c43d8a0b01090b261cc8d8520ae43d480e8a1282a318ac61c822520ad04f61fc84170a8e0b941cc87a91326225c845898d17ce22b44ca8967132e23d41e883df0f3619245058a4705921c3438786f70b562f6c315904b1dea21d4067813d024a05425edc6490f3623d43d48993132a259c4c688ad17ce0f445058a4705921c3c38682e50732225c84587d50c3a41e43178bdb212116ae2ef85aa85930b941cc889721161f541ef83e10ee631a48258825122e2f6c3148c191c560b241108fd9170d306628b85a897b70f841ef882f125e20a41728399112e422c3ea900d209624243198535110243cc2628bdb0abe3ef434180cd0ff52f6e02d90f091eb1f541e883df0f360e641728649138e282c52387a9132626544c6889712ce) (ReplayFast.packedGroup 6 0xc479c8a290d7a2464040891500ce1a8a79cc6a51e7227b27abc2cd074638aa017c02d005e00c41ae83149e2f1004739c7c100d33044465406780ce01a43da87b10e8127960fa833c8d4b00cc0188e730026004400786a512323c5c3ce898312ce25f460889c91eae008416689e50eea1d1c49690c3220d27964e480130022003c35289191eae00841668f17005e00c41c58317123a0e8c3ce895f1306430c4b389e49eaf27240098011001e1a9448c8f17006600bc01886a30de61cbc4af879d12fa30443e08b7507160c5c4de4f17867e0d4488b46a58026004400786a512e13a262e987be93cb27943a387748d4b00b41af803300621a9435c86a08d4b004400780131e2e24741a786a512be0e8c01090791d121e72352c0130022003c352911921ea1afc4904f17805a00bc0188de986b20c52352c72f0d49273615089cc943b06cc0d48304939b0a5420049c185de14ec46a43b7815e2e02016c00f0022004c01689bd13823c5c1758915076e257c50e802f0062273418a831722160e2c3e18993189a1e741b489ec93ab03442af49cd801e0044009802d137a270478b82eb122a0edc4af802f00620c5418b838b139a00844ea90790f8127564e489c107ae287401689bd13262664626880d0f3a10044f682cd06ce26e24e6c02d137a00bc0188317071627244e083d7001e00440098f1705d624541db895f05da0bbc3ca8a1d136626b40118de90f86264c4c689991a7a31345f3880d0f3a30e43ec87db080610044f682990c3a05bc0c987e913aa2db433787f70a5a1abc22989cc9bd300b44de89c1001e00440098f1705d624541db895f0ba637a44e885df1206004c007801113820bac3db8914876f00bc01883b7062d3c5e78b89c107ae272278bcf17143b00b44de833f14393c5e01689bd005e00c478b88a7130e1e744f6836906293ce601980310d6a1a8278bc9c1065200b44de89c1005e004c008800f00620c541b290a89c3b177c3e149d5805a26f44e0802f002600440078031062a0d9c85449c59342169a161c2cd1e2d09c61cf8f3883f70e7c182806584e21002016c00f0026004487e802d13aa0b0c2c789dc805b0b0c0fd80fb00ca00bc016811320ca161a402c5e9197107ee0078011002607ec4af89c913820f5c16189dd00ca06941718341005e00b408980e9065622844d087db0c3e1ebc48141fb83f627223b8c85b03a91b9627a86aa8dab201446542c39392003c00880130586257c0fdc3a303f627041718341136626b4017802d07ae1b5419580e90226064c20188cd1192225c5f383070fb230e489780af1d8d1b561d189b3135a008c44f88a11822319c46689a116ea32e4182913f08061f6c3ec8c3904f2133c0a4829902de21f2161c00f002600440fd8975058618d448190c70a6e18744e489c107ae0b8c1a089b3135a008c3d887ad138a27941c68fe718ce22bc4698f5711aa36ac1be868304d61b9485742c3939227041eb90c7001e004c00881fb12ea0b8c1a087b10f5a1ebc2c389c513ca240c074853706564064450867513421f64019803122210b062e9866a83f707ec0098011001e44f42b6913b06d624646fb89d10a6a270417189c906820f5c160895f226e1f6461c8e1d0586441419442c3936626b45b688d90746008c44f88a11822319c46a88cd16ea1f0c18286d5058644fc3b882790be21c52882c0130022003c2b6913b06d6441448c513787460f5c17183411342269c10dc897114220341828329043644fa4f4c5df0c52127c65c42c1939227041eb80130022003c89e856d22760dac48c8df713a214d4171834100d200c43d789030c5207fc194889f114223544d086730fc227844f4909683f7004c008800f227a15b489d836b1232270417189c906820f4c16081fb065222844669137080144fe1d18400a27b37dc4e880130022003c2c989349f570e847d54ccf86820f346675103806600b43629102a27700bc016800f022e046c0c0c181020544e63ed8c39195144de0098011001e0e8c89ac38d12be1ec448a5133932632e2801c1ff200544c63ad8824a25f0f94195912d82f21f6a895c7111f3e44a626587bea24f02c40964cf7875233da885d10b13b91a9601980310d721a9245dc80111754496008800f002643f2891c5f10f7d44867c99050a23f103c254511d900222ec1d6511b972e309a611c1ff0696308c3ce51198b3e168486389dca22f28744de51158ee611dc3554d4d8e8e19ec6a644d1879e134273dc3e11cf5444e2038147080144464f089e90d45443e3a886250fad41e6019803120f144361f18e7f0fb1442e0098011001e174c2f48de912e544261eb8328a20f1f044af510583fe2702881c52d092d44060e78d0d9a1a1e7287fd0db12e943f66fb8972a1f7207c49585930c6543e607d81a4a1ef19dc33c87f4a1eb019c0168031048e092c15482dc9e5f0b340ff8f2f0d5943ce4b38774a1e30dac3d250ef8026004400787e9214d43b61d182cd21d71d2c71550db805e00b45b950d9832619a24fec9fd060d26261668988a193046c08b8181034942062499081092d42a60ff8918a14f10ac0105091819e422e2178429170141e637987070d46278283bcd19131941ae07c8110a0cb06140d250578c4628c2825c1d11a1540fe394872700e140c61b4902d81c60c4a815c6c1092d)) (q (ReplayFast.packedGroup 6 0x2ac05386690c3a017c4d0908880bf292402f8a6d1a3a30f2403c0cb060e038c51e405f9bb229c45248c65148a0e4c30a805f14a202ac05386690c3a201c2b28db5148228944d088971cbe290404480870116038c1a08ea69b6b3f44403cc65148a292440383d1014e1854055805f14a219a430e87e914d21f6c4d3880d1b6a371c51c8f131b91371e40387e914d20d84734915c9b6b31945228a4907a2029c30a80ab00be2944334861d1bb229c43ed89a1112e022c043856d0c8e3c7c0658393011229041758d8d1e123a9a68ec05f1a3a2942632cc6514da371c6da8a48a2db32642c4515da2ba29826dac0a70c2a02ac334861d0fae3764538808b0112021c02f8a511b1a3a9c40387e914d2267c6088b750dee36d272fc08b0112021c02f8a511b1a3a9c30a8fd30aca0b8c72f4c659b8e292430a80ab014e450452a8d5b18ca19a28b1c3a31cb70b8c1834dc78f6a371a6ddc5e50bc62e1a30ac05f14a217e430a405f80be29222c1c3a704c317cc3e1405f9b7629b46ec8a710a9202ac05380a50112021c030805f0116450452a8c4122da19a452c861d0bbe14dc2c1916319821f6c52083cb07a203f41ad8a4502260f2472d80e70712006c13051639b7629b48a08a551ab631222c1c61d2282295405580a7014a046c08c80cb01fa160c520859f198229344d084911212108c2af4dbb8156029c043808b101e19a46dd83d707a229045228d670f6e191a6ddc0a71bb229c42a4880f015619a430e918706d2201c3f48a690fb6267c6dd8a550b2245745268e9b14c136ee60888070fd229a4053880f015619a46ec8a710112021c04586351b7629648b18a64a30f0224043808b1d4e46141b1836b148228e489b8cc0a30b029c052805f0236046406180e69b77029c40780ab0cd237645388089010e022c31a8a590bbe30746dd518386920cba1dfc2c5077d460638782cb0ee945fe34e86a3047a1b428bec75307c61f628bdc1e3062d45e61ec91778ec21f628b7c3930f813a4627584f90ee5376605580a722de201c3f287e714da3a446ec51758e92368a8b9c2cd081124d61a48934a2e30d244cdc79d133625ea8b6c0ab014e45b4334516f8bfa18528b6c63522d7450452a4dd994d229248a08a551ab635ba68bc3491a2e376452a51698b3a29728b3c2750801459619e8235066d378630a8c410b2e164c6f04d318dfa1a32088c0a7014a0cfc08880f51a6229028b1c5df1b3132263838c88a2c3177c3df515f8c463542034c069080545763f2842b14e1456e70485e922b3258c8abcc111b31455628d842d0ee63ec43454ca38bd2328a8a9c59b14a14546175900aa29f14f475f8a28a29b029c052835b02310bd63fe82f4a297046c08c80c3020545062cb914114b945260718564a28f1a3c3ca8308a283451c8a09148a28f451c30a85f92293164c528514792f62f9c524856d0156029c043808b0cd2187432387db07a2377a8a2c49508da125a8a1c865040d450605380a50112021c045879d067e046c52480e3069e3a9a89ec393155144ee37a86e68afb1e5c2be512595523774567401380260ce2885c3150622058488551198622445e1d983b500e1444618a83110d3e1a840b084df22170a3403850cf852e433a881c7bf0f861c341ce8b6aa1ff22444d24f658a863d920a9c5d10f6e05fc0a981368d371f4c2b4869b062d43d66db88971ef61a3a870c52d0ccd33b63888cec917f0e641d483e7117e2daa86dca41002e005400c89689f9f3f3c32587c29f9f26644068fcea07f1f6461c806705322db280cc02b00521a4a7edc9c105da1fea7d7c05d12ba1c52788c6871ef53a763ce8b9d19b13a66171834106510efe165887c801f003c1df4e39801e43826dcc00f1b7130560078c149c27003c81f4c21801e30826fbc00f1f5d316e0078e9c811f003c047408d801e0232020c00f0081024600780908087003c0214baf801e3a62022c00f00892e2e0078e128e7f003c39f460f801e183a390c00f0e4127b60078c5a93c3003c5d749dd801e2e2a038c00f00e11cae007872a93a3166449049c98c521f5a4dec157026d26e62758f10926b0f5c625491d86260c5c1b381ee8f8f18c41ed87de839b0e8c3e3402f83fa3f6c356402d839a071c5c0402383920b9c184401380660cda008c3611c71003e016800f137a0d6c88b800f802600440078023067e00bc4f68df713a243fc48e892113ba27241a689b922061b1c87a402f80260044007834f12e1008e01789e1002600440079019126a4494016859312ea436c1af8919039e27243ce897d18ba008c2ad8bdca033449448e901913b9247601680130022003c2c7897506c6247280cd10b203143fe01680130022003c2c890fea03300bc4f080130022003c3d287e52031442e1b1802ca20f1b0c5e2501fa03e2f02882c6291a2543f63f287a0a1df0e7c0e8830c9367174c65c4023805e27840e78c5d18ce355c5ee830d061209ec1d08022935b0e9c2f287c2804700bc4f089b30046133421489ad16d5431e31687daa18718bc64950a9857a1e2a212c4250cee1a3a4d6c9ad00460ba417387f486ab03a41aa507988a2381a80cd0ef12bd3ce61ed887c945318a43ed491da1b600b2352c67d0cfe1fea033c16d02de1f6a019c2b5042100c61b18334805f004400780130d4a27b4017891d0066) (ReplayFast.packedGroup 6 0x291430f8d8c8f9f1b840308a6100be29746d287ce8dc33374237805f14ba021c0458c990dc229c43d786431b611b860888a6d14d2240402f8a5d14920224043808b1b5e29943d987b514b229141e886e11b9136be37b809a9afb0c141868d5585d2034a69dd0cf1b69345e28d87471afa395a66ec05f14ba33746d74ce981fa0d6c19c40a780c22984379872f014d337602f8a5d0ada31042b191529203294402f859b14b9044602f8d3a814f29c404dc09b14a2017c52e8d5300be297404d8a510222017c52e8a49014e33744c68be718220224043808b1202295472f83d714b21edc7988a449203026c02f8a5d0b1e2942053c05f14ba029c04d8a510bd21efc5248993189a240468b8a6c9203292402f8a5d120228e41a38110814f026c053833f230907367e88a50814f022c04480871d4e026c528805f14ba17a42c78a55014e264c0e68a4899bb026c528805f19d1029e2b688a1112e3554536808b0112021c753809b014e02947e982e3230a0dac51c8a4907460c1c065811301d233726aac09b1e1127f61cc89fc93130e4c4c441118b1e3f4a04dc11114da026c0308a6119a31af4632490180c2298435e80a9014a3342403c625192504468b5809b00c2298440381dd120203640888f9b00c229848b5809b100e077448080d9231d201e0458089010e4684753805f14ba026c0308a61015202948ca880704961afc6aa4807867e0d7c5248a410f3a0e8c171897d18ce201a8cac09b231e0cfc7cdc35f149229040458089010e468475382e30746017c52e919513263e6c2cb8c40a32b022c0448087232a468604d806114c2467e0f4919d81c6466e1b28314a2d70184530843d22d615b4620856299a307a46684d3787321f024d8c3d71d31203e13b82730445026e4078a6d147234dc02f8a5d0136022404389b1011625f44c1897b18222e5c5f387c10f7e17b42f785d914b21edc3d98a4514ca33c41cd867b0eaa07f435587d71e6a1f626cdc5d9148a36363db8a58901f28e4407806114c20224043808b1b1a3a9c6cd8a690d6a29245ba83a3069a264c44b87a706c629042b282e3100d366e0458089010e3634753806114c2366c526805f14ba146c5248d9712c6328e6088b74917719cc65143b191760ec2784cf0914a146660f78316a32f038c2b4519596ea3a9a6f0c05f14ba16746f0914914a1464e07183169f930e8c7e49014984f2e44613519184160cd28c7c0a7014a046a67cc3cd19f146361b280e31d1d0a5e2018409052e0b428c5c7a90d154626171832ca30f0e943e051698cf206a4346515d8ec21f6415089109a6f017c52e859d0f3a165c5288d3714a919361cd864c9fa329b4784c05f22d101860308a489bc734f46f14d5b9a7e1f7a69acd6d0fb1229636187a680c301844528d351ab5374e633830c9a6b017c52e8fd10ada16542c78a4d14a2374c69a4d5b914a018402f8a5d14da1d2c3aa859714aa356c07e8f08a29b09d413d84089e13345c4be8c6718ba19cc05380a50136022404389b10116044c08c914d01960d7c75390ef1472073c8808bdd061a13341d083a31ed5377e13982d09bb3189c6b3c3db0fb534264098024922319cc35648a5914a0f44522805f14ba0224043808b0f621edc5388a591a12187c6ba48a580be29743398dd914da359c52a86230fbe26846db8d3d0b2a1aac2288a4d14aa19cc05580a5114a294448884910d8e108c51c868f039e3722452c05f1149359e6ec8a6d1ace018268bc05f1a2e29726ecc05f14ba1f644d08c4d1a2f1e742cb8d169b8f1bf433a8cdf0d1a0e2c69cc1c30621342602f8a5d0112021c04587b50f6e299452c85d9198527d60dd81ee83e30d4c3ce4061948207c451c806100c51e3e3858b6a80c70f5c3c7406180c229040f88a39068e018c4d08c4d0f3a29b43e5c74b14d21f8c3e5406380be29746848061948207c451c834707ae017c52e80ab01520224043808b14e2018403187070dfa29a453289f50f161e343f6879f03fe371c4d08e5f1a71371e1eb80a7014a228419780e90231018e5388a4107ae0224043805f14ba022c6768a5900c629943aa87d9133e30443e083931bbd2f363a48bcd1a29018e04380890116017c52e8a411b8e29c2030ca710d0a018403187431482021c044808b00be29743798dc799da34e63d98a5893eb1d143c7c7d9134219cc38fc1ff128d07c652080ab0152029404481f114d2371c3a2871f14da1b0c3c7878b0fc61bcc53889f51bb133b62ec83271cbd27d61eb8d3913262dd238fc05f14ba29040f88a691b8e1d141a4879d12f62f9c4be8c5d0f360f5c4fa809b136219cc3af87610eaa299438f86c5149a3c245388ced1cfa33044128fcf074a0e9c5b54f0980be342452e4e5f8c3e330238fc05f015602a43c7878b0e3e1fb26e3ca411cbe29b41a48c491b8d397e52083d70fb207c453486c314820f5c05480a50112268469c8dd9947a0d9c125824903b6085a69cc8a10152029474c81f506d609220f8ca4103e234e26e3c939148134e68b88a6c83e31dbc02f8a5d0d0a07c4528836b230a303461d87ef149a1d2c33991550dea34e26dac7530eed07c602f8a5d1a3a29346d7880f01520294044806100c6158c2b28449003e106c2c4810901c607c410b82429a3b1b1c632c36b0f4d18560a4840280bf29246328a450c2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc87942dd8492091c14282dca41f01c42228562a41b14c4334520b98223952904d1ad0ac9481e0f183149827304c60e520583d6017c35152038eca0b5c3c5493192621962898c75d226147f63ce85930b3a167c5888b2715e647f4542920186a62b828ffcc05010d47f60258ae106922adc6958ce901fa06841068c0500c147ee2ef85c6a3f31e143be828ea3ef07d40ff8ce9156d47d62d08af30ac6159421f80e100e10ede1eb86a70cfa0eda821c3a3119a264c4d0913f08062dd465c8275207e052482142c1874623344c984031972064c16051f3880231ac18251f18d8e0d843d351ef86b2017a1dbc3a306820b8c3ec89a1133e269c44b88a118222034194832b19722dd40fd8307143a053426783b684c70a0c13146a183ba1a828f6c7551aa233c2881c1db06213fe60f186a286ef26844cf882711020ddc3744dbb92fa25ec6088be721a236ec7fc87510b553fe61f08ea31ff220948814dbb92f62f9c868897d18223a8c3ed8c390c5a20945b68dbb220542161e69084a3d7082c36851e98cd21e0e3c1866aa3cf1bb458943bb87760ee403851e5894221f21b6c31106da0c5a8f1c67519be1bf45d251e194fe0d4c56d51df88ae18a4577516784f6459a032c27700c947761a382ed03ee44228edc79d23b32fa46d1510b867e0c54757405f80be442a88cc05f2231444602f9110801f017c0074e3980be38e26dcc05f1b71305602f8c149c27017c7094c2180be308262dc05f18b5005e02f8016802b017c00a401980be00625c5c05f17151cfe02f873e8c1f017c307472180be1c824f6c05f13d9278602f89e080e3017c038472b80be1caa8ebc27b2239475629c853b16e1474e0e88bb904f60c128e8ca29164934ae1af8d2aa39f017c302860100e147360ae902ca397017c1b2918d01c6159c0d183150aca13740f28070a3930d6c8dcc0e3237134c633a8d30a38f0d7c79e504780be006482351c580be07a47ea86a109be442a8e1c3490f3947061eb8ae4a37f07fc55a5085869242128dec66b0cde13642985085a10a1e728ddc7e918a5445e02f9116a37340b418a91b7851205941e351b5851a0a2c18c51b3906a214a8d8c5e91985413602f8019209946be02f800f0e5e325245bc34303fe19cc0e7868f126e25045de8b7b10e2226c48886af06520cb40178223060a0c2427b817704e60fdc0a58825116d46b602f86070c1601c28d5c7df235334fc48851a78e96356c63b51a587ae1f7a48ac05f002e005400c8914a34720d441f51a180be110c80b869d0d422844270828b00e138965cb89a31c494656281841f096933760c38cdc8f0319ac3c08668a31f1bdc55051858c7611942c25153a2a62a8a728c6c51ca145ae025914aa2a72a7c2158aa6a2830e4c70e5085930e20344bd8b7b12fa22bc608839305d630748b78ea31d520dfc1be84cf02861bdc5b589cd03624212893c5c70b8205d4893513b8d8a1e42880c04b092142be16a878ca09709a41685027933e2de280ec3dd05d60cc27edc0eb15213f4e3df822519813f4605e812c9f77065c7eb4f9b9b4608948b74f7388a204427a9c42d1bd53cc61ee8f1991aa3c264cf87e09bef35d46614de78a12021a6f0c4571bb71d546f54dc98eaa2a826dad16f1b6308948444daf8eaa018a6d2c4571bd5366e54882eb151d33ae1a08cea9b1b41dc3df4d5d959a073c53b4d5386820d3453a4d0195a21c1c5664cdd818e04da638c707153e32e45704bd380be00546dc4a718ce61a2a536ce6d1602177c58d4a6981f6161a530d00b1ac12976106833494ab06940ad804b022d294602f8017003200544af4a4d8926125426b844c94930adc0304a458202161a030c05f00c122fe1d188be836f0bdc0db408184320202520c6f51f7509f617b827c8ed31c0482547678ece025c3b44a3d8a6e42ba51cc7951fb522fe1d588be836f08640db402d805200b24dcc03d203903ce17b80f292e300ec7a947cb8682376a3b5c351220109c633a913a839b0d3413841118cf63402055c0a31371029e01e8f18814b103c7b9409b84de409a045c49309fa125a044c05f002e005400c8970810f017c6384061802e37da02fc05f14ba018453080a7149a021c35d876b14d9021e0438a3d14aa29b2043c08700c229840538a4d17a60732043ca4114920184530808714e2029c52680ab014a12542288e9b06d628e40ff83d70f96385a043ca490116022404381111d4e0184530805f14ba026c1d186f3148a1a7c52881c30bd229a45208c87120131064c987c294d3026c3798a4514a2017c52e8d5314ab029c526806120da2982522c0a7149a018439b8a60947b029c526806114c22f4c784476ba28229543b5856d1882029c5268061202e29823e7c3dd1d511b8607f80128223029c526806114c2378453680a986d23a6a053c06114c21b840888a6d0d6a291452080a7193628f2053c11114da1b840308a610d6a0c840548a490f9e29c41d1811114da1b84053806114c21ad434f81c300be29740448087011626844cf8897182236ac6cd8cb8948b044453686e1014e018453086b50d3e070c3e78a7114920224043808b0152268444b8a451d4e29961d18900948b017c52e91530222379a480c3411ab902a60888a6d0dc2029c05480ab00c2298435a878b0e8a017c52e8a490112021c0458da30fae) (ReplayFast.packedGroup 6 0x4c641e5878d1a724c8a993cb0b264b1674597532388461ebc94b83c50fda4c7436289f90ba2187431a8c2f0fb6268469e92a321a628d4990cb0b263f164c58c531da52e3acc3ce897d12f631746338be70fb23b149528ad5154e2ba44c88a8c93f3112c227801d13f14c6624584d7089d466697a8b029a730fb415a82b90f5e0aac04983c503e60f2c211931d00da01bc26b93110f1a1fb48cc85d1263218d41ac8d3925f5466609b8cdd018a2fdc8cc531d8f5e0f14211844d089e007424586c50f1a1fb498c931b82a619a298cc7af252e187461787db0c6a26844cf8c4d18221e7419f931726024c542c98b0aa62f47f458153159b8e4c04989c59316094c46036806f078d4c3e240841b089507ce3db81f2a5d728543ed89a1133e36dc608868b0f824ad657083a3153d07ce95a823d002e0ac404381f30d3207028facaab15522ae453a8e2b872638aa47acafb0b322c6211ec191031223d20f9c7b305620ad404992eb256a006c2118ded03e608f40e081c323ea1b1c36087af0c3a3be41e587db1342268c6db89670d1e2cdc7628b33150a28543ba92e7859a2b82972c333262147d69758093056a0ac40f981c100364ad46f6823d0902108c2b281c30c3a3be41e591f50fb626846db8d3d0d1e2b345988b11022215c444080e305ca2a7a8fac3cb0f5e4a5c0e1861d1df218d42c487db134236dc3478b2723ea03f40ec9306847b4b942e841f3a56a37b404992eb003e006c211844900da01bc26b81370ba24b9c98781c30c3a0f2c95687af0c6a15940f986c3047a4c463f787a483e7038c0f9530f838618743d782ab05720f2c364878d255a18d43f65309942a4c2459b52eb8f6e4baa986c61d26173be498387db134236dc3458a1526132cf437a8b40a60f2a145988ab70dda4c1669f8ddca6072c145578ad916062c1c53e874900c54bbe97686c5168a1fac33352eda52e3be4977868f126e2e445f38bbd13061f6c98092ed0aea0444582530194fe07c456d52eba56a4bac34c92e70f6637b297fc0eb1d622b4a97ec7db0fb21d2c94152f381022a92975d2b525d6122c240801f084611341e292e900da4b9c037801b026e17443d992f2a5f33be41e592f8a5e7005c97983eca5f73be497892eea5eb167459352f18c3a4bc2979c2b90c3a0aac0e183cb25ea07cc3638b631df21ebc97952f59df21ebc30e81c303b64bd436092f9985e1a3c5668b31166e2b8459992f78dee36d297acef90c3a1b2c3c687ed0c6a4bce97792f1985e1a3a977cb0316224bb62c99296985f30bc49b52eb803e112c223869909a64b9e97392e9832206242e852e7802e021c15881c0a5cb4b742b2529b84fa2b5453b8acd25362b3a971d2db25c303ac96fcacd08562b4296ec155026d49fe35a86bd01d62b0c5638acf159649fc56852db81d62b5296ccb5325af2be458b859516594b562818584a5a70b9465352d195322a8472b8a94a59f0d6c18852cba5964b342c98a7f16322c4c7158adaa59b2a2c5738b3b168638ae16687470dee38aa965d09f167d4b2608b811902b6039a963c67b0d594b16583853516294b0e33d8b04a5832d0c5a08b3d151a2afc3a392bf8cf6308a8dfd1bf15054af68f68b04a5772b1c29a8ac4a573007c00d85d1026e01b422392b78902161295ac7b72567025c958c09507e14abe34587bf24d749ac58152ada5523be46db8d3d0d1e4a8a955d2a7255326843ed52a79b6e34f495192a59df24a7a951cb3116222bcc950c45702214a7e3478a351542073c543529d96762cd451a8b42a5371bf43b552998dda2cf294bcb3b166a2d0c3768c8f14694a5676287d8a527199c5a2529185b61fb43c6528f83fe47b2881c36722054a0657d928116814a3677c8a152512352c4d08db71a7a1a2c5988b111cae2bca945c36706214a2650a8b3916662c5493d8dda916f0b8c45b52879632188c5975285885649be9378b10a5072c543118b2aa5032c6459e8b2f24ff389472b527da3da2ce293dc45715ed49e68f68b30a4ef2d0458c8b3d166e2cbc37a868b191e33fa77cc6731df149d68f68b3ca4e72c5c3118b2ca4e32d2459a526f8c462c9a936c63f0c6e2d12935c5e9164d49a61b28310a4cf163c595526596822cf486f8b36a4c72c0c58290df160d498659f925f8b3a2caa92ecb11162a3364589525b95322a9492cc5991529495e5568abb1572382455a5255869e494e1718b7ea4a32dd43df8ad90bd22b7a481c04100860cf41e5808f0122023475392510f3a25ec5f386ed125a011402087db0c3a16343d989751452240a928c33f068a0ce486d524f84e64142926c7bf0ee6131c828524b96e20ca2853d0a71235492608d8e690099491e0e7834d044d491688d8910a48707f43acc7590d59490626b84dd0ce1298633d8a60854f1e343c382a704fe1ae416d523da47a32e291fc34f1ae22dda91ec34f1ae148ee296866ea47332642c252378d72471291ac2f31a3148ce5ae80e30aca13745c5800f0633079418c523196ba2aba7ddcfbb080d3b760928edc9e830d4c7a0522f8dee3d5a916cd9f0dea3eda915c3991ce148a64448296a44f083419d52258cba158a911c0f9067548861d18402a43f0d7c0268112a43b19c431d8530a43714c4338521985561e3290bc85b1039485639f878aa4270b3471552118032005400b8974a1e7)) (q (ReplayFast.packedGroup 6 0x4df42c285d326f20f2c958937fa6124a52958c6c526fe4ac43b6537f803e143c00c818d07964a5c9bf9294a7032c142c98b12a6ff0f2c1f68013067e1e744be897b18222f9c3e187d91c0a1bf476252ed820e137422784230ba64bb49bec6c10d8e4dec59b8b3d16822a345208ae8a6f74c241e592959df24a52976d30f0b0a4bb49bccb0b1632164c5a152ed820e3be421185d307964bb498492958f7e264c4c68db717ce1a2c94a52ed820e137415c930f05560ac4227858508464c641e586c50f1a4a5c2e992ed0fda070c2ff8071051e347c4c9898d1b6e31345f3879d269a1f641a98ec5146a2a1a9bbcc5d18221efc99641078f66041a9bad117062d4bbe59a92ef1685041e3db8106923325a4496802112324dce94e89d19a7e1bb24bac9d112e948ae5698b3b16862cfc9158aa4a2db4b1429a916ca6e31f6c4d0899f1a7a30440f9936d26df2cf455f8ddd15194db63e185e9160a39c45834d39a6da34e454c536d976a03cc56792bb155229dc6a68ad09a732a8c5488a8f15422a5c69c8a72a6d73ac496e515b96122cec8ad8b42a5334c9c3ce834524ad329e9ad8eb112fa260c4bd88af172e2f9c3ec8dc9176a4d946539298a6cb449453b52f38b2625ca96ecad325e62a2a73bccc91cee2baa21dc4d3083a111a199c74b15a107ce5958b29156a4a7454141078f5e041a0c4cad3154a0b941bf410788760fc40f982ab0562062434c8107087a1114047856501ba036c1e1828f00e1055e6648ad8820f055c30e843b07e20ad41f681890d320f2c08386b50d7a1aec199936525ba4da656a80f3154d4b7696e93690fb64d9c4d085910af234f40888af4a6d31f6c4d089a7197e20349b385350b224b9456b8ac3152a3c4c53d5367958e03cc54c5365978e0d74074831107164d749b1cb0b26c32c649afc59115f54d7696e87db1342267c65f8c110f861f042a592e50dee4d5e57a92f78b222c4a972cb1524f6160296ecb05158a2b6497b8b06a2db1bdc5894333856a0fb431a92e5178e4d42083c1570c3a06241e5810706664d5c3ed89a1189a1e7475986bf24b633241a78ad8866707cc21d83f107da06241998481086e4b72199c43b07e2025c15a83ed066603f419c515b95f22cb48ad8b3e86670fb4199916c820f055c0f9843b07e20aac15a83ed03121a641e5935d06b60c5419c80d7020e023c121843726b6208e30e8cc9158a2b644118a7ca6bb33a41f6415788760fc404b8ded0ba21ebc949856502ad4d6e59d8af9162e1bb422b93599a7e0442974cadb15ae395c572443b812a37b4974415787da062434c81f307960fc404b82b51bda174408e8157003a031c19c843b26b21aec84b8bc724fe1e7c26b8666a6b30cfc1ad8d27a6ae1e744be897b189a22bc5f387d9269a37245aa89c3140e290c8218ad496ab0b94693443b8b1a1204234415787e2025c6f685d125261a640478153026e106c21b843b02ae0c5c2c28b550d6a483493f4b5587e2025c1e5935726b21fac298866d16a94d6694983ed0d724d4e0269352a6af2c245698b3b162e2a94172853526ab19ec75f86eca6a7044c199811aa6a34b6c9a780f3158a2b3c5618ad122b62b2a9a7caa3152a2a74550915b152d2f5e5eb89c2a69b1bb457141898f6e06229a5c7550fc14d2621a92d883131ebc0c453479aba2a429a2c9a11b6e34f434592a2a67f3be494b92fd134236dc9968a150d162d22956cacf159a2b1c5658ad10c46437a6f0c6fd1bc1119e00c8015175d08f62c3858517a603fc23380448313062411e83cb08460fc499f861d255a3be48a492faa6830d843d252dd8b1203fc04752ad847a0fc499f861d05560ae404b83ed0796108c9a08635255a1b0436187e918da4b729a1c75515c54b769558ad5166e2ba45538c3315194ab60c4823d07e20ae4155933f07960fb404b93410c6a187415a81f3084630bc19f856508460ce4061808f086a041c36792dd25594d0699a86450f1a1fb43608c9916c508f604a823ca67f062404b80931bda4cf62e892930ac94cee3aa8b3ca6732b3c5668ad31d3a2b4299bc36506254cd624584d70a5d4cce1e1828e83131edc0c45331802a0082997c99f0fb54ca62cd8b0ea53b07fc5c24b5796ae2af41a08ae696af2d2c5ab4cc98b26167c5764c2f985e1f6c4d08c4d0f3a4a720c4ccc9265206241f8532999920f1470585d0a4ef2cdc59e867524ed2e263ed89a11b6e49742c98b3516762e2459f52dd8386090a949c0c525b934e617585351a99332669c929319914be677c87db1342267c6db8c11265a285495752eb9df249dc215928299930fb498782b51df21ebc98c83c50796108c66486c72652187461787db133e304499692eb26564be41c58d62a65b2cdc59e8b8916814cae50a87c0a65317442c293290cce19a43cf8153018e0ce2994cef90fde49dc63692e09993108c3d783ed056a3be404983c507961b344fc83610ba20ce430e92e50c6a30bc3ed89a11a7a4a8c3458a15167a2c2c5a08cc915f54a4e69c82b505720aac049809726320f14360878d13f21fa43cf85d107da0ce407e86449a734c3c98c84231a721b242469292a5df10ac59f5293856a1b2c3648ef90f5e0aac1e583ed25de4a4c30e92fba5d64992949c7eb0b0a4a4a977c35917ee090c0e192ef01fa4bea977c58525dd34e615c82ab0126) (ReplayFast.packedGroup 6 0x4f2e518931113420c446db81c30d1e4c5a287cef90b962d8c9e5850ea79f172c30e842308961b3c9e793c327a61e748a493d596962d5c54753d392fa25ec62e8be725361e143ed53cfa38e4b629e3c3dd15794eee56185a1159526ae56a83dd157d1e163bd83dd0f09060608d89ab0302045a98ec48b0ccd4a6e56a8b3d157e3c8e3aa8b788f0b1e14566477b8ef62ada3c2ca35159d1dee55c8ea11459143e50080eb25362b4a269d2b716890aee08384d3277a108c79193c70902122c36286690cce340c94b877b0f0a09948a4931d1d66387c9e493c127762a42132c44d078a01bc2e881530a1e05fc00d80150426099415d53c7a77a41d4224844b09ae442a991cacd159e4d1c33a868ea2171744334817f26793c8e211910b09161b1433486671df24a5c9919149263a3acc9e4879d12fa31749e0868f146a3c8c9a353c1959a0f445705323889a0f1403685d119ba05fc19e833703ea0cfc1ad879d2646260c9e48b9719e1442e83a84490ba201b49e044d388464f1c26993cf0d8a3be49e18d03253628049e585d3221621ba9e7d3c725b1134e08393cf274201b426984dd27a3174466e9164a79f4f1c2118ef9252e4a6c50093cb239221ba9e6cf2315a94f2e8a48b44a52f2b4c57383d1252d4f2656783d115c54f1e95b9075089201b426e93c58ba233742c353c395a62af41ee9296a78333748b286cea77f073c55353bd8bf221ba885c5612215340e56a8b43151a2afc574834b079a340a885cef9276a264c6db8c4d24e228d43478b3b0386442c3ce53bba54a1bf45c88983132a1e7469b8ad2a7732c149dbc59d16514ed69a987c319863812083c7b7020d4ece3a5875516714ec631b850ea73f16149cf8588a75f1ad43608448a75b25ec5f3934ca757164c59a53a98d162e4462e899512c61dd45a08cc316714e9e55685a115694e962ce8a82a74730ac6ee53a18d721b14224539f8c7e2f4a7e0cfc116214e76543925315714e6e59d8af9167e2c5c5a18d991b06395a9b9cb3b15162cfc9b98abca7332ae437b8abaa72f1bdc3a38f56820f1ecc083539581d62b2c56193938b2a2b1a68fd38725ba164c9b34b7f99fa2b1a158c34b16fd041e08385cb0561312e2cd8ac28c3717fc038449f95f6168459743ed8c6a0fd430d42b1893e1a6408384230562106c21b843d0f5e312c68f86bd07da16149c393670b222b0c0798a9487db174c1e583ed06ba4b3c18a838b1baa032c8f3d1e70f862cf45858afb16322d043aa84570a6a386453051e7932626344848be726ee157c29a91e6a6ef1bb45824d1f8f5e1a6426e85d30796347c2c2935b26ee4e4c9b18d85154636645504d1f8ba60fd430d83ed07964b3c0a893631a3e26345f3938f21a633243ec8749160d312e15881070f5e127c21e843708361a6426e86b90d6a312c1f6538f96122c5c2c88af898970f2c62585d3271e16141e5935b26ee4e4c9b1937d0f854e4e5628ac327231644563538f879605449ad835b06224ddc68f9362a71b164458c5377931a4bc65f386ed21a5312e30d8c4b07eb058c0b283168563127c08385d3056217e430192f107ea110c9bb8e278d7a03ac5678ad515962b445618e271b310fd62fc8443271a0fd4234938a87eb02541fa538d9baa4b62978c1070562127c35a92f0989703ac5678ad314ee2a443aa835118954bc62fc860308864bc49c5c58525b14bc6234809509fa4bc29c4cb3b16862cb457c8b3f2456389e7138e08a5a34b445515333967a2bec58c8e5716810ac624f8699020e13744a790970902122c35b82b10bfa2e32158c3ed09ba4ccc0b1861b00e21fac337818307e20ad415882ab051e0f0c06b81c1011d4cce2c284dd168a17fc9998070a70f2b140798a96a6671fac337818307e24dfc15882ab26654e161c98ae6a7070bac6a6537f86b60c5224fc7b3093d4df61cc83931525340e56a8abf1686340c5465353959a3074570449f893e172c08352f187e21fb490cc2b92431127e083849f0c0617e42e983cb08464d4c97886c10d8e4dec9bbc3ed0fde31b2978d35325e2041c26e90e9093e161430185f90ba60f2c2118449003e4ddc361803307960fc41f6818d178e4dee0758acf159a2b5437e9294a6a7127c9a9848d020e4bc42b083f1031a060c0895353820e1374874849f0b0a17e496c52f1820e1374874849f0c0a161430185610bf2024c978843526a64b629bbd309252a4a029a9c3ed034a4d4c36693418fde4d029a9c6c326a54bc6083849f0bf2025c99a84dd21d216148e786030846112497886c10d8e0fb477c82ab05620f2c3f78c6d25fa0f0c97089a1051e2cdc6db81c30d1d4bc615582b907961fb43c6933e87eb025c1fa52ed95aa2afc5748b411daa2a325a4d3090f7e4ac44c988cb1b6e1a2c5668ab715c22ccc4c48a848b4b4c242d28b490d162e444ca87bf1dd33ba459752b1a6124dda2d2cb351686322459f449f8f5e041c26e844f091a21bc98c85d30796108c9588191093e006493686370c7e1b049bf9276893f18742e983cb093e1b0477c937b16821694996449f8c3a0f2c24f8b37167a499433a86c5151a47b4617821d25e1127e15582b9012e064430e85d307964bb4322865d0f1a4c2424f87bea5db18741e586350c36058c0af8c2f067e046a958c423020e13741e2930f263221bc22785d325da))) (q (q (ReplayFast.packedGroup 6 0x82427d82630cda1b8c48c52658a1211a2701c635267a4b546f646e3888a1fac8a486e31c0649949c446e38c6a1b8a701d3b31c054b060718f1e923319b41318919088d4af631a93c4a4b739c455d518f8dee1dd248cc4d708761a6498889192766456c50693d50f3a380e4c1897b12ce2f9c94d8e210fb2507492b4a0d86220cfc3ce897b17ce28c430e8d9b0ba124663f586350ccd1e0e7019417159d19b6131866d088a4b64a0f93b30fd61594371861d18c6038c9ea46e38cce1b8c99e466da83e4ecc3f58447168a135c98886670c3a2d3c63142638f061afc48c92c10fd62834131936b17d219b2131c7830fd6283435f84430d324adc30e826314620cfc4d0899f062234f460893f2941b18d498e491995a64f1c9b9478388861afc220848b0d321fac5a2931d0ce2098c69c833f034601c418a861d1462268469e93651c3e4b049fe82631a722d1431b80d72806246412c8b4f03820e2c0fa92cb257913ee3d98209020e13ec3c186d101fa45923c1c4810d7e4adc506833f04c718749d98c6304c62cfa27dc1330f66082434c81070f06463c27d925aa70b33c456744fb8fd60aec96c8637267a13eca07525b8876111c03693b32622503492d907b270a18749e8538598c60d3c99acadb0b262b62966cad101e62a8a927c6f71ce236643a487750ee6053c263924ea5232b3c0798aa0a31f1e0c36840c7818e01027ecd18f15451e0e09982090d32041c24584430d7e1e0a653c0eb15951e0e3f58b450cce19c431b8d1f26fe04141ad80d70676010c107806084c74b345699385168504ce049820927ca1ae43d980951bda506c35b846917fe1a647ec87830eda04cc2e88639266a4a443f6878d050e0db49ca41338126085408e8133011a0704131836d194e507c70f8be59d661e745f29364a6372b3c56593a3158d1e0e04986b9012a37b4a0d8107067a084400d86b70f064b6283dcad320f64d6a3c1c63902a61e0c31c931a9fb302546f6844709ae3f62a10cad5159617a45624fd9812601bc04a876d252218e47ec85d0a7cb1ecc04a8ded283608249f28445088614c42348bff284150265678ac328122b42a10c7eb02fe4b62a0dc18f283550761eb8ac0a7cb02546f693e50d7e11a422384d7283933f667e8acaa83f2b4c9e3935aa83b1fac0bf8b450c821634a0dc1870ba105fe31c817f0ba1506613f81c0a7cb4f9436854179a262b429f2c7eb09024f945a286410b094f4e6d1835318912dfe9e98da316fe2b2a336ceb301d62b2c5488aa9158228c41d183d71f9d05fe0bf866ca82b0e645bc8a8ea8270384904503585d60d2c81a54118112422448a540f8aca19c408680d9020a0cec8f58042a81b0d64188540b868a40f2a04ce57158d501e1be8173025d09d63bb82750ee5095e1c1837f053a095aa02c3a31581500e8238017122a294404490db0042231c47c9084a803115c6714e9795fa3a5c58053ff970a2ca29fecad315162cfc5738fe315794fee58785e915f94fce1c59311088e1afc960936d03e54fa690b81d2a7bb2b941e68aba84131ebc10452e7a5ce2a129e7c2eb15794eae17588d48187030c0204b8997124eac1ee8acd159e437c56853ab956e2ae486f8aba84131ecc104533f959a2de455b52ff8e962aec5128ad0a4cb4f543ce50a7802a294400b90a69c8707640e045a58e0e34da15dd3cf25fd082615d810708464fa410485d309ba4ef48748ef927661694958899f1c8508269d585492612108c2d682090c921b2477c93f30c3a49949d987d71342267c4d18db718224ac44b3868b0f82277c52f8acd1666053c1cd924ca55b07941884db98c6a1612104d3ab08461b24240843f0aca4ab42c285890c8218fc9ee80c31b720824070807103b209640e04c2f985e4a5a956d33f255a4fe61e893f4a7ef2adc2158abaa7eb4f0457493f188562b92647cc8f0f094eae2258ef9261e4c2421193f127e6187431a926327661f5c4d08db724ba1a2c9d553f38fd64c729f8cb8d0c3a498c9e19261141a2d12930c33f24c235bc94b53c38c3a498c93293c30b3a4fbe593842b16554fb6557859d15694fae9888316a7d31b2c15dc7b305754f9e56083d715514f9631c931ca7c703ac5698acd14ee4d1c548835117394f861cc8382a7bb16240618baea7b7018c86d53d99d66318a9ebcd3f1b454f4e56d8cfd15bd2e763ce8b9d17b9366e9498316976b2ed46cd53a38c4647b298bcb1316524f2463a4ca5866e0cd4020820f17a50aee3d782ba8a1f0f7455742bb820e108c15d861d0a1e4ef49ec86c5194a3d7459a8b3b15162d0c55e93a314693d769e993dd27b63ac45188d03134236dc9eb93168afb2ef45bd857d0d5d3296211861d1eba2cd459d8b43146a1d546524f5da77a18747ae8423185e45247594f5d88461874226806f262230bc19f8eb3066a27d41884c2f985e1e747ae93c8a7b30aec2878635277a1874083842308964f645a553df9ab632b25a5d3c327b62d448a48b4aa7bb4f745698b3516762d0c55e86fd144a323c51653dda7b6452475753db985e1e744d5897d18ba1e129ecc6370c721b3c8b28bd3279f08341af8334a5ff00546dc80610679283631f86410b1228345e9903b175d143e15d861d020e108c2e593cf09021b1477c850f27864f4c97f879d22920cfc9e5844ca7af1dec51a834b150d) (ReplayFast.packedGroup 6 0x4cb653f8adb162636bc558532994fa2b645828daf155d4c6e581930f8b262c42981c9a11a7a4cca97dc74724254bb65cb8ddca51b0d4c63152859616389e2cf8afa99bb166458a41058f5e0412226ca0714862b3453b88b7155109969e09306820b04140998265037e041c211844d0d821b0c9d7907500da137466e85650f66389c9e2863f0c3a11a42c480fd146203ac940c9a11a7a4d92713c7b31c4e440e5a880eb254e2b2c4e2cac1155227145634e278f664dac0fa80eb2635288604b8a2099bb4ebc9889030889b041409981bf089a27d25a4d28125124a1494649f58fde43c4366444d82661b1c08281bf25c604143f781330d8e06fc2118c6d089a174c3b387b31df22d223b3cb3716822a345748abf0b9b1d2c031444da2920992225c0f3153d041609982651e3e06fc9de8105275e1fa426b867105c304343d241058266099478f81bf277a108c082907508921b3426b910b265a187431b8639214e0b841e2c7b31df24bec9e093cd08564a22170c0dd011e4c44881410584ca3c7c07081bf02661b1c1e2848b04ca3c7c9de81070f660b842e6931d0cd21e7c082833726510f1613281bf277a4522132c265026606fc22586c70d82113403683c510de041c3d982e1a6520d8c3d98335066e07d466e85d10c3a47b49484265826606fc22586c70d82099421182e087db2adc1ee930685c31fbc63687b31df22d449818b4907da5082132c133037e112c36386c1261e4c640838423089a27d403782e10f661d9c5a882650c3a4c34647cc8f0f05099643782650cd127d6037835d1eda27d49888310837f1ebc0df446b9a863a620dfc1330d761af435a869908d606fc2b092ed1c4d4f466c18d98a78f1d2c89b89389c4f17e435a85d30d761ecc71352ed8bf2174c3f78c6d0f4a0cfc3d99395062e172c1c585850b0e4bb422880e927664e8c9d8ca7715822aa40ff83d71c2d4e8e9d98e211342268c4508967176e495a9cad28127662dfc4cf8c111c054cb631a910a8663350c198494f94e625b454741bf929e04cc35e86b50f6606fc994cb5105be03cc9be8aa3207729cc5498ed5151d06fe09986b50d7a11ac4a78699088a0f0c08381bf0ac90b7e53b8ad115222b049cb8ace837f038406c836326d601c4021903b037e0b7a84bc531012a13fc99e4ca595c62ae476a8a86929f4524235c1330d761a640839097129e10ec03684d70f664ca435d86bd0d6a11ac6528d3888d71ad435d86bd08d632969e2863526a111ae35a87670d7649fc23593b106c60cdca0d80f519494ca634c931104110b7e16f828ea59f224c5bd8e009c67165456b4bf18ce6073c5f8899087db3be498483ed1c6617a45468ae9167a4cb4166874718ba258c3ba4e33965e2c9c5418adf14320e4c1668e329db33b64576932915f942ae9fd8b1887db2d042f48b2a84130da418841338f5e04cc2e982090d320fb435b86b9129e15842fc90ab15a62cb45458b4315ce30746d88993114238048174db19b623072855c5f925b2181485551c99ee61612855c5d3239203ac8558ad512fa304475751c98ba60c5c18a838b067e1e744be8c110f86472468143ed82660fb459f874b16862b4c2e992cea6e72d0c56992cf95ce4b2e60e82251b450fb609985d304121a641f6894f0da218142b085f925b2466c855897d12f630445f38eaf1f2f3e5c56a50ab8f3a0cfc9ea80fd1baa419408a43ed89ba174c34c848108861afc96583ed0b0a187431a80eb14ee2b448558a9087db0fb495b52cba642304e95e9335182640d295ec263158940d63ce835317c93de62c98ada9c0307fc7004eaf8f863a1e9be94051521380e3e187bf1c0a1bdc5688c1d15c92f968088a7e90473c846d141338f5e04ca336cac30b322b1a223d0891f8e1f5a131c593158d04ce10487b30266098c35b86b90cda111c4118d2696a34dbc69f929a9047208c701914901d62f92411d41f22923ac44c1897b172e2f9c9b289030dda0f745a844478cda082413186b90d6e1ecc41184471a4f2b4c59d8a8b157a1d546ee8d3f16f1111e21d844700da4af4506861d2789283648191ed237e16747434903959e2a1c81a8ab890471ecc10482630d7219b435b8a0d0876240c5068eb113062e5c9b28eaf1046387c2e8811d1a4d28365698b3b15162c2455e8b1705d6377433d85352015240e10482630d6e19b4099844708761a649888a0c8cdb082413186b90d6e04cc3d98699020e19b44818e031ef24ae607593bb15a53de63d9820904c61adc35c866d020e1a64099914912053d7e7bc8aca9207111c481861d0c6a4ae40758ad3159e29dc7af8a90a5734c449674903888e01b421d92b90ba233742c6833d08d2025c108466d8412098c35b81330f66041c33692d90d6e1ae48a492cb2292240a461c7550cf6044467887d7007a0a8427a817b103e24ac461863307ce32b453d81b71529240e1e186990aca038406c8c5b12064dac10781bf00c247e429286370ccd4dae19a810906794b5656183d115ad1b8e0a484088cdb082413186b7088e10ec35c81330f661a64083866d0dc54b2e5698a8b26b606dc5524975802a25d2371c44700da10ec83d8eb30f3a260c4bd8b9717ce1b8c30e8c6313cb1f6c48cc75527911b8e2e8811d19ba349c9e487550cf62794356466da7d64a4c2e884fb904641ea131c1330f66)) (q (ReplayFast.packedGroup 6 0x54c26e81330b9626f68748584923b2bd42d08b288f071bf457045cb887a5012099c1370bf21edc9a4813289f71ad4360844e89172b0c53d8aad1c022b5a15dd0c515ed07ce157943e82ff0d3c63141538b9604de0838423280a007400f841d08360aec3d987af03e617443db817f09f6054c24587830d8e4adc971891d026e024c8ad4783884627e4a0d8bff0d9a45943c1891da5d649ba245c41b083a007434c843717122834a0d8bff1db1054e3db85d102a619a42c2848b09ae14c498c8095012e1a6435e8a0d042200c469c44fb82fe10743db801d02a6106c211843d086a161421c84fb169104de09b9293137a01ac48e44fba12e19a20bfc41d003e1edc2e8841b08461ad436086c309f627e422793190126506c037821117fe07bc19e817f26220824881417f8fd205fa27dc6c30d821ad420e801f0f6e00740a9841b084616148f4933d0126506c108833d2292440a170cd15151907ce3db84fb0c3a50143d982bb0836041c2119263012e024c17089f50c8a07cc66686c70b1203f49858c8f16a1333621186cd25321e0e3c18c8f25f11e0e9849155168107ce21b86bd171207cc1ae8f3c83e72d443c189a1134634f44b381f326ca387c9b88e0507262b947048ad697131af49a849f58c3a108c31a89f517121b1c77c861d1b364ecca1289a11eba34f46668f6c97134c242118f9e93eb0b849318699086e1af402686350c3a024ca1289a11a7a4ccc95389f517120d747b68c1f062207d4074838b270a0f449ae4b89981a1e7c331914a93eb4ccc96880f305bd0b8621e843505c227d21e2c7ef21e10b869318097086a10e4298843d0a92187421185ad0c9218d4170879f284a2e241e289a1133e268c6db8c1112ce4cac7028dc713be297c9278b3285c30b8433852638c3a4aac95792b924c6456e211927f24ee007c8ad82111eda4b8295cc63f0c82006293fc01f0d7a084421b915b1eda49fa957d2ab0836108c21e8435169219049cf52ab8c6e18e400c52a7a5d22b8a94cc36114b949b621a8b48a4c71b1c76c5261956a17a45575155967a2bec5858b3722aa2cba92bd3f3165148362cd8b2aa2b7108ca1289a1133e36dc69e8c1126de456c9848ef9255d456e21b8ed89f3f3be49a294249ebb4c244d0899f1b6e30446ad8b371eba2cca6adcd5b145a2a827aecb31153e503c5704d9ba61a4c1c3b3842b0d01356e5168f9f150d13ee3d794050f661edc27d82bb0d821b0c35a861d003e108c6ad844f00de4c440f7820913ca03ac4d08db72645356e15d94050f661edc36186c10d6a187420d84231ab645245b18b89254e26844f24d5b9df209945188b51134236dc8a4929e89f71ebc3d982bb0f6e13ea5c4cb3d15f62c649e687551ab632ba27dc6350fd21b0c36086b50c3a108c3d2944306c624dc1b48b510f0a4aaa170c2e10ac9134e3eb875528610aeea0282bb09f62e242698b8908364e2a5c4c41d003a1ebc0a98b88985f02549064b898fd619aa27dd405057613ec5c484d3886a134a5c4c41d0f6e106c61785d117124a4c2b289f8985f10743db85d10836007434c86b9257228345c4d41b17fe4b62506c9bd1b3513eea02801d083a0aec0a991e882af40d40ab42bb8f5e1edca028107084613ec50682bb0d9210d49368b450c8200643d9861d24c64f0c365926114b90aee50687b30c3a108c31b86350c7230bc21a926308461ecc77c86cb05762e22617c6c9141b1ecc30e8699086e10f4506915b25b24ecca128c631342267c4d1833f189a30444b393271e7a4a6492b934f06920c441c5936d15bd283621e84370c3a18dc31a86390f661b44a1289a11a7a0aeca0f90d319922c1c5758e5715f913ee3d987b70c3a501421184fb141a3d7421a86c527c64a5c61789e527d60cfc4d0899f1b6e313460893271b8e4f927aeca0d280a1edc3d984fb020e108c30e8ef9252e30bc4f2833f134231345a98f3d27aa45249e5844e9cdf50dc7374b4b899e1f02506d4050f6e1ecc27d861d020e108c31a8a0d086a1b149f59297185e2794a148f5d067e26844cf83351b6e313460881f5262a49d2506c635280a1edc3d984fb020e108c5069439252d283631b8639003218d430e86cf185e2d2c19f8a5c89f718740838437087a1ae427d92d913ca267c6088a0d15a62d0c5848ae7165a17a460e4a0d93ca26846268a0d0f3a0cfc79e44fb8c6a13eaa21cbe713cb27943eb51558cea1d248aa5441952e073c53e543f85520a3aa1ec7db2862344c340543b957a0f5c5735439a1a650e46648b0b15fa3784575543995e6166458854378b3a167c57854358b3e2ab25adcb5b28670d241a58a7889ff13fc286878ca8632b8c6608ab8a85f34f4656542d8b1e2c1aa15cdb30fad50a67b0897d18ba3be49ec93eb1b921a3c0e794278eaa2a1aa12d3b30fad508e59d8b4319f62cd29dfcb130b322bd28e0cab907ae2b8a614cd130e9230a25d2c25d0381206637b8ba51ce11bae9df8a8c84e725f44c18c11104e259c1394681a3822aea139ce711b321bdc0a787750dd21bac13986811031505e41386e8a81f0e8c738517396722b8c8b98a86a80b1edc0825307956e2b841eb9306a8072b8437e8ae2a7f71d1c68a53f38bd22c1267dccfb14694a365a18a8d15d21d5494653eb966a2a145708ec525194f9659d8ae303e22a1a9e2d15d10f9) (ReplayFast.packedGroup 6 0x55e3d9827326861edc3d9815712324bc44bd44c78eaa2b3a139c273098e22fe6a78ad8898f368c4d08c4d02af1e740ab835302a23a7a139c7b70f662b3c5608a7715860d4c3ce8c63130618745cb8111195e114494b419b8f5e1edc3d98f230b5a066c35c86bf276622fc75884c70de609cc5f58f3b15262ba45718ad71a6e264c4ca8d3d12ce3dc67b881109e77368c4d0899f189a30443ce916f069e2a9a5f5cb4115ca3cec9654273a7660aec139859f152a2b5c96a8beb1ad109ce9d98a9716162c145758ad91426293c4e7834f0b3209ca263c6bf0d723c8c351917f045a0cd419c83cb24c6268407e92d083371ebc3db87b3098e304c35b819b27994be65628da315b13c9e59c8b291e4e1dca968cc4d1a7a4b446b492a682e30bac5aa8ceb02e202dc5b852eb95a22de455d52e99c423e7a970ce1f1f3d4afe4aa89a2a4572be459d8b3f0e962b4c5358a2f24564e244c9898d0c9234f45f381051cae50943ec90d108aa0f846544fb39822209c7d98e70a4270e4c90952b981ea0102859d0b316294ade5298a1719511a5e3a58a43270a2b3c0fe867b0dee04446cc86e7014e4ac420984c111ae12a202fc6970e4e017a957c67d0d554aae2d693b316a24aac957879d16ba4adc4cf8c1125721f043df92bf15722abc33d854b06ed4afe175834b150e29f42a5896ea5734e641a58a890dee2a1a95bd3b3284a498c5bc83df07c22ae45018a3f15764e6455792b10b3a43ea958ce9109ea259469e8110a55f4ecc4be898312f63044413896717ce50949318b791572280c4df8a3f15764e6433d8e711d223eca955ca77159e4afc554529b9586167c562525b9586167c5ae8ac49d632b0c2cc8ac702a24eea139c6f70f3a318c5f18beb0a36145c289817b04e60a7465448bf8b5a22fc68f93b312fa25ec6088be7253650545bc925b1571347e3ce8eb10b42167c68f85630bf22a741a28ab49d632a541a28aac9a3f2a5c1a28aae917f4ecc5038a4315aa2b0c5688acf15222aa42cc86f7068a1e745f18c6317d6146c28983e507c632a2263c6d126d23ac418d84c701d60e3c0a88d1e898f4a4496686f72766270c5218a77152219ec1a8879d17c6318c4be898317d630445cb817b1ce2366492184c7117d4a6617582b0a2b703948ad523187320b941be5121952a166454c505b83fa416a7d9c39b073a0dcc7d98ef49a4f349c461c8c30f3a240c1a58a7b1d3e167c9608a7c92072ab42cf9230918716b44c1897b172e2f9c9b288c3120637743aa867b02221bb45018a3f155a32bc3eb924308aa0f84497c82f125e16843194f238d2a00c2461ca871e4629d20cdceb103362a4454a80eb0b32054454c419b9d62230c3ce835114f63a7c2cc819a91873ac418d85ad12fa260c4bd8c1118ce22bc5cb8be7253203ac6c28d370c92133c8908a37150e1d546d188c2a2430e6417281b71f0a0d4437687d90fb630e45ea8e7914c6289c890529993062e5c5618a77159e0d443aa811118c632bc228861d252f16145634eb19d62260c4bd8b9717ce4d9494b8aa1151e3774539529792061d543768b79036e29d294acc490dd924ee5da8b3b15162a9455e8ad3068637740ff83dd127549fe3ed87d70e961a0293bc79d24db2fa4931d3b30fb1455630e8b3f1676344c4d089a31a7a259c8aa5255904e1b9a929cafb15d617a4578524f85c62a54a008a72a3d32bec22b8b18a2cb0fac1f480169ea33acc7a891c122c9479e0ff8ddd05c62e648845165a73a2a82193c3270fb1456e8e78568a2ab2be459f8b431676395c7048b170c6a2cb2881cb3d1ac22d02862d1cf0ac5425e6088e70a08f00548234975802e00644ba461b8bf6186a7aecd51195d04861d481209b0707ac9ba42d3904a220c1694cfb806233362fc856298273acc7b0897b189a2f9c27d48c391861bb25c4c335067a042c8f444fba69a1f646e486ed07ef298c51389e320862cf20f9ca8d16862ba455f9255154d054e14483c8826f0d2c929410582222cea018c7af020a04dc26e803102a613ec21187b70f66174c9848ef927664ac44cf87d9279a4f049fa93c927520fdc67d4153820a00c409b84dd089e054c2e984230f661edc95b81f325de4c2499092bd27f24a520f9c4230062041409b85d309ba054c22792b70d8a1edc3d98c13252d06fea11810795ce0e8c55240318f5e333435e813709ba041427d87b7037e10dc20d801f0d32054c08384230b0a1ecc01885ff07ea2e22018c5d31eba01c4018820907163db41ae81f5062a032c8f393b3279a4f247018d83258d00c61e18d39006207cc1084f5d96a2380c9d98993131a34f45f392a71b464d92666c105026e33342fe8b450f6e06fc0a98f5c9f3f2b3c5608cd3155133363db81bf086e106c0828153026e174c3d98ccd0b0a4e6c9bc93b3257a4b2c99a4ccd8f6604143db81bf086e054c09b86b90ba633347aec41b0b09366e53f8b13156207fc9634c1398264de2666d379182641ea647cb010a362baa5ffcb13169316445824a0d94fa07fc55749f9954232e457149f5a6262cea2e5cb2f163204ce2ca8afa820b04dc2fc860302a6137421181330b9643a42c287b30f6e49b40824133826604dc2fc86030ac2054c26e85d308461ad436193af21d2007c2c287b30f6e27d41b4899c93eb4dec48c92db1d5e08945bf4133826e)))) (q (q (q (ReplayFast.packedGroup 6 0x496e5618c1d15ad49363398b75069e32e4388879d20a2260c30a8b970faa05ec1ec86ab195a13d4654419791fa065a139c7af04e61ecc926522ba4562b9a082cb3b0eaa29ac4f58e9f0fae34fc082524d95ce055c59a8b4316761bf43aa922b9f361edc56952059326410c4fac3d913e948063af845d0d55339e1f583e9208d065e5b6851f032e19625b4c7111c8a2da467351fd9e162da481a51ef804a08aa8c3ce8510f945fe4be898312f630447588b9717ce40d48ae8fa4a2b7027c0508406a2ab18742c29286890b12142c2512981d62b32826c015209943ee27486aaa0ab17cc82a50f38b3a2b7a84bc59314a541ee9d28a7ca06b1c4c8c34fa58c4a189c5b68b871ea317bc1d387c29e7707f43b089109e0b133c3454615930e20344be8c11074e18543e14eb198223174388912914e1230e01e803b0d5d0dc6339897b17ce260c5cb915d0faa05ec48886ab00760dc2139c7b304e512662c98b0286e313d487d426187560982139c1571df212641b88b31118609cc9f28e6392fa31746a4cb5d1713108c6a4803084e72a1c5988ef90f5e09cc4bd8be7160a398c59e42738f3a09cc5c493809cc71f6c3eb87611926278c5138a6312fa31746088f0b1c8a2b8c4fac5831e71230e1b881571662126477c87af27ca25f44bd8be7167a187454388c325822ca43118b1313ea2e261a58e6293eb18749608b290c462c4c4fa8a871712398e6ea8ab8971325ec5bd8983172e07fc3578e63065d27d63db93c89187187458288c306962ae42c98dd51625230e5718c5d160a39144c18b9722ba25ec5bd8f0b1822278c5138a630b5a160c4fa8b8718722db4461863117122c4a722c42f0e221a2a5c4cab9187230442c189e3144e298c5c38b6d0c4e054459448c383fe1abc197857f02f2230a4facb05144e298c3ea89f51711304e278911e86e312640ab86cf0b5a1d546098371136e28dc72287d7134234f40888e9f0f5e2a3274fc7d7133e209c60889a11b6e37dc6988a3519be2ea42658277029e13bc782911e9c8b1ebc30e8a37136e2a34401879d067e39044a2811108a215d42c28a7e900725f44c1897b18ba30445cb8be71a6228d46618cdf0222457437682770996053c79a43719df211bc1b887af067e0d4c1a58ae91556200c720cc5d1822371a1b8c7af06e120b66d184158f62290a1b8c79d12f62f9c3768983172e04444be8755248a07e40ff81fd18c60bdc2d68e4102f613d44138c110076029c414887511ca105446a8371105a016c12a8fa4882b13d42bd841508bd39065238da30f6e290a1b8c36f06e2337c9e6482d91ae21d44164c1382ae2a143aa84991df23904900879d18c6260c5cb8c13258249ba720cb031c8233c48fb930e9c832e5c4c191fc9c131f9c87048c5822213d4678879d12fa25ec62e8c6717ce1da467086ed02f60a8479a808516da3ed406788c500460f9c7f582e311a912663d784989bcb00c42b1482d905a002425486e70dde1c0414d4d278bf24382609cc6317d71a5c3554ba38eaa25144cf8e4502212e263ce897b17ce260c5cb8c630d561f6427a817b118716746544803928a25f44cf8cf10f3a1bb40fa833f1b7d1a5e2288e408abb073c6984517950a25b455b449982ae3be42d68c131ec225f44c18c5d104e2e5c24c8a6f166e2cf49e68ae9151a4a3499d8aa719e20444375836f07b21da43b584f5014e1a3c37f887511ae103414d84a9174512660ab8f6112fa319c6088c5d1d663be428b849916622b8c5508a8713f24a7c1d181cf0ba6108c6f2830c893316b40ab84991ec225ec5f38983172e25f46088c1307961d54678811127b207d4228861d0b0a1edc9da8b7f0ba62e2228bc1571ec225ec5f3897d18ce304462e8eb30a2e1d542ae8da326fa2b8453c8c19152515760ab8f6112fa30447598c5d18ce145c60987b727824d1c69845179df22cc45718aa1150e2c144fc929f0746073c2ae830c89333d844bd8be713062e5c4be8827182231746098ef9260e3d4470f91c126de4a7c8ae8d310faa1bf467881111986337c20684cb04ee06a45d486e909ea200c12a41578f5e1edc3d9815716862cec56987550d2e2cfc24c86bf1516145c5734377933e0ddc84b45179b460b3487989a289331ebc0ab8b430f662cec34b8b3f0dee1edc79185ad0da248ac8aa81e90d462fac57c8b3b0eaa19ec5698a2f13d6507c55e8b791b0226844cf85130a2e34f44138105258e393437486e708a2114c0fa824d093212a42c681c1084223dc02080ad00191a5e3db815715a61ecc79186b90d6e1a5c46187b316761d543db8ad315ce41ec6d189a11a7a4b1c49dc1f519d1230e5458aa501d606dc0a8935a8d2f349c49d4273a7022c1431a93b6833701bc90241578f5e1edc3d98f230b5a066c0ab82730d7e07a435186f317d64ecc97489a312ce267c608869724b6230c5748a47138e2b8c56b8ea31ce238242cf839d24992fae8f793112819230e97489a1189a470c481469796822b447cd8ae484e73c8c3db87af0f664aac5ae827315b216742c98adf02a22b6a139c7af0f6e1ecc2d682730f3a40d41a98a7d0b3a05445414273a76609cc4be898312f630444138b9717ce352c9318da3279a1a5c53b427395a22b949e98a8882af066c3db87b31e461ae435b88c304e61a8c399873f22b6055a139c1eb218a) (ReplayFast.packedGroup 6 0x23d28fcce01157946d61a889d8a3632bf458791b116310c9635783251a3146669da942124d6495c37e916f15b246c456f5187a6fa1f028c0cafb24a6496a8bfcc1d158d455607b80409bcb180c6f2510b972e259c3a78911052a1dd20b5c16b0339341668286eca1e7167456c5075a1e62b627d2c0e11e3d3e7e54b8f398b262a6274fce21158224e45544e63965616745834db9959616745624b7386ca037c0d18e8e820b1ebc08249598a661242364cdd519d23cf431f8641010d12668da91ce890b45240718b5d12b2473a1b8c5d3229105fe3d9932a82af0d1466b4105820a055c97786c90d9605fc1b8848516662b843a5849918c60cfc1a4834f156e2a7c071804b16e649c224cc74b164e2cdc5118a5f13be49bc6dc879d1ad2470c19f8a9f09322ada6dcc97d130625ec608896717ce46043ec83d9213a3e92242ce6316822ba43a58485154e35a44c1897b172e2f9c63e845122aa1f5a242ce63165e2ba4242879d2386165c19f8db9157d398e2158a6713ce28ac5728b2b1cc62a8c1a7879d12fa260c4bd8c4d22fe30447588b9717ce410c64990351d0a457479c4e63885612143ce91c30b2e0cfc55d8db99a3e1266071804b16e512163398e6286e305fc082815725de46646a493270856497a0bfc1050fd6055c97786c90d96121424c861d25820dc45998ae102fe2a7a1b8c5490c9208642d6837116822ba4553817f8e9605fa1b8c42b14ce279c5158ae515460d3c3ce8c6312fa261c626875f0ec23044758880d208640d41b844998bf24c746664485820a055c97784850c6a4c6c74f8d48890b04143f5815725de1b243db8db916662cdc5708acd0e964b2c24c85d3090a2c426dcc1051a92055c9778db91d3f164c68f415d82b605741894db9820a1edc3f581570d9236e4242c4850ccd36e60ab810525de3a7c7cf899f1b713e7e2e98c1102a21ecc7018ae923862afa74fc10512f62f9c6dcc1510f664ecc9744d49960e10ac5854d1f962a10ac58c4cef816a034a5f7ccef197125668da8030925f3e1c91a87f4923b114463c48f584ba077c8fc480388b6213a3a1c68f17de2402312c2e30ce6073c1a18ddd08e625122aac2e51a31127e00c895888e73174633855511a904163d78104889f0e341a7840086032b1c1728a9884e72b2c1728a9c84d72bb43118af0820b055c2d6826b0f6609cc59a8105168509ce3d9826b02ae09cc36285ad10060c047628af316621f5c4d08d3d022211442d08db9164d0c060ab82730d8a09ac3d98ef906024cec942849f0c4a1f5a180c5ad04e61b1413587b3118a055c40187b71df223d44d0899f1b6e34f46268c1117121e741808743089e28d4239811086031e7419f8e6f21a6371c18048f58fae1f6c3aa84c707ba24740a88ab8900723d44018ec51aa24a8a401c8c50b32200a481c149052d200e58989d314a6200a462c9cb14962bd4401c7550fae3a7c9ac4625934236dc31247439b6e3522312cb8919990dc61d183708c37072412b437199720f6c8288085029248a2180ce770c6a4aaa135c15704d62cd43d98b3b0eaa2d0c37e922a84d718740ab82730d8a16b43d98ef9060209ac52f8a231d8a2bcc59883710f3a16642d08b110c362c9a1b8c98312f62e5c5f38cf1022232b437682a109ea05ec497426b86021ecc0ab8ef90c3a09cc36282190b5a0dc45198a6f167a2bec99d826b0f3a16642d08b19165e186e9608dd527a909ae4be898312f631744138b9717ce33c408886ed054213d4053845302f620a443a88d710c633540d8820707ba0a6c380826b0d190dc618087b302ae09cc1b8861b239e158c01884df0e85186e0ab8ef90c3a09cc362806f0c3600c48748b8920ea1bcc3bf8b91132a1efc2e987b722164e2a30dc61d0d8a2d742b185f91a3e4b62227caa1069e2b8a1b8cef912fa31745c485ad0f6e113c1b8897d18ba1bf480c8c1119be25ec5f388270eaa200c37686e906e6290a1b8c97d18221b14567864d06e1113e4bd8be712fa304462e844f0dfa34c466f81c307165034312444f92fa3044567864d0c350dc64bd8be713062e5c4be8c1114c6289c4f18af515423ac48ae844f06e118969708f9f22de4d3230dc97b17ce260c5cb897d1822298c51389e3159e3ac48ae8ccd118a1894313909b10f9113e4f18a2714c625f460885490c9249345714371918a189431391868603055c13986c521ae1ecc0ab861d04e61b141b8877d0efe4a1473786670c3617ec22787b706010dc60ab87b304e61b14018890306e24a12481c79d1cee39bc0a893d51206470c45f4cc58b3e2b621b8cef906e24c2a462cb2913b6296c401437192fa31741b886fd20323314525880286e3167c57a43019cde3be430e85ad0c920dc4955897d13064b4462e8c11172e4bc45ba868d203234dc3e08301159e2b145038a4311890dc632482670c3a16b41b8879d1cee4a6c19f8dd51206470c1ee929f261b267c9a6529f9c82434a1b8c2f71df208644be929f06e24c2e5828a4f139e200a1b8c97d18ba0dc480c8cc51496200c57a43718be625f462e8e4512f62f9c4c18b97115e1bf43de8a6313c62bd45678b6b103a0dc48ae8bbb10e6216c1fc81d305e20df2978c6fd21a54b464bd8be715422a5c51d83710dd94aae73b8d1f9baa347a94fcc111986434a94bca950b3e2a5a946c0d72335)) (q (ReplayFast.packedGroup 6 0x1cf40188ccd0789378636392e3199a00c43d9873c9b3716545974171879a05c2652c59515292ffe9d98cae96a32bdc2ca8b2a8eff04145a886c7033609943d98ef926122ffc2c284510efe2cdc5858afb1f323d4a3bfd2df230e264c4c68db717ce1dfc215868b160e10b457b4bffa6c64b7c98493b317fe2cc45998af31dee2c425ffcd1f0856352457b927b1ea52d46132819b08974b349b492df0856112a160c74b1665066e1608d9b1e46158c6f081051b361af413282c11e4633343d98b510d76174c8e781eb03361a8c19f86f3272a4ecc2c3858517fe03a42288ca5274635844a1930a92b3011404889589bc30b04082835d1b363c8c0cd90c49b370b0413287b30e7a00c45ae4b7f84223db25a4cb7f15890dde00b93308583041416086bd0f660ddc5a48b5086ef0ddc3d9810505821af41328b49276616142288bff194a1bdc6b08b971a7a268c4b28e21261532966528ace97ff2ce45448abb260a4baa5a4cdd506ef041416086bb26c61ecc08282c10d7a1aec13285ad06ee3b645a48aed15ea19ec8a84b49a7662d245ff8acf14ee449437b8d3d12ca4bc25ffd3b3169219245ff8de11626366c69f90029bc33bdc6524bff8dee32925a4cad1167219ec6f04377a7663a245a489cb141e292c5758ac315da2bd429a867b0dee0ddc3ec90c307963ecc7b689451f7d2d2676c8e8927662ffc3248b49158e274c50b8afd14fe2c4c33d90031342267c4d183771a7a209c4b3853b0a7204448418dfd20fe1fec22a88f30951400e3eb87d921a24ac41f092b696932d242c88ac496932d2477bc67b1cae25145cb8c11104e268c73890dd0dd12ffe37b8bfe92330da406f81a324910fb6580859515f90b06132810512323bdc5a08b3716161d2c1f686c715f61ecc98482c087db3bdc59b8265168224643a58ad5151a161c2c280e908a231ec4a688a71baa0fb455f4ef784ca4b7c8018b330e9609943d993091ded400e13292df0f664c242158ae516721d547cd4fe3850a0a1c18b491992322c2c58c8265168204142c88afb0d8e2a343d99309167a2ba49e68bcc923309943d9930925be24647628ef79f362b8248cc7b304ca041448c86c70856352457b842d2511246613292df0f663be4615810504ca2462744cb15160e164457b41af835e1efa615c42b185537865448abb24a6400a67ec58f159530ae5448abb24a62b9444f8e0096ff2c1c53e8aaf1fc62b6251ac1c301960c5248cc35d0856376c59c42658f6609920c0c0e306d20602462cd43065d1df6767894489f7164456143ed83fe4072132c1050d6a3be4360826515aa2cf457d933b15d2368c4d08d3d022232b4228826b8b0a2c62132c2650efa00c408287e90d6a3be436184fb0ac6174c13593b5131a2f9c98b875516fd09ae2c28451276a264c69e81111baa402a132c265020a1b0c360826b15aa2cf457d8b2f211a161c2c287a501d2114419f8111129a229c5db8a35157d09ae08286c10d6a1b0c132891907da3be42d68c2b04d623145898595165123162d681050d82099435a86c312320fb477c8c2b04d61bf43aa8cfd16fe3e6c4d0942f15b509ae13588c499fb2b1c6568b97134633f26edce41128a267c67886ed03ea0f2c7b64c2b8b0a11446158acf01d631b48054c2b8dfa1d540888deb128a108c6088e890ac50fb656683ed146b31b40754919820a1ad413286c30d8213ec59e8afb166e4f3499d8b510dda26844cf8d3d182236846ea91b089f7041435a86c10f0a3b648cc898d17ce1dfc27d8af525aa1bb23bfcb3127821bb227dc4fb0b362ca227dc6fd0eaa0b066638f5284cb09942fc86670ac61dfc0184265820a1ad477c86c30d82099451a858518da11443d2833f0f0a0b0456a8afb166e2a345748aa705ca0e3469642c19df213ec1608c2b26450b065988ae1153e4f040888d3d058113ee49b8db717ce2ef427d89190d5528d63c29361146a2bd456b8ac326322bca51ac7851df228d45888ec525464f0429a8457128a386446a4a358f0a4bdc37e8a3515b62b1c77b8f9a946b10b46f0478596162b645628b0516063a349524265820a1ad477c86c30d821e142c28451146a099456a8a8d15d248d455f426584ca376c991caf515ae2b0c98cd315254b1bf47cd4ddb84ca3be4805842d1bb5402e5678a87157248d45714ddb8dfa376a51acad9158a2abc91a8a7c8f0b1e1451a4c2b885a4a9251acaed16322c4c57e8b111dee10b46cd8c2b14691e1677c9323201645444d58cad128a2e5c62e87850a1e14d4216931910fd143e2878ac4a6473be4805932322a329ec57a8aeb15862ab429a91511bb94c8e62b8caca6332adc1758acca0173a3498a84c70eaa14d422b8a8720162ae298ac75515e94c4e3608ed8a49b2b645758aaf249a29f2805c2eb2016338a988cd3d0d614c3e458837e9f733ee458b530b95a22b3c3a392f195a229dc68a8ac0a5d32b9455d8e0115114b865718ab91c022a1a6f4c1e91bd14b46571834915714b1658182718e8e09c2782c4cb1e094aae3398a9ea53f2b941c68aa29c0b0b944b74ca59c0a3292942c1a30cd149c60f38fac9bfb19ec6fe525fa386496e55785931561495e0c1818d023134069a987bf0f863404383839315c9494e96293ab1575493622b92359c022e64671522b958a28347548aaea453137c2b148f58766) (ReplayFast.packedGroup 6 0xbdc9528d1911aa26344cf8591230e5044379936126b230963f486c10a5a30929b0d08915ad4cf616b933c85930b9456c8a4f139e2c2c1c68db107a236d484484cf133e304445782c8a6b74ccc9ad8ecca6bf267c844535d9aae2a229adc2f70c8a03aa9a7c01500324d3a967d2cf1321191676c851d80961b1c7528645031e061428e5359a4a6111a9a8c553060d248600a8019002e24829a7c01712e54d263a38b04a68b2ac42c88aaca54b2ba49528b18a6870dac71b50ab8f7642ac6d88adaa67b1b0c3c45333821e3d6c3d7810f16861ecc0878b0915a60b9458b85351102268468c898d145e29ac4f58b3b07321f0413086ed21861c143818ef49eb719ec7ad4e938a5a3a4a998cb6b103a1fd442d80cd060e0c2c1a681d4a64f0f3c5aa53238e1607445dc46e180361b82985c64904f946be35b91aea4670d9491951fb8a6e47ea975c76f2765492e19580ef01da492a7c9c4f91f250ede01d83b6a07f028481f477f86821dfa4acc03f12b1493e3ca924e85a7028416951e7869a479a853c019214d492674d924881030bdc04052818cfe4a02921c67b2485487e90f811493fb0b944fe4ceb85c633aa82bc36f20ad0a4e30282928d930d6c3644c1385ca4f8225fc4bf18252d5e17b8b56a23f12fc88f52e3813e028420452e18e4a1a7a940c74f04021ab2909c6231c9147d60588256821f1ebc087516d87a2368c7bf8b5487db0da41f6511195b22a5c6a9922aa18b1e44280852e9ffb0c1c2aa88929a5b2b6c2c88ad68f972cc457a8d2d150d043e0cd810f218a161422887a10f4e161c3f4833f01d21f2c1ae83670f664ecc9d88e21134222845db8abf23ea2aea3e5c10f1baa043c862858701d2066c3d087e90f4e1ecc5da833f06d64da496692911ffa1bdc5608a910f962aa27fed3b3222238847fe8f9b13424b8c9cc50c5a4260da486251119c3e2aac9a68d43176d4316909930b2426043c2c380e91baa0dac7ed80eb28422b046e78aa8a0572afc7008a8c9c072ad47008a829a732b3c9708aa907ae4a043764bf383d25032327c1e322210fb61f68e9b15d5043e0cd902b021e2b545748d39178a3e646d189a11142193c64d8abe8c9f38045f98a8c821f066c69c8c9b205643140878ac5158e4aec55487b30c9d36760ff83471b3a25b2327cac107ae2b443a587d9133e30442c18827134234f45038a431386380c56785f10dee39c44b7867b0dd20e9417782ed10422dac43d87f50536116c628410fa05643140878ad915b62aac7e3853505d62de44cf896f0c9d043e0cd810f205634e486287b3264645b4833d3b31b463e6c4d086f327320bac7ea9066a5c307a41b39110a00b0f441c988cd13262684200916f0fb20af437990049a73066c5e18d38a2db45b49d98f9a9a731ecc9708d39033631927fecaa31ffa4bac5505323960e2c1474692eb8dee3e6a970d0c5205548ee1b587aaa33325bc4cf50679142220433d92e0a057066c64b8ecd033631940754ecb86ba3a6a225c36b1d35043e765844b021e16142288b3715aa066c5e28c2b95d22d047cc93d718f9043e2258b0b163214d459b867315aa3b2c0cd810f1f2e267c7688aa723321e9a087cb1926be1fa408787aa889740ac96f844b15c20b047cd87b31429112e615858701d240ac0cd844b0856279c5158a6715ca2aec9ee9067192e2a8a833c2eb06824baa615d23b18562c4429a8acd15c20e4c8158b3314be277c0cd85ad05824f043ec8f9b259626844cf870d0e1e17cc45788011042212c43d906708962ada833c8a105d6388c440837d20ce026c102901c985740ac61592de8f470d743d14c2b83362f0c815819b18ca19cc615444b8f4e0d841ae844aa4773524815d0c51d95043e3f4852d2476199c087902b092a106c9de50c58fd24312164d06105920dfa98cc2eb200e38028d8c96d14ed46661ae83670ecd45469f78b2e9a9335245814ecba4263b2c565919906ba0d9c3d98dae9d973b2c9099151166e2ba48d8930b86d64b6a8d8c67315aa0d741b38abf151a38040ff88a3172e331c35751519d96484c1b491510bd23abc4c988a1067e161c07491b115222edc4f84ecba4260cfc7658b2f13b6287c52d8b2716022b2c56f8b0f0ce60f4429a8369153a09cc982c88120853b2e7658ad516162cdc58c928715d219cc29a90891342267c4408ed105d62a9c1ae8abe9d970da48a885e906d603ac76552eba0864b8e4508ceaa037406c82152b786823f9a952c53525134224929ced1133d49361448070a2a31ecc3c24ecb9d964542909c19b0f4d449654c8aa7224a2a4a8d8c33f23322b545608eaf0746264c44b8dd506d62ed46ae8304a3330dac0755151958a2c2c57e8ad9224b188c6d84daf964e2a0c56f8b291b5e2ad286ecac516062bf4339924ca1a3138426c8790a18b066c3d0508d9bc22a6283fca8915a22ccc5518ae5180e4ba2805cacd14ee2a44560922d159d400e54f86f51541066e3d7819a9f7f17349664fb38b222c3a67eccfd158d2f3637a8bcc9ea72b3453b8aa90b9a2b0277bcb2715062ad42e68ade9d130d1c6a3489d859a47ca3bfc89d1d310b7e5e980152591066e082877f0d7a066c1329369033604143bf86bd04ca1ecc16f92cd27664a4407986f714e6484c5494de18b222a523bfc1050efe066c1328de1020a1dfc13286cd0f66))) (q (q (ReplayFast.packedGroup 6 0x4604087861d0fbe2684450848b194e166c2879110a30334748c04e0d86562edca0e47dfa5fe38349f387dea3031ebc3db810f0c3a1b249338d4922a249fc4cf8c110b364602933c7ef268546c62cd8af68d930b243d787ef2362499c07e83630d92162424487aaa4cf46c4930c04d0d920b228d8c7af2681383e07e83630f4e383c364516ba2d62f1a8d5c6cd0f4d461e56182c314ed1b2636480fd06c61b84964516b810e307a8a5c0eb158138de1b08e36a24b47b45714a5d87d229724e8c9d1022143760318a86a1570d041a38a72a007400c5514cd78682335a847cab715721bd455d506794f24a3c57150019ada49fa1e4c28d0791302607e8c089f6f021c19c40438082010c19c42c98f361edc1644d459a8a1f6279bcf370f853d6e1e591aa9e0307a49454ecd95c22a1459b92fb16613b2e17787fa85c32ba41708b409d830d9c4524db586ce1b1c16e4c958e6232523a0c7471b6901b6036806b0e81345e68b8ad69d1301ac0f589e09bc31bdc1668c289b6b4a744a18d149a83445c88c831303d6037c0384d398d4600c434f42c587a60b142034b498a362d2268fcabf20da2bea5a4c3bf0eed24563ca910890f3116c957486d85c60d0448a84fa8f470b8c440478594fa0d345578a0d05c64422218c80d080d00be3a586630e161c24166834d0ce636dc6488d3d0d1e00bc63e92012106103421888db11be20943fa805d07b60ba41d091f28cc73edc6ab4639858a1dd227dc2e307ae0d04982449d86c63e221f6cd1f162108e69fb8abe80ab043c31c8239158e2a445628ac107da12742c88ac31d9618745638ac115a21d2c3eb89a10b222b0c35d88a115520da402a8663229613ec025879514ee07fc2e5c347221113ee69e91c5236112761f687e90d6a1e8c3d98d3887db2b143d78ac715aa4b7c27d86c110f108e624e85cb0f5e043c30e886d0cf61e14223899f182208e41ae8e9b07da36d42c8908e847321b43c2810f0c3a111c4cf88af18221e5431b86391c3e2d246a08a5313a62b6c58c9211183a45bc1c9858320c20a442f8823906f9350633d87930b221ecc57a8ae3167a1aec833486d821e18743c284471342267c69e8c111a820d7474d886d1b6a164456d8b19162a0e4c738908e9b6b2bdc57d8ad7072639c43d98af490db2bf4583886d15d535063c2810f0c3a111c4d088a11692350456d8b19156236d470086f314fe1af47ea4d418f6614d4223899f182214e45558abf273245ba5a4cb0b140a2d2243cc7e900a91e163f486b500a9172e24e87af021e18dc31c861d0b962b6c58c8b11242236d48448d1f0de61bf44d087e9162622843b2933d18da29fc7008ab08b97172c3d98ef88b97172c29a810f0c3a19243c284471342268c44089670b220bcc178887913de28cc5748b3715f62d047cc8c2b08ba116c61d87f7151a23f41668d15184b1ddc384804890f3111c4cf8c1110f228869f88ae090f30e4c0bf47858b96043c31b86390c3a1fa463685350a722aac86d8abf1b6a16443798c251559172e3d7810f0c7218dc9a78ad90c3a2c2c3c28d491b6a1fa43b286f3267a309463690dc893b172c33d849c8b97043c54c861d0b962a5c29a8539151e16448368a948b97043c54b86390c6e3a9c30e8a9f20022a4c6da842b0de62a8c6128de085930b245a2453985d63b0228ec6bf2389085e0f4864f0496091c154821687db1ecc96142c99d9a147416485390f5e043c30e83ed10f2172a502c3671cd121e633d858f10f1172e8558b188a732a5c3d78f5a8a3b3b34087861d0592281429c8a211c1614742e58a9915b62c547b690890e9607d46a045cb8a72172c0758c6d0c8b1ebc3f745cb8a72043c5108e0b24ce18741b08f011eda07d42c78adf07a2469c7348b268a3b0b245028539021e187428e8adb156249fc4d088a11c02191453f451d821e187428e85cb15be2ad454191bf05d63a22802ca79253a2aaa28ec10f140a18742e58ab505d614748c345cb8b1e281229cc10f0f5e3d6c2e5835d0a71172e30e85cb0a3a40145748abf151a38346a18e00a00b387c80290ab0a6a220495445cba24a172a099c133165d44968559187200b0bac55592611b613d6e54e8aa70bd24492502c2c9152e1ebc1f6ca0507da3522502c3690a734c4c3d342c983da4ccc5698b09162e14d430e8f5b25122b9a0f6d33326b614e40f6867b0f662b3a0f6c7af03d908e6410887b013507b62d6861d0c920b2433d81ed0f664d5a0f6c5ad0c3a192416486370c7207b422380f31342267c44b8c11115e38c4331823920da0dac8b542398cfe19f4339879505ee2cdc9e08ae114be288c4ef8b33140a0e6413090610be24cc20f6c67b05ee1fa436087ab200a07b4379871d167a36d457141ed8fd21b043d5852d184a1e4434f8017050a08e40f65005867e19cc3ca8b3715c2297c4ef9005136a228448ac3b7221114e6999935b0c6e18e430e8539158e4aec48a8ac50f5e13ec56a82f7254a2b4496f874b0d761f5c4d0888117862ed2952cac115aa0bdc3f48c250d821bcc3d58b75132622041b18bb48a731ebc29c51878a6a23544cf859126c114e6999935b0c6e18e430e82e50c9216b4164918714a6274c50b8adb163236c41e8838d0be217cc84489a1133e225c4408c11115e14ec29c855320c20df4185881d03561fea8c3c53505ca) (ReplayFast.packedGroup 6 0x51ce29592a8a8e32acc1eb8adc9c5b040c716546f95d2177c56c4ea99c3e3aa2a36c09705b551ae31e85869f6f0d8c1f7cdd51e7a03f45b1850907de3eda2f3c2e30bcd519e88b843f16b9475e3df87c3098605048eb536599820f5c9b289a0a11f2ad430f8ab297d70fec63245e7871a179c667493195a231f456643fba1e21f94a3386bd0d8e1e7c91983fb01fa37545b1883d0a12284470a90650c8635941f7823706750fee3f289311716158c2b2883d01c203a403884df00621eb477c8beb07f651ba5f5d3b3114622845cb89a117d650f21fdd3b328da51c4847896117ce50f432583fa92631f9449885890b0a03a430e87ad276650f44d089a31142259ca36946f28e2423e8478ae1153e51ac55b5471953a2b7ca358ab4a8df1a045728aa319ae2aea847d08f19e551b654a8ad7155a51ae1eb8cd6a11f400c37a908f2382335c571493180de43a4a3543fb8fae1f641fd8adf0c3e2b721fdc3d70d0247045598aad211e2ad430f851b18520fec4985469958251a4571546b8f92158aa34ce1f13a14ab69568070907b20f42c3418f812a063c91c54678d8651963f187a08f1f1c243c7546383d601c2a30c72f1b51517e0e787071f455176229845516dd516e6a58b2aa8b329b45928b2f0baa2c2aa2bc4890099514663388d50a320c3417487f507422daa80dc68311a908fe1d1901a845b0d8c071919d0f4e08b411f833528a2046a7a5cf4b0c9251563f78d8e9e9730347a5942da85a40c681880e30fa2003c21f856aa8a71ec45685451a4ae0572710cd151afe3882a27cb3f170a2cea526c59d22a1040e29b85351619010600f81db0c9e302c00b804108ca2932020c041020651360ed820b048d0bee62e8d3103921da460886751986337c78282fb0756235440e8f6520a1512e2218a10a89305942b2544781ca0da48e6811aa88b28c41128eaea887152402a46d587460b3436a840084370e8c1eb8cb92086086c4cc543f9142410a4fecad313fa2a92a1cc7af1681085e02586bf042d50a616691132851217e02481d310be23faa02d405161150de0f5869e9ca7148c729437780320dda7f7c1691fdd50be38187051039448e3869122a8530674203542383c61a7aa10c049283f0b3c44588fea10b273c5278ac5210a2aba786cf0d01a14db69b6896ca83b04bc0d5838292231d3c488541b83fe08a2a0ac12f07053eee8898fbaa4d307a4934541185961bec3ba4911840a2442a04c593142d501657c842d1669500655582c315594fe61c5903c93c327840f3807096b30d245ac51ef859a47ba9fbc74f1221489e19f92271d654fd656085551525367e5948b27153a367c5414c8f991e2c1a2becdd70afa24da9f9c30714e54fae0258112a7c7012c12253e18e7e36a20dfc1bf16850b5e1af804b05ad432e51d90cb146d4f760259144a7b331ec59b53d796ae2d3455246a18d7e1a829eacb3d1bfa2d028c5cdb723154f4e4139356976302945d8911ea7972cf433a8b36a7872b0c5668da1158d4ef65878da1164d4ede3cb837ea76b0b640f2824aa7634e7c55353af83c21a7a9d4c2d904960a2c3c553a586ca47129d1cb37154e1dac546539f95aa2d54574539d96762cd437e8b42a7370e8c81e53958332100a236c46d09ad4e2e69e9408a71333445465137874644da766d2b51d994e160d2815b26f7057c2b2477d8ce60b8c67181cf0ef938a63a38e28a6f31654561537181b2159a24cd14901c60da424c836916ba00c43d34d1795ca345c571536d92860b0a68bcadf1a2e2b6a917cac115a229dc5678ad5245e2a420aec15d03494d964508cd69adb35b43eb536195d20f5c55f5349a6922c1a9adc7490dea19d495fc6e7257e1f629acca9f05c62ada688c3d71a89297627e866e821f043c5e98d10821f0d8452e40558592015431a87b7021d24e649c93f0a6af19ec374529d96822ba45468abf167a24e469f929ca6a32ba455f8aa7151a3e6485582e3269f07fc6a243c985c63afa036c06d07914d060ff933d8e963512999c9a109a5189653c8a9315c6189455547839d4247041eb878283db3a9c8268089003207b486d52a5a54a2b5a496c2870f2107b68f3892c80ab0b243cd87b703da0152989cacd15a210ac56a5305a1e21b343d04d1186c234440438336a5ff29f42c88a7aa5f714d460152e98dee27e295dc067080524e69d98938a26f0b8c1a08f369d9b4c247668b329fb7278c5138a6310f9383e4ef8a2314be21f2322c0fd06c63edc79e42d785ae083412442c98f6e043c30e86451c1e0b247ed9136a4c307fc53c514b9a8628c289bcc970d8228c44d088a1091628c44d088a11c06166c2878ad914fa2abc1a3922a9c072b2c7018adea0572b548158ae89fb719147608e0f8f6e043c30e864505921ebc65392db01d63f6c8a58a77155244dc5184ca78d863192164c2c90c8a329c7079260a55f0d8473452a98f221e1c15682daa54b2bcc98a8a7b00c62ab2947cd3f19e14a265d780f70b11469e37e8aa0a3030b8c1d183d706823f9c6088c6711aa4d443e14ca786c222923efc73f0d391b2622889d089af125424984d70a6519168c086c90f6e191465387dea2534ba456851118a1e2c0c50691a69f7f2b0453b8acd00c62aa23efd14b225203ac53b8fbf155119163ef86451e291f7e3ef8ca78c8a30323efc6c90f6e)) (q (ReplayFast.packedGroup 6 0x2e667bb8bb68087012c0214b4f8d6e468252ac72f19650c765a68a5501c62aaca19919d03ca482456f8b99063a2d3a5cccb4d14aa2aaca19919d03ca2e625a7c5a115ad295656c8b4f17a61edc52a4bd395b20c746a74b4f95561eb43d887af15c62b0470f8add0cf60bac5a74baf81c6430218ecadd155650cc5a6831d15d21ec470f87b115820bac3d68ae30cf648cc56c8b4f8a6e22044d0934c863b2aac5a69433042e2b8418e8ae30f6a1eec19f8b4f15b2295699a859d14aa2b7a18ed433067e0c743dd8add0cf61bf45a78ad928de2e7629b8d8c969f472c5a7431d867e0bac18e8ac10f6a2b8c720930c9733473c8a44b4fa05a038c8a48a598ace13740b2861694ab0cfc5a68a5115b2295456e87b30c6a331ca344a55955650cc19f8b4d1c3e2ba456082eb0a6e29544d0899f110230443398e1d15c20e2c5a74a558fb21f6c5148fc70c3a2b6c2c2858714a22b642cf8ad70d8a0106231804094a346e48a44a0985d62dec80e86a704063d9468c49b3a75a1e724bacddd17321b2a10bc365042d25ce0258dd501fa34ac0c28a5492d300e401d918914050a963eb82a50fb5257e35f873692b3146c2ec81ae924314f4601491b95ba3d0c54048f9a29e2a621f9c09707e502461ae8312811f2e2c2b2408d8122023c0468014918f1c1c72a4811992e057467480fd046e515c2c547d595e61bd457a477f9cba2c0a38fc5f10e061efa365c34b1ec5135e0ff849f99261d7c27a86b086ef1e5417382e90ff625c441487610d590b7e3cb879312da1f54158427f92f62dec0ff834b13062e5c3568795065a0ca40bb867d0d62420c60d859901da26e43fa881120b507b62e384c30f7d02261a7904280c309fc12240458bbe3622021c52d0d8a125201fc1ff0fb2351401ac9a10f2a1c7a010c2e51dc900660d78e3d1911005e68c898d1971005600c8017002a124401083630085008686d849100420da475382e306d6413419f808907ae005400b801911f2231c01a81ed03fe0ca445090430f5a257a010c08921b601141bb84910042006400b8015007e2f4c08c811701c61b2c0ad895f034a441c3d681ec808b005400b801909222ebc90880451242018416f8595093e1f94528808909ae436c365c0210032005c00a88f9007e231c01a8bd3022e038c06584671d4d135e00c8017002a010a233c3d706820b8c11f42df80c21e94248406180c20114490876f0042006400b8015175e48442ca849f05be257c30490c10ac60434920921a85bf0184248836b06d23a9c2488089074641341668d8f21b607fc1eb877e80c301144908019002e00545d792110b2a127c248879f01121f945288bc306d20dac86d8ea7278e4132022c76f0042124400b8019002a011401f806105be1e7c24984d721fa110c85342df892238c48268019002e005478a891b0e96363c9ed808880c3022400c8017002a0184021896880c312443d386c7209a0d1c16681ff0042006400b8015007e2f4c08c81170326038c75382e322120f5c45088cd080d0086248801700320054022803f17a601844b984672422163c2c8849f12421b2c010895902320b7c0c9916b1b6a022486d8055209a0b3452c83470c520f5c6608f21080d2566248846724220d8c86d83691d4e0b8c1b5904d01120cfc02a8a5903fe18a46a346cb8d824032248c017002a00645d79047173a005c00a80190922008490889751412164c4b989590d963a9a4acc019002e00548a480e30ba618242b38a51088625fc48d46cb8d96436c04490472422005c00c80150b2625cc5048975173a124401082e30f3a25f46088959123626cc8608b7714a126ce065903d273644d2365c089208e484400b8019002a164c4b98975173a1244022803f1b9a0d7c1ad904d1d4e1e744be8c5d1822256448d81cf0d9640a424949598032005c00a8959202e26cc5284dcda08e484400b8019002a164c4b98b9d007e2f4c0308119022e0cec0c980e307963a9c3ce8987101a100c9109134973b005c00c8015008a00fc5e9833f01120d3c7538589022e484407192f28923411c00b8019002a12444b985931b991246a1590470032005c00a8491175e2822248c01700320054022803f173a12445d78974892314b42484dcd975e48425cecb9d0846005c00c8015008a00fc5e985d30c1215846e68a51022e162c19f897501121adc48d879d1b1225f41c583a318ba3a9c5d5cbab17b92e762118019002e00548a48ea708ce25d435b86c5123641341a881cf1739119e00b8466a857411c00b8019002a01145e9942b0b1225d26e6c65f1b9950ae823801700320054022803f17a612542968589141125667c88958a1f318a43a5942a92b3110c022803f12b21adc24949598886158c30889589f531ed459e4e2588ae389463e4977a1e21e9c36187ee81f73ea459240f78ace13742b2409992ee0264121404180960d9407d80f7008201120c1c369288e038c08b90f9023505761b48d651e7a060c0ae51c98f3a318c4c1861d172e4722a40c4a50eae1b9a8fdc009016247ec0dc84f1095551fe0cc8141081151f67918ccca2bf457c656547ba88e12645ae914909ba185a80acfa3202951e60358616a7cf187c592513d97ce397a716caab227a2afa081ce2d02062bf270fce1f27cd3a867508abea8ef2c7459286fd163d51d657d842d166d) (ReplayFast.packedGroup 6 0x1b0c3d785cb0916008454f8a85129e2ada010d4650af61b0ca2487bb085a1f2c53a8a8f0f62008422647cb8ce651942bd86c321561f2c53983d703fe336c4c047cba8ca1b0c8558673085a15ec36094490f760b8c7b389b7146e18ac1eb8799111a229c45a87b1065211341c681710f5a1f2c22984a710613d9e17190ab03fe3d9a2e5cb1d15022acc56e8a9b05c607fca42457b8f5e519436086c328921f8c3cb857b1ee643a496793f30b9614dc55981ff181a2b74a419485868e3d9e80391088b974fcca3287af0af61b0c56c8aaf1ee61e5c3c985cb11462e5c7b3896ca7e71f8c6c74f439e862bfa967caef0a6e2baa874cb1d0a6e2c0a7b9ca810a6e29f22bdc7e31b1e15ea3bed1ed162515ee3d887930f5e519436086c3009a51247b48efd030214f42458b1d15022a6c559857b06861df27b4d46528921f8c60687a5091618742c38585021215942b3861121d13bf656d8ab114fe2b1c70088a3172e3bf44b64eeb956214f4559448ba8ca1b0ca24848b153e2a1455b8ae1129f479c7b44843908603c2245d4650d86253c775848b14f22aac0ff83431d5230ce3d88ac08917253c77594650d86122c3d88c331551122ea3286c31aa6122c17194650d860f5c66b8b8f01d21ec453b87ad150e4d2c4d08d3d1ee61622775d4650d8629cc5478a931c0226063d88a90929f19cca3286c311462e5c4c0894f0f5a37224c0d4650d861b044c08eeb1e0f228c5cb8c1b113e31743398a79155607fc67181cf06863c1c1134eeb913e319ca3286c30d8226047758a7513221ec45544eeb91422684a3286c3200e0f5c3f087551dd5401e4518b971836227c62e867303fe338c0e792471e0f11d45ee4981952a29ec56b8aad23ce3c1a245c7af28ca1b0436194490f622ed44c08af315da2bbc245853d0ce6401a4c0c7b128ca1b0ca248981246b2a145668b11156e2b8422b93f3246926063d894650d8626045638a9915b62ac49678a7ea7e71eb477c49818f6251943d786c313022aac5478a7515522acc29e802093035124a3286c30f5e52143d8948908ae19cc5da8ce3150229dc53c8a730a7a0f34855838d1a321e642ca8893114e2a0c4c093f2a913251463394890a7a2a6c48d8ac8a9132e5c3398bb510fd52163d887af0206519436086c328925214a43859116222b1c54c8adb004229faa43caf3152a2b0c53d802115ad52165818ac514fa2a5c0108ad898672aac5478c3314e9520e54d8537152d51a604a80930ed9518e56e83d1159151465148a98a5432a1c53d92a114fd0326064808c9fff3ffc54f534b87ba4d2a1cac39516394fce5da898b171e4fca4c5ca8f156e262c53a54498d6a5192866ca43140e0212478ca95219a2a5a278c4f104aa21ec47880850c5a12fa64ac6b7192950ae60888d30f86170c1c5811d07114f6e54386fd15094f1e1568014a75b2b445908b15269b18a4844533395ee2bd496a90be985f382c61783f099cb182467248b3870a22cc2e350b189ce42c291dc7e5247541a606f9068a1ff43fc2e1530d93424bf2979c0df06b60c4a2e5ca7d155e28342e5527b8fd23b545835241a8c60c4278dc71d1e35488e1618d7f1b4522ce44888b2a4370d7c911521191060a5a3b2c7a70f4a1b043f747638ec61d9400a520fa1de0c24011830d05d20e848454fdf903a3f7c8454c8d869a073c3398c5d18ce355c34790ef06121334214879728a120461b18f3d19d2323440850fb8e9a43ec3b94e358fb234d44cf85df18222c8471a8b1c87e702541f944278fee109c5c34cdb85d6336a651cca3133d0f261e48cc0a39f0384a24519b86d2038c08b48f38ce610a4217802b1a7a14dc63b874b18fa220446187d70366267c4d188d3104e259c0dc85c120c602f427787fb10ee23cc25586f518522eb46218bb2835b08643398537110236dc6408d3d118610b45dd868b0e161c240d6919b2392166c54e41ad835a17542f08a5b27d2207463e82e908a61fea5c1c537085a08643b786850fca2ba41f689ef14de28cc3a58673239e26846db8d3d11021a2c34793d9035a1c2c3848453241e17843c78b8327d1483e21686852392466c8a951cf8fae1f6430e83d71baa08e28cdcdb712121a3c2af81c30196466a8e5caf715f610ac57951c99b6e24244408bbb05fe157a8dcc74b139146567178aeea297187c6bb40dba052159440d80db011944d6215927b18f1436e3f490a78f6a5092770d37f062626740ef83c696ff0d740098093031a2dfa48acee1043234f44508adf214e2ad48df8347122a25b2853c46f043201340ae504d8ec20f7c3ec5047956a28945654f558f6646543784e438cfa3d52030c1d900c2390a5b0c44916c20232814d1ad241d403634f869d03d611140384f6381ca182c2b2428b851607ba7a1c61f16013c8630f8af09dcb2c9c30f8b1c9d4f495c0434e5d9566175455a4e3d8e922cfa718c629164937365b68eb1170d36d656081f114ed300e6b68b4297a70d6c79e45738ac6159421f856f81ca01c218ec31d0ae62b042b787b515c62b6c3aa91c89733168456f45738ade2b6c18e8aab0ae625ec5f38b7b173228922b9c31d0f3915be18e8aab17a62b743db8ac105d6300c2b9856f22963832601caab17a62b743db8ac105d6387c3d9935515c52f4e3148bd30f6a4ccc18e8c3c97a718a418e8c491461)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ac4f385630ba63dcc572443987f62a8c2b18cd1166619cc2b380cb0ba6066c55d82e316a22d045f58e15162a10e45904b5187f62a8c0cd8abb226e2b9221cc681229d0fee071856701ea066c0c083fb08711216a2380708873038c1b4919d205a2d7c0f2808d0872473c03843fb803600749b8928d229207a426e8b608303038c1b4804d288e2d741fd8181088a40b4926831487f7060c606419b83360fec5ae8aa287f7066c2428b151422363c8488dd506c61e9c07a90650fde35941fd804c890b03d457b84570ada0bdc0cd83630f4e363c5728b5121ce3334590862917fe268469e8111167212143da86bd25992ffe57290db2759066e1b187a703361a646d28aa30d7a03cc5ff8ad09b4b038c9bf4bff9b1e36943f783630f4e066c7918b2101ea0d5458a862915ee436c4d087b51a7a2ffc59c4da581ea0d5458a831b1b4a2bda0cdc0f506aa2c5418d8af7033636962ca923483372ccc07a8355162a108c57b819b26124ecc6d2419b81ea0d8c3d38ae516822ccc1aa8b150f6a066a1aac0fd1079066e1aa861d0c52066a1aacaf708ae2b441e8907f0a7a28a44d08cbf1a7a16041aa9134890b03d49828b41199a2c848488b150c52121282fd05f134112162b185d31b621212848d2251ba941fe3d98b209e5717648a542d385c619cc1a18f2a844707fc435889f128a267c111912f1e76127c1694ff183fe0d0c86a44858f6a4b7a07acd1d01e911ae33981ff068e1f0c4c989991b6e34f44068f0b12da31e4201840109ee06647f840f59512121455d81ff15ca0d1c07a8a671456279c340846b1d3202a45514e99a87e3a62235c48515122aec572846b1666018c82bc7b527653d2ea33902c9a530d1c1718d28890b11ac54480f520da12145518b33039e2b941a683a3202a1ed450a4e41a1220c325c0c5c30b8204fc2078b80890b11ac07a87bb173e2c542428f4b1655121607a87bb08d62e7c58a8363193612145908c0d20da2ccc31490db133e3904770c7b516710e1e1c38310973f0d8c07e8bd300264594602876488d703d45728ad107262e7c58a8ee1225211ac6a190569dc32b440798aa306d2326c7708b21090b121402a4ee181ea1eec8368ad101e62a8c64d8b9f162a0da457286291b62174c2ef8b0701c63b842b5848d288d2e7e07a8ad101e62a8c1b48ae507261eec64b87650c9211ac07e8ce9066e3014009820f1c1645ac2c5945724ad11ae5688ae507a22a245338a2b157644a4175834703fe351444f88a10ebe1d8445788cd06fe3fbc20140f595ca2d042358b151a3a2a2407a8aa3181a325c3d887e515a220445958abb05d60d1ca47861d0c3e066e0cd8b2081eb2d0483f87e5165611ac58a8d1d15122b941a682f70f5e2c8430f932f05c62aec07e836320da03d4a46833706724b2459983cb03ea011c0e78b9f0fb54cbe5a0907f0fca2cac3d78b210c3e11ac58a8d1d15122b941a6948f01fa0d8c836948d066e2ccc58383cb0ce6073c239932ea91f2aec340927f1a862e3aa46c0fd06c62d8ca4694570f4d41fe68e82f71b1e3c5483f87b1168111ae5a0846b154650b660687e5285a2caa235c2f708d647c43d892cc81eb006c07a801288d72aec171856d08d62ccc3398681229e4282235cae50d76334483690fd15122aec340928303fe11ac3ed45778aee1f6aa46c3370232045c92b80e1034934a60e78e8083070da48a481830cca34a2643cc8706093a0682183a31d012ece65c849b08cd188646d88df10e620943fa805d176618842a2907ca91718743db819aa9131cf4366548780aa51f45d887e90d99437e07190c89e4f0dac452873c9763441c39ec0550f5e1cf463286c700621ebc666915126122ec486f83ed0ac6174c3df8993132a263469e896717ce4c249d98f27290b39249eac6970221437e77c93b322be472a5d8c7af22a24c2477c8bb09a971fbc3d04bb1966e1ebc2a485ad17624f549434bb196824cec59e8d4b21be26844cf89a31a7a209c4b390fb17614f563d78b4126762cf42a485ad0c3a4ac42c2845118fa37ac4a28d3d104e25945d8d3d50ee6146c5d8546587ae2a4aa2fcabb26ca2a8a5afc36716bd0c3e0b08289061e0f02a24c02115ca2a8c54491e71671353654982e31a994fce15a8214989719240758c4b270d48d60108b2b21ce2aea6a6ca791a9a2b8a90ec76f1a2203cc0ff8a769a231d2c688403f952629cc7fd83d7007d4796171831b1aa60f5c9a88d45074628340ff8d350bbe2a027f6c3d7131a26645f3880d198230e43ec8407222618b43a98fec9ee70b8c10dc34d04353da61a68b770746517c4c94f6787462a5a783ca2115d13bf62ef86d491e3232c84a47e38e1e0e94875466b964e2ca437a8b2a8b972a8c4788a9e8af74874335448b894a4792010c7e31b1e15eca3286c10d860134a2480210f623da40c094870042519436194491ed21ec491a802128ca1b0ca2486c1009a3da40c0848b0f621ebc3398efd0c52172a010c02128ca1b0436194490fc62c0c5758a7d155e2b646068a97200e1e12754c7b1158926061ee8cda929f0f3466d444d97ce341a010d4650d820084a2486c30af61f8c3d88c0d290d008622680208f97152476c444d8fc63032010c7e31b1e519436194490f7600845708a0b148e29e45558a93085a07fc1a18f071d5222da010d44928ca) (q (ReplayFast.packedGroup 6 0x2b5466892dea43b126402a4c4ba55e00848738acb20da312a908c6bb21f9461e3d79187241f439c565518795922b443a58fdf1346259c8369186a41b0d3417183d7269d3576568864905ee0b245648fdf1342357468e8acd14ee41b41a68aa923cb2ed490e4fdf8c3e0cca6aecac508de2b4433986851386290c5038db71922225c9918d1d14ee35741a690ad21aa1a3c7ef80cf241d11ce0e484730a3146c627c8299104938e66748dd5041a38e28b5c35b0669452e30f91bb15951c7e2c1871f16d627d489887d89a4f2b2430e8d26a26b052490851339d624f127d0c70b073e07447d04e1b87b6386a894c75321f70f643ec50ed9d0e362286dc35f12e5435617480cd061111ce3c9879708e542967fa868d0d16072421350a181c2305434e8445087a40ae81580709de73bcc9185065a1821824070881b182a40a4815d3af01b13ede2b2881b01b13e4e6fe85b10f7d1a5e4b289611a7a2f9c6b086971a252e060138b809e5f3ed47c94e9986823a6277ec67321f53b363dd8ecc9c1319cc79746d5869a1b522f3c3410bcd37a63cd81b69a5719eca404135a44e2d3206ec6091c11023606e808c826304c404640ff81fe023206ac0d50119036606c808c81af035c04640e7826a0232062c0c5011902b6056808c803b00740734139803a04e200dc01b02711c9654085df14f915eea378adc808b3a1c02240df80be384c392871d0de62d0c77e8ae90af62c2c06f879d0b3a167c4c1897b165e2bec4b38be71a563e641704d2b8346012c69587279f324d843ec40df86a60d241a78a8d157e2a9c06f8de88af73bf402f87b31c261c9c392871d0de628442218afb16823e643f5857b165e17ac6bf8cf28af7182c2b2815b0af53bf6392805f16863ba4392805f16863bf47094bd981c2182c5ec4efd96324c84070860b0ad6110c8524b6580962d92771cbe7237117ae9f385ea9c9f3cac54e405f99a21c7439286f30f6a017c7cc8f971afe0b8202fc71d0f662ffc3da805f0de63edc9b38e4f0c523ade54d80f31591393e7438e4f06671f5c22383329c431ed45644dbd8f6a29da6c6d34115012ffe39286f30e3a017c5e887b51c3d2f469a88bd11f8e2a4c53c8aab05c60d0c9a74bd181ea2f4454790ed14e92f46855803f16a336f45ba447181ea11c49a88b5117a22acc5478a75155e354c77e4bd18e962d4485591e5007d2d467e38add28de0c9a238cb5f16a24d84a38874b16722b6453c8aab15ae51bc8b081ff035e264c238931096a34d845a88b5fa8ca2a3a5a8c74b28e22ce456c8a0b138e29e45558a3928de45841f182e303fe0d0c6bb8d8d035e264c33f867d0156242445087f70abe02bc8c44b398e960f5c7ab8a7494732b7429b8ad894131aec8d049e983c607022a8c62915620f5c56d405f8f6a017c70987250e3a3d8c3f787a10d2a284202fc7250f661c743798a050aa2017c3d34551867e0d7470f86e113d215442ef8a088aa328342a84a0996422a045648add0e9638824f4c7bf064e264c450874b22511b868158d431f2d15465628b070a1e2abc175933c87f7187ca12419b8f261efc2a8868a81eb0fec370819b246a2c1c07a91b08dc30fec0cd8b0701ea2bdc37087e524191b861fd90f1181a1eb4a24443981fa0d8c02686e102ba4b221fdc19b00aa2c845838b410bbe14dc07a8af715ca10e41fd8abb13d228246d887b515a1282607a8af703362c1c02a8b210a6e2d042ef8ae508720fec55d89e90b222c545338a2b13ce1874315862d0b0e03a43da8ad1259628243b08828941330749658a09131927a65338a2b13ce2ce49d9926313a24d5469a8327133e114c1d38a39285d0fee07a8af703362c1c2c88b1507f62a8c5728b4118da1fbc81180f515ee066c58380551642164458a8bd30bbe36c456883eb0e57191427ec63b1ba910e61fd8aa315ca066c5838055164214dc07a8af707960f443408c1f15a231b407480fd0fde2c5422b86290b022f4486d43fb95ca066c02a8b21160e2d042ef853701ea299c51589e71972264c4508cbf10da2aec1b183fb07960cdc79e80e9162a18a497243fb93ce299c5a08a2b15ca066c5838055164214dc2ef8cb9132622844368abb131a2f9c4f487db20462c520cdc0f514ce28ac4f3819b15760fec551843915ca0d0427e8b2105261a045a880311e462ccca44867317121cac6db904316812d460cd8abb07f62a8c57284fd16422d44340834114ce28ac4f38b5f16821fbc74c87ab03fe0dac5444b5f89fa42825a8ca671456279c78f80cb08ce50e227ec3fb1546066c55d8ae5068210e417180f514ce28ac4f38b5f16a22cac27e8b150a7a18a493f948f13422a24450923b10da2d025a8cb5f07f62a8c0cd8abb15ca0d0421c82e301ea2bdc2ca8b15107a1e9c63287a102122a245a8856503fe2d042e9913315ee22848c4859501d220f458a4b6181d246225afc43907f6066c07a8ae515760f5c551834105c613f458a853d0c5228a4a47899f15121af475b8b3289fb2aec1eb8aa306820b8c5338a2b13ce20f47f380e91822517c5d9861d0c3e2d042c28b2b193213f43f28ee296a31f94595861f291d10e65a88b410872066c5b0889f18ce2d7a5b0c7b122512d7e5a88b4107f62a8c0cd8abb08722a241a182e30ace032c183929f28a52d4621c8a8907f62a8c0cd8abb14ce) (ReplayFast.packedGroup 6 0x2bec5a48b0b181a1fa40ae938c938b0cfc98493db138a2b841a98347069a4e7475089311f12013457987a517eb3be498487e91d8a2c9c0ae915f162127169ed833f26121bf45718353068e0d349ce8ea112623e240268af5138a2c145a4c0e31b1e511c3f490c8938b1bf49848c0d0fd2057497b4931a34e2a7a0c3c931030e006a498c0c7030e04e243ec2d922751b96649875f0dc9214e548801315a62aa45da940a8ea70d14171912e8e6f1d7c5ef46c787ae022234bcbe9145114563168d6688db0e8c70e43bf9ac61a4a1aac51b077e2d243bc8753104a1e3a0d6c62f1861060e5c7879512d905ae22886b0802705ac3b7846d14ee2b0400981ad20da2aa435d8579192e2a420b5c1ad002605ac02a8ac9158a2b44010914b15aa177c83680a92889004e1aa816b00aa2b2456280130bbe17549078ad480272b0c0b580131bfe2b2a009c35502d601545648ac50a2a0d740c18013071638745fa8ad480270d5428a835d158605ac56281ad19ea3c040f1801301fa4e420c1c98d17ce0d540c18ad102d60154564874b23721f6456385cd87962f4a28ac18315a20d54560816b00aa2b240d68a9118962b547438cb9131a26645f3880d246a29dc02682cd069a10248dc81931aca2b1a0c1c1ad0d6a060c5e28aca86ab14541aa418383062b0a28acaa9158248d453b8347035a1ea4568851523ca2a4228acac1246a29dc0d687a915a20b34554834703fe2b0c324816b00aa2b2456289c31486281c60687e51c3e2b543a58d111fda1f8c70b82ef05da160c8918b6b08a61fd21aac16b1be5060e6ff816b835a1a5c02f816b0d761cda0b5c1ad0a2a17343d48ad110fa1f9456a8ac10e961b1c53b818315223d5c38682cd0fc60d34743869700be19244e18a4315860d5456384571262271469c8ac90a7a18a48dc8d6d1342269c2f28cbf101a2e1c2c0840910a605aa4e2c699178524c61aa8ac715861b1c53b8ac103062a441a685cd10fa1f9456a8e87035a1a5c02f87a915a21d2c66686a31592070c8dc89a1112e34f47bd8cac86ab21f42e6851506aa42420c1c1ad0b9a21f428a87a915a21b1c0548c9b15860134a3e8ac91262060c563493188ae14f431491b9134232fc8cd80e90b011a5e0d685cd0f522b4443e874b0fca2b5456086c714ee0b34567922f231e02a44b28697271521f66c785148f531ad45e245cd95821b1c2e68515035a461ca2a45cd835a1ad45e185158d8e14540d680a9030114563638a77155214545688a91158215e63a5920c8a2b145454881ad01521b1c28a8181152114560108ad50d8e29dc55481ff1552270c5218a071582387c74c447d8ba61ea21e4c83d0acd06b60d685cd1596441c5668a77079221f45548515158e19cc2bc89a112622b0c22b8ce3128a25340c08c5d10e22a449a38ff108fa1a3a498c1ad0b9a2b2c3f483c910fa14545638e1f146228a46934579955207fc69e8c790aea15e22e6c87d155214545638acd0c4624c45618d1d14ee07fc4e28d3d18f215e62bc85cc938b145443e89c4926314549c9487d835a00846c787e91bd6145456381ad1b1e1fa4565862300422b0456a8acd23fa21f45648cfd06ba1d949bc487d835a0f2428a8ac71b1e1fa4565802115aa12645608acd23fa08644e18a43140e2a449a38e871f920d34388887d112e43d46ac830c90fb188c4c989a11d0a430c70d82a510f914560d680210a2a2b244988d5d1ea71fa46c74d5d9aba37ae53b8dcb86c225da6aecad51596187c5608acd23fa204467ec21915aa2b2c2ec8ac1159a290c5038a91268e3a1c7578fc9069a321c4c9898d0e221e5c17482e7112e43d44688b81061924c60d68ca714ee2aa428a8ac9035a2b340ff89310c3a187c2c285871596114407487e918f21e944a6833f114e387c1974931955207fc56685cd01d216242288c79172e268c51845cd955207fc5608e1f14620d1c462451587922b340d6802115aa19cc3d98acf098e1bf428a856308461a2c6f5893717ce11442c2861d1c91145637e86730ba61efc6fb89930c3a372a0d6d2df15aa06b43d78ac8835b4b7c56a85cd1596187c568874b159a270c5218a0715823f7c4d0899f134634f4469896712623e9c22881ad14ee3efc97882cd1e762d8c38586f50eee2b1c28a86550a7a21e42e085c3095623dc02e811f105d17363f287a50f5a2b441b5900a879301545628ac90a6e2b343398ac119fa3574565861f0d8e0f2453b8a910b9a325c2cd8ad10d822b0a6aecac10ce6270c5218a07246a29dc2e68ad100421fa456a8c0d09f62a4267eccfd15520d8c6ae8ad525be363c7c48ca70fd210e26aecac1004206b48738439159620446ae8a9099fb2b14563859115863d4c55483631f124b7c56a90e719f93d4e5668ac500aa2b242c88ac30c522b0429b867306360f245488369244e2b5401081ad1ea650b2913d2df0b1e1b0456592258fd21eaa805cac1159e1d1c56686f514ee402c704835d15511b1e1b588a508db06b491242dd8d7a1a7a0d6ccd1244e2b2491a8acb00423f7c4d08d3d15a21d2c566893118ee11440fa82dd1a3a2fac56181ad15890b7691a836b2786012c363849308da025c16e5235a46a2b5491dc7e521e148d63dd91072449489e1b589c31486281c02a921d15222b043d78ad512ee441c78f92df01964abc2338aa8a44b))) (q (q (ReplayFast.packedGroup 6 0x35344a285af22ad0076668804d01ea00743f2879f00da03a407e803f02c63f1c53c8aab03fe0d0c171811282c7054c085816302d7324c53a416382a6042c1eb816316a100fe5498a8f215600fa0b1c7b50219054e9b0935082270cb469388a30c3a2e5c0b58584821b4a747ec93990dee2a1c2bc8ae28217004c9b480f326fa40ea036cbfd0b0d0076668804d01ea1e946c7833f0216317c2c3946b0b12187431d8c9908d2005400f84db003a068c086865f0272159c03686a313ba0a0414487d308e230c43da8389253a50f47ec939907961bdc4d082e3150e22845c7406d8de63054238401d9b1e03d408986710ba6058c09c801d0c1246b4618825b02a61bcc5ff806d17a20f2c1c441538d46054c3da8389253a50f41e5899f17a2304497444db8a62136c03789dc82171e940858bf50c3a29725fac7a5067e363c6688bf501ea33446c780e90f4a312c3d8833f19fa0b8c693d27f13422284196832b07ae498267ecaab14ea2afc649d3970f6a2ae2625c7a5067e30c600980f317eb00fc5474a658bca207252ec58514ba46f22dac8270b6a37f2522cab30bbe2aba50ac70722dd24861728920938b07fc4a749ad80aa2a5c8b08a9a927b03cc54949319de636123c1cd150a0335fc4e4447d98ba3044345847d0f7d12460188491156e14045558f8906d629d41b48fc913e114062488ab700622aac653818114ea3f24547449180620d8c6c787a71f121fa477c86c3009a2d2424887830a022b8c56f875522be523456d47839b922a748af948d153114060188b75132634f42808b311e9e4a8a280cb75132634f47e4948d254112465798a7b15ae3f2454a40318f76285401889c502ba4e7424887bb02ba4e741ba86fd14c6289c01889c5280624f41eb8501126234a468e93da8a031eec0ae939d0062271450a86c1192d12463608bc31d4111d61b290de82bb500c3cd8031138a3be450a87bb08ea25f44c1897b18222e5c5f3815d020a1b14372947727b614544d68c9282bb00c44e28a150a0233f42968475130e20344bd8be713062e5c4be94031df21bcc3dd849127b605743c186e519260f6c03387d9080e1d1485447838f7611d44be8c1128060e9c3e185e528ee1e0c1e887b717e912462808cfd148a12423c1c50119fa11d4a0187bb0c2a29140ae4501a80611d44bd8be722f225f46088501100e37647a88d5c8923086423a897b17ce260c5cb8ef90dca1244a01847512f62f9c8bc8987101a24f42808a150ede456c30a9167170e357444280671be51246248821914ca24c423a897b17ce500c4c18b971df21b948bc8031138a140450a878307b622646ae8cfd18170e9c2f78d8894cb11d44bd8be72806260c5cb8ef90dca230c8bc8987101a25f46088c4d127a140450a876f074632e4971808907b6357441280572269124623a897b17ce3134a0187bb06be0d9475087831262334c1fb44758062271450a87bb09221b1423a449182ba1e7223ac4751862167467e8a450f39010623184650096010408b811901ae06840ed8c0b0921291601889c5280628543dd833f06920d3c75089311133012ca26852d1d26125c20d80d72572045a39ac63d148911d6a018031138a28543dd879d067e05741a786c51262463402580e3239a4ed486491ad229100c6a0187bb00624e7439a859f186222643ce91c308ea3a8244cc7bb00624e742cf8c310b4233f4a01893d12f6313444c8be700e601e41ed80890fb624c43168d669133500c3dd897b17ce45e477c8983172e1cdc461897d18221cd42b685011aba013c1d387c30bca17bca3b8cfd195218d46ea84d285471abc15186aa8e870f6c95d47358f7600c49ce859918951a261ad902c88eb1eec018939d08de500c1a789311baa1cd45ae406980d21f0a018c03108de285423a89311d8230340c087e91862166c67e447586ea1eec0188ea128063be450a8743084610b43448c3114ca329c2b3889927b6032c60d8bbf08ea3fc23a1d40307460dd43dd80311d423be450a8743039e329c9ed47358e6a2d8a018c031189611bc50a8ca70c8b37541b180fd16c6013408c8509030a1912671c7b7002500c677c87bb08ae3efc7508fdf28ee1e0c01889a11a7a338c79393da8063500c02a86f30b4e1f6c67e8d27199a00c43d04fdf8f763efc75084571df2285429e859519fa1fa47ef93db19c6251446a82e3181a24c27efc59519fa441c50a4d27942a1fa46934fbf942a16547a98cfc9eaf0b8c0e782d304453c0606c811686470c8c46a4e838e0a39243768f350221324e77c88c3127a14046ae8c9324862cc26ffc52d2275233e2f28e8282930e9c3ec8d35134e05244674df385a2101a6b3d2c128ed2fd656786fd159914063888703166113ee3c485010ed90dd652f89df144628543dd8ef906ea3a8498386c306d62b846b3805521d213ec64b893086eb28543dd83631ace30c402a94770bbe0dd495a8ec118da3e240268bf513890dd67628d6d0c3a0dd26f5c6d70b81359e50a8ef90f4a1e9c7c487e90d8627147628cfd260e457ca468b109ac70bb480d4cfd99fa2c9a6aecd5916621c4c7ed4d598e0a1bf47074d278ada188c9378cfd8dfa2ca2649c6fd0e26298c8994c4b96261bf45884c31960a1bf458149c595ea1bf4579415d867e4c244e28a8d15d20d4c1a3834d273a3a845538f89009a) (ReplayFast.packedGroup 6 0x22f20a8cc6718220e641728151149e1a945358a4716ea32e42f386f30ba6299c5bb8a5f0aca032c183830b069a070c16e8a368bcf291c0a88a4f0d4a29ac04f8c6718220e643dd82e51972174c4f98a370d86159406583070bce0cfc51f92251b9527ce1e8807700ea01cc029809f009e01441cc8991069a297c5e081c31e3634147ed49af8ce616dc46a499781960c2c0e18d388d4b3e2c2e986a5069e291a352c151149e319c4cb4151982236142a485df14ae054402a8a6a82a3177c52b85e914b6319c1cc82e50d4a14d42a98a53060e05441a28a3e8d4b0b941cc85df14ae17a452d8c670d4a03341838345147e054484b46a585ca23546088d3700ea01cc02788af0d4a212443b812f0136304a352c2e511aa27cc4d786a4827b1a1c09e4d278bca362268fd1270abd00ce67480331e7934062e98d7299fb0cb48cb469b8fa61a6c0728c14985b110c196856901ca305461687d2992719e4630c2f11a3122f642e81d4875f208440e88bd102a47bc1d74c5f81b2159a62bc7031d05047e08f88fd8fde3032112cd01044a28c22a8c3d71451145e3eb85510fb1047e324810b08de01547838d490a2e315c3a587d71342267c4d18d3d1822234c4b38c5f13de28cc5378a8d166e2c949ec82cd1a2a30ac3bb87090e1613a402488fb11fa20945c385e1023e06e262fc583224610ac52f8b1d13be4b9c87485df0fc61ddc85885c098af3524783805516422d042ef8db10026415c5a08db100262ccc6fb8ee08a2f145c07a4c2b9e761d841ec8c56973f1c446308e448a2f18740858055072a30ac0858d491e0e01543a5842b163a2a142ef8b9f04720f5c1a381ff0fb234444d087951a7a145a5cfcf0725962e7a615c10b0ece30ac5cfcb9f002530ae59b8cc718550e561f683950c52312e2158b24984345447728c2108564f9a618cb071cd62c12610cb210c3e2caa5ffc22522c12ff62ef86291b612fd66cc8b128aa31544a3849518a4e110424b428192a22bf2085c0a917a20a0407a906d0f6a042a5e8c7b10152004c90880ea9767073c1a683a319723f2464389930e260ba417388971c8243d25c1c0e309b52d460ff8343039e0b4c7f241098ac61594084883c96731fa46064a5da82640a2522c0d90ac927763da8012937b177c4dac6291ad914062808776935b004c079803e93131ed40b149398cf62202140c9890a9224e44d680f513121524836844b00aa0a024d6c05516492626836898901523a6c1b581529313282407a872b20da2abc5828ad90dee0f5c3ec899f18222dd405489ac92870b8c5e749399272177c83680f51a3a058a49cc0a9127214dc395906d08de347c55382e326c246643ec49398e5641b459e85df15c6470469a83a301522a8248cc4391db123168188c0c8ea31ec4009472ba5d603d2392c38d23e51b861b4944721bd19961ae8dda8cbf10a434745798a2a209489885aa8a63166456b44db862a07ac61083128967034c00391f488e346e469f8c7688771d443158c6287ef115c56b432d97160ef45c581eb065a0c5a1bac43d0d450cb65c581eb0c2630542b086a28413500453a410f918a397a086c93908fa267a036c10d181a0da464b806d22922d7407186650cba181c92489bc80db043464b8c0d0fca0da407a810f19a224640268055065a004c1ba8e1f0dc20a04036820903c607ac34c915500e212cc21084510e961b8474f89a1133e269c69e8c11101a1ac450683f70726498471643f79a6a3874392857b13122aca104c0f5021a30343f2810f19a2246402a804d065a004c1ba8e1f0dc20a0402f820907160f1c0f58fad050610ec37887451a6a1c942bd8ed514890dd61b480fd183e33a49598ea6865b334460687e506d203d419680fd00d90cb602a87b5253a0a069d981630e4a15ec16682810bbe4b0c5578a0d160a0f5c8f686f70b624afa140cab3163e463c4a18ddc82c7058c5558a7515724e648ac93fa82c7058c1eb91c127a240120b1d3b324c60c9c4d086f7114234f45718d9d150d043e0878055021a325c60687e506d203d43668d4904b608e478391cb07ae058c1408b1d0582177c19387b506e90a0621580f4821f004c0868c0d0fca325c3668d4900aa03d478391cb021e058a12dcc091c71058e3f2856d166e2e0c592410f87a20e4c3a58e34821b007408687e52609043600e810d22a6058c087823905c63c1c1a083d71fce00740868f0702c6043c11c83d722a60d0407a825b0b0e03a466b88a1134242fc3da83f684b73c1c11c834118ce0b8c5ea8c1107ae03d430e927f1342269c6a388a104b6203401d915b0501043e39a8dd50c76043a140ccb910da2ecc23385531a91096e69e88a11e0e2cdc63e84510b122d8c074823926c2335a0b1c01d22a603d40098163166e2ba44f78a6f15f63e5c61589a1133e114422a8453114234f44578b6318ee05c411c4163803a454c743816304721cd4395416380260b9407a831b1c3e3c1c1a081131fce1c1c6088a5f1446277c5d982c100aa38d4581410d821a0074366410d803a43f46328bc30ece007487e87a7178603d4632810d0856058a089c2e30225058e19f89b5153e2b8459b935902270f5c8208b74821b454c11c81530e0e2b842bc8a84803b03d4668801d17861e9c19f90fd18621edc0a9803f0f6a04345e8947123822ce48028aab20ce)) (q (ReplayFast.packedGroup 6 0x324486585f514c60e8c1a692e3119a324478d81c31fb917d61d1834d25c62334648807300ea01dc02780530bea1bcc6ac86b51e8e3f722fac3a3069a39cc97145e794b6166ca3d8a4e8a7f164c0718a4e87074cec9ec408d811a15921abc3570bca178c41043578f861efc1d38711104106de03891ad189d054649b898d0d1a1f040e1838b251502fe1b580e3205a452424c8a58816b1cfc39994128137304405a82190136098405f40b58bce30441cc87c318ce0bdc9858eb304fa02d40db409b8bce30441cc817f0f8634dc379809b115e319c172836f043202fc2f781431cf217941bf8c13067e2d5c1a78add079606ac56c8a0b15be3cf456d83830a7e4f0205fcc111a6e0e643e184cf013609e40148151115e0b9440085a5109623542fa83e107a2282c1ab80bf000e50722facc1107321f0c04d88af24624b4c0d585b7017d179e608817f1a6e0e643e184cf013609e401482dd02a222bc1728a2f15ce0f4491892d30356050c410880116d6256c49285e711aa16dc7c380bf043217d22f3c2790d0e1b7438a41738c7a005205fc09b182234dc13c83990f86133c0a88029104221ec40e885b1002212c45782e503aa337c12b80bf025e01fc0b98d288a7f265c78f438384f200a44578c1119be1a1c12b88d510f6150429f87fe836f39e41728151013600a460883990f8634dc26785a511aa09e43248c67060e154c828835717b6284a05ac09b182234dc13c83990f86133c01482dd02a222bc63382e5236a37a41a892d3060e39e47d781b70aa602d21abc09b182234dc13c83990f86133c01481510bce2992137c7870a1a199a05ac5b720a1026e63382e507320c2c01382dd02a222bc6088d370f86133c0a6809b0d0a02d413788011f5e212c41c88d50dba0df41c1817301621a9409741b7982234dc0bf88af05ca23540db86dd246109be63382e507320c2c60887c30ab2319c1728399061622bc6088d3704de0e0c08e809b0de61dc40658dab05ee0d5c66583451d662aac56c86b90d3e1a740ee843d09674ae4064435798ce0b941cc830b115e304469b826f070602c483087c3029a36ac0bf83dd07a2034c41a88ab036e0d5a05acc6705ca0e641858c110f86053469b8151115e154c05a84b304de41841c181730b6e3c3a259c0b50aa6053426780271db5026e63382e507320c2c60887c3029a009c04d8553016a034c60883990f8634dc2678151115e0b944198839108a2004137906107060f842db812e81370b9446a8c111a6e00c43698c6707320c2c3e1814d099e009c16e8151115e12cc5118faf04de41841c180b10cfe19f43fe87ff109620e443d809b0d4b387406944b398220e643e1814d1a6e133c0138151115e0b94471851910022084425883910f612cc12b85df0d491dc616e8c6702fe2cfc6658ae485bb05444578c6718220e641728d370f8639c467b84cf10ee15243b885e5117a0c2c01382dc917b1dc44578c1107321dbc7388cf70f8634dc26781510bca00a4410887b17c216dc42e82e511aa020409e4877917a1dc6608876f1a6e1c1c67b83991ce21f0c4578b6f010234e40a18c1317c206ac3b888769a7300a46088d370e0e0e643e184cf19ee39c40a888af05ca200441085a51096217443d88d503aa2f8405f81ab280d1a96608826107321f0c69b88af05ca154c06688d5025e05cc3524b6f98220e643e18d37099e33dc7388151115e319c172830b004e05344008821109620e443d84b30aa6033446a86a501370f7c1f0809b28291a9691892d30d4a026a45ecc1107321dbc3e18d37099e33dc7388151115e319c1728e1d0bca273c50988011042207441c887b010222f42f3cc1107321f0c2f28d37099e054445782e50bce2dba694c3f924612f861cc82e506fe304c14e83f8978314c456d4b6f8b4a23524f9c593161926be58185df1639249e3398b10923728bc4f58b6e8bcf16dc7b281ab1825169613c921702790b76410880110f620e4259417f82fe0b746338c1115ca34dc38386f315c2169419f8e6901e5169617b8bc103861a7c35e893c82ff05fc16e85a50f522b822d2c17f05ba1fa4633910714f227641a18f2c82ff0b7456f817f182234dc37985a50d6a3d1c60883990f86174c2f38c6705ca40da2d2cc1107322f8416e85a515b922f6259830a8b4b304469b87b3006105fe608839902fe1a142d2932b16562f8483f46a580fe04ba0bfcc1107321f0c2e98d370de6179c63382e502fe2c9c13e86bd0d3e070c81b417f82fe1eec933827c82ff30441cc8be102fe2c722f3c05505ba2b7416e8ad918220e6470e42dd98222dd42f3868500621ecc6088cb9115e0f442f392d305ba1a1463382e5135e246a16ecca705b9179e16e876f182232e445783d125a6050c5ba84cf05ca41840a88c670732179c5ea83071042256c38a86a50aa64d52352cc1116ea0b743b782e5115e0f448308cb9099e0544969814318ce179c5ea882112b61c545e092310dba21740d581d50432017449385f5982232e445783d125a6050c5ba84cf05ca09f446a86490b6e17d22f3c2dd067e0d342f38dd11509179e16e833f11490b766088cb9115e0f44969814316ea133c91882e520c20544633839905ba009c0588821103a2dac43d8837108a034c8a08553025e01fc04d88d485bb0c1c185834d005206ac07a882116ee) (ReplayFast.packedGroup 6 0x1d2c358894d172e21c44d18d210fb20d1c1e58bd31405043e087921d1435043e01d80390c3e145c3d38c9b067e280c50583d7021d145e01d803d0d6a28ac3a58d86871f166c5074331a042079c5c5405f8662286c29e8517007600dc01c89a9007a0e3c517857b146618a42c0890f1226304446988ed172e31e435786b1144619ec3a28a2700be1a74211874b14561aec50f87e90f0e1444296847f141d1aee02785d91caa1f0c2e085c304f6130c0a08fae8af70e3c51785170f4200845158331143614f42b68039007a1f94756905f23710e3e1988a1b0a7a15b401c803d2812284c2cc8a0f0af6145c01d803d18f246845114331866228bc1c78597143d1a963d88a06871f0cc45178f1d0bf20cc4517803b007a1664507838f1446381c8a48a0b0c470d3c4ff43318a2e015419885f9178a28ac28b803b22922f0c4ff8a0314160d041718d108663145c50f8331197e26845e18a030b4e282a198ca1f0c46145c01c803d0b021e5c5e18a03007600e45058cc107ae0cc228bc03b007a145c51786bb144619cc63c894518ba1bf451586c1141e164450986a514362e2466687aa8d4b00f401d86bb144631e44a5888f00721a9237ec03d00761aec5118c791296223c01c87788d77145c51786bb141e1bf43d5c595143d1bf628b8a2f0d76283c35a8a2b007600e401e874b0d62252c4478591142651f437e4779885628cc3d786fd94361a9629e8dc48d0f27ec9238a0a8a2f00ec01c803d0f36041450d853d0a2e288c63c857b9296223c6e245178b26284c2cc8a0f0d0e27fc35b86bf0886145c2bd4687807600f42c985971426287c3438a2318f22e5c4c180a113f607c450546878b26284c2cc8d79141d15ee2bd86bf0b32283a2bdca2b0f3627ec36883510886165c50f8bd90d4600f47098a272236358228bc1c30a2e2d744ff451793f600ec01b83511011126e1768eca882b103c46e88d708661bf425543218eaa274420992be81473464641409f96420084591409d9c622c6203bc8f7095501ce039899f1822015403ac0750af62ddc4d7407598e21efa039c0550a2d014e3838b2680a3454c61d91ca809f0c84535809d146e013c02a805114ad013e027832114d6027451b805186d6028c4528a66809f0c84535809d146e0dac3bc8a6f00e601d40288077009e014c04f87ab1a661af420a409f864229ac04e8a3714ae487451d87790d0e294c523809f147e372c8f887e914961a94533409f8ef229bc1d1809f06820f5c416849b00d120b63bc8a6f07460d049718c6b22c51de685e832114d6008453380a38d0e028c5294687864229ac04e8a3706d60c84535809d146e1a1c3bc87fd97d625da3bcc68714b6293c3bc859b14951de61908a6b013a38bc51b46878d0e0c84535807300ea014403b804f00a6027451b87e50fd229bc5338e690856383a343c3210f4a29aa20ace0f0856299a190ca47082a28fc1eb8415147e0c848e18c4522b51056523868714760c843fe8987101a4b8c3bc838d082a29ba3fec3210f391dc61ac851c8d0f027451b868714a6165c2c98a5b0142293a343c09d146e0d6412d8a5b0b421a1a190c09d146e0cfc1908a5b148e0d2451f85970b42294c343c973149514fe37b8e288143038c0504321867e027451b8a4706920d3c51f8a3b04b6294c2c9853f149e02868ce81e5241102761908a6b013a0d4c523409d81420c84535879d130e203404f809d080e291a04ec0a1013a0c84535868714de1e744c18c1b045207fc51f81f5130e203452383cb0ef245ac51d4733a046318a343c07300ea014403b804f00a61ec43d68a431fb61d545238da317d21a1a241cdd509062d8a343d02506430c84537802114ce291c3a5906312c22f9c41645f5809a1b822f3cdd51aca06149c240a38e9602840518500864317d453383211476179c21580a914bd179e3438a53064228ec2fa8a670f76086452585e70d4b115c050809d01461d2c831850112ca295c4758055199a108c23f46878bea299c3438c910d4a1ccc2158a5f1d3601b2399c68719221a941908a3b0bea299c3dd82190856297c74d85e68d4b0c8451d80a1013a0cfc1ae822903fe28fa2f3ca4b009a179a343c5f514ce02840518686864317d453380a101460c84343c9651fd10c8610c8321009a292c2fa8c910d4a28fc3998a4f00aa1a1c6ea806d1aca2d8c28481850c851cce2fa8a670e66297c64886a5147e0c841b187a714961dc452987fd0b2a296a3fec0a1014651f487c8a568ee332443528a3f0642086432243218bea299c3998a5f0d760c840e1877112d6203474d833f148e1de61d192e28ee3299c05080a31b161de2190c5f514ce1ccc52f86bb0142028c190886b19221dc44b28a430eee1ed4395432186423f72399c0a10146073c3838c351f621de22fac5f5148d1a96050809d0686506a2fac2190142027c2fa8a3b0d4a0cfc1a38a3f1f12292c0268b49149e015452b87331c3a2664406840507962f4c3434733868e28fc19f8219071633d42c88a53006606ec67446a58bea28ec10c86a525c6456c1c583930796290c09c83d7147d04e667a80911eda307c0dd821116fe030c15783890f6e055409c46a58bea23346488a3b014202747ee8229038607d40ff8a3f06ba0c547c480e319d2292c52786878b22294a2fac21905ee0d341d192e3119a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fba4a5c04f27d124be0028fba9227013ca17490f809e492a476c005009e4cc2475c0051da51fe602787f891bb013c7b5402f809e0014017486d800a013c43648c3800a24ba45ec04f223905c60278170916f00140279204832f001402781969157013c0028ca8914b001402789f4876f013c1db48a3800a013c76e488f809e00148214877800a43da438c005009e44c242cc04f000a36ea425c04f000a22da417c04f23a90ec602783b0905b00147b24829800a40fa016c005009e00b2055c0050155029e02780a6904b00140278a3c9043013c4dc481f809e3cd240ec0051fd5203e0028f86901300147fa4801809e001479747ff809e001477a47fb809e41423fbc0051fad1fd6002804f1d8d1fce00287fe801b001400647ab800a1fda3bcc005009e3cca398c0050ff51bf600287f48d4b00140278b6c8d43001402788288d0f013c00288248cdf0014027882e8c470014027881e810b001402780848af7013c4004573809e208202ec04f00b915be027881c8a2f013c5c344d5809e2daa243c04f12e111fe00287f2882300140278c428697013c5b842f59b923512132c0eb002508a6027800513a62a6453f8adb16323dcc558421b809e001454a8afb139629ec56b8f731559075e0278005153e2adc9ac89df15c22a1410d8b3682e7001417a407b966a2c24339853700f504d637884d51ea9043e2b7856480fb46b42b9407b95a62b9c54593191579017e9e78ad2807b2b4c59a8abd0ce614e201dc04f000a22bc1758b79144a0f745db910d225e13e47638085017602dc43d88d51c460e14136900e806f18ec0b9400580be001401d803d006e19cc511807b0d621d2c6378a2a806f00ec01b88c3129a21c403d8a2300fa1a1c03e88c3129a229c02f810f067e0d844b4410f80be00143d2407d93fe0014606805e80f72534438805f000a00ec01b87a10f4a1ad435e833f145627ec6908a0a80bf28bc02f8a0300f628ac09a841080f7017c501807b143e04d401d803d1c0e288c2ce85a114262d3c507407b80be280c03d810f00f904d61a48a0a821f001401d8037007a306c5cb8c5118f21ac45138a230e8a1c743c68787057a1ae44fd834b045101ee02f8a03007600dc01e85110a5a283c0878c1b11da2e5c03d847f18a231e42cf8423144e288c509871d16ba46b435189ff24e2070c1a2822713f5043e501807d9306470c505407b806e00f4476847f0b3e108c2b18a1280f30d7c604405f80be285c01d807b00f201f450f859d142637545b184430c3a118c5ae8c5f13fe1a8413e8a070f6a47b4513407d80be285c03d8079026a408c002803b23da318c51387450e9628ac29686b7202501e602f8a170076283c2d0859f143e284c6ea8b630e6a187431d8c99021e2d742b189ff0ba618245198d8923da0e6403c407b80be285c01d803d144601ec50785a1143e375439a863b021e381a03dc05f142e01ec19f8dd516c6119479e819100f904d619f805f142e03f40028c05021e068431e81190cde121c2c5410f80be285c07e801500fa2f4c09a407d810e282c674862280f700f401d8e0680f31eac50340398e623a2a002c00514661a940028a33141600f41e889d11f050016505810f13fe00e4517805f142e00ec01e8005142601e4703833f06a60d244fd8a0304b615ea03cc7bb1416043c4ff8039145e017c50b8779009e043c4ff8a23000a284c01c8a2f0f76282c01d8037135200f43f585170f3a25f44c189071822306c5cb8583118631443c98a270e3a1ecc6598a1b13f6177c70e9161044e203c1c58faf03860c5c2668d2e800b00e43dd8a0b021e27fc02f8a17101200e4517803d0076381c511826513062e5c60d86fd1162043c4ff807d00f600dc0028079233e27ec114822711860b1c3ca867b03ae289c42c885d0f6a21cc86683f907a20e4c1be4809941628bc3bcc33f06a60d244fd8a0304b61fb237ec03b007a34f462686fd18f2288a37ec10f13fe00e4517826506a60d244fd8a0303d236922bdc59d143d043e0878a0a871f1afc8d0410f807228bc01d803d069e043c50f851714561f9c1c78a272236314228bc039145e104601d803d0e9610443ce438f807228bc1a78a3304ca25f404d87b5140d099601c879d145d043e01e803b007228bc1a786490fda043c4b488a3172e31447c1410f807219243f68f8300be285c01d803d18a22e5c4d190231c9100e602f8a17007600dc0878a2300720994515842b18ee28cc4a687e510e2229c5058a1f248e26c44fd8a0317d60d845098e2f071d099601c810f144600843f48a0b007600dc01e8c79129a21c44539247136227ec6e58a028073043c511803b007a27fc28b8a2b0fd2282c50f857b0eaa289c63c8021007600e44a68b97114e268c3da8a072112341c80e861d1436280c1328c9a8af719cc01d803d0d662e5c4d18da30fae1bf40094517821e288c01d842b0e9631dc5198b970f62268c5058da3140d043e0878cd10af6145a37ec61f0df9145e4ff89fb007600f4505834d0a2e28ac35a8bc501d6004c3bc8c510f571ed451347798d6a2f1450f89ff141628cc4a28c111972176437ec7b71435145e01d8037007a1d2c28b457b821e27fc66889fb007600dc01e80211456282c3a5834d0a2f1ac45d08d20821f33444fd805f142e00ec01b803d021e287c3f48a2b1416) (ReplayFast.packedGroup 6 0xf743d6879b013e1e4c54080c1163a2c7c5e68adc88d72c942a4864928b2259455980c1163a1e4c54089d715ba51c4339806316d21d542358b1f072627724b2c6490a923aec4b28b250f26030458e83630f4e10ac59086c10871259675d864912ca1ec4408496580421e4c3d88eb6902b20543504793a1e2329c3c98aff01822c745908965164a1f945f58b1b161a0dac712919492cb2c84060842b16391e4e68e8aef0f26166c58d4793a476441c59080c118962c723a8d1a90fb103060608adc8a2741b4957804d0bce10e2060c0c116421ad46688a8117022c9464b8bc3188a2a6a060ccd115022e043a8876f0fde1d2c060833f069a3a6c54d8aef00da2fa451b8b0c81831d445c0876f0fde33444b28d3d18be41b41b18aef00da2c3422b86b103ea36fc5c08b2519a22a0416687510ede1fbc4b28d3d18be41b4577806d161a32b43f184570d6207f40fa87950f2621e4841864913ae1f644d189a712ce20343bb8d15227e100420391130992144c54d838b12d213545e380910dfa03a406580c092cb2e046688a81059a2c944b289a1231e2c7c6d189dc98df1fa40854c5f8e962a04559947103fe36344a3c9470fb131164eb8ab328e207fc4fd4b818f62004c3a887e50f36027c6688a81188a2bbc5c09223163531166688bd097031e6c3a5809e8ea34d0c5408add17020f5c4eb81ff0ea22c944fd8c0d15351d4656e8a81068e1e6c04f8c450ea12e065598c6d1536317c5928021156638dc3d6872b15ba1e6c04f8a8118de2e040094c6f98be31ae3d88b2498bf2acc71b8a8115ba31bc5908c6d15364e5c75b8c578f6a2c7a627c6fd14bd311617583dd1b19310e3508863040d30d650584d489170944127848a98531ecca4348e591ca1a8260fc35d03d64462604c7e918d920f64b289611a7a2f9ca42418f831e20f23c1ca930f062a625f4c3691705256e7c485f4890b0da43d3843f091a121238cc57312b61c625f0c6f515c12f6e321923886631afc1984bb38d7e405c198d44b182a0cc23e8c0e317161f4418c4ba18e961e0a5c4c1ff11c12e1e037947897030f444118f1286330d9418c4b7f96222b6c53f8bcd16252dde12988a28a5f4aa4862946d0a5d2dc6042888905a1238672f8d432211136e071835b09b5222e35c865586b24712277c969080512a634390e287fb16240748bb683df007c0f7421f8f622b22001c31f0cf61d2c10f83fd1a26000c4a988271a7a258c88a43fd9342268c69e896722290c7e33d874b25621f5c4d0899f1a7a209c35584ef1bf9087e3a5888b0caa344c0018955104e26544b187bf1d2a1dca001ca5907fa05ec35088630cde23dc352874b1bfa4d5c0018993132a34f4626896719e21e743ba831f0362087c10340038f821efc0a7826d098216c428b8003095119564cf89a31822209c4b387bf1bfa1dcc26086550091222e1fe8a590e9623ec47f88e10d0e222c3eb8c6323da30a41ed899f043e304441382cf0f8209b49ab43fd94b219ec3a587d9064e274462c92bf1342267c4d184c109de34f4608882712ce33c43e093570eea1dcc32a826d07fa087c23b942091c319ec470868702f618c44e8832108bd296633d874b16e2268c85f90cf053a29648c74b718e96259c5cb8775052a33c25b7c74b130625ec4b38be7219e1dd2535c72b14d52db61ac859d0b262ca412d8b12807307a41ac803922312dae3aa89e28997132c5a44b5784ee2d260a787fa94df00c43df4a6b9c7a2cea533cb4319be2cd2532c339066e07d47ad46398e9e18e2531c05f1a31297e382870309a9296e83e848a94b3505c4b14a578b92171441685db0add294e169889e949f234c60894591b321efc3e185c30b821c3c3868141082613bc02e807694971cc43504a4787424e52521ca990a7a2a6a0c1cbbd16f6060a4b5c91f132626842e185c1144a25aa51fc591239528f61a0888f114221b251dc6fd09a928de2c88afe935f1a1c26a403581ea26bc1eb874b146e29fc0ff83471a2200d43ec4a37a5fe28ce3a581ff068e385c8ef91a51342228469e8182945f064c20349af95b62b5c2c88ad88f4726bc0eb43678d860d9c912400180421e8c000809d0c52275c2338a9a8f47274c58c8467153100061eb80010fb64d944d08a9b197e14f42c0845723762a52000c79b00020f5c01087db134234f43d1846715364aac8a791072376493a3d1cb37164a2a9c339853d0f4528ae339914e928f26843ca8946893710ac542439587da18a41ca8b2086af02747cc91e91aa24f62002c0050935013e02783569237013c48d45a5809e1692513c04f1f5d288e0278ebc875f013c1d746c7800a013c3634a1f809e315a50dc005009e44e22bcc005009e15e250bc04f000a2eca509c0051ead1886002804f0c41122e027800509150d56002804f06a9283e02780052149282e02780052361088e0028222940f00140278cb69407013c002913293ff00140278b8093f700140278e9893eb013c0028e80937300140278f7288d7013c002846a8e3f0014027871e89e3001402784f08f1f013c3c74427809e001421349a9800a013c6464997800a013ca2e4973800a013c6e6427f800a013c13f4377809e00141bb4089809e00140444971800a013c8454467800a013c233423f800a013c11f496b809e475a17dc04f000a0bea4b4c005009e)) (q (ReplayFast.packedGroup 6 0x32c08b8a010116165c56f834f0ba6091412590810d7e04143ce8b2716362e1c4be86730a7a0b7446a424b8d8a0b6412542458f36045c500834f0116165c0e182451dd2225418482dd8f6209ca122c34f1915090e3cd81171402022c2cb8adf069e174c5a28b8b1b2a3ba20bbc0e102be3a3a08bc08b0b2e1e6c5a28b53022e2a0c0b2c04b06ca090c8a441178f362d145a9821902ca1e6c5a291490f362d1407185670ba6022c2cb879b16a608645ad8b4501c6108c221843f164e045c774800f062e070c0bb81a5984e1a3a0bbc6751ef9045e593879d1b1225f41c58c5d1755022e3cd8b4516a6045c0458a012292038c2b385d315b6108c221843f02ee2c641229301034a25f40e18c1126ea45fa122c04b06ca090e8348474834b2c445588adb06921e744be8c5d124e1a3a0bbcb1101c6159c211800f062e4cdc0e1930112fa317434787ad1f81022e55882e3068a06940458a7f16220b74588892703fe05da113c5731111022e0458ab105c60d140d28b11044e09141218b14844f032c11342458d8a108c55882e3068a069458889270f3a25f462e868f0386089c2b283030ba605dc0fa93e305b22e2c6c48b1882ef0d143ce897b16f6260c5cb82e30d5e491419491891cfe13dc0bb8c3710821a82121cadb08462ac41a28e9d0f3a2c4c4bd898716f6203412293eb01d233ac121424595b6064c6678242844f2ac458782e3068a06941d7843f044e091403880e10aca184c58c939b15b5089e1718345034a2c442118b151d3a1e74589897d18ba29c43838226875f108c58883450f361b140828b15161a3a743ce8b1312fa304446382278f5a2c62045cab105c60d140d28b110ace032c16e804b0ac628441138497011613640388533048b0b64025834505c61e744be897b18ce2dec18481c3048a2b6c0fa89b085bb29fc169c1cf17f1089e2b380cb15620b8c1a281a5162211bc16e86c514fe249c0ff81cf05a62d445df886b113e25147308227171e46244b6802502ee13dc40a42dd961e2ac41718345034a2c443cd8b150f3a25f44bd8c1117ce041458688c7163204143d68ead2849069622190170ace28442e980cb23421adc58a879d12fa3044633840b1729045e3cd8b4516a611bc08b8165140206945a7876f14fe2c3c16e87b126162b1a16ecb11039e0d444e98b0f16321e744be898318ba30446338c1b048e249c7858bdd1d9e0b9c1748e85084e42ea123c3a3061a3dec065868f08462fba0d2cb15022e29fc56d83530f362d4c5a2816514021e744be8c671822274c16e85671422158c0d285d31622102c1d7824685bb045c53f8adb06a61e6c5a98b4502ca28043ce897d18ce3174211844324ba2c444c8824282cb45241ad8b8301c640b49bf899d0ace05940ef843f00e1091e60885d316320b746cc824689271ed4589440b982a384c5fa8b18875f1a8c0e18ccb0f622b1a123cb1304871ed456341a583e2260c60d897d18ce31741a9879b16a611bc5a280cb01c628047b481cf13223e84184830d0f2a0e841d787090ed5045e5a9846f0f362d141af804b048e1b1435f8b15162206940b3925701f2486c08b81f50416038c06c8adb1402102c1a792451c0e1d343a788e508bd0696121879b168a159c1218b53048e1afc362892f0a421e6c5a28b4701c6069450040a58392029400688de834b038c0658b11161e2c54586804b13a611bc56d81a5069e35a45b2897d130631746088c6711a6209c4b38b972646231c0118b190ac62e2c24992b908162e04538910b1dfa2da4310c7471bfa4d5c7d387750c4202925c0cb150dea2da63d68b1289270d7c04cc20b03b202640e0424396a624bc3cd804b06be2d1421f843500e2124c06c820b03b25064121449386be4322123c92f0f362d145a98493048d24be3cd8b53168a03849bd892e848f012c1af8285002a08341238071087e125c26c856289271e6c5a9804b06be2d1492b80f92436045c8d081f50416038c58880d915b6280421a834f20f2124a290c79b16a6012c1af8b45052604145c0828516d2005407c8b64850b012c1af852100e2022c21a824704164ae47804247848e0a141244521887e148424b4b81841a0924155833496d31e6c5a28293034a2d4c3cd835f00962d1414989d30f6e03e4563811715b611d43d783d1019628041808b19069e08fa497c35f1d1d226650584068f271b1444c46658b3a2c6a04fc66500261e4c54080c1163a1e6c4eb8b69013e2c9456e9463125e2a6c0e782e5069a27d2497c92f16362da459c8b2096d319943c98a8101822c7456e9463179a2c7c51bc7ad189525960e782e306860c146f78c670e26088a4adc707059a3c5a332c7b515ba256c54d8b1f0f621994592495b8f620304a3b8b1f164a1e4c5408b1d0aba2e444ca8b7515b924be324879312ca004c075892f164211ac57f86490f260da44ad49698bda17bc4d749658f3624bc04f8b2501822c743c98a8115ba259454d87b528ee3f224b2cadd0f3624bc04f8b2518ae19963c98a8101822c743aa866500c62aca497c0c1163a312c2358aff0c922b744b28ab312d21ec449749698f262a041a68a9b1b1e40c42fa492fa8c6004c3c98a8115ba0b340608b1d13ae1d2c6158da31346269c4b3880d1a2a1ddc385892e92cb2b743c98a8106360d1c62f446b88d6259455987b10026) (ReplayFast.packedGroup 6 0x10760178b0b0592015404f853701f62cdc546811f154e107455f82e31f323ae220ec31b005e0b2408f8aa701f62cdc3758b41151a2c2c02a809f0a6e192423789ef1f3203cc20e8c5d0a3241cc99190ad085203344d48ae8883b19cc4a28963133e1b9479d87d70fb218b450386871a2a0b3447d8c2486af145415286a485930d5c1b182c9009a107407e8f3d16c6375419c92571bcd1076017936283bf077c0ce4357957e03ec0178b0b28ea2bec59b8055013e14dc2cd8591165e2c641648a8d06ae2a9c205cc0d0fd201b21abc1ff0ce60d0c4c0884a85932bec0178b0b0b222c642cd8b2f220e01b2161c8770d1d077e31188548267012402e88fe813b37545b1861d08a2357a017c02f18ca1b0c87887ef005e43c463286c31a3a03ec0368c2906ad00be0998d8f013a077c3db802e83bf4da43f492da805f03ec59b809d0dd62a9c57481331b1e0d8c5e1854907de00ba0a9c5090672021e0c88086805f027c54680fb163200bc57d86cd0fd2366a017c0fb166e27bc23786c1168246e401789a0813b04cc1b180fb0932038c6d2809f133a077c0dd8ce9178e3db458c809d01d20f2c29e91d1134232fc2c091e90eca12148d6856a826704cc07d815303021b043b3415395d22a3455f81ff01f62cdc553815313621b048038afa82672afc3d38369154e0b8c07d833f26c22a3459b8a53171d03ee161936108161ecc16481330f522d041619361157e2ba407d8b1914664e22161c133058610743d492af17d24da220ec2c901f64d8a205cb3d059203ec8f489d0858704cc07d8b1905921edc04f87a9168246e43da9302826703ec58c82c9026503ee2058a8d05861ad45e28b2f192e1e9c553833f06c62ba455f82e323ce2e2407d440b994e0b0e5a082c915f62ba42058b2f0fde1e8435e8f99151a488c1618ad5107a3ea2205c2c900d90ee6225810a859341b455f8d1d01523a6c5468153154e2ba419f81ff23760b8c59788e1164a0b2414993e0875f25144b18c7b1c9a3bf43d58fe0866319cc46a887f14c222346eb894512c62554885840d1122393477e94110c410c0e3da8ad4842306ec10842dd96862cec59f867b0e8e2062169cb5b0f390b3e20e869c852b21d43524245891a15aa0d2c6f712a6264c7c9417782ee3ab2066c0cd019e28ea0bbc1770f761fbc65387b70026487407541778f42522c756411792fa25ec7218b7b121d028e57283491575022e9de8af080c30064065860900c20e2c0b08f910ac640a41de83b920ca3c8c3ce897b17ce022c2cc8aef15ae4d34561408b860240f454c4061803218243d68f910ac6419434a879d19ca25ec3d88be7266616645898b15158e45d456d40198f362d4c5a2808b0b2e045c500801906a2028c5958061164e05dc3ce897b17ce215c8dc8b1a82ef1e6c5a28b530116165c0308b2701462cac00c811714020d44774879d12fa25ec6088be7202e174c6cc8b290f6605da030c08b0b2e028c59580190f36045c5008351168a073c6138061034a3ba4383897f04961a4c2e98546834b022c2cb879b022e280400c83510f3a25f40308b450496032c6d68eb5163501863cd808b0b2e028c59580190432045c3428a0106a2309c6cf81cf0f2a1a34383806081471e6c5a281a50146091477486f30ba6045c500801906a235ca122c61313d9028e0d285d30f36045c0458597168a2d4c05182731b521ec400c879b022e28040458597164e073c3b7835113b62d4c2378ee91b1235cc3ce83ab07520e8c38889830ae6145c60d8889102642e2051c1a50ede00643cd81171402022c2cb89db16a611bc5a38b45048a0a5459480a31dd20b3c6d48b26859f19d42ae89371282346444d8541059d028e3018b1b0a7a159c2118443164e073c33a80a2852b1eb400c879b022e28040458597168a2d4c14a8ee8859f073c1a88309060a052c1d483a301a620cc41c8877110e205c2bd80250e2242dc639868c852b0d446d48b27112a27643da8aca848b1e6c08b8a010032022c2cb8b4516a6032c0708294834b06943cd8b4501c2032c00c81171402022c2cb8b53048a2ad4171829584964f84593424b86a20b4a122c79b022e280400c83510116165c10c879d12f62f9c4c18b9701d62b2c12283cb26d607d4678820a848b1bb4105c7b5165106963cd808b0b2e2d145a9856b08862c9c33980190f36045c500808b0b2e2d145a9856b08862c9c0e7842306a206920ecc6c50a52125a0bbcead28b501863d68ee88033022c2cb879b168a2a0c0bb85630f362d1400c8b53087e01c4070808b0b2e2a0c0bb856480332d4c3cd8b450116165c5418177202e012c08b8a01168e091477485650ac6108c21a80d903b200643d987b504be2b2c75681c10136082c4cf90468033099c5938a830f362ca40ae86750496018408280191635092e0fa820b156a29c417183450af9006659486751506276c3628b2b14320bec4a2896312fa3584963918f1ad2114414a82cf003222142f185e50a2d09163d7879b02ee2d14045859716a6405c593811716362b7c3d687b1165209cc565867504870f448a741778116165c3cd8b4502ee0d7c55a82430c062c6c29e8b5306622c9c08b8a0105c62b7c3398b668487022c2cb8adf0ba61e6c08b8a011dd232e44c683d71b9e2f9c2bb41778f362d4c0258b4502ee43242b0824300de))) (q (q (ReplayFast.packedGroup 6 0x47c0088a7d28820d34643842506ed047e65c899311420014883878480e7001458180730f522c1c3a586f7259627745824073997226544b3800500e62c0c08f82238f522c1a08fc0050e960c9c68a83d714fa4abc55740f987ae2aba039c9931b6e00143dd86851aae35248838a7c806b0b2c3f14005823e03e4002806d006a03e4039811f0a92088c1ae832b162a2c4457694430e0e10b404f810322c2177c4c98db712123f3451a855e865700d407c811f0a51088e01a854900aa03e43dd822307d90896057832a8447027c2ef80f90c5214cc3da8224806b088c039811f0a9203e4502800500aa01b401a93448447047c2a480f9000a03d40368055013e177c69682230c5236c4009844b133e429a225c5df023e30446cc85910f6a2bd2111c005023e01cc07c80f500da152402a809f1a5a177c0818a05093a29fc3a582cd2596004c1118907182238741c580910272032c1e5855f0fb211ec6d94223823e152402a809f1a5a177c3a592cb002629fc1668963231e124a08cc06f28e503e60028b3900e501d60d080f9023101ce0398477023e1eec0028d8f0fd201b48e5859107d901ce00280750fd21dbc0398477023e1eec2a48d3300aa1e8c04f86730a6e177c11187c30436264c21691c880eb01cc23b811f0f76152400280f500da015403a898d17ce0e5493f407388ee1eec8a98005151e2a4c23b80730a921fa46998055255629cc8559483138a2772039c477000a01cc54f8a8f15262d7c22587e91a6637240318a728897047c2a493b3089501ce23b811f0f76152400284d900da03d49d9807289b3001423b8031023e1eec2a487e91a66015477c92a50f46027c3128fc909b22e4a2f5cd9913f111de08f8477000a1ea403644778bd611dca21809f0bbe047c3dd87a706d61a4c11445eb88ee510c04f85df023e1eec35e85eb0d27164410d45eb813e177c3dd822888ef047c2f5908d178617ac35e86b52886027c08f80f506c634b4236898d17ce11dc8dc8aec88ef11b44ca8967132634f42ef859114fe1b54166874b07961ddc19a8477196917ae5e186b5023e01b400243b98f6a27e208fc005023e1ea41dc411f800a46ec2f58013023e3474079411f8a921eec8a98c3b023d17ae00291bb1a3a17aa310c2e307ae4ada2f5c7bb0a9200142e58055013e177c23786490f6a1eec8a980311e0e3b342f58fc9151117ae65c898d17ce26544b3849b059a10ac36a82c107b60f6468a8d6b0d0e1ddc38690e28b9730ec8dd811e8b0300ac013855e8abb2ab453d938315e913661718a74893b41b45764173914605ca235c58f124d001600287bb0a9211ac1ae8dcb0eca2462235c4d908d600142ae859b093a2a522aec00509b217a42c09443013e187c6d8801308d60e8c6b687b5093a15722c0c4d908d63e7400245298f7628fa235c00507cb1eeca2a400589b2152423584d90bd214a44cf8c110f7e187c29b88d30b82130c3e1827b0b8605041f286850b02172c29489a11a7a24244cf84d90c3e14dc2d683e5000a1eec2a485e90abe166c0138cd1155a2bdc53d874b149e41722e5c3e5000a13642f487bb0d6a166c6688c9704351606015840f00ba237c2c0452989b2001429445818b3610ca2bec0b1027e04b22aec59b262914ce3958d7514dd0f9600284d90a920f94235412f825e211c35243e587ca14a62cd8aad1cbe2b5a1f2d443013e17a430f859b15ae36c42948012800b136468e83e50d821dbc2a48055013e187c2f485330d0a3a6c19f8c97288a157430f85370bd226844cf88a11822234c3df8e1d0b82170c13d84c3028215dc00289c71526250c35d40058c3e0e8c1eb89bb14e62e3c35d80050add15de5478cb91555001625380048abb1ed4269453389b2347429945478f6a00c2299c3e50d821dbc2a48055013e1eec2f48c970f4614cc01389c7137e44dc4dd45338ce617a430f94450a6e14a43ed8b5f044638744c9888105c629d450b8aaa844719cc1d183a9155629e41718343039e235411145298bd2267c60885218f6a29ba1f2c54900aa027c30f87bb0bd2042c08f823922a60b8c07a849b068610ac3a581ff171235dc4ef8d6d0fae3514387870d075626941f183e514461fdc76f446b80aa11aa26cc4d90a420ee49f785218a92015453684d90d82276c5e18f891a3a2b7c55a8369150626e454e44f7918623ea26cc5490f761f2c26c8ab51b9610e226cc4d9153a2b7c4ed83d723020edc4fd44d989ee152402a809f09b22cac35a8c9689ef2b7c5788549164e015404f86730a6e13645958fb3194e10e45418daf156a46fc1a3894f13b9136626c8a9d0f761dbc2ef854922a21eec3b787ef15be276c9a18a8313722ad42898ed889b31eec3b788fc81f703ec017447585ca368c8b689a1133e220441385370b7e09c4582444b954232742e5441d8f6200ba164c4a70942093c51d40fb8fca439c01090f1181a1ec44d6402f859203ec8dd82c91a3a112c17b802f00aa2cbc9f38b0b013e14dc96d841d179e3ea220ec41d08970b2407d86c1192e2a9a20ec2c901f61b041718df481f70b240178b0b01f62cdc5a0841d165e01542f58c210896027ca2c89a1023e1bac6db88f317b9112e1648c3b154e112c8f882c8883b0b2420e91f10592107461d8aa7089700bc5858055013e14dc07d8b37157e0b8c3398ebf0e4d) (ReplayFast.packedGroup 6 0x39745558abf06d629d41b48a8f067e26fc8478695155a2f4455b81cf0aee1acc1cf83a10d760c242ad8aaf000a2afc1b5836900aa1a545568bd1156e19dc33c8a75151e073c371868e8cef0cfc1b48a8f06d629d45578005157e008407d8055211e1a545568bd1156e073c2bb89bf1cba2acc29b8abb15561acc1cf83a10d760c2486a89710dc642b4347867701991b8e5598aaf000a03ec55f802115762ad449b86d597ce3cfa35dd0d505ce0bf44b8855f1216451a359ca8f14ea2abc0028abf00422f4455b81cf21aa2aec07d8ab513160c341738f3f039e14dc4d0899f1b6e43d47d188d3215a1c2c4ff4577955e001407d8055157e224c5f3857689e72aac5478aa91c3e2ed4392429386d629d45558369151e1e843598abf09e61aec14985d315560da454783a30f8626345f38c1106d603ac00987b51572134c5d181768d771fa455d832b19c513ce1b48a8f1556000435984f31a951ace359879b06d22a3c555836b14ea008455b87ad15762ae4535922c8d671e843e48625a1421592149c7a1052615942b187af0fde189440d873f088a40aa312c625156d1a563dd869381f6166c55a457780422aec5598f3f1569086e65c8c7f043513ce0108abf194e29d455989bf0f4e1e84555833f06d21fa45478ab5211e17642bb8993131a225c5f388d1043613cc0e78ab689e7070c78d84d284370e8c643901f061a1e5c17385c30b8235b409f84f3043518960108abf15561e9c1b48a8f07461e843f48ab5067e329c53a81cf202a1c4c38886251566423c2ec8577190e264c4c6879705ce0ba444b90f511a227fc186462580422afc0028aaf0d0a1ecc24846218d0a1eec3b782388bd7111467e45dd980e47e22dad0b5161107b648f899303d915fe5e4882c82db10040b6840885bf25ec5f383d7187233044c18b9722f214a415882df0d421e541778841064a15fc078452986a607fc3ce8b7d230513661d386e2893b067420442578bca178c8dc874b1342267c4d18d3d182222bc469896710f2420c75184d5114621cc47786fd0b920bcc5e7825709561ef4273877289270d241eb847b0c96330223dc9a7101a428a000c00101f511de1718f02884b46b480b4395894217742e041f792f62dec5f3897d0f9e07dc01d434b8b424c52114c357106a32e44c988970746086c00382e701a60c1a10dccb9131a23443ed83db054a0e8c1ab86a1108e20b42e1857d1e6e0ba409641d783ce40820b5c7bb018205ac3b2836302d62aac68e81d682ff1eec17b836f01d605fc6e5899f146105ae0b580c104fa004c56b804d0436027c3da80c115be187c0028ad915c6419c33d87551556457c2f38ada843705ac060827d19c5075e060827d00261ed453c81ff0686030457190671bba18740bb894d0b0e229c5b0416b994e2b943dd800515b2030478387ef0f421af413e80131b1e2aac171816b0ac6174c4c4416b8f763c1c791816a81831eec00081d704363c1c0d280c115ad06969578c6f1e290306000821b03ae1eec78392af01e6004c3db87b515c62b9406081a50dee3f1c23792a7107a3dc20d2cb971a7a268c0d2942484373d4c0ebc00100222aac0eb8a790686086c3b787a915c225941d48a128437000455581d705c61eec78380f300261edc0b5c0c10f6a05aa0ebc0010f76441c6688f0682d72b8c7e38ae5138e05ac314807315b505ae37b9425179e35dc2da899e80e719ec30e862d0c5606942c28d3d1102114435985430a8a0d2a000c47b0fd2363c1ca816b08f646ec00887e90f4a1e8423b8493013e000403985d3021101ce1d182f70f7632e410d81d7132630446db8621197a29d40e780728003004423b847b05ee124c04f87e90f4a0cfc1ca816b23761eec21282e307ae00042e981d7145608a2212c3a3156e29d44df8aad15623bac33991fd1f9230ac0e7862912921c440398cb90bca1354343811f07b626844fa8db71b860ba421286fc80030bdc11180270001124e3f487a119f63e94390447b88ee0e5407989dc872b3474883847702d61eec03687b3072a1ed4009833302fe267a23bc16b0f7600c45ba898d17ce11dc883844b9762498ca1283d708960e5223bc16b00622dd44c68be7132634f46db82f708ee46ec766842b26b911de23b8d57150e5214950447796625214951444b847247c4036416b99a21ea41d1864905ee05ac07980130f6e03043da93b3089611dc4f18a87069a0b3401a90eb0e1a11ec4cf89a7182220342f59173227e17941ed857b10aa067223dc9c90fae408c5894477a81e4e5c4c9898d1a7a2f9c4e4948514fd112e3d480f4885b0e8c4c989a119721f0408f85e514bd0cae0bf88f082d71ea407980130f6e00443d480f300260e8c17b87bb018205ac2e98cb92002304431482290c42262455d416b81e6004c6a9832b02d62aea195c3a305c60f5c111802913ce22744db42239e4a119a008c22300210b2e1eb89fa844733440028ad90446001453e82f70ede4e5c7239386802300143dd8d49220e0014581805515fe00442f185e515b20e8c4e782f714fa51041a68c2b23fa15ec26a8839023e268444b8d7c823f14546b5868680e70d343398993131a36dc44b8d3d17ce109418286e50a2a0dda008c00500aa2bfc56c83a3139e0bdc3dd8cb9132626346db8d3d17ce14546b580730d0a35243f491bb15d6)) (q (ReplayFast.packedGroup 6 0x2bfc577816522922a04308800f03e21a240fb8ab287ff0f4441483ff108e145c134907088f70d6c00792f3248100ee61c82eb0076001c3fa422b95ba0f440878b1b04560e4c7e787db08f636c235dc09f1646043c58d85eb1f191ace4cb8d608d5f038c99b466585d21cc2151c2a315fd132e0878b1b013e2c8c2d0901715dd109671f91548547027c591810f0cc905e61f19176821f043c3a68dd5099605e2149c6bf2749096e35082f30e61043e04f8b2313e6043a0bcc09f02f22acc087874d1646164c6ea8b0c82f32c8412d8a9b021e027c591859f15de164c5868add0526261c406897b16f62f9c1a4864907ae33048bc8a1b00ce05e4203852923060af454081f506ca394212dcadd09d22b246358add013e2c8c1a4810f13ae0a8a087c09f1646043c559842515de1d346ea86b282bb265c357410f813e2c8c087917115b9043e56e8aff021e2c943d88ac909d22ebc54d410f95ba027c5918aff06922c843b386bb04b625f460883d70c2a260c4eb8c4d01122a6c39d810f0f7e0e945cb815d0de62c844eb8685241203940388cb309762a046ee8a26821f2b741d28aff235a19244eb8b490976043a39dc09f16462b741eb83490c92275c39d897d130e1e24608880d22ce1f0235dc09f16462b741eb83490c92275c56486bb05d60e4c3ce897d0f12304445790608ecf2b743c283930ece2b223c2c78504ce027c5918add07ae0d2432489d70f3a1e264be861518222d2c3fd4767813e2b7418d876715fd1e1604f8add06362bfc35d873b0ecf0e2c1d18a9b0ece05763da815c8ecf01ac39f81eb19660db239dc09f1b262c8a35dc09f16462b741a4880b1591132e04f8b2315ba2acc1a4947118b1109657f86490ece2c842128b1d0ce61cec35d84cb16491cee58e8a3716411aee04f8b2315ba1ec4564946309d21aec62c4425813e2c8c3b38b2115fe1e1437984250e761ca45928003163d10962128afe8f0b10942218add013e2c8c0eb8a8106a61a8c56e809f1646070c0f58a9b1f2241bc6b48b25019625f41d18dd283af1afc0eb476795fe1d9c58e86b708860afc58f852d091e1144115809f16461e744c18b9702211d9e3a68aff01ba2c94115809f16462b7432489d70ce61e744be8c1109961d9c3e08d890e261c443fd86150f6a518a3b3c6490e9a2bfc06e8b250ce6132c56e83931c41132e04f8b2304561e744be8c1118ba1a144eb8b1f14de34c466f8f0516ad0576115809f16462c7456e86490f3a25f462e8c11206a027c5918b1d13ae2c7c0ae8a6f19be132c516474f86e2362235dc6bb153519863c486610f151d36115809f16461874631872728c61ed477d4727813e315459145418a822352392c2e322191c860bd82a111551c2629686b70f0d1b8e921867b0dca37743768e4902f6281a36ac22b04b51ace2cc8b0c8d271c4428b422b8d261acc1158aff0d762b72361cc1701191aee04f8b2306a60284540422b8d661a4c04f8b2315ba08ac4f946b3813e2c8c3598a8106a62b72359c09f16362c8c7c68b1b013e2c8c7ac81650d251a5633986e514051a4e54d809f16460d3c56e4679806e375233bc3d50d49198e58d809f16461684577809f164615de86d801889d30e34172836f013e2c8c1a794630c42368c8448c39025e100c200806714160a644198623125615dc4be84e918ce22bc319830710022d540cc9048825f0e3417288cd1196225c457830706fa2d5414f8175016204fc0974621869e31222bbc09f1ad22c8a279c09b115113a627984e88ab7220c16844f3813e2c8c1a78ac905ca0e344be8c67060e261c406897b17ce22bca3186310802100c5aa8145105202c482c44e9959225ec5f39088873f19fc39842a38d8e225c45091630a9e21b2149c09f164608ac3ce425b813e1e74591422b813e2c8c19f835306922a0412d8ab2843b03cc53942098ce631e41518c4283db178c0f6404784122a3c0238aaa841308ac10e8be90412060436088c50471082610e8be9156e038c1cf822b0d862aec33991490ace174c3e8842319122afa023c39f04561e7c10e80470d7a1b0c7178ab715762ab40008ab50c422afc5f58e251561011e1cf822b0f3e08740238e9b0d6a2aec0008ab50fde1d2c104896117ce3cfc04f8f231c29011e53a82f704560e7c55b8047157e3f247b48ea115761fa4274422b843a0a4c3d3404780421b341cf8a75156e073c0108abb059a1f9455a8d53043a1d2c33186f3008e3cfc6f2809e808f19cc3a589a1134636dc6488d3d12ce1a3c1158c7d0eee108c0238e3a873f43c460687a1155629d4547839f155a1b0478a8abb156e3da455f87b1073e2ab478a8ab7181a2a3c8788a75039e2aac3d086c115760b343d2833f09e50e7e1cf8ab521e2156c55f87af1566008455d846f0f5a1cac10486d512c1156e6068a8f21e229d455587a10ab61ad455d939715720cac4ee455b843a1e8460690f108de1b34248839f09d303ac4ee439f981a2a3c0008aaa843b0e7c55b8aaf000a2afc0108abb01f62ad44df8aab00aa156c3a58673156639748478aad0a6e3cfc68e89a1133e268c4d38a751b6e242469e88f311a6259c40682cd21062904538868f0abe31dc63e85c30b823e9c3bb870b01620874274841328fe12f21cfc39f1d362ab42adcaaf000a1a4a1cfcaaf00aa2acc29b800501f6) (ReplayFast.packedGroup 6 0x10ac017401b883a01f402383d7003626844cf8897114234f46088051018e039407b82e319720d045ea85d3044503de3da80310de601f402383d700222a647ec8cd11b5229cc855924f171d039603e804707ae006c4d088a100a2031c3da8be90061031e3da8031000a01f4023801100aa273c582810310da1bdc54b8b0701521ea474b405180fa011c1eb801b133e30444d08d3d000a00443da8051018e015457f89cf160a2bf496187bf0f82453c72692bf0bca0e94177821e818f1ed403e804707ae006c4cf8c1116ea268469e8011018e4c1c54f8c3b2545031e03e804707ae006c4cf8c1116ea01444d08be91a7a228403e804707ae36746688a7280a31ed43cd8a6b1d8a1ea47f9920b0149006e03e80110f6a498c3ec84d31d8a1ea40bb40118f6a01f400d8011260e00443da805101ca509c063801b004200bc018807d1df2011c3aa81ff15c6470423e8347113e267c1978f772861039606387b500360144010802f00623be4072813915c503960288021005e031c3da801b006201f40088ef9008e0f5c03190dd064e1f6495f89b70ba626844cf84c10ac6088c6db8c11104e108c3e090350dd21a440a781ab1295031e3da801b00a20084017800500fa00449948b0280a310743da801b006201440088ef900fa011c086930680a31ed43958011003601f40238357160e29f45818ad90efe3822008c01b00222fac0288ca70f6a1cf404f87b50e5600bc018821a814b1edc04f405197d600bc883806d08de0304028401180360d5c05280fb00221eec54b8ec11a9102961ab8ad900362c0c3da8b05139e015404f856d00fa011c58080c70e562c1c3bf80e508de30ec54b82e30662150c2a283af18ba209c5388bb9014a4b12072c7b5160e1dfc3958b0100aa027c57589590839031e00d87b500fa011c010802f006233b2062c59b0fa901ce469821f0b81006e00d8cd10f52042c036401b8f62006a00ed2c314fa2b649b68aea803700bc668800500fa006c50680050f6a2c1402a8f4323d9006e00d801f087a206c2b380cb17d233447a286b50f6233445f485d3022600ba00dc07d1412006c66881808037031403981e1174a09743db8a09003601f4668821527e6025c049838908d20a342c2869f0c861ad400e407381ca03143db809f0f6200bc03e87b5008e01c4814844501ee08a4351856301961a740e181dd0ba61ad439580f5018e0b8c03986f7150e2ca41a1861f0612303ca1240739e5635dc59489db00e5031e7ec80c6822701f40238155007d039606287b7013e1ec4017807d1412006c3da806b1422063c66891cf01c201342b292090ba6057c5ed811b067e0fcc1c481bd01ca1bcc34f86b502c603d2072c07d0f6a011c063811302d5031e6e48e4e818b45542c385890a122824234401b80360314063906f0791006e07287b7030e006c0c5858686af001420e434da34603c2114c4e12451086e7959150838b329454c4155a26e05aa03ec7b700fa10720a8c02f004249e493e84710ef903960aa81590ac901f603e87bb28aa03940e2831b0f6a1242072c07d07ca1ad45e140db953a2c9c5418fc915bd01f604f80c100fa4abc3d480db15263fec5518a730f6a0b347ec8aa10eea20f43c140db838a0d740a891ad01b6481c072902882a301bc60f407d838a030403e87bb013e2a7c5708c0905822ccc0a88a850a8e2e8468a83ed107a1ed4598415181422a7a03ec7bb0d0a1ed401880c11df201f488393f122a60544225407d8d0a1ed40e2809f0636124403e413988fa2e8a03ec1c50f6a030434287bb22a6086c64d83ed0d9a1cd403e9185076600541f4813884371cac34280310c52272429989a1133e174c6db8c110ac61f04211838b077e356a0a8cbe702a107163da86630f6200bc002805504360714114834d00da042c6a4434d800a1fa463680c1152d08a6017800528b23d0c0028b051cd62c1c21c86c11d1a326c7b38d6c838b1ec40e2802e84370dbc02a86630f62086c017800505022c1453e809f04523d4ca378de1160d08a60028f531861086e01780050502040c5828a7d139e027ca2c8c31038a048c54b835d1f123a5a0e2c00515b1048e65c83a3069a26346b68be711a21d6c11485c30b82086c1ab8123094e07143d546638f6200bc00286631b962b643f48d0f0d77000454b4663805e00149578d488997027457942df85ca04a4440930e8547009c014830c8457004c569421f894e128451d410f839e1dac125830502961e3a04fc09f04562c7a04fc2df1536087c59282a315ba0e8c04f8b23021e2c6c36986bb0ba6124c2658ab3163a51dc3318fc915011aee04f8b2305be2a6c10f8b25247a2b72115c22b1c41150641082e90a8102ee05d87f48ad333c4005c2070362002c66a421f8456087a112c0b304490b7e04f8b23021e2c6c7c6809f1646043c58d8add0ad251c4559834904562b248a48b5d09ba445c3578a810daa1c9c31382de8ad308ac564809f16462b741ad873b15020d4c3a68d410d762c94151868901c611141c58d910ad11aee1ad822b15921d3435d8d408e9b08ac56487b10e762a0456e809f16462c740f8897d182231741ad822b15922c946e38c568457027c5918add04560d241a98ab315021cee087866289d3003c97992ac845708ac5928add013e2c8c0878b1b09d22a6c2ce85a10b2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3284028859525aa28ac57940518e962b6c5768927162245b439b8fa7025204941aa404d914603ea010cca70035007604d935e80370004002801a801b187c6d8400580a60da400680211f1200bc026800515d6165457e8ca700a1003600e800d118a01da006c01d1a3a0da474d800d1df203d402980010022004c02a809f0116001429b861f0a72011c408815103ea3db41e5858f16fd022e02a809f06d2007468e8e9b001a1cac07a80530022004c56c877f14fa187c3ee401d992e022c0268055001a03d400080110026007496789190ab90076045804d001a1cac07a80530002024421c80470b360072048c04d0121022e35e80f500a6022c28d800d009a1cac00880130206011c0628d808117013402a92cf001a3be404f80010022004c0818f210a72011a026c0010dc2013408580be80ef038c1b487a700021b84008848d205a0c548db856a801b014c0008011002600345f48055013e187c3d680c0801b004400980010da6014c045921d1a3a027c30f8103008e28c44d0899f134634f446989670212008407a810b021a14e42a185450a6e4b3c87489cf191e1d2c4888e4d129209d47d38779001a01dc07d410d9cca166c3398af2821743c43e8914882130da40008976820734740008011102208b404840c1820600ba048c0011db1022e000808b01821ecc75687ad00020044009802f0122040ea2c80051b622b62060c08b0022004c0008369018200bc00281771462267c60881031f12060402a8ad928b23072081c00111f9030600880470116004c00080530042030407a805502063ab429c846b2221022e0008369181a022c3d687ee81f7295c2eb85c4818b03143bf40a98dd2122c373408b800200843b2805080fb00043fe4053800202a4029807d1a3a008456f801100260f4476192fd134234f4668808a815301f4029802100022b7c008801317d6334402a8b01164e027c33985371d86368c4d0888105d609cc408804680fb0004054807c81b723344d09113080e30e428a81de81530004054805301b62f445788a83004203d456f801100261d2c6d18ed91342245464b40db800202a45808055013e14dc008801300a6008407a8a8306d22b7c16689db164e19cc77b83d10e96368c5e68c2b102226844cf89a5161e3ab469e888111a614045d08d7b14ca21e4841920105e6132438580e91146209441084bd032a05f2054c053000202a4060c8c50be902a6000807d9506014c01080f515be00440098a9d021a4252029c05300020dac4bb4053800200bc0028b010022004c03e889f1c060d8c5e18091153a014c02685e702ee05fa029c0010d823a6c07a805301b502465e1800100221b840718da5009a02448db824480fb00040028b0115be00440098c1101362a741b486e117d21e9c0268b270d82285407a4051804200bc0288005000200440098ad9160229f402a8e6d183a264c4508e010872011a028c021009a0004a3d805080db04a41c040518002006e0088264800303ec00280010036014454b80fb000a1eec8838a051a91006e07d800500022b6435d800101f61eec00d85cb0815006e00080fb000a29f44e78ad90022004c57e801b068e011c6c787e9160e015404f8281020601f200dc00101f6001456c8a7d0036011c07d800515fa0044009839307a2363c3f48b07059a100402a88c91dc6027a00dc00101f60014008801315b20e4c93d8c0c800300043f487a506d200043f487a501f603048838011002629cc549801b22de264c4508e0113e1006e008801301f600040608a930fd2314c3d492ab220e29cc3d2833f0f421bcc67d801b148627144f84001800202840548cd1000303ec0088013021600040798109259a08747158aa10f6626ec2b68011002603ec04f8a430c523fec036407d8e9601b612b92ca800304240858011259a01b40008a7280db004400980fb021601f4195806d153104363a5882282132fa4084410b821200440098be91279042607d8a2101ea04240088013021603ea084c07d067e46aa03ec0fb0f76004403e8109021a3c1c07a849b068e011c6d2868901c646dc14484850ad5043607d87bb00fa3c1c008801301ea042e1c983d10936256c16684010582208a084c07d015303ec3dd80c122a501f607d80a90182069401f401b80da1fa43d2801b06c6011a00dc7e90f4a441c8dd8011002603ec18d82eb07ba3f9c0848c110ba606047574011883a004400d816a80a3030407d40118022014407d801b15261eec1b38a051e0d004600d801115b601f43da804714f207fc3db809f0c52449207bc629014901460288021005e001400d8a9315b2126400d8adf00222b6c028809f1c660084017800500362b6456f87b515c61b043aa8f2b234200c2028c01b00221ed403e8ae515c62a4c56f87b1005e1bdc68b8c3b243a4014085809e80370d5c3d8805100361a146a487b5003600bc0288b0501ee01540088e8d050237dc883945881ef01443da801b00fa0d5c9944051803600443da807d00a20434996405180a2329c07b410d994e014207bc01100a2008401780f702ee1ed400d8685006219cc03e80471b5e169c7e989a10ba6462a085d20b128903de0288021005e006c34280110f6a01f402380c10fd2441c8dd92a507ae4cb422b89d1181a2a82072c29504a9031e3da87b12611014607a801b0f62) (ReplayFast.packedGroup 6 0x25bc177821f01a90e2654e81150b3a16841c445318a6e41dc70e434796b2058c1a3817e82a703f45b181531ba913261728ffc85f31dd42648776856b33a415a8bd2820b0ebc1ae8eb305f20ebc1ae8eb3020a0cfc2b6859915ae1b1402580430a5a451428584611cb24ea42988285235a4a12298c56d08ad14060d185010cd10fde2288b6300860fdc56d41059d660d741d7810505f30efc56d41058a622a4c759835d075e0cfc17c81050aaa19e456d4555809601d400a856d0ae216d42aa844308ad16d62b6853d08ae110c1368f068ae315b429184970d7e155429e84570996158a2aacae10ce62b947838c7d128a3b4461942f986ba0ebc759845116c62b6c2e5857105f23bc42da42f98b96110c570867308462a4c2e78a71126e2e444ca855515821ec45748d1905f21f022e7cae50e0e1bd47a4836a8b970d742288b6308ad16d65f68f0681ab1e5c06a40038dee000a2d6c5ad0c8d169e2d686168b4b16b43dc45978b5a190a25cc5ad0c3112d62d684b881cf16b425a409f81ce027a2aec601013d151e302809e8a7f173c04f45338c06027a258c4b1013d1476320809e8a3718dc04f45138c6a027a280c5ff013d13a62fe809e89c317ec04f44cb8bf2027a257c63f013d1016257809e84db1ebc04f41af8dee1d1c28d877312c6209c52c896117ce1f5c3138807080a4d5c29f826d12d206ba260c3d7147901061b28040864b2ef41924345868a1c9225ed019141d12862ef91fa801b1764006449ba74605421dbc3b7059503d607a8176818b031408144998d7227821cac5370729033601380cc80731adc01c4415899a1052019c35b0065109e1ad8792805700ac2134491805625c2246c0291295122e01588ea89134c0408d423d806e08f2242c35b09d111f601485a480f301e471c42d78d8a0b5a064c0c90205028e051815e88e3496c0b1413d84f204f2235c729286d11a631e8a6888af4cd40ba44559b7208aa225d32102a1111e968816a88734a6c115441da1a605aa205d3bb045510162d08176863b0c740ba42ab9d6605fa124c4371de104161ae8eb3075e0efc56d820d00960cfc7e3833507960aac70c8249020a1afc04f8a2b15c10f163f99142875f0ebc1a783c507e72e6456b4087a38e021c1b443e58f5a27921e4c5d1013d0f16759857706b90efe6ea8037041a0da21d7ca9d1d660d741d790db20890ebe54e859715310e2654b8da915290db68228a9c86d72a9c0a8834f15d10ae62858a490eda0ae419e436981fa0d7c19c4047a2aa011a1b3c2ab06790006000903286c700042ee4361800216d21aec00127ad0d5e000927286ab000453343438002298a16ec00105b9017e000805e8683000448d403d800200f2198c0011f1d01060008040865f00049b9432b8002300a146c00117190a06000944e84eb00044fe42658002501212ec0012739095e0008ce684ab00048fc424580023ee2082c001020907ce00081f2845b0004a1d41078002041a114c00125dd0626000818884470004681421d80024ce210dc00127c9085600093fc83c300041b641c580024b720dfc00125b106f600091ea834b0004843418f800240ba0c5c0010f89061e0008ee6830300043f5417f80022a2a0bec001165905de00089ea82eb0004573417380021fc20b5c0011675058e0008abc82bf000459f415580021fb20a8c001168504e60008af88237000458b411780022c2208ac0011549044e00086d0821b000459a410b80021b3a084c0010ede2cb45a18b090bd2040c3da8ad326e636c41e88393183a13e43b0861d0ca2189c4c9898d13321a1c6ea88a1115a2034441805f23f21014825837c820700045a240f5939e164c4e940d58b82171c0ba8fd0819300040b292d8818b436c737407b800201ea00dc01b2291030636293dc817f049426a409192fa0b8c08b892711a9022e000938e80fb000496b407790f2313a02ac001037d014e77c879d12fa209c3748a8716621dac550405180022d0c59d91e31669011e06a80c8805f02f425384a102e5008600089eb15a62cec0958125043d006e5ae84dd0d5e46749199117236d004e0008ae515562b9c7838c59067e2d34a19851d233e22fa008c32d0d3500163d9809e8003006c1b58001000a38bc56b400580a60154849800180a2011c0088013079a01540108001261a0154000800502ee00bc3d78eac800b01440238077068200140088bb51142004c5db80e9071a225c18380cb003628944d3836b101a333c0c9811480ef001402a801b1a3a01dc54a4055800a0004008801301d6334400880130116015404f8051008e01f40028bb50042014c30f80f514621d2c4d0899f1b6e228469e88af1c86043435688810d564b3c8748a3929061154640817081170084000801b17d60f1203ec011000200140098d1d01d5014600280010022004c02891f101d5014603e854900a2000421c805100fa014c0108cd101ea1d2c2cd84ca80fb022c1b080510042000403e8b070e96144c04e8b028117022c23780be8117000404580911b9602fc02880011786179c2448b62817f1914028409180a22fac00d408b804200140088aeb23e24e1a028c00500a6006c8f88051038901de02980050b2a2a62028c02101ea004400982e5003647c40108053000243c466887ef0f5e027c75584471342268c6db8d3d12ce)) (q (ReplayFast.packedGroup 6 0x1a1a05bc22b02d61bcc12480b7196605fa124c163045605d41e6805f011a05ac134815f02a2080685f899f03530d8413640b782c605d41e6825511422684376408d835202dc124804d0de6080402f830b03d6078c8d6881b01190c2e65981e107660ed462d420183521bcc12480b702ea058c659817f068e07fc0b1816b045a00045cd41a982d61bcc0268163049202dc0ca815102ea0454083835d02c60b8c382868502ee0f5c165846713ea223c0d488a11a0a2e3c0a281d510b6244a0cac1750c1233942b190c1088a05840078499022a479c0bf40b7809a09a40a88609229209a40a8816b02be08b485f89a102c605d445089a7101a267c46988af1a7a080409c8177022a0d7417189b119ae1ec4136822b071a2d541be89cd032a02dc12986b2851b13fc333424984020134379825d06620f3c1368ce50c12158c109c7b10c12159406580e304560e2c0b1811506ba38441bd84c90892224c29e841b16f60ff408d4201809a1bcc100825d021a0f3c3f3860919ca1ec429685630aca0584115843f036e003c43e8175022a0d8c0bf4201809a15541348f9102a105665ae843d16ba452426e85a707ea05640f1804683bb2d8c9328dd4834f0d6c32780328317163c0be41718d7237e2039c45105190136026811702d601cc0be817104561474052417182d601cc026811702e2062c7c0826c82e30dbc000804d022e05f40a885e9065d002e33d8cf11c9a4804100800a81cb0a74072409f887a1a72026c04d021a05ac0be817702ea027c0a8800103ba26844cf88a11a7a22bc0c5826d0f6208ac1e881710ba60cb45c586110c260454133827d071a104424c86f902bd05c60b89017027105c633d81770b2a046c8a481150d5633c42b8845108a605c45b18162827732b408d409f809a01cc0be816b02ee1bcc382870304261ef42ec85ef0ade20dc42d81750a9205ac086817d02ee04ec08a867b03ba26844cf88971102026c1158cef08ce0c2c1838163038606941ba81d5034e036404f84b2842705ac0ba804d021a01cc0be813b022a32e44c68be703bb1bb472483d7031d04ee0ba816b233e05fc00084db02c608b41a38dfa82471ec40a8407d914a1bb2039c13b063601340868073022e05d43cb817d02d605dc0c781dd00fa2d8c26d8dd50a12045404382e502fe08ac05287b102a2176409141dd80e6045c026810d0de636a4134817302a21ec44af8c2d038904ee0398117009a0434379816300be0b8c08a919f01c61ec40a882691b5205545ae844526ea1a640f5852e80e71bcc026810d0a92040c0be859b027200043ca816b00e6077430e87d7134234f409d821322aa4a24228846518a209240b182e303fe0b3e08a829302fd092686d8ce9067a03ac12b822a8427118c1248b6302fe25b40b1413b820607d409d8c5108a24a2421b82cf084107762128586827707d435f91ed042618742e840738de60134086854902fa166c09c816b00e607d40dd869f0d4612048f6861d051901ce026810d0de61524081817d0b3604e41f7879502d601cc35b826902be054437c85c901f501ce0d3879702fa05dc9d7869d0d3e11040ee81e300e20454075813b05c60ba4115816301fa0cf41e591650dda23a4257899f0c3a175403943ef82fa166c09c854902060134086816b0e0a05442fd81750dda269c4069167067e0fbc1ae8217068d17ee0ba85f587a203ea2f3c6fb0df2135202ec05d12ba1c6a2edc8d11bd5175e3cb861f21fe1f5a026c68504ba013407d45d19baa040a28ec61f1f010136342825d031601321efc51d095e0052026c16b0e021a1412e804d0ba219d40be8177000209b429b85d511023c6448f83df07c2296c2e045d185ca04541b7805f0ba218746ea83568ba300040be835b14ca03f42c745c982ea1e5c0be8177031609b484485d50b9e267a2c7c58f023516e63f08f19133e150c457837f16ee0df22dbc05f1e610136342825d009a09b21bdc11502c60d7472d404d8d0a097408b804d01f71ec4115404d82fa05d42eb817507a205f40b587010dfe05dc02688d3115e187c3ad875d0db21b5c2fc85db0a2e1a9409485c90f2e0e12026c04d0d0a09743e4882711a60dbc0be861f02d61c0433a81770b721bbc12980fb06f616da2dcc8d3115e05d41e8817d0c3e05ac380867502ee1b7c2fd907d0ba216e41c282f305e2087a2e8c17d0c3e05d41e888af0bf6234c1b785c30ba23c62026c17502d61a1412e87010dfe19d40be81770de61ec40c5826d04560f442fa87d30ba6179c45788d3104e17e402686df0bf614e42e181630ba20df41c68689022917ee3cb85bf0709013637785c104a6150c02645f98eb61d7436b85c5025204944d745f58f6209b40c5838b0f9a16de8a485b680db1b6403688708bbb234c457907d024a4eda2dbc17504560f4438086ff0cea05f40bb811505ca17742f388af06fa2d5436c85b71e31179e0ba822b0bae05f22eec3d10822175e4cf8d0688230b9445788d306fa2d5420882530a86228a2e8c22b05e200822e7c8d30b9e129c2e045cf91a623540dc82f11145172e5728be115c5141626d8e76879f05ac0af86f5021909a60b586f702bd039e28280e6832b0f3c094838106fe1004201826904a61e5c179819502de087c2e445b58cf627343ac45718cf61d5c5ef455597b24f8206ac8d31ac6) (ReplayFast.packedGroup 6 0x35609c811b0c524f7a03ac1750f6208ac1e8867b0c3a1f844d0899f1a7a01d42aa8139027618ec06640758fce09b43d8822b0fa6045c1b082e5022a46bc09c859119e224ec08d405d8de6013403d803904ba017403a81150a4a00043f387d3071605ac08687010dfe19ec0ba81770f6209b411583d105ca3b5c2dc40758a4a025c3f387d30f62003c1de92b300ea046416d810b09fe03543c640758a4a0d6419a828d0a4a08cc137405d8de600e412e804d0fce1f4c03d805d002a1db403a800f077a14ac3c6878705b609041198bf7031a0cd203ac6f3009a09743f380390fa6017403d876d012604e4000816b0cf6045403a87b1019a08ac13689210235024e296878d0f0e0a1c36282da80eb01ec026825d00ba005400086f300721f9c0b587d30272099411e807501261ec47084093850e0eec0388257033e0584117823120d501d6379804d04ba00e43f387d304ca08f409c807b00ba1db400a800102d613ec3c6852b0776095c11a823700e9017603d804d04ba000437980390fce1f4c0b5805d0126099411e8279041a1f9c00783590a56486419a4279841a1bcc04981390f62095e08a81170cf608ac172836925f6046a11ec7e7021a05d40bf810b02320eec007822b17e20452049c0930fce14b490c82570f1a0adc11e42578fce14b490c8093055208f6333826d054a16b202ec07b009a097401c86f300ba03363f387d32182158c0b08b63193206dc296848112590176026825d02ea1ec411583d10de609b401c87e70fa60e2c08d853d2292017204ac11b0117272469f8cac80bb0454172816b02ee043419886ff0e0222040664039809a01ec02e803902d613a40ba85d30c1e182408b8001011618a427e811a811719ec133817701f601b629b83d10fc2267c46983950b9d00e6026805d0ba605d403d825d02a20004036851b0c7600e412b808a80db054412e805d012e02542e9817500f601340b581770de6000413c806d099646b412b8585047a11449d785a513a2044447a83d91a7a10b408a406d809a01ec02e80390272025c08b85910cf2046a01cc16b0cf600040a887030e0a0974026805d0a4a13942e9817500f605dc3798555022e0cbc03e80a50ba60cbc08b86b709ca025c036853711020a9c01c82db0f16142c2478441055f0d6c6a042a782a205d49658115020e32e417482e7065634d44ca862d07b225540728341094e1bba13cc67b02a21c0c382852509ca174c0ba81770de609e408b832f00fa34f46ea811b195a04e435b80a500da26d49548039020d01f64c989a100f909e62e981750996375412bc11b1392267c6088cb909b6045202ec5d300f60134379805d0cba196c12b84cb0c12181c8d6825d096a155409c8279023618740b580011eb909e60a8861d02ea05ac01b82d50f1a000415982b70cf639244d0899f1a7a30443558cb908a2045477f858913d203fa12bc04d00ba196c32e861d0ba601ec379811704ae144c01b8537243209e430782d50f1a0adc152c0fd067909e6379921902d609740a880011c920cbc4cf942b05660a9a12bc04d00ba196c32e861d0ba605d413c84e904ad09e60b5867b022e046c29a861d02ea05dc37985ad000251a43c3859102721adc12e810d0dfe1c043d8822b07a2173c78440bf98c2230a036c06f00d612e202ec279061601b402e811b022e174c03d817502d6054405f82de84af05446d8812d814a08aa05fc53502ee18a46d8822b04ae0cb408a80bf07160e9c52f8845054a267c469942b0b86170436d88d5017a04b40b38015055e0d6c9b58312854b0a942bc40bf8c5226d405f87c2865b18a41d18cb9136a02fe2ed898c80bb1a1408b811b0a6a174c0ba876f00f601340b581770f7613a4307860d0f62099c115862907a211ec08a838d05ca017419683950dba248c45a837c80db09e408b830b023614d42e98175009a05ac0bb825d021a0cc427486ff0e0218a419687b104560f442e782e505e60bc44cf87e10db217e448f8923121222d41b1838100da02fa1b1c535072215bc248883713a90cb6440891f0b821b5c2fa8f188617375403d42df8002029419742798ba601ec02684cb0c1209746ea81510236000426d81071369048e24a850b2289035698e850709c502362c8811680f701ec052807b0246000404681170bbe14dc03d836f02d61c140b1817702ea08b469a87d9074e267c52f884501a909262c88138824b107c25b405d8a6e01742f08125049222c448f83850dbe171a124c5371f7a220434186dd0db6228c45940cd91622684124407b80be08ac046811702c605ac0bb8175079a01ec08a835d071a03341e7815f0d0a1bec37c8a6b217e35144d088971f7a3ed450e88ec819b01ec08a8163045605d41e6816b019a054404d899f0dd90336136822b02ea01ec08a838d06ba058c1e6805f011a045c0b581770de614dc185867b06c20d0c16f84c91102336c4a28893019e22c4102820312020df40e182790db20cb437f80cd09aa1aac22c8686865b32c4086430b811a045c29b822b02ea058c0b5817f016f19ec98c407b82c608ac0ba83cd00be023408b804d02d605dc37980b704ba043419883cf0fce09b437f87010a6e220468c88b113422414124838b0fa6174c307807b022e0b640f28dff062e0994697424986fe0df409481250db2094426a87e10c56))) (q (q (ReplayFast.packedGroup 6 0x65408a8175004218243d8822b05ca0e341e8825910364304312856301b203840de869920520704126825f06fa09b47bf831484b305d411583d1001e0454109c2e5023609b48a787ad066106560ca80210c121ec440d90c10c4a158c06c80e10d3211140de9029038209649b583f1034230ba0cac609001e158c21187b104da1eb40ca89a1062906566db8c4d06164972047cc59011d03a61a781048043182400780e900421f9c3d880dd0a5a19c40d181a113da33942b183c11be20a0c1448435218213fc3c680d914920702074c60900421eb413680e902c605ac2b2856301c227b467281950662084a074c0210c120da42b280e113da33943d8800f07820a0c187838b0196387c3d68bb506ba03a440d80d9038240f40fa82f5151d03a600787b10c12159407089ed19ca38442b1835d08920e0420d8a8f15221624074879d16fa2eda1b4c0210f62387c00787b1176a1eb41ae860906d21cbc40d8ce50ac60e2c70890c10c4a032c9d0903d10a629cc5508975151d0da600787b1176a09b43d6860906d215941c0c7b1001e2ed41ae80cb01c227b49fc8ce486d33ffc47c4021801e0d741b4817502c608b408a87ad05c6057c0b5800914d642fc6a289a1133e269c44b8827101a07ec3d8826d04560e348b68a1d004237f21b4c7ad0f62387c007836386ba49da185c59915ae35a454a42df96be5142008c0e51759003e00882df001d0b261e88aca811f28a458a40118f5a023c18580e30d12430435791930022070c8a485330ace108c16483511df23004642930685931ec470f4173868e3d7c5944011802251840b941f78f2e171a047d149171614cc304830b011e038c34482c9037e15b43d881f70f3a387c4bd8be7180107de56f8ab515062b2c0fb81f086a32b7c7f9893515690d1e30f89e4866b2b2c7ca8da2865b42247e54315862a2b8c56d910515c90c5618a8b13162a0c668ba8ac6862b18a4514908927924414568430b861645245c583bd0d110c2e3d68baf06150c4e3d8805e861705f48a4853302c605d472f89a11b6e0c2c004816b021a2d742118a2c86171eb40b5830b175e05cc00885eb001d0c2e0b18175011e1cbc0ca87b102fa017c1368a5511c207fc0bf42df8c224522047c0e3011d0b563618070811f0cfc18a83130512023a164c3bd06310ade1a493a685670fcc0ba42ab868e2d6c0ba40c9803203241a38174854f00046d0428d8c3e318a143c22501a509e61e9867684df2b842e5868a84af1b4c00481770dce0b24374425382c616dc1154127824e1f9c12b934b0c3a4382036c3d10fc201b44cf824f27a5049e0ba87550cf613a430481170a6e183c13385d30da600240bb826f110222c44a986e726ae129c3d8822b07a201b4129862d024d09be3d887550cf613a430481170c1e099c2e981770456017c036825d8c3a18a46ea811a84af043436980090cf6375c211856304c90906600826c847b15ec4924127845605ac00486e904a21b9c0bb80a9094a00841c88127068108de9928150846b177c5ce4233800a05aa118c7b502d508161f18761040a1d42117cf2b0149083604d9026836714e407d419fa2fa1f5c05587d8831b1ed40044161810618ca09dc7b50455035602586bf092d02e602586bf0a463a3c7528e74815b177c052408b8996405a03dc2f706a20aaa01cc15106d6318a004c04d00f600241e7826902a200e408b8f910f6208ac1368a6b02d619ec0ba83d113a23d3406a405d9e52081a01cc00904d2054407d816b001229ac01c811b04d2054433d853502be1bec0bb826d0c5205d41e8806d179e27442f082f305e2116c37e85e6807300241348151007211440b581750bea274201ccb6300f500be6d180fa801305ac03d803900ba1bcc026807502a200243828dd500ea05440ba831b02d605dc30e8513000239244d0899f1a7a30444698077022e0d8429b85df08da06e42e0802f03664b1a03bc55510360772004c16b0de6013403d803900ba01d40a881750636000409d80770116002408b408b8456046c33d85550115002608d81510e061c1433d8177041a00246568138801305440bf80770456046c38187050d0a19ec0bb86f308de14b435b800908a2116c22e848f00fa108c21b8909048a02e4376899f1822160c489883702c21cc417480ad284604520b0c535000e0b9c05285df13a902e60a8817707b20f6c343818d14bd00260bb81510e0a1c0c08d820d0cf631440fe81f9017201f412289d107b600240cf40b982ee05443828703041a31440fc85350c5e05845e780b9033e2742106cb971a7a268c861807c833f0f6c1ec853502a219ec0bb818d14be20ac34386fd0746430c31784a3133e35b42ab884e831b08ac0a885f3074e26d405240098a6a1c0c3828009017202cc0b0807d0d0e242446d8a5f086617cc2af4161a18618bc82f4077823619ec0bb8da31342267c69e8c11195a04e42aa8117048a160c17982f100ed04ee379815102ea04ec11586b9023605446fc8cb3020e058404f8117137a02920b0c11b014a26f4522811682771ae46d1899f01363f5408a408b8272022c0524119996614b435b8e89255101d60b5867b02ea1f9c3e987b10456000413683d100ea046408b85370276046c3148f1905ca04542c891af027104ee0b5800100ea375208cc1750f6208ac1e885551baa) (ReplayFast.packedGroup 6 0x2872024c7ad007e003c3d881a1009205d40af8a6b021a0cc4115809d022a11d4136409d801e00fc3d881a1009205d41158331021a29ac08b815f02d60024237864905ee0f446d1935b179a26844cf89a31b6e209c4b38ce1038a1a32024c18500922ccc9e08a9f01d23162024c46f0c9202744e38ad91f862b8c57285cb020a2a4c56086751a1a2f8c3ce8c631d3a0724275897b098a10a427b8048813b03349d9809d154206f4567409d837e11bc37a809c837f2a8c56893b3037b03a48ed4185830a2b847e28acd1b46268462689350f3a2adc1a98079150906162378649030a2b647e18ae315ca172c56081bf1342267c4d18db7189a209c4b38ce11a161e741388bad0ee61dd42738251049e0124110941e830b11bc32480cd037a07049e4926d0309070617b87490dea07044d0899f134636dc626882712ce338468581f104e207165d687732822139c0d5885e83831d240dfce9f0b9a42fa0decad12766368c49a89a1157631340f88079151103369a492f91342313406641a18f6200fc324800f037a06840ba811714d60cc408d81150456368c29a925283434c6c23790b3037e2b8c2e58105034106fe9c090b308de1bd40d0834f1f3d06f63d8803f001e3be49d981bd02ee05d4004816b02be045c086822b07a2368c5e683211342268c69e824522160a0417582f105e60f120dec00f08ae4c6c9d9800f037a2b3c8ec8184837b003c9d990b31df211bc32486f503420d4c0de81bf1342268c6db8d3d12ce33642c98773084629fc2888bcb220106fe9d98da304c506f637a93b3001e4be4562817314fa26841e8804b090a36dc4e885271a3629c20d0c7490f3a318c74e8be312fa25ec27584c50092209c5f388fb04e20c5447784be832b117c103886711cd02769d98649032a2684626879d013a0d720cad3b30fb2509489483db0c3a06546ea835c832b2f8c74e8c69085e12a20c8c47300210616582879d04362db42234173a69224d4557403f8f5a00fa099d435155d04a6099877680eb192450d403f801e10740b987b1007e1d24007807502ea08ac6d189a1133e34f40948f4d1ac104a602f81a880eb1d2403a8ad7266624d44d08aad189a1e741a9834f025101d60078cc50e9224d42cf92f9155e2684626879d06a60d3c03a8a7c82e71ec401f80210272046c3a481750456368c4d08d3d1cad04a653d8079152903363ce8ad903e224d41a78a7d155e01d603c8a96807f003c15d815e8043003c73b40119a2642fc3a48e9102f60042007c7ad0042003c08a8175001205ac3d8822b05ca0f440008da30cf645b495f89a1110216fc1364021801e008403a803f15261ec4560827d019a2ecc56b40cd807e00845cc403f8f62033401f826d001e00841d78c47001e008403a81290c3e2f9c1f24129875e09cc565838d04fa1e7435c897d12f6319c5f3830502e6070c97040e185ce1992066c075007e1cbc0078021071100fe0078021075e01d407087ad0f620e3c9d9803f01e60334565403f807e2a8454883d113a23d3400c40e1801e00841d780750d0a15243d687b101c20f4409482e5071a02040c282411342267c4d38897115e2034665830703f62d541be8a4703560754058885d1076034a0c2cc49066904a6007802106d903865658acf15a21d24066c28d04d902be094932681330e843c740758f620264010800f0a9202bc0ba8115021a08ac0be83d1019a15b4136861f0fb6268444b899102fe436c1ae8074819b003c057811502ea1ec411583d1042502be3d88099001e00841d780af04da03840668ac101d6312486d8a30819b003c01083af1892003c01087b104da038406687ad068d03762288208819b0ebc06640af8042006204cc7b10132003c010826d01ba05d4086822b02fa02bc19f835d16c603f46ea84510a12165c6838673032226846f1833a815f003c08a822b05ca05d41c6802102fa15b42a4807516c603f46ea85090b2e061490f80cb060e113444940758c3e05d411583d1022a0e34518816300ea26844cf89a726ca22842ee880d015e0a1c268834c81bb0084159800f00421ec413683af01c203740ca8ac31892341a0cac00f00421ec413683af01c2168406e40e1875e187c4ed827315be2c9c5658a9d012e0e343ce897d12f6261c4578be7101a0dfc2278403025616f441488091da1037656f80cd9ede2b2a04cc021037d025e1648ade81272b7c6608ab480eb05d41bd8163227a224a030c35f23210086010809900c201d48608609230a033407089ec80eb1824241856280c302643d887ad004218240078093032a1cbc6728e11239e430424c80751d660182049c26d0fce182406e852d0ce2068c0d089ed0b5a339404b850d0125065600787ad0f6209b40ca8099218203844f68ce50716032c3d8800f224203a40de8301207906f604c826d0a7a003c3d887ad2242430407089ed19ca0e2c065859915ea2bcc5618675099106560ba8115023608ac19882e504850266010809901fa18242b18b6308361cd427e8015218203641078339067e4dac1f48dd5010e003c0e285870c3a1e744bd8be7066502663048021032a003c7c890c10ac610d43d881bd038a038406c804b06be02640db41bd8f5a065430485631f22003c3d8842304da0c544d08db7189a06f477c879d069e09ba0deca9f1542400c5164195801e)) (q (ReplayFast.packedGroup 6 0x62c2b6802f1342267c4d18d3d104e259c9ab8dfd02a60c6c68a8cf3063e2e1431c8d610362104c0ca4153802206a2076c22d0fb10046010800f01da03ec879800f004203b407d80110f3a16747378103075e05cc3b8803281f72b7c8e181f101f62ad2076c02112f62f9c0768adf07f609b2076c97b17ce260c5cb80212766368ca2987b106663a7c0768acf0c3a358422880fd0b190046010800f002241d43ce8353020a16740b98119818a29f2082c35101f7031454140118042003c83a897b17ce25f441380212766003c6d18e63020a00443d880fb159d00469d9897b17ce368c4c18b9712ce25f44138c5d16522c9c33593ff28220042082c021003100468b4801081f7443c3a490bf01f63a7c1e58bd3075d03ee6ec91290d4a235c3a48d13217e368c30f93c1043a447c13840ed866a4c5c0768cff063103b6941832d15a100964bd8be71306259c4be8827032100863d6800f004a045c0ba8021000209b43d8822b04ba14dc0b5867b07a200240bb806d1e321f842f082f105e6267c4138256804b1eb401240b78cbe0dda01fc2e5071a105c6654025804200fc3f3800f004a1cbc05b8ad908ae167c56b852d0d6e1c2407e879128d230149e340b7807e1f9c012872f04da00843d880fb020a14dc2c9859f01da02dc107898312f62e5c5f38da3023102de05b830123322c4a08ccacf0dda33c41e581f50549041601f8021004a1cbc3f38119024e141207dc03f004a1ec40078e8d25f2268462681f114fa295454b80a981d21e72012c021007e1dbc0078ef904da1ec405489c715b22b8c5708ac10a6e03ec549810527ea3b4449b8869112625142cf8ce10ed23ed408885171026221401283f714f2073c85b40fb801e049c22b40a98f6209b4010800f0152054c07d420185ae19e20a9c5371df2054c2cf820f12fa08045508ed1159d083e7b0879d01d2084c54a420193062e5c7a741538a6e02dc4d088810b260c0207dca971d1a03a462492f881531ec41368021007e003c05480fb024f2f4c1ad815281f702dc4d08c4d0b2612242138cc8816f27943148b131eea2b1a054ce8d25f2268462681f114fa01e4048c4271ced00863d6802102c6003c08b817502ee00fc004816b01f61cbc3d880910456017c1368537000219ec05b8253068622040bf862d1126254c65980a91f6a045207dc02102d6058c0078117007e1ec4115805f04da14dc1b0899f024d00863d6802080932f9c5bd8e9f187214548bc8e0d06521a8410186a90d4e15fc1924021807e1ec470f80490122008494a8ab88043008418e40ed8e8a1c2498a4021807e0124048802104da1ec42b6879d1c3e25f44bd8be716f6145474f803b098d01263d88e1f007e003c0248aaf157227443768451134231343ce82ab0b3e010c556404980920d2418e40499df21ec4007826d0f3a387c4be897b17ce4ddc74f85372756131a010c7ad007e0124010809186ba29541554021807e01243d88e1f0e5e1f9c00780210a5a1adc38487910e8a51a415e82ad1d3e00544d3850d101a115c5178da6809300fc010852d0fce003c024835d266a1e744bd809117ce13a43d88ed713c902461ae897b17ce134c16f86290c56274c57e8ab10a6e0f5c048404984da1ec470f804905564c1c3ce86972659012601f80210f62387c18e800f00921f644d08c4d24bd0126362852d0fce1d143c38b7313d900fe007803f009203b40ba815f041e1eb4110811501f60f441728200844300243a5877102fe34544b08be7005d0806100816a841f1eb407681a9845a057c007816b217e267c18981a881db1eb407682210f62083c9668eb327664a443ce8c630482260a107c22101da083c01f8049006711ec019873908823fe2120c61d172e3bba110c20f01da084c01f421b8a263752109c0fd1baa3014043420f8f5a1ec470f8213041e0d8a109ce1f055649da107c03f0526012209bc681157604dc54440efa38e0fa433c40ed807e012407687b101de1eb4007820f02ea057c08b811b001205ac535822b0a6a368c4cf89a312ce084c702811484271dc468a817e841f003c0c3800f0ee207068f0845706a640420c3c0e91f3d03be0768049007e003c077817502be045c08d85350f6208ac1e881870e96368c4d0899f1346269c44b8967101a09b40e08115071a0b940408dab1da245b40fd812b08fd07063a586d304560f440bb86850f761dc40bf82cd1742444c17c91670e31061e0ba822b07a2003c08b811b0a6a057c004816b14d642fc4cf89a312ce19ec68a8ed1059d03be00787b101de3de43d8800f01de427c0c390e5158d061e3d8800f0b2603be5838ad921ca2b12076c049007e03b41ae8293055503b6024803f0c92003c0e0817502be045c08d822d02c61ec4115805f030e14d40bb90bf041e26844cf89a7022a22847de8d63101a33e407780ed0dfa0a4c428942902fd083e85f8535038b268417189388383003c22b800f0382427c2c9899b15610706583899b155d06fe0d283bf02fd06f628a8d6b2252310a0d6c3bf1d6506862898584830b06748a64129880e377c201410f85f204a2066c6a50d0e145c3c7842f14e102763e389c90fae44a40d6809d128a15d463d409d8d4a235c35086730a6a317428c88d50a820384214884f0d16130c25640998f3a25f46338c5d0d0e043c62191690132) (ReplayFast.packedGroup 6 0x30e4097844f0e86100c14c8a0b11060b4402b805b03f6414c1ff40b795ae1b1c55640b380ae072c16381cd061a1024174819d2366034a04ec7bd224d0096007879d12f62f9c28a8987101a25f44698c6718ba27bc012809d07423c4469283050d1e02cc09f81450f2e0b9c0fb84030b86103c1ec862b14950276007851513de237426a887121f615e2012c00f13de009403dc14d029e0c32012c23d0bed005e00780170452003c00b80251a9101b629b806c804b005c012800f1499009600780171a92003c00b802513be2cdc54f8b3315c24ad40748d890f3a17c42f9897d130625ec6268c1112ce2e5c5f3888f0d8e0b048bc803500bb229428b86e518d2127c430867f00b9009600b8649001e454c074879d12fa260c4bd8c4d18ba2e5c5f38ca1004a01ec91f8f0680f730444718ae51d6219cc37288b6804b003c8a980e90f3a25f462e8ca112f62f9c4c18b9708e63e645a0807b1b4600e492287d9004a19cc8bc86e507ae0f6c04e88ab013206f410c80b68107020c867810e80f7003c3ce897d18ba32844bd8be713062e5c6338f99168249143ec93d90fae19cc991915d02f613d406681531f6a281a00bc00f002e05d403d817d02a2045408b85e91972264c4c68be71b6e04240b58009021a000445d8d57242603b409c817f21b6046a082c00f263d005e03d83af00f6005c54b8b03001e2c2c58089cf0f3a25f44c1897b18222e5c5f388e31d0a201c5018dd915b1005e03d92f500f63fdc007859d13b62cbc83a818b150603149f6867305c6005c233407b80f6045408b810506ba047409c8591037e046a08ec00f020a0d7403d810d0ce6045c08a815102ee14b40da8175020e06940bf86c50402012c02182450182125c458899309ca3a9423085030a620d544718cb910de0f240b585f1023a1ed44528188836b14b4082807b022a0b9411581a502fe1b1402584970846003c3da8054820b003c03d810d0ce6045c08a815102ee06d409c8591023605d410382e302c60efc07e810502fe177c50b4207801e04540a88175020e005c1838f371126152c68c40178ab2153c00b41b5801e06d403d810d0ce6045c08a8151040e15342ab8d19131a32e40ba4207801e06d403d810d0ce6045c0a881070a62001402a41b580f60434007811505d20b9c296846f022e05440bb8649040e108c21486fd122e083c2d4856d02ea3f240bf86c50369081e007811505ca08ac3cb8673022e054410382110d1624fc48680ad0abd084608a820f85ca06341154207801e05442ac82ff05fa43d462041b59ca603020d9c5f1173d033e1d585f3019e3cda0d4c3a903a240520cac11119e21bb41508820832313cc21c407b80f62a5c0c88b03001e2c2c4e786490f3a25f404d82fb1c8e2b120c8c0e9152d024e1d5904f1b1101ee03d8093032902a62a784668127003c59b89df0b262c44074879d12fa31346088093156e1b1c5704093801e2cdc07e8ae108da041203dc195012603740548e7712fa260c4bd809b172e2f9c5bd859f0872304413088e318ba328433986e514061d4c55680fd01de041403d819115ad03760078e26812706540d4809301d21e744be898312f6313462e8c1108e62e5c5f38b7b1942238c130818b0ce63ac48ae86e50ae622dc50188650ea6081c7038451008629e2049c00f0ce627bc2b680e90f3a25f44c1897b18ba11cc5cb8be716f61b9406e88d50a6e14ec40e85131baa2afc3a9809281bb003c33986e505c6037455f80fd15d2145408241a9832a03a40cb879d12fa260c4bd8c4d18ba30445cb8be71942238c3398eb10dca22dc22b4197801e112a06ec2e3016e086406e8042816f003c33989ef151a1bac05b4195801e2a7c79c8aa7137606541ae8a8f0f3a08144be897b18223ac45f38197000a38748b0827b1526160c08f84d4832f003c6088c5d154e4aac54f803114de155c3454195801e4aac54f89bb154e03f40828a93035a06462ef879d1ae625f44c1897b0e2630445cb8be70dca14542c18a028317073c776897d18ba3044633847311c6098489590d509aa124416141058a26161a078c6a1105a22aa05ec2b5042233a2012c97d18ba1bd43b48024812f14dc3914093907e1a94078847680ff1a84036ce43073e2352026c52d018100ce396851e805f4fb41a49074804305cc2ce8092801f1eb40074011a25e286a007c0110ede008400781050d0a00bc0bb817502fa045c026816b0206166c00081390cf609b430f85d50a6e392c04b806d179e26844cf89a521b6175c48488d3104e24cc01980bd0b820e5469586e9022a129c0da80e109161eac424855f032e01fc2be417396022b6472f8aae82334bb44c141058042003c017817d022e01340b58331021a09b4081859b027200840be861f012e436c0bf81051c96045481c89a0820b2f4c67483cb03ea4a3c3ed4097804205f400781170a6e187c0d9816280e7025c15a83de805f00840079075005e0084007810500e600844bd8be7005e003c082859d1c922ca2039c59d00e504167468c63126a0d4c08c8aae80e72b7c0f88104805f003c039802f21e5054e4178322805f01cc00780210c3a1674017409799d203f40fa891d0b1900be582802f07a23aa2039c61d0042003c594802f0f62025a017c07313a100463d68021001e00440ba817d02be045c004816b14d6)))) (q (q (q (ReplayFast.packedGroup 6 0xe43248115021a05dc00b8549001205ac00080550352405417d8ba700a207244658945133e16d411741cf85ca026c1e888cb133e1f6c89f87d913ea1d0c5058299039e07442ad42259bb205440bb82e50136368c1e89089113e13e411f818f044a1fd2117c4f11c9106360c687b500af00041174039800e043402b8016801f003c01c4237801e08da0acc00f02b109c600785a684df003c1b5426d801e4c4a084c00f02110156007805480a3003c0284013801e004a135c00f05b9098e0078f9884bf003c9b0425d801e3c1a12cc00f14a1095e007832e84a7003c1954251801e472a127c00f28dd092e0079102848f003c9e54243801e0fb2120c00f24e908f6007939e8473003c9d84229801e0b82113c00f0471088e00791528443003c6a4421d801e45420f9c00f03e5084e00792868423003c99d420f801e08a2104c00f26dd081e007822283f7003c4d541f9801e4f320fbc00f2539073600789ee8303003c0c041cb801e2cf20aac00f02a906f60078abe82a3003c0a841b5801e2ba20ccc00f154d05b60078b0a82af003c5a0414f801e2cba09fc00f15f504be0078b18825b003c1e140d3801e0f1a05dc00f166d02260078a8c80f7003c56a4057801e05f408a815100ae00240b580011e5601ec09640859c9247b44cf829b282d01ee33982e501360e641068def128a267c80a86e519e2457473d81c91885015e0be85490da61ed40078673022a05440bb822b05ca026c1cc8945133e1b948ae8e7b0d420214352883710f6015c3e08275202a264c4c683f9110222b4609813f19dd015e1cc82e50e2600ac74285ef131a3cdc64388ad027e186a015c7130d25008e0b6849c8017304465c8b75099e25ec4c38be7101a430c70d91790d4a1a1c46c88510e2a015c0c24007801e002c0038b3700463b1477c8b3100621e746318d7312fa16c492a4023801e001c59b8a9f0f3a25f404d87b51599002e0078007166e1e7454f897d013602945664007801e001c005879d12fa3174650897b17ce260c5cb915322a219cc3728f071bb2008c7cc8c630fb218749438dd526c1008e60888e31d0a280a003c00b002e1e744be8c5d1942003c3ce897b17ce260c5cb897d182231743398007154e2a7454980a71bb2302c34a4007801e1dbc03d8b2f15d2008c003801880471e744bd8be713062e5c8ae86730dca376434388830d4a23643508987101a25f46338c5d00ae01641d08199052e073c6ab8bdd060a1c5c070840d0221001e3ce897b17ce260c5cb915d0ce61b946ec86a5106a25f46338c5d0a92001c8e98d5521dd001e3ce897b17ce260c5cb915d0ce61b946ec86a5106a25f463385490056001c0698022805715b43ce897b17ce260c5cb915d0ce61b9435288350d422dec4c2897d0a9200ac3cb8cef049602241eb87d90176055a044c00f029e2afa015c00f0a2e317446a82e305d2038455f84bd00562d8c2618451106100fe00793cd0dda00fa03dc76f01121e744be8c6718223a141d58adf1b12054c0e7807a81131e744be8c110ce63174053897b17ce260c5cb8c4d0d2a04bc56f83db011104be3ce897d182219cc62e80a712f62f9c4c18b970d2a026c3138dd91c9204bc571418b8e2217b46b94189800a00c2019c5ef0c3e150c2e2865909561684019414f9e9a0822012c00f0dca1a84431866f11ee2cf499d8e4b0ad1002e0078017001600948a9800f0a9219243ce897d18ba328417d809b262610ac77040258016009400b879d12fa3174650879d12fa1dbc10c814f02a62a4c04d80a51581054e3ce897b17ce260c5cb915d12fa3ac43398c5d1822029c4c3880d02a6019c1ed8615044e04a20a9c6730dca457434a8085074e22244818d88829f1e744bd8be713062e5c339915d12fa3ac462e8c11014e19242a4808101322a4c56082fb0f6a2b8a053c7130f8209dc34640818f3a25ec5f38983172e25f4029839d1a4d014e608864d0ce61b947588a030ffe431a005c00f0ce62a9c01282190f3a260c4bd8b9717ce4574005879d12f62f9c4c18b9712fa00140078ae90da619cc372915d115e319c5538515010a21ec3da803e8017003c3ce897b17ce260c5cb897d13de4cec59e838318c61f64228861d02f6029c46b826b0dca1a8443188271392002c2a04025804a014c040879d12fa026c00b8dbd1822026c6338c5d039e091c097c7b5158102060298081021f1ed454840998f3a25ec5f3811f09aa0e9c6934081804a4aac3ce8983172e25ec5f386e522ba29cc4be8c5d1e16261c40689bb06de2a4c74383d10e8618544b94053804a192400b854900a600c477c879d0ed625f44db82fb150d014e0188aa114e637243ce924518c6014c4be897b03fa07e462e8c11104e2f9c53889790f822ea43ec837309e1009600786730dd62a3455389ef0c92005c2a4879d093625f44c1897b18ba319c5cb8be717ba45743728025021e2d040408f9918f6316463b8c2318c610340bd83770132281a087c00f0da62a343758bdd099a2a9c3b78303001e27bc0878f8511b900960078c5d17ba133433986e522ba27bc99d8383167a318c3ec896d21063b2437a817b1bd2281c2a08025115504761728bfa821f0e5c60c403f801e2ba456a93cd007d03b638685e31ae5033656f8ab507ae223a02dc00f15d227bc56a93cd05ca0e343108da32112) (ReplayFast.packedGroup 6 0x108c66993551a6a052419389a105de0bb41d289130e62087c42640158072011c02d8057007e02a40f980fd180a00541f4833d1baa07d430e87b5048102a601c804700b6015c2aa803f0c9201a43ce85df06de25f44c1897b18222e5c5f38cb914f21b8c1dc406995b2273c53e83a303e236244be897b130e178c6338be7101a45e428a80b30131015e2aa86b70a5a11bc2b6864904320804021845108ca0054148806900ae05b412f81bd039614dc0e286ec80af04142ef8057004e26fc89b89c680af14dc02b846d015213044c9898d0cf634f44408be718a20b9c6b585151885015e29b8ae3155619ec17180cf11021e6411a89a1114e015c52f410595b2273c55785a309820b2c48b85450a86080c37e40698e3a480a022cad9139e1b1c557403f80b6011c3b7803f008a05440bb811504560b9404d8399113e232c4cf81751b460f444fa8761080228a4032811f0236220c168873504a9011601f816700b6011403481cd033206d40fc82e50f3a25f44bd8c67115e390c5f38ccb023a08f48268d6b035604ac5254069808a016c01c86850ede01a44dd814c80d313cc022c03f00b6011c03d8a9113862b04022866d0f3a313439a8e1f111d00fe02d80470c9200e401f815102ee045411582e501360e64465899f025a05d408283d1211214546d18117047e27d4910840100ca000406581c3028a0af450584d50e3a482414785e3049a24c201fc05b00d2066403d879d12fa25ec63388af17ce41346b581b5007e145414a406980d2174c876407f8f3a35cc6c4898312f60e745cb8be7209a287a034c06900fe44840eb84f30cd901fe02d80390d0a1dbc03f89bb03322a440a6ca9307a21e74405897d12f6261c30a85e3015f30445f3880d041645ba03fc05b029a07340da807b03f20b943ce897d12f622bc5f38239015e35ac82690890b7a04ac03f414d80d20644743805b008e00e42b280cb00ee2ed470f83071e6e224c44d8be7115a28c42d985af25a61e644e18ac1076e2aa2090c59f02d901a602380390aaa14b402d814d03322a4454b8a931d0e177c1e88db1024201a20a6c039008e016c022814d05ca155435b852d036a07e40b6838d0a6e30fc2278403057a064c334861d179e072c38e87630cc10536023805b09e6011601c855500f6011456241218c3a436202dc0a500b5030e1d1897d130625ec6088c67172e2f9c5ba8cb90242386c26787fb029a0c1c17382e9032902a64f180a91571002e005897c80b7030c023864900b6045408b822b020b054404d899f11960e641728175019e0f446d18743080630e43b081de80b7030c02d8e7700b6030c02380390a5a1adc0e7810502d9073e7cf8e8700724af404d88cb133e115c1e890891b46100430e8745057a140490a405b8186011c3b7805b039e076494b420ba2ce1bb451341d98ede011c061805b039e064202dc5130332016c10c8dd503e5073e023852d0a263a1c0e78a9315220f440028dc915424b2c68285d321b1073e74380c3000a082c3ce897d130625ec0ec8c1118ce073c04d898f172e2f9c1308bd7159e45e450f420b800a011c289879d1d0e00e435b897d12f6026c4c78be70b0e131c379869d02e23a7c21b80fe83b325f44c1897b01362e5c5f38a770dc62b3a075c0dd02d9030e02380c3014a05440ba811502ee132c11582e507a23c9411f40c3814a011c01c85550c921a143b780c30f3a44840eb80eb0da625f404d8ac100162b1a0adc0b502e23eda061c047099600e42b28513019637545da8e1f0186056c0b881d914e60ac454741d9840e3a1c5da903c82b71cfc0ad87808187132c40d85130aca030c2c341d7827e166409740eb92fa260c04d8b9715862b1c2638caf159d015e1a2875310e216ac3434047808e075c07581d902a205f411581750212015a0ecc1d701d6011c01c86850ede07641058a9d029e2b2c56f83a3015a3622105c76f00721a1402381d70b3a07620f9c25f03e5076654b816d139e2c0456c8a7d074607c44be897b130e36246088be7101a17bc2f6864b0cae4944724914d144d075e02381d702a205f408b85e902ea041c084800900020c9c6b683cb045a471c1ab41d7808e075c54e8adf13b6053c58080c5156a02a605484c083af011c0e8c59d20ea031454b816d07462abc2498d88839f05b404d8ac4831b16740b64047808e04c608a817d02ea04c40c6822a83931ed40b580091946484a0c6c17d031a054202bc00900ad04c60a8809b07a2267c63a8224808f011c075813103922a740a789db15be2a0c0f8897b189a2f9c8bc80a5085a082a0e4c04701d604c401c879d0f6a2d3c052897b17ce187c1a587d6826301ec7438ac113862b2c53b81f11b1225f44c1897b0bde17644c78b9717ce45e450f8005159d011e02380188183084c72481ca808f055401c81c906da00e40aa81c9008e01560d4814e808f00e40aa81c900aa13cc20580c1008e276c61e80cc808f1ed402386f3014a187c905899f09a5011e0e48445087a1ae46fc90c505b201c4098804680ab00e40aa81c90d722d8c0ee841b00a9072635c8443202e512c39f81d7204201c40ec823b21a106a62d0813e81831ae402aca110fbd00e60038039041d014629686c5009603041428ea5250900e6003810d022a05440ba8177020e1dbc0e7822b0f6a001c0a8810702ea)) (q (ReplayFast.packedGroup 6 0x2a4c5518ffb152e1e7401a8c5907b225f44c1897b1822259c5cb8be72246160c02e40518dca3ca402840278f3a009c4bd8be70e96408c3eb405188fa3dea013c79d002a2b940038b07003a25f4608846d0435001e00a800704de055c131879d18b2003c4c181f90c3a2e5c01380f7025d009e3da8068800f007400a80070446009c05c8eb315320e3c92c4027802a001c551800315422a4c62c83d1021d001e2a4831b003a1924074802700a20e8c003879d12fa260c4bd89871822319c5cb8be7101a33dc65c8b750546133c005c3a30e8644a43a58099010e1fec16684d8800f03a40038685002a279c58a879d00161d5463186290185014600a806101e6009c07480070d0a00743248ae5178201440454061804e03a4003838f0f3a25f46268c1118ce2f041d18cb90546174c44783cb00c1021e04c87fb01261e5417386ad0dca310a030c0611f6d009e074808701dd007600a802702a205dc08a8175020e057c3a5801d02c608b426084671a6a032c2a985d30aca045a00ec015004e057c3a5817d041e0544083801d022e040c2f4902304a5007618d801502fa05440ba8115026206940bf818f003a08ac0af80d502a1009e1d78101023a02dc04e802713b603ec62680cc804f0ebc08080b7013a074401340b7802a097c00b409d816e009e00a83af0202047409b879d12fa25ec6268c1118ce2f9c67b802724fe03347428627013a45f48948aaa816f0ebc080811d000e0e3c05b411d802a2d7c62c8aa2816f04041d7879d12fa319c6268027019a168405b4105802a1a044478ae48203006408c83af01de015c1d7801502023fec3994101a0f60ebc00a879d12fa260c6268c1112ce49440828cf70e1a04044ed8adf1d862c047948c6309d622da080c79d12fa3044399801502023f1a077c007002a375430e80ef023a098c00740ef9baa2d8c28481dd1932007c077411d800e005480b85d318c636247e383a31ff504660438018820b00545958ae5100a2c1a080c8051ccd021e6ea8b630a12021a077c01502263d12070c00504d103663da826881ab0e3c09c81af0461033e1f090c6816b0b8c3ce809312fa25ec6088c6717ce2dec67b802722fa1d4c046409f8bbe14dc3ce843b12fa25ec4838c1117ce2dec2c0808322fa1d4c352409da21e1a9484e8516811b10ec07689ae80d3331c12540298f6a072a013c0270052327c4df40518f3a25f460888cf01da33dc4bd8be713062e5c60d896711a6319c001874b18b246e421d87d702f6274c28b84d50ae615bc46086a5108a23bc42e917d16de4a041508051105a1ab40ea87950cfa0c1418484ab0139011662c874b18c605ec3ce897d182233dc4bd8be713062e5c4b38c672246098403482e307c62f5445584d7008901a64df8069010733dc89182610a2d01a60bd88c1125205841f340518e963164631862d07ce34ec0fe808320b611e435840458e9645f4022404d8c620f843ed40458a2e1fe40cf8776802f31640ab4015816a014408d811502a201a400a835d034a05d4083817f002e011409c808d009a011c265815a809b1ae438e809f02e21a7c06c81e72411005e0288115002a06940bf80b5023605dc0a880690c920d7400b810d0a92013409c80cf02d60a9c17d8944819f014405a811b022a04340ba813b0ce60f44172914f0009014606780b5153201a400a835d1d660144022925880a3005475980cf016a2a64034835d002e4964026c04d0d8a0a143058050819f03a400a4069816a01a41ab811b02fa04540a88175003a072411540b5802a0d7405a80cf037e0452067c0b5002a02e60d6835c816b01a408a801506ba37545b18509034a021c0bf40979822426c73d869480d30ebc00a405b8bb22c0202bc16d0b3a053a01fc1f9145204ba00ac05b007e00540a8811502ea041c3da804782ee05440b58009000219ec5ba8995131a25545f393571a561b9c28a8e490dda0a7425385b10d4203842dd403997fe1f5a00ac05b008e005401c81d722422f04324879d074625f44bd89871822319c5f3880d119e32e45ba82a30a2a45e408f85e310a2061426a4039802a016c02380390aaa3e7c2aa81970aaa115c324805700d235c423640578aaa025c02b846d1326164c450804513a621b455840578aaa025c4e784c1155e011635b852d009a010c025835f0a1625449d48071034602e200ac04708d2005201bc10107d60cda00ac03f002a1e744c18b970f6a372455093d518c500560228015007e016c023803900ae04fc0f980370241015e324805700d2177c6ca8d4e80af297413380370f6a015c1d1879d1b1225f44bd85e318ce2f9c15191790131015e53c8aab15c604643ce403794ba02d45b18dd501fa01dc3da82b9006e196c32e90ae808b005401f805b008e00e402281b50f3a25f44bd898718ce2f9c40691790a2a047c4288883036a0864324876f01de015c12f81bd02da04a41718fab0339011601c80ef00ae011429b859f13962b5c2608aac808b30f4022405782b6181c3058498802b00fc1b7805b008e00e42aa8015137606645498a970bbe14dc02b8a7303e202ce6c48d7312fa25ec1d283a7120e234c5f391791ad61454054c0990d4a133426188471a3d015e00a803f0f6a3724550867b00b6011c01c8555152e14dc0cc85df152626ec2968201008603545478b5f08a2) (ReplayFast.packedGroup 6 0xfa040c007042e004203ac0050f3a25ec5f3902313c901ce1e8804c80d3018470f80110d0a1e744bd8be70dda1f6400284c716d601345714061800e136c0084051800a072a01fc50f245500966bc800680230044012807b036a1e744bd8be71b4600fc0028210804b00945708acd13be4f04026cc590f3a202c4be897b130e00ec6088be7101a45bc3768047a2ce00ce2678a26804b0044339879d12fa260c4bd898718ba30445cb8be7101a3284053915d004a4af404080970066013434a905500762b62012c0070f3a25ec5f3867313062e5c8ae897d18ba30440538ca1130e203400880250102025c019804d0d2a0e743a7403b87a21852019cadb161e0e4c1e8874300e90096003879d12f62f9c3398983172e25f462e8c11014e32840088ac71582386c34a83a70e9d00760288018802300ec01280691c3e00445708acd13be0182008c03b00d2007470f80250ada1e744be898312f631746088b9717ce2dec650864d22ba00cc04b801100e6011c555401d9c3e270c5608aa9003a1e748fe852912fa260c4bd8615172e2f9c896869480e70f741758be716f628948868c3900e50046557850f05d60042039d12f115500ee01d8069817619cc012816d00f607343ce897d130625ec62e8b9717ce413437281b503f2368c108806914e210a40028537019e324c12d88d480d3005405d879d12f62f9c6d182110dda31643398983172e1b948268987101a25f44838c5d02da07348b380050a6e033c08f8c9311aa1a94419895705e61eac38b842900b23c144ea403b804a00ec5708acd13be4f04030cb0318b21e74405897d12f6261c30a85f1015d011e1c9879d101625f44bd89870c2a17c46088be7101a19348448da30e8630d4200403b807619243ce897d18ba3ac465080470ce61e744c18b9712f62f9c8ae897d18ba30440538ca11d6200ec56080990435011e0408189008d01762cf8250808f1e744be8c5d0ce63044053897b1ae61f04538839d169210a426a819b017d00ee0128057004a1e744be8c5d1822328401d800713062e5c22a808100e500ee9359352804f08742ce8220804b009c012807b011201140de81fb2531009602380270f3a25f462e8ca112f62dec5f380250ada014c019803a80a7001c028c4cb2291011e0138044807725f462e8ca112f62f9c4c18b9714ee2b345608eb122ba3c2c04c4027804a009c05d867300f60734324856d0f3a25f44c1897b172e2f9c5bd904d0dca00ec0de82eb144a1f3c89788d5040603c201dc00701761e744c18b970ce625ec5f386e500f641344c3880d1ec600ec10c940d071606d40fc80d30e863164200826716e100ee00381e503b646b416a4033819e020455b933f07ba00ea013c02700661e744be8c5d1942261c406897b17ce25f46088047072630748b783d10802100c2f285e322ce145c414404781022b82013c219004d00ce10c8025099615942b1802700661e744be897b18ba2f9c2658563084600140188ef90ef61a2c7628b788067144c39a81a125260f240028ded080a0492013c01d158100962b680250066009c023879d12fa3174650897b16f62f9c4c18b9700a22a143658ab680a33044326809715061b2c55a40478f3a25f462e8ca112f62f9c4c18b97155229dc5658acd1e1639f44038a030bde36241d38ac0806701ec0a781bd03f61e744be897b17ce2dec3ec8e7b0075009e10c8027003a001c1b8880a804f00940138007004a2b844e38aab22920bac2e98033073a3622019c79d12fa3044326897b16f62f9c4c18b97012e1a548978ab4804f005413689c315522b2c566876f0ce61e740c5897d130625ec4c28c4d18ba30444698b9717ce24cc05386e51cfa280c2f78d8914de330c0a38141000a187c019896a804b009c05d814f0ce61e744c1897b172e2f9c8ae804500f61e744bd8be71cf6260c5cb897d104e0c6c10c8025000a341c0da4027804e011600380bd1b49009e10c879d12fa3044022801d22de0e4c01880270009011600380450f3a260c5cb80470816009c1c58688808f001c0398ae0808b059400340278f3a36244be898312f617642f28b9717ce276c0298b26803b09b44e18acd0ede054a00ac2f7000d003e894808c8017337457b4007800e00540af874b02a2041c0ba81150016267c6d1822b0f6a011c052400b82ea04540a880151822026c5ba80d90455001e003835d003a192408e80b7001e009c0058ad90b260112005c027000e0d7405b811d003a19241d1835d0e9635a401a8c590016318c6c4897d13060f5c1ec85f10be630446338967172e26fc2b78517103e2dd442d80ab0d563ca409e8f7a808b0d7400a8aab1f8e2b64106809f0089003e0138549000e0d7405b811d003a1924007800b87460d746b4803518b236244be898312f6261c1eb8c11172e2f9c40689bf00161c345ba4027800e0d7405b811d002a279c61e8104801f001c1ae80b7023a00545728aab0026000c8e080b50009001e00a8007004e098c007819704de00540ab8c59036a06646b48983172e18741e580fd067a42642c54027800e007401380b9030d009e003831b00ba009c3ce805d00c20074324897d182233dc4c3880d12f62f9c4c18b9712ce319c626874b18b21f5c22b83a319722dd48bc82a3099e002c2c18083116e02ac0284061802a42ca02ec0151376))) (q (q (ReplayFast.packedGroup 6 0x7c01080298f6a082200fc0070022029400e801300fe1e744bd8be7029e30041e5825f17a61ed4060401d8052004c021801d16b61e744c3880d12f62f9c4c18b9712fa304400f864900ea00bc6c48d7304f6435c62e8ca1007e22fa017c5df0bca093c2f189cf16062abc81a85150af613541eb8cc110aa1f640ce88988053001c009802f003b010c00f8013003a00a4003801706b600440188f3d017a0f2c188838b1a6a1ed43aa841c8053005c014401d8086007c10d801d1ced010e00980750086012c237800716b61e74014803112fa260c4bd8c4d1ae615b462e8b9717ce2dec650807115c22a1455b91f70a2a05e46b583d72212460c040c62305de210a038cb5b1b1209ec46989070e2201ac01fc515007d01ae00a827b00220dbc56c8aab117a14dc0bc8d6b12d6052c0a0862d0abe171c20a86a48097001c0098043005f038c5ad80110f3a25f4608802e808701d400f8013002200840188037800e0d6c6748f3d01fa00dc8ff40318052070422b80f50f3a35cc6c483a712fa260c4bd827b172e2f9c28a8695263500a62ef824f0bc6273c53e8b0300f247f461580988043001c6d2868905120ed40db401f804239bc0098021003e001c07180110aca2d7426e827126ea112403581ee803f00847378007002600840aa80e3000e00442b285670a8e1574224937500e2007c1458fe302164312010c01300ea00a4018805b16b61e746b98d8912fa260c4bd827b18ba2e5c5f38ca102e6008497a862d20ea00fe1d38694806300a45ad80110f3a25f4608800701c600be2b285d30a4100a6014805b000e0d6c00880191e7a1ed41e5803127721d541934029800e0d6c7a580108027001c009802f014205b406e8011005e004c0408028805f004c0a781a9000e00fc009c02f0086001c02580a104321dbc00988bf21ae1e744be8c5d1942054a025c0070142020a021c02f000e0284362852d0096125c021841b10de001c362836500964ed45b980710a5a125c26f80430836109c0508041013a115c72c847102461e7433483d70f16261c0c982bd086100be017801b1cdd020600384270086097c364402f800e15dc0b282190ede02043b790750b3a00bc4ed8153164d0206003816504322b644e78b03155e0d240a9407b8f6a004203ac0a50021004e049809c80230044009808103820044009807516b501e60458ad880932b941a98a888027001c0088079011a387c03d80a300260d24113919f052650d40244079800e006c03c82930106031203cc007003601ec110811900f2026e2c98242812f164c1104081800e004419f825880f7004403d8081012e026c008809d88e20d2422b409b800e02845ad4097800e03240084081802202045ad809101272d6c02088bf069204ca020c00700861b1402040918142001a046c1b5069206f2040c011005e001c0088b5b02ca0adc159407b802201ec0408087002e0702045c35314f9021e00382b50cf1020e03c8e768103001c0418081012201ea041c00700f201ea040c007014201ea03fc1b506a6022203dc01900eb001c15a8bd31c16375200dc01b000d01ce00380e322f63eda036c5150119018615d86f70839007600e800680b7177c02d405188b6208424393f6809b001c03c8113034d01268428ad8808f145c684403f829e05940c6403ba46e001a00bc00701c6369434482892411004601d81f9002e001c01f803b03f201ec008804702da14dc02481bd040e0bac65582110396466474f404982da164c09781b5009202240f8805712f62f9c3768da303961d1406f80dd000e1adc29682bf08d61a7c3c5843703c60b6c15480ff06cd011e003803b036a0044034804680931ae4041403f800e00ec0fc81b5002200fc023c1bd040e32ac1088934807f001c445808903e225ec5f386ed00a100ee01d803f00221a14023804907a231644f380728093270c5688c5901da00d41ec8098808f2b044e38ae510b21e7201dc0611c3e00fc008804d00da01d401d800700da0e4c3b786850da632ac02381f114ea29f41758e1d0092263203ac007002200fc0308e1f009a01b4554807519560202036c00715822aac56c82eb0a6e0ac49aa8a7919562b8a026c0611c3e00fc008806d00fe00ec003868519561e740268983137e26dc60d8cba80ff01b40308aa900fe0206263893480ff001c0308aa9138601b470f803f00221c746558da91b6a29dc561897b056214a40c18be70f2a1e5c17682ef064a1d8428a899680db001c0308e1f00222b0455582eb056229e465589b280c300fc036806100fe00ec04040838caa001a040c007002200fc036806100fe222c03a407f9582271c571824f00fd00ee3ce83d112fa25ec4c3803b18222f9c406916f183a35ac37680cf209a459c2678fda80db001c3b7803f00221a143698cab00c201b403a879d008f0f441c9897d130e00ec608880d1c3a45bc60e89cf008d01d601f89c3158a36d42ef8537016501b656089c715b2093c29b8d891ae61e741cd839d12fa25ec6268a2717ce07b46b580cf209a04ac1bc806d0d4101a626d8006807f00143ce897b17ce260c5cb803f0c920044342807500d227942ba811080eb0044342879d130625ec5cb8be713ca01a433d8cf10dda1b943904069a7922b3c57189e3009900fe0348e6f00d2006403a879d12f62dec0408e030b3a) (ReplayFast.packedGroup 6 0x15b400f8018801f25e453884c5001d007e0de81b504be44a472f80da803306f40da825f2252330420380670ca622aa007c003036a004c0ab82cd039a00441b78f412226024a005c04b00ea08640098003000e02343ce8987101a260c5cb896712f625f405d81bd02ae06d40e6801b02da14dc62e86731dfa2ee45388d19138210a417687f30f56217413c806500ad001e00180130016001c03f879d1306259c1318228800f000c003806902da02c406e40078006001c0cb80030176002c053807b0036070c123807f1a19001e00180130052055c04c8f3d07960064003800e803300a403880a7003606ec040400b8006012c03481970006004c025806902da00a40ab8f3d0796002c007c07f18b1002e1df8236800f000c0b6819700260efc86d805c8007008c00c8003006e000c011800b001e177c2c991e11ae5000e009800f0032000c01182d300422f940228b5b008d000e0088019001e1ed4003801f0b26000c589401f80062c12003c0070022007c05c84e10f6a004c0c08023001e012402193b318c6149c76b401f8026006400f82208033008c005801100e200640348b5b1ae6174c039856b088a022a011c027000e024400780130045002e007800b006200941698b5b00422f940078013008a011e2c98ab113362b6a022c0f5155e2bf4733827e804b002c018804b002202e425d802500421c3c00781c1006e008400780130f3a10ec4be897b18222f9c07a808f114a115a01bc021001e01e457e86291add0096008804b01721bcc0078007002613840c080430882149c06084e30cce12c429f80a30965002e025800f0022009400586f70f6a4efa005c00f0026002a018c04b004f003c05780b11ced008e04b82428043003c00990b2803f026c007c0110026001c0138037001e016400f8b5b1ae61e744bd8be7014a177c0108b06803f003c0088007004e016405980b107161f0445f8993189a470c099400f8022004c0038027006e016400f82bb008a2d6c3ce897b17ce003c2cf802195b23704557401f88de003e0088013000e009c01b80a500b201145ad80231b121e744c18c1b008e14dc4be89070b02261c40688d304f61924010870d001e007c1d3857b10aa00c4162879d12f62f9c036400f8f3a25ec5f38aab074e145400740218022004c0038027006e01643428020808f09ec56c89cf160e2abc53e83a70e1a011c691402396b6001c32480130bbe178c2f2824f0f7a273c5838aaf14fa470c38782cd130e15ec4068855004501160088013000e009c02c80b10f6a018201bc0370099009e03a8019008a012c0098221044e177c013404b8026031c00840458032001c0098011006e017411040279ae60d2412e4019800e004c00880710122159490485d3009602ac0638b5b1ae5001e0038018803b12840294007803a001c0138044800f009c03a805b003a004c00880291e7a001c1e5806b0f6a0e2c9d98d34808b2d6c3ce897b17ce004c83a93ed07ae1f64733859d1d850076013801d016239ba013c01d002602bc0388025016e01142b28b5b0226151c2e98d730de6027a00ec01d0026009a00ec0130022006c02280c70039001e05e80068187049c00340c19ff2001a05fcbf3000d02e61578006816f056400340b59956001a059d269000d02c61498006815f467c00340ab8d12001a054c427000d029e6d280068147035c00340a197a6001a04fd00d000d005600a848c813b0784003409999d2001a049c0150761022e88b8006810744640034081933a001a038c0e3000d01ae188800680af00540e94055862e001a029c01501a1012e1d98006807f07ac003403b83d2001a017c359000d00a61ad8006803b001c071801b0aca2d6c6804013805e0044009803f00b203ac0088013007600bc04481b5003a07c44c18b97005100fe017801300ae009402a402f80ea00bc008801300761a143b7804b00a601645ad879d12f62dec5f38983172e008456c89cf14fa2bac557803f0a2a05e40ff91dd171e1e54177815c8043167c0104059800e038c5ae8a5d088a360a029c007005e0044009803b06b6136c73b80bd070e3cf2025c075005e004c00c800702b239ba021c0531ced00fe07c8ad88077001c1b2803a806306740b78169037100be003807500260a4c008801d16b6009423786850ede1e744bd8be7005e008456c8aaf0aa22bf2017c00700260a4c008801d16b61e744bd8b7b17ce01d4012846f0d0a1dbc2b6802115b229f4557851507ae05e45c78d6b010214a2010c0150f3a25ec5f3897d11a630444838c4d00220dbc29b85df0b02458470e827b003e14542c1802118721c7c51381ed099a130c2af912701623c32010c79d12fa30442c1897b17ce14548b08e1d04f614dc2ef89070b02234c008836f07b235ac054401f802a25f460891611c3a09ec29b85df120e16044bd8be711a63134008836f155601ac4b581791ad6016431686a511720eb200ec007192a0aba009c01d004205b406e801d004205b405d801300fe02243ce897b17ce25f40da801f005e097c0de8c390fb600c428a862922f219cc29486231382210a018c07f0f3a00bc4c18b97000a0822017c011006e065a010c007003a02ec009807f0f3a25f462e801101c600842b28b5d0c0e108c9ba81c30f6a091c3474021803a015400e801300fe1e744c18b970022)) (q (ReplayFast.packedGroup 5 0x540078010802f1ed4008c003000e0054006822b0022045c2ef8175002630746d880b50212264c314817f1142046c04382548023000c115800d002e05d41e88da31342267c4508d3d182222bc00980110236000c0ba8015001a02d40bf8255016e006439a8762802f000c1158015001a000405a817f02ea0f4400b811b14522684450806904a9005e0018001001a02d438e8745002a02dc52e806f007e0dd400c809d05061bc47aa80168033003438e8a5d007e0dd47d6806f002a01dc2b08055050604d4378801781ce161200ac0a5000608ac00c81748023000c003800b07261a143b786d30e3a36a409c8cad0f2a30748b7906106fe050c019400d8006001c00580110236005c314800d06de05d408686730f6a05ac00480011c92267c6089035009e21ec0424011800600340ba810d002205fc061801e8023000c008800d02ea043410c8091077e058c05280150c5a18ac0208003000e045c08686730272099410286a10d4a216c010900922c1008600580070e2600ac2c183a7132614c46db82ed00ae2eea00ac0070006045c2ef8537077e058c10c867319823f4c4d0899f0e261c446db8881182227041768583002a12443474011800e000c006810d02fa005c2ec861f0f6a004200fc7b502c600040314017814a00360018007003e05fc0068649045605d40868021010e046c00b811717fa001c0058003023614d433981b302ea30ac11580130da6008c12b8db1183a1d7c3188993132a26343378245192623dc1798821068212b421484188047000c003800b0ce606cc08d8c2b23fa17cc28b80230c6218bc35240238016001c0018673036647f42f984d511de046c29a80130da642244d0899f0aae36dc69e824517ba4804179802d095a200a010c007000605d40bf8c2b07a20e4c0b182ab04aa018c44f88a10ebe22bc46684ef1c45007e00180070016007c08b800d02ea08ac1e88393021a19cc010811b0a6a008c02f8343007a09144c686310c5e22c44d0916f0b060df474f802b053e1a92011c00301520922010c003000e007c08b800d02ea08ac0098393021a19cc1df805f0a62001200fc091001900660028012801b000c0ba822b001a004e0018007001200047cd400d8006001c115817502fa003400240118006001c0b580011bed002e0018176800f0544001c011000e000c009800b0f6a07da007c059016d002e0058003016202bc075400b8006001c009808d0f3a31344be8c5d12f62f9c4c3880d001602240258157036a260c4b38d97045213b400c812f16f62e5c05d81bd039a07fc5dc800f13ee31e40e383d505de014200cc003036a004c0ab82cd011a) (ReplayFast.packedGroup 4 0x400a8017000600240058007001e1bcc01d86a308461c3438786f70022045c002816302ea08b43a587d91342267c4848d3d1822234c726858309aa15bc477880f106e00342ef801d0abd00060008009000e000c0b5874704d2004408b800502ea08b40098327015a08aa00bc003001200140b1817f03fe0aac0ba822d0e96251c68840158012001c00181750e963e6c09d40118006003c0088015015e05fa00ac0070002000c004816b04d200140b1874102e9004600180070002001400d87b50429001600480010006001c005800f02ea1d2c00a8117006a00141b7801704d205ac18f801102fe00bc01d80bf01060e2c25d87c104d601f44c68d3d17ce33c43ec81b107b60392008c0070002000c004801704d2005408b874b002205d200bc7b5000b0024003800302ea005408b874b045600147cd401580d2003a008cd1512c625846088be7000e002c00480030e961f64891916102ea00d4452831f046500160008007000609a400287b50bbe095a007c0010006083a006c001000e000c07040098002000c0af40018006001c00a8011001a045c000811b0c521ed400740018006001c00a800d022e177c00b800900020c9c1e580a10459003e0048001007100360038003002a003400b816b0012000433d8f2b02fa155409c8095001a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h63 h64 h76 h96 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u51 Z911 51),Z3948,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1609 u64 64),Z2360⟩,⟨⟨(R u7 Z296 7),Z3534,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4039,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,(R u57 Z2505 57)⟩,⟨⟨Z519,Z3697,Z519,Z519⟩,⟨Z1280,Z4115,Z1280,Z1280⟩,(R u71 Z1994 71),Z2760⟩,⟨⟨(R u71 Z717 71),Z3861,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),(R Z2196 u59 59),Z2899⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3378,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z962,Z3964,Z962,Z962⟩,(R (R Z1687 u105 105) u113 113),Z2386⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4058,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1860,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z586,Z3739,Z586,Z586⟩,⟨Z1330,Z4136,Z1330,Z1330⟩,Z2038,Z2782⟩,⟨⟨(R u76 Z772 76),Z3883,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1493,(R u44 Z2240 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z995,Z3986,Z995,Z995⟩,Z1731,Z2421⟩,⟨⟨Z391,Z3608,Z391,Z391⟩,⟨Z1168,(R Z4077 u96 96),Z1168,Z1168⟩,(R u6 Z1914 6),Z2690⟩,⟨⟨(R u6 Z641 6),Z3783,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1376,Z4163,Z1376,Z1376⟩,(R u57 Z2080 57),Z2803⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3910,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1528 u96 96),(R Z2297 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,Z2469⟩,⟨⟨(R u76 Z460 76),Z3642,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R Z1215 u96 96),(R Z4095 u96 96),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1951 70),Z2712⟩,⟨⟨(R u70 Z676 70),Z3826,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,Z2161,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z878,Z3926,Z878,Z878⟩,(R u63 Z1550 63),Z2336,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3952,Z925,Z925⟩,(R Z1613 u64 64),Z2367⟩,⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1835,Z2560⟩,⟨⟨(R u76 Z556 76),Z3710,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1293 u58 58),Z4120,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2002 71),Z2765⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1475 u89 89),(R (R (R Z2220 u105 105) u108 108) u123 123),Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z976 u52 52),Z3970,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1701,(R u63 Z2394 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3581,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),(R u51 Z2613 51)⟩,⟨⟨Z596,Z3752,Z596,Z596⟩,⟨(R Z1344 u59 59),Z4142,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2049,Z2786⟩,⟨⟨(R u1 Z795 1),Z3895,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R u44 (R Z2248 u12 12) 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3445,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1002,(R Z3990 u96 96),Z1002,Z1002⟩,Z1742,Z2435⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3614,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,(R u6 Z1921 6),(R Z2694 u115 115)⟩,⟨⟨(R u6 Z648 6),Z3789,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1382,Z2117,(R u63 Z2808 63)⟩,⟨⟨Z854,(R Z3914 u96 96),Z854,Z854⟩,(R Z1533 u96 96),(R Z2302 u61 61),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3508,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1060 6),Z4008,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1795 u115 115),(R Z2483 u108 108)⟩,⟨⟨Z474,Z3653,Z474,Z474⟩,⟨(R u57 Z1226 57),(R Z4100 u96 96),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u76 Z1417 76),(R (R Z2168 u105 105) u122 122),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z886,Z3932,Z886,Z886⟩,Z1571,Z2341,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z947 u115 115),Z3956,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨(R u71 Z310 71),Z3559,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4049,Z1110,Z1110⟩,(R Z1847 u108 108),(R Z2566 u58 58)⟩,⟨⟨(R u76 Z574 76),Z3719,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4125,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2011,Z2770⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,(R u44 Z2225 44),Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3405,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z983,Z3974,Z983,Z983⟩,Z1715,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4067,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z612,Z3758,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4148,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2060,Z2791⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1506,Z2278,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3469,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1746,(R u44 Z2442 44)⟩,⟨⟨(R Z442 u12 12),Z3620,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1186,Z4086,Z1186,Z1186⟩,Z1926,(R Z2698 u115 115)⟩,⟨⟨Z656,Z3803,Z656,Z656⟩,Z1390,Z2122,(R u63 Z2814 63)⟩,⟨⟨Z863,Z3918,Z863,Z863⟩,(R u63 Z1538 63),(R Z2324 u105 105),Z3200⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3515,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4012,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,(R Z2487 u108 108)⟩,⟨⟨(R Z496 u12 12),Z3663,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1234 57),Z4105,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z697 7),Z3837,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1429,(R u44 Z2172 44),Z2863⟩,⟨⟨Z896,Z3936,Z896,Z896⟩,(R (R Z1584 u96 96) u127 127),Z2346,(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z3960,Z951,Z951⟩,Z1661,Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,Z2583⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3730,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨(R Z1321 u122 122),Z4130,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2025,Z2778⟩,⟨⟨Z755,Z3879,Z755,Z755⟩,Z1488,(R u44 Z2231 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z3982,Z988,Z988⟩,Z1724,Z2412⟩,⟨⟨(R u1 Z382 1),Z3599,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1156 71),Z4072,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1902 u69 69),Z2686⟩,⟨⟨(R Z628 u69 69),Z3776,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4158,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2072 57),Z2796⟩,⟨⟨Z814,Z3906,Z814,Z814⟩,Z1516,Z2285,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3488,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,Z3998,Z1031,Z1031⟩,(R u51 Z1758 51),(R Z2459 u64 64)⟩,⟨⟨(R u76 Z451 76),Z3629,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1202,(R Z4091 u96 96),Z1202,Z1202⟩,(R u70 Z1946 70),Z2704⟩,⟨⟨(R u70 Z668 70),Z3811,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R u44 Z2130 44),(R u51 Z2819 51)⟩,⟨⟨Z872,Z3922,Z872,Z872⟩,(R u63 Z1543 63),Z2332,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3522,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1076 6),(R Z4035 u96 96),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z506 76),Z3672,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1270,Z4110,Z1270,Z1270⟩,(R u7 Z1978 7),Z2756⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,(R u44 Z2179 44),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u51 Z902 51),Z3942,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1592,Z2356,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u51 Z913 51),Z3949,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1610 u64 64),Z2361⟩,⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4040,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,(R u57 Z2506 57)⟩,⟨⟨Z526,Z3703,Z526,Z526⟩,⟨Z1286,Z4116,Z1286,Z1286⟩,(R u71 Z1997 71),Z2761⟩,⟨⟨(R u71 Z720 71),Z3862,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),Z2214,Z2902⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨(R Z973 u52 52),Z3965,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1693,(R u63 Z2388 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4059,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1864,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z587,Z3741,Z587,Z587⟩,⟨Z1333,Z4137,Z1333,Z1333⟩,Z2042,Z2783⟩,⟨⟨(R u76 Z778 76),Z3884,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1494,(R u44 (R Z2245 u12 12) 44),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z3987,Z998,Z998⟩,Z1733,(R Z2432 u127 127)⟩,⟨⟨(R u65 Z396 65),Z3610,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1170,Z4078,Z1170,Z1170⟩,(R u6 Z1915 6),Z2691⟩,⟨⟨(R u6 Z642 6),Z3784,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1377,Z4165,Z1377,Z1377⟩,(R u57 Z2081 57),Z2804⟩,⟨⟨Z845,Z3911,Z845,Z845⟩,(R Z1529 u96 96),(R Z2299 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z4005,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,Z2471⟩,⟨⟨(R u76 Z463 76),Z3644,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1220 57),(R Z4097 u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1952,Z2713⟩,⟨⟨(R u70 Z677 70),Z3827,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1411 76),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2835⟩,⟨⟨Z880,Z3929,Z880,Z880⟩,(R u63 Z1552 63),Z2337,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z3953 u96 96),Z926,Z926⟩,Z1640,Z2368⟩,⟨⟨(R u71 Z303 71),Z3551,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4045,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u76 Z559 76),Z3712,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R Z1294 u58 58),Z4121,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2003 71),Z2766⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R (R Z2221 u108 108) u123 123),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3386,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z977 u52 52),Z3971,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1705,(R u63 Z2396 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3582,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),(R Z4064 u96 96),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z599,Z3754,Z599,Z599⟩,⟨(R Z1345 u59 59),Z4143,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2051,Z2787⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R u44 (R Z2249 u12 12) 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3446,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1003,Z3991,Z1003,Z1003⟩,Z1743,(R u44 Z2436 44)⟩,⟨⟨Z421,Z3615,Z421,Z421⟩,⟨Z1178,Z4082,Z1178,Z1178⟩,(R u6 Z1923 6),(R Z2695 u115 115)⟩,⟨⟨(R u6 Z650 6),Z3791,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,(R u44 Z2118 44),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z856,Z3915,Z856,Z856⟩,Z1534,(R u125 Z2305 125),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4009,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1796 u115 115),(R Z2484 u108 108)⟩,⟨⟨Z487,Z3654,Z487,Z487⟩,⟨(R u57 Z1229 57),Z4102,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3832,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u76 Z1421 76),(R (R Z2169 u108 108) u122 122),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z889,Z3933,Z889,Z889⟩,Z1572,Z2342,(R (R Z3312 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z948 u115 115),Z3957,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u1 Z1653 1),Z2374⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),(R Z4050 u96 96),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1849 u108 108),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3721,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4127,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2017,Z2771⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,Z1485,(R u44 Z2226 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z3975,Z984,Z984⟩,Z1716,Z2404⟩,⟨⟨(R u1 Z376 1),Z3595,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1152 71),Z4068,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1884,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z619,Z3762,Z619,Z619⟩,⟨Z1354,Z4149,Z1354,Z1354⟩,Z2061,Z2792⟩,⟨⟨(R u1 Z806 1),Z3901,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,Z2280,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3470,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,(R u51 Z1749 51),Z2444⟩,⟨⟨(R Z443 u12 12),Z3623,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1187,Z4087,Z1187,Z1187⟩,(R u70 Z1938 70),Z2700⟩,⟨⟨(R u70 Z661 70),Z3805,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,Z2124,(R u63 Z2815 63)⟩,⟨⟨Z866,Z3919,Z866,Z866⟩,Z1539,Z2329,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3517,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),Z4032,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u44 Z1801 44),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z498 u12 12),Z3665,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨(R u57 Z1235 57),Z4106,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨(R u7 Z700 7),Z3839,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,(R u44 Z2174 44),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z897,Z3939,Z897,Z897⟩,(R (R Z1585 u96 96) u127 127),Z2348,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z3961,Z952,Z952⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1853,Z2586⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3733,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1322,Z4132,Z1322,Z1322⟩,Z2028,Z2779⟩,⟨⟨(R Z760 u12 12),Z3880,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1490,(R u44 Z2234 44),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3418,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z3983,Z989,Z989⟩,Z1725,Z2413⟩,⟨⟨(R u1 Z383 1),Z3602,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1158,Z4073,Z1158,Z1158⟩,Z1905,Z2687⟩,⟨⟨Z633,Z3778,Z633,Z633⟩,⟨(R Z1373 u123 123),Z4159,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2074 57),Z2797⟩,⟨⟨(R u65 Z821 65),Z3907,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2287,Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3491,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z3999,Z1032,Z1032⟩,(R u51 Z1760 51),Z2463⟩,⟨⟨Z454,Z3632,Z454,Z454⟩,⟨(R Z1210 u96 96),(R Z4092 u96 96),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1947 70),Z2706⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u76 Z1404 76),(R u44 Z2132 44),(R u63 Z2820 63)⟩,⟨⟨Z873,Z3923,Z873,Z873⟩,(R u63 Z1544 63),Z2333,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3524,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1077 6),Z4036,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1810 44),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u76 Z507 76),Z3689,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1274,Z4111,Z1274,Z1274⟩,(R u71 Z1988 71),Z2757⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1436,Z2181,Z2890⟩,⟨⟨Z903,Z3945,Z903,Z903⟩,Z1595,Z2357,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3331,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u51 Z916 51),Z3950,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1611 u64 64),Z2362⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3546,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1831,Z2541⟩,⟨⟨(R u76 Z554 76),Z3707,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1999 71),Z2762⟩,⟨⟨(R u71 Z721 71),Z3863,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z974 u52 52),Z3966,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1696,(R u63 Z2390 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4060,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨Z590,Z3746,Z590,Z590⟩,⟨Z1336,Z4138,Z1336,Z1336⟩,Z2045,Z2784⟩,⟨⟨(R Z789 u96 96),Z3885,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1496,(R u44 (R Z2246 u12 12) 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3441,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z3988,Z1000,Z1000⟩,Z1736,(R Z2433 u127 127)⟩,⟨⟨(R u65 Z399 65),Z3611,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1172,Z4079,Z1172,Z1172⟩,(R u6 Z1918 6),Z2692⟩,⟨⟨(R u6 Z644 6),Z3786,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R u57 Z2083 57),Z2806⟩,⟨⟨Z847,Z3912,Z847,Z847⟩,(R Z1530 u96 96),(R Z2300 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3505,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1055 u69 69),Z4006,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1777,Z2477⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,⟨(R u57 Z1223 57),(R Z4098 u96 96),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1958,Z2719⟩,⟨⟨(R u70 Z679 70),Z3828,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u76 Z1415 76),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2836⟩,⟨⟨Z882,Z3930,Z882,Z882⟩,(R u63 Z1553 63),Z2339,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,(R Z3954 u96 96),Z929,Z929⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨(R u71 Z308 71),Z3553,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4046,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u76 Z565 76),Z3713,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1295 u58 58),Z4123,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2004 71),Z2767⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,(R (R Z2222 u105 105) u123 123),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z3972,Z981,Z981⟩,Z1707,(R u63 Z2398 63)⟩,⟨⟨Z368,Z3589,Z368,Z368⟩,⟨(R u71 Z1146 71),Z4065,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1876 u5 5),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1346 u59 59),Z4144,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2054,Z2788⟩,⟨⟨(R u1 Z800 1),Z3897,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1502,Z2276,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨Z190,Z3456,Z190,Z190⟩,⟨Z1004,Z3992,Z1004,Z1004⟩,Z1744,Z2437⟩,⟨⟨Z431,Z3616,Z431,Z431⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,(R u6 Z1924 6),(R Z2696 u115 115)⟩,⟨⟨(R u6 Z651 6),Z3792,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u44 Z2119 44),(R u51 Z2812 51)⟩,⟨⟨Z858,Z3916,Z858,Z858⟩,Z1535,(R u125 Z2316 125),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),Z4010,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1798 u115 115),Z2485⟩,⟨⟨Z490,Z3656,Z490,Z490⟩,⟨(R u57 Z1231 57),Z4103,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3833,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u96 96),Z2170,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z892,Z3934,Z892,Z892⟩,(R (R Z1582 u96 96) u127 127),Z2343,(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z949 u115 115),Z3958,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u1 Z1655 1),Z2377⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4051,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1850 u108 108),Z2579⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3722,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4128,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2019,Z2776⟩,⟨⟨Z742,Z3877,Z742,Z742⟩,Z1486,(R u44 Z2228 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨Z986,Z3976,Z986,Z986⟩,Z1721,Z2409⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),Z4069,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2684⟩,⟨⟨Z625,Z3763,Z625,Z625⟩,⟨(R (R Z1370 u89 89) u123 123),Z4150,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2067 57),Z2793⟩,⟨⟨(R u1 Z809 1),Z3902,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,Z2281,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3472,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1752 51),(R u44 Z2446 44)⟩,⟨⟨(R u76 Z448 76),Z3625,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1193,Z4088,Z1193,Z1193⟩,(R u70 Z1940 70),Z2701⟩,⟨⟨(R u70 Z664 70),Z3806,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1399 u12 12),Z2126,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z868,Z3920,Z868,Z868⟩,Z1540,Z2330,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3519,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1073 6),Z4033,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1803,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z503 76),Z3668,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1237,Z4108,Z1237,Z1237⟩,(R u7 Z1976 7),Z2754⟩,⟨⟨(R u7 Z701 7),Z3840,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R u44 Z2175 44),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z898,Z3940,Z898,Z898⟩,(R Z1586 u127 127),Z2351,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,Z3962,Z953,Z953⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1857,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z580,Z3735,Z580,Z580⟩,⟨Z1323,Z4133,Z1323,Z1323⟩,Z2033,Z2780⟩,⟨⟨(R Z761 u12 12),Z3881,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1491,(R u44 Z2235 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z3984,Z992,Z992⟩,Z1727,Z2415⟩,⟨⟨(R u1 Z385 1),Z3603,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,Z4074,Z1163,Z1163⟩,(R u6 Z1909 6),Z2688⟩,⟨⟨(R u6 Z635 6),Z3780,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4160,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u57 Z2076 57),Z2800⟩,⟨⟨(R u65 Z824 65),Z3908,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2289,Z3178⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,(R u51 Z1763 51),Z2464⟩,⟨⟨Z457,Z3633,Z457,Z457⟩,⟨(R Z1213 u96 96),(R Z4093 u96 96),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1949 70),Z2707⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,Z2135,(R u63 Z2821 63)⟩,⟨⟨Z875,Z3924,Z875,Z875⟩,(R u63 Z1547 63),Z2334,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3525,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1079,Z4037,Z1079,Z1079⟩,(R u44 Z1814 44),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u76 Z510 76),Z3690,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1275,Z4113,Z1275,Z1275⟩,(R u71 Z1991 71),Z2758⟩,⟨⟨Z709,Z3859,Z709,Z709⟩,(R Z1450 u61 61),Z2185,Z2896⟩,⟨⟨(R u51 Z905 51),Z3946,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1598,Z2358,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z3951,Z919,Z919⟩,(R Z1612 u64 64),Z2366⟩,⟨⟨(R u71 Z301 71),Z3548,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4043,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,Z2548⟩,⟨⟨(R u76 Z555 76),Z3708,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R Z1292 u58 58),Z4119,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2000 71),Z2764⟩,⟨⟨(R u71 Z723 71),Z3864,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u125 Z1458 125),(R (R (R Z2219 u105 105) u108 108) u123 123),Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z975 u52 52),Z3969,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1699,(R u63 Z2392 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,(R u51 Z2607 51)⟩,⟨⟨Z592,Z3749,Z592,Z592⟩,⟨Z1339,Z4140,Z1339,Z1339⟩,Z2048,Z2785⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,Z1497,(R u44 (R Z2247 u12 12) 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3443,Z141,Z141⟩,⟨Z1001,(R Z3989 u96 96),Z1001,Z1001⟩,Z1741,(R Z2434 u127 127)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1174,Z4080,Z1174,Z1174⟩,(R u6 Z1920 6),Z2693⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1380,Z2086,(R u51 Z2807 51)⟩,⟨⟨Z849,(R Z3913 u96 96),Z849,Z849⟩,(R Z1531 u96 96),(R Z2301 u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3506,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,Z1783,(R Z2482 u108 108)⟩,⟨⟨Z472,Z3651,Z472,Z472⟩,⟨(R u57 Z1225 57),(R Z4099 u96 96),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,Z1416,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z884,Z3931,Z884,Z884⟩,Z1555,Z2340,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3955,Z935,Z935⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨(R u71 Z309 71),Z3555,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4048,Z1105,Z1105⟩,(R Z1846 u108 108),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u76 Z570 76),Z3718,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1312,Z4124,Z1312,Z1312⟩,Z2005,Z2768⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,(R u44 Z2224 44),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3390,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z982,Z3973,Z982,Z982⟩,Z1710,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4066,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3757,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1347 u59 59),Z4145,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2059,Z2790⟩,⟨⟨(R u1 Z802 1),Z3899,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,Z2277,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3465,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3993,Z1013,Z1013⟩,Z1745,Z2439⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨Z1184,Z4085,Z1184,Z1184⟩,(R u6 Z1925 6),(R Z2697 u115 115)⟩,⟨⟨(R u6 Z653 6),Z3801,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1388,(R u44 Z2121 44),(R u51 Z2813 51)⟩,⟨⟨Z860,Z3917,Z860,Z860⟩,Z1537,Z2317,Z3198⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4011,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1799,(R Z2486 u108 108)⟩,⟨⟨Z493,Z3661,Z493,Z493⟩,⟨(R u57 Z1232 57),Z4104,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1971 7),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3835,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R u44 Z2171 44),Z2859⟩,⟨⟨Z894,Z3935,Z894,Z894⟩,(R (R Z1583 u96 96) u127 127),Z2345,(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z950 u115 115),Z3959,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u1 Z1659 1),Z2379⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4052,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1851 u108 108),Z2580⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3725,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4129,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2023,Z2777⟩,⟨⟨Z749,Z3878,Z749,Z749⟩,Z1487,(R u44 Z2229 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z3981,Z987,Z987⟩,Z1722,Z2410⟩,⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2685⟩,⟨⟨(R Z627 u69 69),Z3775,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4151,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u57 Z2070 57),Z2794⟩,⟨⟨(R u1 Z811 1),Z3905,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2283,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3483,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1754 51),(R u44 Z2448 44)⟩,⟨⟨(R u76 Z450 76),Z3627,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1196,(R Z4090 u96 96),Z1196,Z1196⟩,(R u70 Z1944 70),Z2703⟩,⟨⟨(R u70 Z667 70),Z3810,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1400 u12 12),(R u44 Z2128 44),(R u51 Z2818 51)⟩,⟨⟨Z870,Z3921,Z870,Z870⟩,(R u63 Z1541 63),Z2331,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3521,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1074 6),Z4034,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u44 Z1804 44),(R u57 Z2496 57)⟩,⟨⟨(R u76 Z504 76),Z3670,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1269,Z4109,Z1269,Z1269⟩,(R u7 Z1977 7),Z2755⟩,⟨⟨(R u7 Z703 7),Z3841,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1433,(R u44 Z2177 44),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z900,Z3941,Z900,Z900⟩,Z1589,Z2355,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z3963,Z956,Z956⟩,(R u65 Z1679 65),(R u63 Z2385 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1858,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z584,Z3737,Z584,Z584⟩,⟨Z1327,Z4135,Z1327,Z1327⟩,Z2034,Z2781⟩,⟨⟨Z769,Z3882,Z769,Z769⟩,Z1492,(R u44 Z2237 44),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z993,Z3985,Z993,Z993⟩,Z1730,Z2419⟩,⟨⟨(R u1 Z386 1),Z3606,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1164,Z4075,Z1164,Z1164⟩,(R u6 Z1912 6),Z2689⟩,⟨⟨(R u6 Z638 6),Z3782,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,(R u57 Z2078 57),Z2801⟩,⟨⟨(R u65 Z830 65),Z3909,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2294,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3496,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,Z1768,Z2465⟩,⟨⟨(R u76 Z459 76),Z3641,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1214 u96 96),(R Z4094 u96 96),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1950 70),Z2710⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1409 76),(R Z2142 u58 58),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z876,Z3925,Z876,Z876⟩,(R u63 Z1549 63),Z2335,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3531,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4038,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1822 u52 52),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z516,Z3696,Z516,Z516⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,(R u71 Z1993 71),Z2759⟩,⟨⟨(R u71 Z714 71),Z3860,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),Z2188,Z2897⟩,⟨⟨(R u51 Z907 51),Z3947,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1601,Z2359,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
